/**
 * Minimal, transport-agnostic collaborative sync controller (`SyncClient`) and
 * authoritative room state machine (`SyncRoom`) for `fugue-lemmascript`.
 *
 * Delegates convergence, deduplication, and delta sync directly to the Dafny-verified
 * Fugue CRDT core (`src/fugue.ts`, 15,292 VCs, 0 errors, 0 axioms):
 *   - Immutable 52-bit CSPRNG `replicaId` per client instance (never server-assigned,
 *     never restored from storage for new edits, never remapped):
 *       * `ApplyOpIdempotent` makes duplicate resends, half-open socket packets,
 *         reload-before-ack races, in-flight `persistBatch` reconnects, cloned tabs,
 *         React `<StrictMode>` remounts, and multiple live editors on one page safe
 *         by construction — zero fencing, zero resume tokens, zero Web Locks!
 *   - `ExportDeltaConverges` (Theorem 18): `hello(syncState)` <-> `welcome(delta, serverSyncState)`
 *     followed by `doc.exportDelta(serverSyncState)` converges both peers identically,
 *     including across room restarts.
 *   - `applyOpBatchChecked` (Theorem 14): atomic causal batch validation on `SyncRoom`.
 *   - `FugueDoc` atomic single-press undo/redo (Theorem 16): survives every reconnect
 *     automatically because `onWelcome` never rebuilds the doc or remaps op IDs.
 *
 * Zero framework or platform dependencies: runs in browsers, Node.js, Bun, Deno,
 * and Cloudflare Workers / Durable Objects.
 */

import {
  applyOpBatchChecked,
  binaryFindNode,
  isOpKnownInDvvFast,
  type CursorAnchor,
  type FugueId,
  type FugueOp,
  type VerifiedSyncState,
} from "./fugue.js"
import {
  DEFAULT_MAX_RUN_LEN,
  fugueIdLess,
  isIdInIdSpans,
  isValidPackedLog,
  isValidSortedIdSpans,
  packedOpLogicalLen,
  packLog,
  packSortedIdsToSpans,
  unpackLog,
  type IdSpan,
  type PackedOp,
} from "./fugue_log.js"
import { applyTextDiff, applyTextEdit, FugueDoc, type SyncState, type TextEditHint } from "./doc.js"
import {
  chunkOps,
  encodeIdSpans,
  encodePackedLog,
  fromWireSyncState,
  isSingleCodePoint,
  parseFugueOps,
  parseIdSpanPair,
  parsePackedLog,
  parseSyncState,
  type WireIdSpanPair,
  type WirePackedOp,
} from "./validate.js"

/** Default chunk size for outbound op messages (prevents frame / batch-size rejections). */
export const DEFAULT_OPS_CHUNK_SIZE = 1_000

/** Current `SyncClient.save()` / `SyncClient.load()` snapshot format version (`v0.3` R1 clean break). */
export const SYNC_CLIENT_SNAPSHOT_VERSION = 6

/** Sorted, disjoint insert and delete ID spans (used for compact unacked & atomic-group metadata). */
export interface IdSpanPair {
  inserts: IdSpan[]
  deletes: IdSpan[]
}

function hasMixedInsertAndDeleteOps(ops: readonly FugueOp[]): boolean {
  let hasInsert = false
  let hasDelete = false
  for (let i = 0; i < ops.length; i++) {
    if (ops[i].tag === "insert") hasInsert = true
    else hasDelete = true
    if (hasInsert && hasDelete) return true
  }
  return false
}

function hasSelfCancellingDeleteOps(ops: readonly FugueOp[]): boolean {
  let insertedIds: Set<string> | null = null
  for (let i = 0; i < ops.length; i++) {
    const op = ops[i]
    if (op.tag === "insert") {
      if (!insertedIds) insertedIds = new Set<string>()
      insertedIds.add(`${op.id.replica}:${op.id.counter}`)
    }
  }
  if (!insertedIds) return false
  for (let i = 0; i < ops.length; i++) {
    const op = ops[i]
    if (op.tag === "delete" && insertedIds.has(`${op.target.replica}:${op.target.counter}`)) {
      return true
    }
  }
  return false
}

function parseOpKeyParts(key: string): { kind: "I" | "D"; id: FugueId } | null {
  const first = key.indexOf(":")
  if (first !== 1) return null
  const kind = key[0]
  if (kind !== "I" && kind !== "D") return null
  const second = key.indexOf(":", 2)
  if (second <= 2) return null
  const replica = Number(key.slice(2, second))
  const counter = Number(key.slice(second + 1))
  if (!Number.isSafeInteger(replica) || replica <= 0 || !Number.isSafeInteger(counter) || counter <= 0) {
    return null
  }
  return { kind, id: { replica, counter } }
}

function sortAndDedupIds(ids: FugueId[]): FugueId[] {
  if (ids.length <= 1) return ids
  ids.sort((a, b) => (fugueIdLess(a, b) ? -1 : a.replica === b.replica && a.counter === b.counter ? 0 : 1))
  const out: FugueId[] = [ids[0]]
  for (let i = 1; i < ids.length; i++) {
    const prev = out[out.length - 1]
    const cur = ids[i]
    if (cur.replica !== prev.replica || cur.counter !== prev.counter) {
      out.push(cur)
    }
  }
  return out
}

function encodeOpKeysToSpanPair(keys: Iterable<string>): WireIdSpanPair {
  const insertIds: FugueId[] = []
  const deleteIds: FugueId[] = []
  for (const key of keys) {
    const parsed = parseOpKeyParts(key)
    if (!parsed) continue
    if (parsed.kind === "I") insertIds.push(parsed.id)
    else deleteIds.push(parsed.id)
  }
  const iSpans = packSortedIdsToSpans(sortAndDedupIds(insertIds))
  const dSpans = packSortedIdsToSpans(sortAndDedupIds(deleteIds))
  return {
    i: encodeIdSpans(iSpans),
    d: encodeIdSpans(dSpans),
  }
}

/**
 * Dequeue the next wire batch from a FIFO queue of outbound chunks, coalescing consecutive
 * leading same-tag plain batches (e.g. queued single-keystroke inserts or deletes) up to
 * `maxOps` while keeping any mixed insert+delete replacement batch intact and isolated.
 *
 * Prevents 1-op-per-RTT send-queue backlogs under fast typing or high latency without
 * breaking single-message replacement atomicity.
 */
export function coalesceNextWireBatch(
  queue: FugueOp[][],
  maxOps = DEFAULT_OPS_CHUNK_SIZE,
): FugueOp[] | null {
  const limit = Math.max(1, maxOps)
  while (queue.length > 0 && queue[0].length === 0) {
    queue.shift()
  }
  if (queue.length === 0) return null

  const first = queue.shift()!
  if (hasMixedInsertAndDeleteOps(first) || first.length >= limit) {
    return first
  }

  const firstTag = first[0].tag
  while (queue.length > 0 && queue[0].length === 0) {
    queue.shift()
  }
  if (
    queue.length === 0 ||
    hasMixedInsertAndDeleteOps(queue[0]) ||
    queue[0][0].tag !== firstTag ||
    first.length + queue[0].length > limit
  ) {
    return first
  }

  const merged = first.slice()
  while (queue.length > 0) {
    const next = queue[0]
    if (next.length === 0) {
      queue.shift()
      continue
    }
    if (
      hasMixedInsertAndDeleteOps(next) ||
      next[0].tag !== firstTag ||
      merged.length + next.length > limit
    ) {
      break
    }
    queue.shift()
    for (let i = 0; i < next.length; i++) {
      merged.push(next[i])
    }
  }
  return merged
}

function getWebCrypto():
  | { getRandomValues(arr: ArrayBufferView): ArrayBufferView }
  | undefined {
  const c = (
    globalThis as { crypto?: { getRandomValues?: (arr: ArrayBufferView) => ArrayBufferView } }
  ).crypto
  return c && typeof c.getRandomValues === "function"
    ? (c as { getRandomValues(arr: ArrayBufferView): ArrayBufferView })
    : undefined
}

/**
 * Generate a fresh 52-bit CSPRNG positive safe integer replica ID (`1 .. 2^52 - 1`).
 * Collision probability for 10,000 editing sessions on one document is ~1.1e-8 (32x
 * stronger than Yjs's 32-bit `clientID`), and every value is an exact JS safe integer
 * satisfying Dafny's `replica > 0` precondition.
 *
 * Requires Web Crypto (`crypto.getRandomValues`); throws instead of silently degrading
 * to non-cryptographic `Math.random()`. Pass an explicit `replicaId` option in runtimes
 * without Web Crypto.
 */
export function generateReplicaId(): number {
  const webCrypto = getWebCrypto()
  if (!webCrypto) {
    throw new Error(
      "generateReplicaId requires Web Crypto (crypto.getRandomValues); pass an explicit replicaId in runtimes without it",
    )
  }
  const buf = new Uint32Array(2)
  webCrypto.getRandomValues(buf)
  const high = buf[0] & 0x000f_ffff // 20 bits
  const val = high * 0x1_0000_0000 + buf[1] // 20 + 32 = 52 bits (< 2^53 - 1)
  return val > 0 ? val : 1
}

function makeInstanceId(): string {
  const webCrypto = getWebCrypto()
  if (webCrypto) {
    const bytes = new Uint8Array(8)
    webCrypto.getRandomValues(bytes)
    return Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("")
  }
  return `${Date.now().toString(16)}${Math.floor(Math.random() * 0xffffffff).toString(16).padStart(8, "0")}`
}

export type SyncClientMessage =
  | { type: "hello"; syncState: SyncState }
  | { type: "ops"; ops: FugueOp[] }

export type SyncServerMessage =
  | {
      type: "welcome"
      delta: FugueOp[]
      serverSyncState: SyncState
      /** Required logical room/note ID enforced by `SyncClient` to prevent cross-note uploads. */
      roomId: string
      /**
       * Optional room generation/epoch. Must be set from room creation if purge/restore
       * protection is desired; bumping it prevents stale clients from re-uploading purged text.
       */
      roomEpoch?: string
      /** Optional server-enforced node cap advertised by `SyncRoom` so clients can pre-check capacity. */
      maxNodes?: number
      /** Optional server-enforced per-message op limit so clients can preserve single-message replacement atomicity. */
      maxOpsPerMessage?: number
    }
  | { type: "ops"; ops: FugueOp[] }
  | { type: "ack"; keys: string[] }
  | { type: "rejected"; reason: string; fullOps: FugueOp[] }

export type SyncWelcomeMessage = Extract<SyncServerMessage, { type: "welcome" }>
export type SyncRejectedMessage = Extract<SyncServerMessage, { type: "rejected" }>

export interface RoomMismatchInfo {
  reason: "room_id_mismatch" | "room_epoch_mismatch"
  expectedRoomId: string
  actualRoomId: string
  expectedRoomEpoch: string | null
  actualRoomEpoch: string | null
}

export interface RejectedRollbackResult {
  /**
   * True when this `rejected` frame arrived while already awaiting a post-rejection
   * resync `welcome` (e.g. second/third chunk of a multi-chunk draft). Ignored so
   * earlier recovery text and post-rejection local edits are never clobbered.
   */
  ignored: boolean
  reason: string
  /** Concatenated text of unacked local insert ops rolled back by THIS rejection (empty when `ignored`). */
  rejectedText: string
  /** Cumulative rejected insert text accumulated until `clearRejectedRecoveryText()` is called. */
  cumulativeRejectedText: string
  /** Exact unacked ops rolled back by THIS rejection (empty when `ignored`). */
  rejectedOps: FugueOp[]
  /** Full local document text immediately before rollback. */
  previousText: string
  /** Canonical server document text after rollback. */
  restoredText: string
  /** Fresh `hello` handshake message to send when `!ignored`. */
  resyncHello: Extract<SyncClientMessage, { type: "hello" }>
}

export interface ResetForRoomResult {
  /** Concatenated text of any unacked local insert ops discarded during the room/epoch reset (for user recovery). */
  discardedText: string
  /** Exact unacked ops discarded during reset. */
  discardedOps: FugueOp[]
  /** Fresh `hello` handshake message to send to the new room/epoch. */
  resyncHello: Extract<SyncClientMessage, { type: "hello" }>
}

export interface SyncClientOptions {
  /** Required non-empty logical room/note identifier. */
  roomId: string
  /** Optional server-persisted room generation/epoch (set from room creation for purge/restore protection). */
  roomEpoch?: string | null
  /** Optional single causal op log (preferred v3 path; supersedes `committedOps` + `unsyncedOps`). */
  causalOps?: FugueOp[]
  /** Optional sorted, disjoint unacked ID spans within `causalOps`. */
  unacked?: IdSpanPair
  /** Optional explicit indivisible atomic replacement groups among unacked ops. */
  atomicGroups?: IdSpanPair[]
  /** Optional initial committed operations (convenience path when `causalOps` is omitted). */
  committedOps?: FugueOp[]
  /** Optional initial unacked local operations (convenience path when `causalOps` is omitted). */
  unsyncedOps?: FugueOp[]
  /** Optional deferred same-room peer batches awaiting missing causal parents. */
  pendingPeerBatches?: FugueOp[][]
  /** Optional initial accumulated rejection recovery text. */
  rejectedRecoveryText?: string
  /** Optional explicit replica ID (defaults to a fresh 52-bit CSPRNG safe integer). */
  replicaId?: number
  /** Optional unique client instance ID. */
  instanceId?: string
}

interface SerializedSyncClient {
  version: typeof SYNC_CLIENT_SNAPSHOT_VERSION
  roomId: string
  roomEpoch?: string | null
  rejectedRecoveryText?: string
  causalLog: WirePackedOp[]
  unacked: WireIdSpanPair
  atomicGroups?: WireIdSpanPair[]
  pendingPeerBatches?: WirePackedOp[][]
}

function idKey(id: FugueId): string {
  return `${id.replica}:${id.counter}`
}

/** Deterministic canonical key for a single `FugueOp` (used in `ack` messages and dedup). */
export function fugueOpKey(op: FugueOp): string {
  return op.tag === "insert"
    ? `I:${op.id.replica}:${op.id.counter}`
    : `D:${op.target.replica}:${op.target.counter}`
}

function isPlainRecord(raw: unknown): raw is Record<string, unknown> {
  return typeof raw === "object" && raw !== null && !Array.isArray(raw)
}

/** Build an exact DVV membership predicate backed by Dafny-verified `isOpKnownInDvvFast`. */
export function buildSyncStateKnownChecker(serverState: SyncState): (op: FugueOp) => boolean {
  const totalEntries =
    Object.keys(serverState.vv).length +
    serverState.dots.length +
    serverState.deleted.length
  if (totalEntries <= 128) {
    const verified: VerifiedSyncState = fromWireSyncState(serverState)
    return (op) => isOpKnownInDvvFast(verified, op)
  }
  const dots = new Set(serverState.dots)
  const deleted = new Set(serverState.deleted)
  return (op) => {
    if (op.tag === "insert") {
      const prefix = serverState.vv[op.id.replica] ?? 0
      if (op.id.counter > 0 && op.id.counter <= prefix) return true
      return dots.has(idKey(op.id))
    }
    return deleted.has(idKey(op.target))
  }
}

/** Strict parser for untrusted client-to-server wire messages. */
export function parseClientMessage(
  raw: unknown,
  opts: { maxOps?: number; maxSyncStateEntries?: number; allowLegacySurrogate?: boolean } = {},
): SyncClientMessage | null {
  if (!isPlainRecord(raw) || typeof raw.type !== "string") return null
  if (raw.type === "hello") {
    const maxEntries = opts.maxSyncStateEntries ?? Math.max(50_000, opts.maxOps ?? 0)
    const syncState = parseSyncState(raw.syncState, maxEntries)
    if (!syncState) return null
    return { type: "hello", syncState }
  }
  if (raw.type === "ops") {
    const ops = parseFugueOps(raw.ops, {
      maxOps: opts.maxOps ?? 2_000,
      allowLegacySurrogate: opts.allowLegacySurrogate,
    })
    if (!ops) return null
    return { type: "ops", ops }
  }
  return null
}

/** Strict parser for untrusted server-to-client wire messages. */
export function parseServerMessage(
  raw: unknown,
  opts: { maxOps?: number; maxSyncStateEntries?: number; allowLegacySurrogate?: boolean } = {},
): SyncServerMessage | null {
  if (!isPlainRecord(raw) || typeof raw.type !== "string") return null
  const maxOps = opts.maxOps ?? 100_000
  const maxSyncStateEntries = opts.maxSyncStateEntries ?? Math.max(50_000, maxOps)
  if (raw.type === "welcome") {
    const delta = parseFugueOps(raw.delta, {
      maxOps,
      allowLegacySurrogate: opts.allowLegacySurrogate ?? true,
    })
    const serverSyncState = parseSyncState(raw.serverSyncState, maxSyncStateEntries)
    if (!delta || !serverSyncState) return null
    if (typeof raw.roomId !== "string" || raw.roomId.length === 0) return null
    let roomEpoch: string | undefined
    if ("roomEpoch" in raw && raw.roomEpoch !== undefined) {
      if (typeof raw.roomEpoch !== "string" || raw.roomEpoch.length === 0) return null
      roomEpoch = raw.roomEpoch
    }
    let maxNodes: number | undefined
    if ("maxNodes" in raw && raw.maxNodes !== undefined) {
      if (
        typeof raw.maxNodes !== "number" ||
        !Number.isInteger(raw.maxNodes) ||
        raw.maxNodes <= 0
      ) {
        return null
      }
      maxNodes = raw.maxNodes
    }
    let maxOpsPerMessage: number | undefined
    if ("maxOpsPerMessage" in raw && raw.maxOpsPerMessage !== undefined) {
      if (
        typeof raw.maxOpsPerMessage !== "number" ||
        !Number.isInteger(raw.maxOpsPerMessage) ||
        raw.maxOpsPerMessage <= 0
      ) {
        return null
      }
      maxOpsPerMessage = raw.maxOpsPerMessage
    }
    return {
      type: "welcome",
      delta,
      serverSyncState,
      roomId: raw.roomId,
      ...(roomEpoch !== undefined ? { roomEpoch } : {}),
      ...(maxNodes !== undefined ? { maxNodes } : {}),
      ...(maxOpsPerMessage !== undefined ? { maxOpsPerMessage } : {}),
    }
  }
  if (raw.type === "ops") {
    const ops = parseFugueOps(raw.ops, {
      maxOps,
      allowLegacySurrogate: opts.allowLegacySurrogate ?? true,
    })
    if (!ops) return null
    return { type: "ops", ops }
  }
  if (raw.type === "ack") {
    if (!Array.isArray(raw.keys) || raw.keys.length > maxOps) return null
    const keys: string[] = new Array(raw.keys.length)
    for (let i = 0; i < raw.keys.length; i++) {
      if (typeof raw.keys[i] !== "string") return null
      keys[i] = raw.keys[i]
    }
    return { type: "ack", keys }
  }
  if (raw.type === "rejected") {
    if (typeof raw.reason !== "string") return null
    const fullOps = parseFugueOps(raw.fullOps, {
      maxOps,
      allowLegacySurrogate: opts.allowLegacySurrogate ?? true,
    })
    if (!fullOps) return null
    return { type: "rejected", reason: raw.reason, fullOps }
  }
  return null
}

/**
 * Minimal, transport-agnostic collaborative Fugue client controller.
 *
 * Holds ONE `FugueDoc` with an immutable 52-bit CSPRNG `replicaId` and delegates
 * sync directly to Dafny Theorem 18 (`ExportDeltaConverges`) and `ApplyOpIdempotent`.
 */
export class SyncClient {
  private doc: FugueDoc
  private readonly replicaId: number
  private readonly instanceId: string
  private roomId: string
  private roomEpoch: string | null
  private roomMismatch: RoomMismatchInfo | null = null
  private unackedOps: FugueOp[] = []
  private unackedKeys = new Set<string>()
  private atomicGroups: Array<Set<string>> = []
  private atomicGroupKeys = new Set<string>()
  private pendingPeerBatches: FugueOp[][] = []
  private lastServerSyncState: SyncState | null = null
  private serverMaxNodes: number | null = null
  private serverMaxOpsPerMessage: number | null = null
  private committedRevision = 0
  private connected = false
  private awaitingResync = false
  private rejected = false
  private lastRejectReason: string | null = null
  private rejectedRecoveryText: string
  private listeners = new Set<(client: SyncClient) => void>()

  constructor(options: SyncClientOptions) {
    if (!options || typeof options.roomId !== "string" || options.roomId.length === 0) {
      throw new Error("SyncClient requires a non-empty roomId")
    }
    this.replicaId = options.replicaId ?? generateReplicaId()
    this.instanceId = options.instanceId ?? makeInstanceId()
    this.roomId = options.roomId
    this.roomEpoch = options.roomEpoch ?? null
    this.rejectedRecoveryText = options.rejectedRecoveryText ?? ""
    this.doc = new FugueDoc(this.replicaId)

    if (options.causalOps !== undefined) {
      if (options.causalOps.length > 0) {
        const checked = this.doc.applyBatchChecked(options.causalOps)
        if (!checked.ok) {
          throw new Error("Invalid non-causal or conflicting causalOps in SyncClient")
        }
        const unacked = options.unacked
        if (unacked && (unacked.inserts.length > 0 || unacked.deletes.length > 0)) {
          if (
            !isValidSortedIdSpans(unacked.inserts) ||
            !isValidSortedIdSpans(unacked.deletes)
          ) {
            throw new Error("Invalid unacked IdSpans in SyncClient")
          }
          for (const op of options.causalOps) {
            const matched =
              op.tag === "insert"
                ? isIdInIdSpans(unacked.inserts, op.id)
                : isIdInIdSpans(unacked.deletes, op.target)
            if (matched) {
              const k = fugueOpKey(op)
              if (!this.unackedKeys.has(k)) {
                this.unackedKeys.add(k)
                this.unackedOps.push(op)
              }
            }
          }
        }
      }
    } else {
      const committedOps = options.committedOps ?? []
      const unsyncedOps = options.unsyncedOps ?? []
      if (committedOps.length > 0 && unsyncedOps.length > 0) {
        const combined = new Array<FugueOp>(committedOps.length + unsyncedOps.length)
        let k = 0
        for (let i = 0; i < committedOps.length; i++) combined[k++] = committedOps[i]
        for (let i = 0; i < unsyncedOps.length; i++) combined[k++] = unsyncedOps[i]
        this.doc.applyRemoteOps(combined)
      } else if (committedOps.length > 0) {
        this.doc.applyRemoteOps(committedOps)
      } else if (unsyncedOps.length > 0) {
        this.doc.applyRemoteOps(unsyncedOps)
      }
      if (unsyncedOps.length > 0) {
        for (const op of unsyncedOps) {
          const k = fugueOpKey(op)
          if (!this.unackedKeys.has(k)) {
            this.unackedKeys.add(k)
            this.unackedOps.push(op)
          }
        }
      }
    }

    if (options.atomicGroups && options.atomicGroups.length > 0 && this.unackedKeys.size > 0) {
      for (const groupSpec of options.atomicGroups) {
        if (groupSpec.inserts.length === 0 && groupSpec.deletes.length === 0) continue
        if (
          !isValidSortedIdSpans(groupSpec.inserts) ||
          !isValidSortedIdSpans(groupSpec.deletes)
        ) {
          throw new Error("Invalid atomicGroups IdSpans in SyncClient")
        }
        const groupKeys = new Set<string>()
        for (const sp of groupSpec.inserts) {
          for (let k = 0; k < sp.len; k++) {
            const key = `I:${sp.replica}:${sp.start + k}`
            if (this.unackedKeys.has(key) && !this.atomicGroupKeys.has(key)) {
              this.atomicGroupKeys.add(key)
              groupKeys.add(key)
            }
          }
        }
        for (const sp of groupSpec.deletes) {
          for (let k = 0; k < sp.len; k++) {
            const key = `D:${sp.replica}:${sp.start + k}`
            if (this.unackedKeys.has(key) && !this.atomicGroupKeys.has(key)) {
              this.atomicGroupKeys.add(key)
              groupKeys.add(key)
            }
          }
        }
        if (groupKeys.size > 0) {
          this.atomicGroups.push(groupKeys)
        }
      }
    }

    if (options.pendingPeerBatches && options.pendingPeerBatches.length > 0) {
      for (const batch of options.pendingPeerBatches) {
        if (batch.length > 0) this.pendingPeerBatches.push(batch.slice())
      }
      this.drainPendingPeerBatches(true)
    }
  }

  subscribe(listener: (client: SyncClient) => void): () => void {
    this.listeners.add(listener)
    return () => {
      this.listeners.delete(listener)
    }
  }

  private notify(): void {
    for (const listener of this.listeners) {
      listener(this)
    }
  }

  getDoc(): FugueDoc {
    return this.doc
  }

  getReplicaId(): number {
    return this.replicaId
  }

  getInstanceId(): string {
    return this.instanceId
  }

  getRoomId(): string {
    return this.roomId
  }

  getRoomEpoch(): string | null {
    return this.roomEpoch
  }

  getRoomMismatch(): RoomMismatchInfo | null {
    return this.roomMismatch
  }

  getText(): string {
    return this.doc.toString()
  }

  getNodeCount(): number {
    return this.doc.nodeCount
  }

  /** Server-advertised `maxNodes` cap from the latest `welcome`, or `null` if unknown. */
  getServerMaxNodes(): number | null {
    return this.serverMaxNodes
  }

  /** Server-advertised `maxOpsPerMessage` cap from the latest `welcome`, or `null` if unknown. */
  getServerMaxOpsPerMessage(): number | null {
    return this.serverMaxOpsPerMessage
  }

  /** Monotonic counter bumped whenever server-confirmed state changes (used by persistence to skip unchanged committed saves). */
  getCommittedRevision(): number {
    return this.committedRevision
  }

  getLastServerSyncState(): SyncState | null {
    return this.lastServerSyncState
  }

  getCommittedOpLog(): FugueOp[] {
    const all = this.doc.getOpLog()
    if (this.unackedKeys.size === 0) return all
    return all.filter((op) => !this.unackedKeys.has(fugueOpKey(op)))
  }

  getUnsyncedOps(): FugueOp[] {
    return this.unackedOps.slice()
  }

  getPendingPeerBatchCount(): number {
    return this.pendingPeerBatches.length
  }

  /** Number of active unacknowledged atomic replacement groups tracked for reconnect/chunking. */
  getAtomicGroupCount(): number {
    return this.atomicGroups.length
  }

  hasUnsyncedOps(): boolean {
    return this.unackedOps.length > 0 || this.pendingPeerBatches.length > 0
  }

  isConnected(): boolean {
    return this.connected
  }

  isAwaitingResync(): boolean {
    return this.awaitingResync
  }

  wasRejected(): boolean {
    return this.rejected
  }

  getLastRejectReason(): string | null {
    return this.lastRejectReason
  }

  /** Cumulative rejected insert text preserved across multi-chunk / repeated rejections until dismissed. */
  getRejectedRecoveryText(): string {
    return this.rejectedRecoveryText
  }

  /** Clear accumulated rejection recovery text (e.g. when the user dismisses the recovery banner). */
  clearRejectedRecoveryText(): void {
    if (this.rejectedRecoveryText.length === 0) return
    this.rejectedRecoveryText = ""
    this.notify()
  }

  canUndo(): boolean {
    return this.doc.canUndo()
  }

  canRedo(): boolean {
    return this.doc.canRedo()
  }

  /** Number of new CRDT nodes the next `undo()` call would insert (for capacity preflight). */
  peekUndoInsertCount(): number {
    return this.doc.peekUndoInsertCount()
  }

  /** Number of new CRDT nodes the next `redo()` call would insert (for capacity preflight). */
  peekRedoInsertCount(): number {
    return this.doc.peekRedoInsertCount()
  }

  createAnchor(index: number, bias: "left" | "right" = "right"): CursorAnchor {
    return this.doc.createAnchor(index, bias)
  }

  resolveAnchor(anchor: CursorAnchor): number {
    return this.doc.resolveAnchor(anchor)
  }

  utf16ToOffset(utf16Index: number): number {
    return this.doc.utf16ToOffset(utf16Index)
  }

  offsetToUtf16(nodeOffset: number): number {
    return this.doc.offsetToUtf16(nodeOffset)
  }

  /** Dotted Version Vector of all ops in `this.doc` (backed by Dafny-verified `computeVerifiedSyncState`). */
  getSyncStateForHandshake(): SyncState {
    return this.doc.getSyncState()
  }

  /** Build the outbound `hello` handshake message (`{ type: "hello", syncState }`). */
  createHelloMessage(): Extract<SyncClientMessage, { type: "hello" }> {
    return {
      type: "hello",
      syncState: this.doc.getSyncState(),
    }
  }

  private static hasMixedInsertAndDelete(ops: readonly FugueOp[]): boolean {
    return hasMixedInsertAndDeleteOps(ops)
  }

  private addAtomicGroupFromOps(ops: readonly FugueOp[]): void {
    if (ops.length === 0 || this.unackedKeys.size === 0) return
    const group = new Set<string>()
    for (let i = 0; i < ops.length; i++) {
      const k = fugueOpKey(ops[i])
      if (this.unackedKeys.has(k) && !this.atomicGroupKeys.has(k)) {
        this.atomicGroupKeys.add(k)
        group.add(k)
      }
    }
    if (group.size > 0) {
      this.atomicGroups.push(group)
    }
  }

  /**
   * Filter tracked atomic groups to ops still unacknowledged.
   * Deliberately preserves a group even when only inserts or only deletes remain,
   * pruning a group ONLY once all of its ops have been confirmed.
   */
  private pruneAtomicGroups(): void {
    if (this.atomicGroups.length === 0) return
    if (this.unackedKeys.size === 0) {
      this.atomicGroups = []
      this.atomicGroupKeys.clear()
      return
    }
    const surviving: Array<Set<string>> = []
    const nextClaimed = new Set<string>()
    for (const g of this.atomicGroups) {
      const next = new Set<string>()
      for (const k of g) {
        if (this.unackedKeys.has(k)) {
          next.add(k)
          nextClaimed.add(k)
        }
      }
      if (next.size > 0) surviving.push(next)
    }
    this.atomicGroups = surviving
    this.atomicGroupKeys = nextClaimed
  }

  /**
   * Partition causally ordered outbound ops into wire chunks while strictly preserving
   * explicit `atomicGroups` boundaries (including groups where only inserts or only
   * deletes remain after partial ack/welcome filtering) whenever the group fits within
   * `maxOpsPerMessage`. Never reorders ops across causal dependencies.
   */
  private chunkOpsWithAtomicGroups(ops: FugueOp[], chunkSize?: number): FugueOp[][] {
    if (ops.length === 0) return []
    const maxPerMsg = this.serverMaxOpsPerMessage
    const effectiveChunk =
      chunkSize ??
      (maxPerMsg !== null
        ? Math.min(DEFAULT_OPS_CHUNK_SIZE, maxPerMsg)
        : DEFAULT_OPS_CHUNK_SIZE)
    const maxAtomic =
      chunkSize ?? (maxPerMsg !== null ? maxPerMsg : DEFAULT_OPS_CHUNK_SIZE)

    if (this.atomicGroups.length === 0) {
      return chunkOps(ops, effectiveChunk)
    }

    const opToGroup = new Map<string, number>()
    for (let g = 0; g < this.atomicGroups.length; g++) {
      for (const k of this.atomicGroups[g]) {
        opToGroup.set(k, g)
      }
    }

    const bounds = new Map<number, { start: number; end: number }>()
    for (let i = 0; i < ops.length; i++) {
      const g = opToGroup.get(fugueOpKey(ops[i]))
      if (g === undefined) continue
      const existing = bounds.get(g)
      if (!existing) {
        bounds.set(g, { start: i, end: i })
      } else {
        existing.end = i
      }
    }

    if (bounds.size === 0) {
      return chunkOps(ops, effectiveChunk)
    }

    const intervals = Array.from(bounds.values()).sort((a, b) => a.start - b.start)
    const merged: Array<{ start: number; end: number }> = [intervals[0]]
    for (let i = 1; i < intervals.length; i++) {
      const prev = merged[merged.length - 1]
      const cur = intervals[i]
      if (cur.start <= prev.end) {
        prev.end = Math.max(prev.end, cur.end)
      } else {
        merged.push(cur)
      }
    }

    const chunks: FugueOp[][] = []
    let pos = 0
    for (const iv of merged) {
      if (pos < iv.start) {
        for (const c of chunkOps(ops.slice(pos, iv.start), effectiveChunk)) {
          chunks.push(c)
        }
      }
      const atomicSeg = ops.slice(iv.start, iv.end + 1)
      if (atomicSeg.length <= maxAtomic) {
        chunks.push(atomicSeg)
      } else {
        for (const c of chunkOps(atomicSeg, effectiveChunk)) {
          chunks.push(c)
        }
      }
      pos = iv.end + 1
    }
    if (pos < ops.length) {
      for (const c of chunkOps(ops.slice(pos), effectiveChunk)) {
        chunks.push(c)
      }
    }
    return chunks
  }

  private recordLocalOps(
    ops: FugueOp[],
    chunkSize?: number,
    isAtomicReplacement?: boolean,
  ): { ops: FugueOp[]; opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    if (ops.length === 0) return { ops: [], opsToSend: [], chunks: [] }
    return this.recordLocalBatches(
      [{ ops, atomic: isAtomicReplacement ?? SyncClient.hasMixedInsertAndDelete(ops) }],
      chunkSize,
    )
  }

  private recordLocalBatches(
    batches: Array<{ ops: FugueOp[]; atomic: boolean }>,
    chunkSize?: number,
  ): { ops: FugueOp[]; opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    const ops: FugueOp[] = []
    for (const entry of batches) {
      if (entry.ops.length === 0) continue
      for (const op of entry.ops) {
        ops.push(op)
        const k = fugueOpKey(op)
        if (!this.unackedKeys.has(k)) {
          this.unackedKeys.add(k)
          this.unackedOps.push(op)
        }
      }
      if (entry.atomic) {
        this.addAtomicGroupFromOps(entry.ops)
      }
    }
    if (ops.length === 0) return { ops: [], opsToSend: [], chunks: [] }
    if (this.connected) {
      this.rejected = false
      return { ops, opsToSend: ops, chunks: this.chunkOpsWithAtomicGroups(ops, chunkSize) }
    }
    return { ops, opsToSend: [], chunks: [] }
  }

  insert(
    index: number,
    text: string,
    chunkSize?: number,
  ): { ops: FugueOp[]; opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    if (text.length === 0) return { ops: [], opsToSend: [], chunks: [] }
    const clamped = Math.max(0, Math.min(index, this.doc.length))
    const ops = this.doc.insert(clamped, text)
    const out = this.recordLocalOps(ops, chunkSize)
    this.notify()
    return out
  }

  delete(
    index: number,
    count: number,
    chunkSize?: number,
  ): { ops: FugueOp[]; opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    if (count <= 0) return { ops: [], opsToSend: [], chunks: [] }
    const ops = this.doc.delete(index, count)
    const out = this.recordLocalOps(ops, chunkSize)
    if (ops.length > 0) this.notify()
    return out
  }

  replace(
    index: number,
    deleteCount: number,
    text: string,
    chunkSize?: number,
  ): { ops: FugueOp[]; opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    const ops = this.doc.replace(index, deleteCount, text)
    const out = this.recordLocalOps(ops, chunkSize)
    if (ops.length > 0) this.notify()
    return out
  }

  applyLocalText(
    nextText: string,
    chunkSize?: number,
  ): { ops: FugueOp[]; opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    const ops = applyTextDiff(this.doc, nextText)
    if (ops.length === 0) return { ops: [], opsToSend: [], chunks: [] }
    const out = this.recordLocalOps(ops, chunkSize)
    this.notify()
    return out
  }

  /**
   * Selection-aware local text edit: uses the browser's pre/post-edit selection
   * and `inputType` via `applyTextEdit` so insertions and deletions among identical
   * neighboring characters emit exact Fugue positions (preserving non-interleaving!).
   */
  applyTextEdit(
    nextText: string,
    hint?: TextEditHint,
    chunkSize?: number,
  ): { ops: FugueOp[]; opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    const ops = applyTextEdit(this.doc, nextText, hint)
    if (ops.length === 0) return { ops: [], opsToSend: [], chunks: [] }
    const out = this.recordLocalOps(ops, chunkSize)
    this.notify()
    return out
  }

  private anchorAfterLocalOps(ops: FugueOp[]): CursorAnchor | null {
    if (ops.length === 0) return null
    const anchors: CursorAnchor[] = []
    for (const op of ops) {
      if (op.tag === "insert") anchors.push({ id: op.id, bias: "right" })
    }
    const hasInserts = anchors.length > 0
    if (!hasInserts) {
      for (const op of ops) {
        if (op.tag === "delete") anchors.push({ id: op.target, bias: "left" })
      }
    }
    const offsets = this.doc.resolveAnchors(anchors)
    let best = 0
    for (let i = 1; i < offsets.length; i++) {
      if (hasInserts ? offsets[i] > offsets[best] : offsets[i] < offsets[best]) best = i
    }
    return anchors[best]
  }

  undo(chunkSize?: number): {
    ops: FugueOp[]
    opsToSend: FugueOp[]
    chunks: FugueOp[][]
    caretAnchor: CursorAnchor | null
  } {
    const hadUndo = this.doc.canUndo()
    const ops = this.doc.undo()
    if (ops.length === 0) {
      if (hadUndo) this.notify()
      return { ops: [], opsToSend: [], chunks: [], caretAnchor: null }
    }
    const { opsToSend, chunks } = this.recordLocalOps(ops, chunkSize)
    const caretAnchor = this.anchorAfterLocalOps(ops)
    this.notify()
    return { ops, opsToSend, chunks, caretAnchor }
  }

  redo(chunkSize?: number): {
    ops: FugueOp[]
    opsToSend: FugueOp[]
    chunks: FugueOp[][]
    caretAnchor: CursorAnchor | null
  } {
    const hadRedo = this.doc.canRedo()
    const ops = this.doc.redo()
    if (ops.length === 0) {
      if (hadRedo) this.notify()
      return { ops: [], opsToSend: [], chunks: [], caretAnchor: null }
    }
    const { opsToSend, chunks } = this.recordLocalOps(ops, chunkSize)
    const caretAnchor = this.anchorAfterLocalOps(ops)
    this.notify()
    return { ops, opsToSend, chunks, caretAnchor }
  }

  /**
   * Handle `welcome` from `SyncRoom` (direct execution of Dafny Theorem 18 `ExportDeltaConverges`):
   *   1. Verify `roomId` and `roomEpoch` (refusing to sync or upload ops on mismatch!).
   *   2. Apply `msg.delta` directly to `this.doc` (preserving undo/redo & cursor anchors!).
   *   3. Export exact missing ops via `this.doc.exportDelta(msg.serverSyncState)` — never remapping IDs.
   */
  onWelcome(
    msg: SyncWelcomeMessage,
    chunkSize?: number,
  ): {
    opsToSend: FugueOp[]
    chunks: FugueOp[][]
    mismatch: RoomMismatchInfo | null
  } {
    const incomingRoomId = msg.roomId
    const incomingRoomEpoch = msg.roomEpoch ?? null

    if (incomingRoomId !== this.roomId) {
      const mismatch: RoomMismatchInfo = {
        reason: "room_id_mismatch",
        expectedRoomId: this.roomId,
        actualRoomId: incomingRoomId,
        expectedRoomEpoch: this.roomEpoch,
        actualRoomEpoch: incomingRoomEpoch,
      }
      this.connected = false
      this.awaitingResync = false
      this.roomMismatch = mismatch
      this.notify()
      return { opsToSend: [], chunks: [], mismatch }
    }

    if (this.roomEpoch !== null && incomingRoomEpoch !== this.roomEpoch) {
      const mismatch: RoomMismatchInfo = {
        reason: "room_epoch_mismatch",
        expectedRoomId: this.roomId,
        actualRoomId: incomingRoomId,
        expectedRoomEpoch: this.roomEpoch,
        actualRoomEpoch: incomingRoomEpoch,
      }
      this.connected = false
      this.awaitingResync = false
      this.roomMismatch = mismatch
      this.notify()
      return { opsToSend: [], chunks: [], mismatch }
    }

    this.roomId = incomingRoomId
    if (incomingRoomEpoch !== null) this.roomEpoch = incomingRoomEpoch
    if (typeof msg.maxNodes === "number") this.serverMaxNodes = msg.maxNodes
    if (typeof msg.maxOpsPerMessage === "number") {
      this.serverMaxOpsPerMessage = msg.maxOpsPerMessage
    }
    this.roomMismatch = null

    if (msg.delta.length > 0) {
      this.doc.applyDelta(msg.delta)
    }
    // Retry any deferred same-room peer batches whose dependencies just arrived in `msg.delta`
    // while recording any mixed replacement batches into `atomicGroups` so group boundaries
    // survive reconnect chunking (including when only inserts or only deletes remain).
    const drained = this.drainPendingPeerBatches(false)
    const opsToSend = this.doc.exportDelta(msg.serverSyncState)
    this.unackedOps = opsToSend.slice()
    this.unackedKeys = new Set(opsToSend.map(fugueOpKey))
    this.pruneAtomicGroups()
    for (const entry of drained.appliedBatches) {
      if (entry.atomic) {
        this.addAtomicGroupFromOps(entry.ops)
      }
    }
    // If a fitting delta contains an offline undo/delete cancelling an unacked insert in the
    // same delta, send it in one message so the undone character can never publish on its own.
    // Otherwise preserve explicit `atomicGroups` boundaries in exact causal order.
    const chunks =
      chunkSize === undefined &&
      this.serverMaxOpsPerMessage !== null &&
      opsToSend.length > 0 &&
      opsToSend.length <= this.serverMaxOpsPerMessage &&
      hasSelfCancellingDeleteOps(opsToSend)
        ? [opsToSend]
        : this.chunkOpsWithAtomicGroups(opsToSend, chunkSize)
    this.lastServerSyncState = msg.serverSyncState
    this.committedRevision += 1
    this.connected = true
    this.awaitingResync = false
    this.rejected = false
    this.lastRejectReason = null

    this.notify()
    return {
      opsToSend,
      chunks,
      mismatch: null,
    }
  }

  /**
   * Drain any deferred local-peer batches whose causal parents have now arrived.
   * Each ready batch is integrated atomically via `applyBatchChecked` and retains its
   * original replacement atomicity flag even if some ops were already present in `this.doc`.
   */
  private drainPendingPeerBatches(
    recordAsUnacked: boolean,
    chunkSize?: number,
  ): {
    applied: FugueOp[]
    appliedBatches: Array<{ ops: FugueOp[]; atomic: boolean }>
    opsToSend: FugueOp[]
    chunks: FugueOp[][]
  } {
    if (this.pendingPeerBatches.length === 0) {
      return { applied: [], appliedBatches: [], opsToSend: [], chunks: [] }
    }
    const allApplied: FugueOp[] = []
    const appliedBatches: Array<{ ops: FugueOp[]; atomic: boolean }> = []

    let progressed = true
    while (progressed && this.pendingPeerBatches.length > 0) {
      progressed = false
      const stillPending: FugueOp[][] = []
      for (const batch of this.pendingPeerBatches) {
        const checked = this.doc.applyBatchChecked(batch)
        if (checked.ok) {
          progressed = true
          if (checked.applied.length > 0) {
            appliedBatches.push({
              ops: checked.applied,
              atomic: SyncClient.hasMixedInsertAndDelete(batch),
            })
            for (const op of checked.applied) allApplied.push(op)
          }
        } else {
          stillPending.push(batch)
        }
      }
      this.pendingPeerBatches = stillPending
    }

    if (recordAsUnacked && appliedBatches.length > 0) {
      const out = this.recordLocalBatches(appliedBatches, chunkSize)
      return {
        applied: allApplied,
        appliedBatches,
        opsToSend: out.opsToSend,
        chunks: out.chunks,
      }
    }
    return { applied: allApplied, appliedBatches, opsToSend: [], chunks: [] }
  }

  /**
   * Apply broadcast remote operations from `SyncRoom`.
   * Ignored unless `this.connected === true` so unverified broadcasts arriving before
   * `welcome` or after a room/epoch mismatch are never merged into the wrong note.
   *
   * If any deferred local-peer batches (`applyLocalPeerOps`) were waiting on parents
   * delivered in `ops`, they are integrated atomically here, tracked as unconfirmed
   * (`unackedOps`), and returned in `peerOpsToSend` / `peerChunks` for immediate relay.
   */
  onRemoteOps(
    ops: FugueOp[],
    chunkSize?: number,
  ): { applied: number; peerOpsToSend: FugueOp[]; peerChunks: FugueOp[][] } {
    if (!this.connected || ops.length === 0) {
      return { applied: 0, peerOpsToSend: [], peerChunks: [] }
    }
    const res = this.doc.applyRemoteOps(ops)
    let removedUnacked = false
    if (this.unackedKeys.size > 0) {
      const incoming = new Set(ops.map(fugueOpKey))
      const next: FugueOp[] = []
      const nextKeys = new Set<string>()
      for (const op of this.unackedOps) {
        const k = fugueOpKey(op)
        if (incoming.has(k)) {
          removedUnacked = true
        } else {
          next.push(op)
          nextKeys.add(k)
        }
      }
      if (removedUnacked) {
        this.unackedOps = next
        this.unackedKeys = nextKeys
        this.pruneAtomicGroups()
      }
    }
    const drained = this.drainPendingPeerBatches(true, chunkSize)
    if (res.applied > 0 || removedUnacked) {
      this.committedRevision += 1
    }
    if (res.applied > 0 || removedUnacked || drained.applied.length > 0) {
      this.notify()
    }
    return {
      applied: res.applied + drained.applied.length,
      peerOpsToSend: drained.opsToSend,
      peerChunks: drained.chunks,
    }
  }

  /**
   * Integrate an operation batch from a trusted same-room local peer (e.g. same-browser
   * `BroadcastChannel` tab sync).
   *
   * Uses `applyBatchChecked` to integrate the peer batch atomically as a unit: if any
   * causal parent is missing (e.g. BroadcastChannel beat the WebSocket carrying an
   * insertion's parent), the ENTIRE batch is deferred in `pendingPeerBatches` (never
   * leaking a replacement's deletion without its insertion) and retried automatically
   * when dependencies arrive via `onRemoteOps`, `onWelcome`, or another peer batch.
   *
   * Newly integrated peer ops are recorded as unconfirmed (`unackedOps`) until server
   * confirmation arrives, and when `this.connected === true`, `opsToSend` / `chunks` are
   * returned so an online tab forwards them before dependent local writes.
   */
  applyLocalPeerOps(
    roomId: string,
    ops: FugueOp[],
    chunkSize?: number,
  ): { applied: number; deferred: boolean; opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    if (roomId !== this.roomId) {
      throw new Error(
        `SyncClient.applyLocalPeerOps roomId mismatch: expected ${JSON.stringify(this.roomId)}, got ${JSON.stringify(roomId)}`,
      )
    }
    if (ops.length === 0) {
      return { applied: 0, deferred: false, opsToSend: [], chunks: [] }
    }
    const checked = this.doc.applyBatchChecked(ops)
    if (!checked.ok) {
      this.pendingPeerBatches.push(ops.slice())
      this.notify()
      return { applied: 0, deferred: true, opsToSend: [], chunks: [] }
    }

    const drained = this.drainPendingPeerBatches(false)
    const combinedBatches =
      checked.applied.length > 0
        ? [
            { ops: checked.applied, atomic: SyncClient.hasMixedInsertAndDelete(ops) },
            ...drained.appliedBatches,
          ]
        : drained.appliedBatches
    const out = this.recordLocalBatches(combinedBatches, chunkSize)
    const totalApplied = checked.applied.length + drained.applied.length

    if (totalApplied > 0) {
      this.notify()
    }
    return {
      applied: totalApplied,
      deferred: false,
      opsToSend: out.opsToSend,
      chunks: out.chunks,
    }
  }

  /**
   * Called when the room confirms our ops were durably persisted.
   * Also checks that every acked op is present in `this.doc` (returning `needsResync: true`
   * if an ack arrives for an op rolled back by an earlier stale rejection snapshot!).
   */
  onAck(keys: string[]): { needsResync: boolean } {
    if (keys.length === 0 || this.awaitingResync) return { needsResync: false }
    const acked = new Set(keys)
    let changed = false
    const remaining: FugueOp[] = []
    const remainingKeys = new Set<string>()
    for (const op of this.unackedOps) {
      const k = fugueOpKey(op)
      if (acked.has(k)) {
        changed = true
      } else {
        remaining.push(op)
        remainingKeys.add(k)
      }
    }

    const tree = this.doc.getTree()
    let needsResync = false
    for (const key of acked) {
      const parts = key.split(":")
      if (parts.length !== 3) continue
      const kind = parts[0]
      const replica = Number(parts[1])
      const counter = Number(parts[2])
      if (!Number.isSafeInteger(replica) || !Number.isSafeInteger(counter)) continue
      const idx = binaryFindNode(tree, { replica, counter })
      if (kind === "I") {
        if (idx < 0) {
          needsResync = true
          break
        }
      } else if (kind === "D") {
        if (idx < 0 || !tree[idx].deleted) {
          needsResync = true
          break
        }
      }
    }

    if (needsResync) {
      this.connected = false
      this.awaitingResync = true
    }

    if (changed || needsResync) {
      this.unackedOps = remaining
      this.unackedKeys = remainingKeys
      if (changed) {
        this.pruneAtomicGroups()
        this.committedRevision += 1
      }
      this.notify()
    }
    return { needsResync }
  }

  /**
   * Extract visible unacked characters in canonical document order immediately
   * before rollback or reset (excluding characters the user inserted and later deleted).
   */
  private extractVisibleUnackedText(): string {
    if (this.unackedOps.length === 0) return ""
    const unackedInsertIds = new Set<string>()
    for (const op of this.unackedOps) {
      if (op.tag === "insert") {
        unackedInsertIds.add(idKey(op.id))
      }
    }
    if (unackedInsertIds.size === 0) return ""
    const visible = this.doc.getVisibleNodes()
    const chars: string[] = []
    for (const node of visible) {
      if (unackedInsertIds.has(idKey(node.id))) {
        chars.push(node.value)
      }
    }
    return chars.join("")
  }

  /**
   * Roll back strictly to canonical server state on permanent policy rejection
   * (`canWrite === false` or `maxNodes` cap), preserving the monotonic counter floor
   * on `this.replicaId` so subsequent edits never reuse `(replica, counter)` IDs.
   *
   * Multi-chunk / repeated rejection safety:
   *   - Sets `connected = false` and `awaitingResync = true` until a fresh `hello` -> `welcome`
   *     resync completes (preventing silent divergence from later server commits).
   *   - Ignores redundant `rejected` frames arriving while `awaitingResync === true` so
   *     chunk #2/#3 rejections never overwrite recovery text or wipe new local edits.
   *   - Extracts visible unacked characters in document order before rollback and appends
   *     them to `rejectedRecoveryText` until `clearRejectedRecoveryText()`.
   */
  onRejected(msg: SyncRejectedMessage): RejectedRollbackResult {
    const previousText = this.doc.toString()
    if (this.awaitingResync) {
      return {
        ignored: true,
        reason: msg.reason,
        rejectedText: "",
        cumulativeRejectedText: this.rejectedRecoveryText,
        rejectedOps: [],
        previousText,
        restoredText: previousText,
        resyncHello: this.createHelloMessage(),
      }
    }

    const rejectedOps = this.unackedOps.slice()
    const rejectedText = this.extractVisibleUnackedText()

    const prevCounter = this.doc.getCounter()
    this.doc = new FugueDoc(this.replicaId)
    if (msg.fullOps.length > 0) {
      this.doc.applyRemoteOps(msg.fullOps)
    }
    this.doc.setMinCounter(prevCounter)

    this.connected = false
    this.awaitingResync = true
    this.rejected = true
    this.lastRejectReason = msg.reason
    if (rejectedText.length > 0) {
      this.rejectedRecoveryText += rejectedText
    }
    this.unackedOps = []
    this.unackedKeys = new Set()
    this.atomicGroups = []
    this.atomicGroupKeys.clear()
    this.pendingPeerBatches = []
    this.lastServerSyncState = this.doc.getSyncState()
    this.committedRevision += 1

    const resyncHello = this.createHelloMessage()
    this.notify()
    return {
      ignored: false,
      reason: msg.reason,
      rejectedText,
      cumulativeRejectedText: this.rejectedRecoveryText,
      rejectedOps,
      previousText,
      restoredText: this.doc.toString(),
      resyncHello,
    }
  }

  /**
   * Recover cleanly from a `room_epoch_mismatch` (server purge/restore) or explicit room reset:
   * extracts any visible unacked characters in document order as recovery text, resets the local
   * tree to empty while preserving the monotonic counter floor on `this.replicaId`, rebinds
   * `(roomId, roomEpoch)`, and returns a fresh `resyncHello` ready to handshake with the new epoch.
   */
  resetForRoom(roomId: string, roomEpoch: string | null = null): ResetForRoomResult {
    if (typeof roomId !== "string" || roomId.length === 0) {
      throw new Error("resetForRoom requires a non-empty roomId")
    }
    const discardedOps = this.unackedOps.slice()
    const discardedText = this.extractVisibleUnackedText()

    const prevCounter = this.doc.getCounter()
    this.doc = new FugueDoc(this.replicaId)
    this.doc.setMinCounter(prevCounter)

    this.roomId = roomId
    this.roomEpoch = roomEpoch
    this.roomMismatch = null
    this.connected = false
    this.awaitingResync = false
    this.rejected = false
    this.lastRejectReason = null
    if (discardedText.length > 0) {
      this.rejectedRecoveryText += discardedText
    }
    this.unackedOps = []
    this.unackedKeys = new Set()
    this.atomicGroups = []
    this.atomicGroupKeys.clear()
    this.pendingPeerBatches = []
    this.lastServerSyncState = null
    this.committedRevision += 1

    const resyncHello = this.createHelloMessage()
    this.notify()
    return { discardedText, discardedOps, resyncHello }
  }

  onDisconnect(): void {
    if (!this.connected && !this.awaitingResync) return
    this.connected = false
    this.awaitingResync = false
    this.notify()
  }

  /**
   * Serialize client state into the compact `v0.3` R1 snapshot (`version: 6`):
   *   - ONE compressed causal operation log (`causalLog: WirePackedOp[]`)
   *   - Compact sorted `IdSpan` membership for unacknowledged ops (`unacked`)
   *   - Explicit indivisible `atomicGroups` among unacked ops (omitted when empty)
   *   - Separately packed `pendingPeerBatches` preserving deferred batch boundaries
   *   - `roomId`, optional `roomEpoch`, optional `rejectedRecoveryText`
   *
   * NEVER serializes `replicaId`, so reloading or cloning storage always mints a
   * fresh 52-bit `replicaId` for future edits while keeping existing ops' IDs intact.
   */
  save(): string {
    const packedCausal = packLog(this.doc.getOpLog(), DEFAULT_MAX_RUN_LEN)
    const causalLog = encodePackedLog(packedCausal)
    const unacked = encodeOpKeysToSpanPair(this.unackedKeys)
    const atomicGroups =
      this.atomicGroups.length > 0
        ? this.atomicGroups.map((g) => encodeOpKeysToSpanPair(g))
        : undefined
    const pendingPeerBatches =
      this.pendingPeerBatches.length > 0
        ? this.pendingPeerBatches.map((b) =>
            encodePackedLog(packLog(b, DEFAULT_MAX_RUN_LEN)),
          )
        : undefined
    const payload: SerializedSyncClient = {
      version: SYNC_CLIENT_SNAPSHOT_VERSION,
      roomId: this.roomId,
      ...(this.roomEpoch !== null ? { roomEpoch: this.roomEpoch } : {}),
      ...(this.rejectedRecoveryText.length > 0
        ? { rejectedRecoveryText: this.rejectedRecoveryText }
        : {}),
      causalLog,
      unacked,
      ...(atomicGroups ? { atomicGroups } : {}),
      ...(pendingPeerBatches ? { pendingPeerBatches } : {}),
    }
    return JSON.stringify(payload)
  }

  static load(
    raw: string,
    options: { replicaId?: number; roomId?: string; roomEpoch?: string | null; maxOps?: number } = {},
  ): SyncClient {
    const parsed = JSON.parse(raw) as Partial<SerializedSyncClient>
    if (!isPlainRecord(parsed) || parsed.version !== SYNC_CLIENT_SNAPSHOT_VERSION) {
      throw new Error(
        `Invalid serialized SyncClient snapshot (expected version ${SYNC_CLIENT_SNAPSHOT_VERSION})`,
      )
    }
    if (
      parsed.rejectedRecoveryText !== undefined &&
      typeof parsed.rejectedRecoveryText !== "string"
    ) {
      throw new Error("Invalid serialized SyncClient snapshot")
    }
    if (
      parsed.roomEpoch !== undefined &&
      parsed.roomEpoch !== null &&
      (typeof parsed.roomEpoch !== "string" || parsed.roomEpoch.length === 0)
    ) {
      throw new Error("Invalid serialized SyncClient snapshot")
    }

    const maxOps = options.maxOps ?? 1_000_000
    const packedCausal = parsePackedLog(parsed.causalLog, { maxOps })
    if (!packedCausal) {
      throw new Error("Invalid serialized SyncClient snapshot")
    }
    const causalOps = unpackLog(packedCausal)

    const parsedUnacked = parseIdSpanPair(parsed.unacked, {
      maxLogicalIds: causalOps.length,
    })
    if (!parsedUnacked) {
      throw new Error("Invalid serialized SyncClient snapshot")
    }

    let atomicGroups: IdSpanPair[] | undefined
    let expectedAtomicCounts: number[] | undefined
    if (parsed.atomicGroups !== undefined) {
      if (
        !Array.isArray(parsed.atomicGroups) ||
        parsed.atomicGroups.length > parsedUnacked.totalLogicalIds
      ) {
        throw new Error("Invalid serialized SyncClient snapshot")
      }
      atomicGroups = []
      expectedAtomicCounts = []
      let totalGroupIds = 0
      for (const rawGroup of parsed.atomicGroups) {
        const remaining = parsedUnacked.totalLogicalIds - totalGroupIds
        if (remaining <= 0) {
          throw new Error("Invalid serialized SyncClient snapshot")
        }
        const g = parseIdSpanPair(rawGroup, { maxLogicalIds: remaining })
        if (!g || g.totalLogicalIds === 0) {
          throw new Error("Invalid serialized SyncClient snapshot")
        }
        totalGroupIds += g.totalLogicalIds
        atomicGroups.push({ inserts: g.inserts, deletes: g.deletes })
        expectedAtomicCounts.push(g.totalLogicalIds)
      }
    }

    let pendingPeerBatches: FugueOp[][] | undefined
    if (parsed.pendingPeerBatches !== undefined) {
      if (
        !Array.isArray(parsed.pendingPeerBatches) ||
        parsed.pendingPeerBatches.length > maxOps
      ) {
        throw new Error("Invalid serialized SyncClient snapshot")
      }
      pendingPeerBatches = []
      let totalDeferredOps = 0
      for (const rawBatch of parsed.pendingPeerBatches) {
        const remaining = maxOps - totalDeferredOps
        if (remaining < 0) {
          throw new Error("Invalid serialized SyncClient snapshot")
        }
        const packedBatch = parsePackedLog(rawBatch, { maxOps: remaining })
        if (!packedBatch) {
          throw new Error("Invalid serialized SyncClient snapshot")
        }
        const batch = unpackLog(packedBatch)
        totalDeferredOps += batch.length
        if (batch.length > 0) pendingPeerBatches.push(batch)
      }
    }

    const snapshotRoomId =
      typeof parsed.roomId === "string" && parsed.roomId.length > 0 ? parsed.roomId : null
    if (snapshotRoomId !== null && options.roomId !== undefined && options.roomId !== snapshotRoomId) {
      throw new Error(
        `SyncClient.load roomId mismatch: snapshot has ${JSON.stringify(snapshotRoomId)}, options passed ${JSON.stringify(options.roomId)}`,
      )
    }
    const roomId =
      snapshotRoomId ??
      (typeof options.roomId === "string" && options.roomId.length > 0 ? options.roomId : "")
    if (roomId.length === 0) {
      throw new Error("SyncClient.load requires a non-empty roomId in snapshot or options")
    }

    const snapshotRoomEpoch =
      typeof parsed.roomEpoch === "string" && parsed.roomEpoch.length > 0 ? parsed.roomEpoch : null
    if (
      snapshotRoomEpoch !== null &&
      options.roomEpoch !== undefined &&
      options.roomEpoch !== snapshotRoomEpoch
    ) {
      throw new Error(
        `SyncClient.load roomEpoch mismatch: snapshot has ${JSON.stringify(snapshotRoomEpoch)}, options passed ${JSON.stringify(options.roomEpoch)}; use resetForRoom() to move to a new epoch`,
      )
    }
    const roomEpoch =
      snapshotRoomEpoch ??
      (typeof options.roomEpoch === "string" && options.roomEpoch.length > 0
        ? options.roomEpoch
        : null)

    const client = new SyncClient({
      roomId,
      roomEpoch,
      causalOps,
      unacked: { inserts: parsedUnacked.inserts, deletes: parsedUnacked.deletes },
      atomicGroups,
      rejectedRecoveryText: parsed.rejectedRecoveryText ?? "",
      replicaId: options.replicaId,
    })

    // Verify every serialized unacked & atomic-group ID matched a unique op in `causalLog`
    if (client.unackedKeys.size !== parsedUnacked.totalLogicalIds) {
      throw new Error("Invalid serialized SyncClient snapshot: unacked IDs not found in causalLog")
    }
    if (expectedAtomicCounts) {
      if (client.atomicGroups.length !== expectedAtomicCounts.length) {
        throw new Error("Invalid serialized SyncClient snapshot: invalid atomicGroups")
      }
      for (let i = 0; i < expectedAtomicCounts.length; i++) {
        if (client.atomicGroups[i].size !== expectedAtomicCounts[i]) {
          throw new Error("Invalid serialized SyncClient snapshot: atomicGroups not subset of unacked")
        }
      }
    }

    if (pendingPeerBatches && pendingPeerBatches.length > 0) {
      for (const batch of pendingPeerBatches) {
        client.pendingPeerBatches.push(batch)
      }
      client.drainPendingPeerBatches(true)
    }

    return client
  }
}

export interface SyncRoomOptions<TMeta = unknown> {
  /**
   * Required non-empty logical room/note identifier sent in every `welcome` so
   * `SyncClient` unconditionally refuses to merge or upload ops across mismatched notes.
   */
  roomId: string
  /**
   * Optional server-persisted room generation/epoch sent in `welcome`. Must be set
   * from room creation if purge/restore protection is desired; bumping it prevents
   * stale offline clients from re-uploading purged text.
   */
  roomEpoch?: string
  /** Maximum total Fugue tree nodes including tombstones (default: 50_000). Deletes remain allowed at cap. */
  maxNodes?: number
  /** Maximum ops accepted in a single client message (default: 2_000). */
  maxOpsPerMessage?: number
  /** Optional write authorization hook (e.g. RBAC editor/owner check). */
  canWrite?: (sessionId: string, meta: TMeta | undefined) => boolean
  /**
   * Optional authenticated user/principal ID for a session. When provided, each
   * newly seen `replicaId` is bound to its first writer's owner ID so another
   * authenticated writer cannot forge future counters under someone else's `replicaId`
   * (while the same user's own reloaded/second tab can finish syncing unacked ops).
   */
  getOwnerId?: (sessionId: string, meta: TMeta | undefined) => string | undefined
  /** Optional persisted `(replicaId, ownerId)` map to restore on room restart. */
  replicaOwners?: Iterable<readonly [number, string]>
  /** Allow legacy UTF-16 lone surrogate ops (default: false for live wire traffic). */
  allowLegacySurrogate?: boolean
}

export type HandleHelloResult =
  | { ok: true; welcome: SyncWelcomeMessage }
  | { ok: false; reason: string }

export type HandleOpsResult =
  | {
      ok: true
      ack: Extract<SyncServerMessage, { type: "ack" }>
      /** Ops to broadcast to OTHER connected sessions (null if all duplicates). */
      broadcast: Extract<SyncServerMessage, { type: "ops" }> | null
      /** Newly integrated ops to persist as a single batch row (empty if all duplicates). */
      persistedOps: FugueOp[]
    }
  | {
      ok: false
      /** Present on permanent policy/validation rejection (client rolls back and resyncs). */
      rejected?: SyncRejectedMessage
      /** True when the server should close the socket instead of rolling back client text (e.g. unknown session). */
      shouldCloseSocket?: boolean
      reason?: string
    }

export interface PersistBatchMeta {
  /** Brand-new `(replicaId, ownerId)` bindings introduced by this batch (when `getOwnerId` is configured). */
  newReplicaOwners: Array<[number, string]>
}

export type HandleOpsAsyncResult =
  | Extract<HandleOpsResult, { ok: true }>
  | {
      ok: false
      rejected?: SyncRejectedMessage
      /** Present if `persistBatch` threw; transport should close the socket (1011) so the client reconnects and resends. */
      saveError?: unknown
      shouldCloseSocket?: boolean
      reason?: string
    }

/**
 * Minimal, transport-agnostic authoritative room state machine.
 *
 * Delegates idempotence, commutativity, causal batch validation, and delta sync
 * directly to the Dafny-verified Fugue CRDT core (`applyOpBatchChecked`,
 * `computeVerifiedSyncState`, `exportDeltaVerified`), leaving only:
 *   - Session registration & RBAC (`canWrite`)
 *   - Optional cross-user `replicaOwner` binding (`getOwnerId`)
 *   - Strict untrusted JSON validation & `maxNodes` / `maxOpsPerMessage` limits
 *   - FIFO-serialized transactional `persistBatch` (`handleOpsAsync`)
 */
export class SyncRoom<TMeta = unknown> {
  private doc: FugueDoc
  private readonly roomId: string
  private readonly roomEpoch?: string
  private readonly maxNodes: number
  private readonly maxOpsPerMessage: number
  private readonly canWrite?: (sessionId: string, meta: TMeta | undefined) => boolean
  private readonly getOwnerId?: (sessionId: string, meta: TMeta | undefined) => string | undefined
  private readonly allowLegacySurrogate: boolean
  private sessions = new Map<string, { meta: TMeta | undefined; awaitingResync: boolean }>()
  private replicaOwner = new Map<number, string>()
  private writeQueue: Promise<unknown> = Promise.resolve()

  constructor(options: SyncRoomOptions<TMeta>) {
    if (!options || typeof options.roomId !== "string" || options.roomId.length === 0) {
      throw new Error("SyncRoom requires a non-empty roomId")
    }
    this.doc = new FugueDoc(1)
    this.roomId = options.roomId
    this.roomEpoch = options.roomEpoch
    this.maxNodes = options.maxNodes ?? 50_000
    this.maxOpsPerMessage = options.maxOpsPerMessage ?? 2_000
    this.canWrite = options.canWrite
    this.getOwnerId = options.getOwnerId
    this.allowLegacySurrogate = options.allowLegacySurrogate ?? false
    if (options.replicaOwners) {
      for (const [rep, owner] of options.replicaOwners) {
        this.replicaOwner.set(rep, owner)
      }
    }
  }

  /** Rehydrate a `SyncRoom` from persisted op batches (e.g., SQLite / Postgres / DO rows). */
  static fromOpBatches<TMeta = unknown>(
    batches: Iterable<readonly FugueOp[]>,
    options: SyncRoomOptions<TMeta>,
  ): SyncRoom<TMeta> {
    const room = new SyncRoom<TMeta>(options)
    const allOps: FugueOp[] = []
    for (const batch of batches) {
      for (const op of batch) allOps.push(op)
    }
    if (allOps.length > 0) {
      room.doc.applyRemoteOps(allOps)
    }
    return room
  }

  /**
   * Rehydrate a `SyncRoom` from persisted compressed `PackedOp[]` batches (`v0.3` R1).
   * Strictly validates every run (bounds, no root-left, valid Unicode scalar values, and
   * `maxNodes` capacity) and replays the complete history atomically via `applyBatchChecked`
   * (rejecting missing parents and conflicting duplicate insertions).
   */
  static fromPackedBatches<TMeta = unknown>(
    batches: Iterable<readonly PackedOp[]>,
    options: SyncRoomOptions<TMeta>,
  ): SyncRoom<TMeta> {
    const room = new SyncRoom<TMeta>(options)
    const allOps: FugueOp[] = []
    for (const batch of batches) {
      const arr = Array.isArray(batch) ? (batch as PackedOp[]) : Array.from(batch)
      if (!isValidPackedLog(arr)) {
        throw new Error("Invalid PackedOp batch in SyncRoom.fromPackedBatches")
      }
      for (let i = 0; i < arr.length; i++) {
        const op = arr[i]
        const logicalLen = packedOpLogicalLen(op)
        if (logicalLen >= room.maxNodes) {
          throw new Error(
            `PackedOp batch exceeds room document size limit (${room.maxNodes} nodes)`,
          )
        }
        if (op.tag === "insertRun") {
          if (op.parent.replica === 0 && op.parent.counter === 0 && op.side === "left") {
            throw new Error("Invalid PackedOp batch: root cannot have a left child")
          }
          for (let k = 0; k < op.values.length; k++) {
            if (!isSingleCodePoint(op.values[k])) {
              throw new Error(
                "Invalid PackedOp batch: insertRun requires valid Unicode scalar values",
              )
            }
          }
        }
      }
      const unpacked = unpackLog(arr)
      for (let i = 0; i < unpacked.length; i++) allOps.push(unpacked[i])
    }
    if (allOps.length > 0) {
      const checked = room.doc.applyBatchChecked(allOps)
      if (!checked.ok) {
        throw new Error(
          "Invalid PackedOp history in SyncRoom.fromPackedBatches: non-causal or conflicting ops",
        )
      }
      if (room.doc.nodeCount > room.maxNodes) {
        throw new Error(
          `PackedOp history exceeds room document size limit (${room.maxNodes} nodes)`,
        )
      }
    }
    return room
  }

  getDoc(): FugueDoc {
    return this.doc
  }

  getRoomId(): string {
    return this.roomId
  }

  getRoomEpoch(): string | undefined {
    return this.roomEpoch
  }

  getText(): string {
    return this.doc.toString()
  }

  getOpLog(): FugueOp[] {
    return this.doc.getOpLog()
  }

  /** Return the room's causal operation log compressed via Dafny-verified `packLog`. */
  getPackedOpLog(maxRunLen = DEFAULT_MAX_RUN_LEN): PackedOp[] {
    return packLog(this.doc.getOpLog(), maxRunLen)
  }

  getNodeCount(): number {
    return this.doc.nodeCount
  }

  getSessionIds(): string[] {
    return Array.from(this.sessions.keys())
  }

  getReplicaOwners(): Array<[number, string]> {
    return Array.from(this.replicaOwner.entries())
  }

  /**
   * Register (or idempotently re-register) a connected session.
   * Safe to call repeatedly—for example, when re-attaching open hibernated WebSockets
   * on Cloudflare Durable Object wakeup via `ws.deserializeAttachment()`.
   */
  connect(sessionId: string, meta?: TMeta): void {
    const existing = this.sessions.get(sessionId)
    if (existing) {
      existing.meta = meta
    } else {
      this.sessions.set(sessionId, { meta, awaitingResync: false })
    }
  }

  /**
   * Mark `sessionId` as awaiting a fresh `hello` resync and build a `SyncRejectedMessage`.
   * Once rejected, `SyncRoom` refuses further `ops` from that session until `handleHello`
   * succeeds—so even a pipelining client cannot commit trailing delete chunks after an
   * earlier insert chunk fails (or after a transport-level payload-size rejection).
   */
  rejectSession(sessionId: string, reason: string): SyncRejectedMessage {
    const session = this.sessions.get(sessionId)
    if (session) session.awaitingResync = true
    return {
      type: "rejected",
      reason,
      fullOps: this.doc.getOpLog(),
    }
  }

  /** Update session metadata (e.g. role change from editor to viewer). */
  updateSessionMeta(sessionId: string, meta: TMeta): void {
    const existing = this.sessions.get(sessionId)
    if (existing) existing.meta = meta
  }

  /** Disconnect a session. */
  disconnect(sessionId: string): void {
    this.sessions.delete(sessionId)
  }

  private extractRawSyncState(rawSyncStateOrHello: unknown): unknown {
    if (
      isPlainRecord(rawSyncStateOrHello) &&
      rawSyncStateOrHello.type === "hello" &&
      "syncState" in rawSyncStateOrHello
    ) {
      return rawSyncStateOrHello.syncState
    }
    return rawSyncStateOrHello
  }

  /**
   * Synchronously process an incoming `hello` handshake from `sessionId`.
   * Safe even while an async `persistBatch` is in flight: any op resent with its
   * immutable `(replica, counter)` is deduplicated by Dafny `ApplyOpIdempotent`.
   */
  handleHello(sessionId: string, rawSyncStateOrHello: unknown): HandleHelloResult {
    const session = this.sessions.get(sessionId)
    if (!session) return { ok: false, reason: "unknown session" }
    const maxSyncEntries = Math.max(50_000, this.maxNodes)
    const syncState = parseSyncState(this.extractRawSyncState(rawSyncStateOrHello), maxSyncEntries)
    if (!syncState) return { ok: false, reason: "invalid syncState" }
    session.awaitingResync = false
    return {
      ok: true,
      welcome: {
        type: "welcome",
        delta: this.doc.exportDelta(syncState),
        serverSyncState: this.doc.getSyncState(),
        roomId: this.roomId,
        maxNodes: this.maxNodes,
        maxOpsPerMessage: this.maxOpsPerMessage,
        ...(this.roomEpoch !== undefined ? { roomEpoch: this.roomEpoch } : {}),
      },
    }
  }

  /**
   * Queue-serialized async `hello` handshake: waits for any in-flight `persistBatch`
   * before computing `welcome.delta` & `serverSyncState` (avoiding redundant resends).
   */
  handleHelloAsync(sessionId: string, rawSyncStateOrHello: unknown): Promise<HandleHelloResult> {
    const run = async (): Promise<HandleHelloResult> =>
      this.handleHello(sessionId, rawSyncStateOrHello)
    const resultPromise = this.writeQueue.then(run, run)
    this.writeQueue = resultPromise.then(
      () => undefined,
      () => undefined,
    )
    return resultPromise
  }

  private validateOpsForSession(
    sessionId: string,
    rawOps: unknown,
  ):
    | { ok: true; ops: FugueOp[]; ownerId: string | undefined; newReplicas: Set<number> }
    | { ok: false; rejected?: SyncRejectedMessage; shouldCloseSocket?: boolean; reason?: string } {
    const reject = (reason: string): { ok: false; rejected: SyncRejectedMessage } => ({
      ok: false,
      rejected: this.rejectSession(sessionId, reason),
    })

    const session = this.sessions.get(sessionId)
    if (!session) {
      // Do NOT roll back client edits if a room woke without re-registering `connect()` —
      // tell the transport to close the socket so the client reconnects and resyncs cleanly.
      return { ok: false, shouldCloseSocket: true, reason: "unknown session" }
    }
    if (session.awaitingResync) {
      return reject("session awaiting resync after rejection")
    }
    if (this.canWrite && !this.canWrite(sessionId, session.meta)) {
      return reject("write permission denied")
    }

    if (Array.isArray(rawOps) && rawOps.length > this.maxOpsPerMessage) {
      return reject(`batch size limit (${this.maxOpsPerMessage} ops) exceeded`)
    }

    const ops = parseFugueOps(rawOps, {
      maxOps: this.maxOpsPerMessage,
      allowLegacySurrogate: this.allowLegacySurrogate,
    })
    if (!ops) return reject("invalid ops payload")

    const ownerId = this.getOwnerId?.(sessionId, session.meta)
    const tree = this.doc.getTree()
    const seenNewInserts = new Set<string>()
    const newReplicas = new Set<number>()

    for (const op of ops) {
      if (op.tag === "insert") {
        if (binaryFindNode(tree, op.id) < 0) {
          // New insert: enforce optional cross-user replica ownership
          if (ownerId !== undefined) {
            const existingOwner = this.replicaOwner.get(op.id.replica)
            if (existingOwner !== undefined && existingOwner !== ownerId) {
              return reject("replica ownership mismatch")
            }
            if (existingOwner === undefined) {
              newReplicas.add(op.id.replica)
            }
          }
          seenNewInserts.add(idKey(op.id))
        }
      }
    }

    if (seenNewInserts.size > 0 && this.doc.nodeCount + seenNewInserts.size > this.maxNodes) {
      return reject(`document size limit (${this.maxNodes} nodes) exceeded`)
    }

    return { ok: true, ops, ownerId, newReplicas }
  }

  private recordReplicaOwners(ownerId: string | undefined, newReplicas: Set<number>): void {
    if (ownerId === undefined) return
    for (const rep of newReplicas) {
      if (!this.replicaOwner.has(rep)) {
        this.replicaOwner.set(rep, ownerId)
      }
    }
  }

  /** Synchronously validate and integrate an ops batch from `sessionId`. */
  handleOps(sessionId: string, rawOps: unknown): HandleOpsResult {
    const validated = this.validateOpsForSession(sessionId, rawOps)
    if (!validated.ok) return validated

    const applied = this.doc.applyBatchChecked(validated.ops)
    if (!applied.ok) {
      return {
        ok: false,
        rejected: this.rejectSession(sessionId, "non-causal or conflicting ops"),
      }
    }

    this.recordReplicaOwners(validated.ownerId, validated.newReplicas)
    return {
      ok: true,
      ack: { type: "ack", keys: validated.ops.map(fugueOpKey) },
      broadcast: applied.applied.length > 0 ? { type: "ops", ops: applied.applied } : null,
      persistedOps: applied.applied,
    }
  }

  /**
   * Transactional async version of `handleOps`: serializes concurrent writes in FIFO order,
   * validates causally without mutating `this.doc` before `persistBatch` succeeds (using
   * Dafny-verified `applyOpBatchChecked` for `<= 32` ops and `FugueDoc.applyBatchChecked`
   * on a clone for larger batches), and leaves `this.doc` untouched if persistence throws.
   */
  handleOpsAsync(
    sessionId: string,
    rawOps: unknown,
    persistBatch: (ops: FugueOp[], meta: PersistBatchMeta) => Promise<void> | void,
  ): Promise<HandleOpsAsyncResult> {
    const run = async (): Promise<HandleOpsAsyncResult> => {
      const validated = this.validateOpsForSession(sessionId, rawOps)
      if (!validated.ok) return validated

      const treeBefore = this.doc.getTree()
      let newlyApplied: FugueOp[]
      let stagedDoc: FugueDoc | null = null

      if (validated.ops.length <= 32) {
        const batchRes = applyOpBatchChecked(treeBefore, validated.ops)
        if (!batchRes.ok) {
          return {
            ok: false,
            rejected: this.rejectSession(sessionId, "non-causal or conflicting ops"),
          }
        }
        newlyApplied = []
        const seenKeys = new Set<string>()
        const newlyInserted = new Set<string>()
        for (const op of validated.ops) {
          const k = fugueOpKey(op)
          if (seenKeys.has(k)) continue
          seenKeys.add(k)
          if (op.tag === "insert") {
            if (binaryFindNode(treeBefore, op.id) < 0) {
              newlyInserted.add(idKey(op.id))
              newlyApplied.push(op)
            }
          } else {
            const tKey = idKey(op.target)
            const idx = binaryFindNode(treeBefore, op.target)
            if (newlyInserted.has(tKey) || (idx >= 0 && !treeBefore[idx].deleted)) {
              newlyApplied.push(op)
            }
          }
        }
      } else {
        stagedDoc = FugueDoc.cloneWithReplica(this.doc, 1)
        const applied = stagedDoc.applyBatchChecked(validated.ops)
        if (!applied.ok) {
          return {
            ok: false,
            rejected: this.rejectSession(sessionId, "non-causal or conflicting ops"),
          }
        }
        newlyApplied = applied.applied
      }

      if (newlyApplied.length > 0) {
        const newReplicaOwners: Array<[number, string]> =
          validated.ownerId !== undefined
            ? Array.from(validated.newReplicas, (rep) => [rep, validated.ownerId!] as [number, string])
            : []
        try {
          await persistBatch(newlyApplied, { newReplicaOwners })
        } catch (saveError) {
          return { ok: false, saveError, shouldCloseSocket: true }
        }
        if (stagedDoc && this.doc.getTree() === treeBefore) {
          this.doc = stagedDoc
        } else {
          this.doc.applyBatchChecked(validated.ops)
        }
        this.recordReplicaOwners(validated.ownerId, validated.newReplicas)
      }

      return {
        ok: true,
        ack: { type: "ack", keys: validated.ops.map(fugueOpKey) },
        broadcast: newlyApplied.length > 0 ? { type: "ops", ops: newlyApplied } : null,
        persistedOps: newlyApplied,
      }
    }

    const resultPromise = this.writeQueue.then(run, run)
    this.writeQueue = resultPromise.then(
      () => undefined,
      () => undefined,
    )
    return resultPromise
  }
}
