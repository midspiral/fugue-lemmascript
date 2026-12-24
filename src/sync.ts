/**
 * Transport-agnostic collaborative sync controller (`SyncClient`) and
 * authoritative room state machine (`SyncRoom`) for `fugue-lemmascript`.
 *
 * Built directly on the Dafny-verified core (`src/fugue.ts`, 17,215 VCs, 0 errors, 0 axioms):
 *   - `applyOpBatchChecked` (atomic causal batch validation, zero orphan buffering)
 *   - `remapUnsyncedOps` (op-level remapping onto fresh server-assigned replica IDs,
 *     structurally enforcing Fugue's `PairwiseCompatible` assumption)
 *   - `computeVerifiedSyncState` & `isOpKnownInDvvFast` (exact Dotted Version Vector)
 *   - Left-neighbor `"right"` cursor anchors (proved to preserve multi-delete undo order)
 *
 * Zero framework or platform dependencies: runs in browsers, Node.js, Bun, Deno,
 * and Cloudflare Workers / Durable Objects.
 */

import {
  applyOpBatchChecked,
  binaryFindNode,
  idEq,
  isOpKnownInDvvFast,
  remapUnsyncedOps,
  type CursorAnchor,
  type FugueId,
  type FugueNode,
  type FugueOp,
  type VerifiedSyncState,
} from "./fugue.js"
import { applyTextDiff, FugueDoc, type SyncState } from "./doc.js"
import {
  chunkOps,
  fromWireSyncState,
  parseFugueOps,
  parseSyncState,
} from "./validate.js"

/** Provisional client replica ID used for offline / pre-welcome edits (never sent to server). */
export const PROVISIONAL_REPLICA_ID = 999_999_999

/** Default chunk size for outbound op messages (prevents frame / batch-size rejections). */
export const DEFAULT_OPS_CHUNK_SIZE = 1_000

const EPOCH_STRIDE = 1_048_576 // 2^20 connections per room boot (< 2^52 with 32-bit random epoch)

function randomEpoch(exclude?: ReadonlySet<number>): number {
  const buf = new Uint32Array(1)
  for (let tries = 0; tries < 64; tries++) {
    let e: number
    if (
      typeof globalThis.crypto !== "undefined" &&
      typeof globalThis.crypto.getRandomValues === "function"
    ) {
      globalThis.crypto.getRandomValues(buf)
      e = buf[0] || 1
    } else {
      e = Math.floor(Math.random() * 0xffff_fffe) + 1
    }
    if (!exclude || !exclude.has(e)) return e
  }
  return (Date.now() % 0xffff_fffe) + 1
}

export type SyncClientMessage =
  | { type: "hello"; syncState: SyncState; previousReplicaId?: number }
  | { type: "ops"; ops: FugueOp[] }

export type SyncServerMessage =
  | {
      type: "welcome"
      replicaId: number
      delta: FugueOp[]
      serverSyncState: SyncState
    }
  | { type: "ops"; ops: FugueOp[] }
  | { type: "ack"; keys: string[] }
  | { type: "rejected"; reason: string; fullOps: FugueOp[] }

export type SyncWelcomeMessage = Extract<SyncServerMessage, { type: "welcome" }>
export type SyncRejectedMessage = Extract<SyncServerMessage, { type: "rejected" }>

export interface RejectedRollbackResult {
  reason: string
  /** Concatenated text of unsynced local insert ops that were rolled back (for user copy/recovery). */
  rejectedText: string
  /** Full local document text immediately before rollback. */
  previousText: string
  /** Canonical server document text after rollback. */
  restoredText: string
}

interface SerializedSyncClient {
  version: 3
  ownerTabId?: string
  committedOps: FugueOp[]
  unsyncedOps: FugueOp[]
}

interface UndoUnit {
  id: FugueId
  value: string
}

interface ClientUndoEntry {
  deleted: UndoUnit[]
  inserted: UndoUnit[]
  anchor: CursorAnchor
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

function makeTabId(): string {
  if (typeof globalThis.crypto !== "undefined" && typeof globalThis.crypto.getRandomValues === "function") {
    const bytes = new Uint8Array(8)
    globalThis.crypto.getRandomValues(bytes)
    return Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("")
  }
  return `${Date.now().toString(16)}${Math.floor(Math.random() * 0xffffffff).toString(16).padStart(8, "0")}`
}

function isPlainRecord(raw: unknown): raw is Record<string, unknown> {
  return typeof raw === "object" && raw !== null && !Array.isArray(raw)
}

/** Strict parser for untrusted client-to-server wire messages. */
export function parseClientMessage(
  raw: unknown,
  opts: { maxOps?: number; allowLegacySurrogate?: boolean } = {},
): SyncClientMessage | null {
  if (!isPlainRecord(raw) || typeof raw.type !== "string") return null
  if (raw.type === "hello") {
    const syncState = parseSyncState(raw.syncState)
    if (!syncState) return null
    let previousReplicaId: number | undefined
    if (raw.previousReplicaId !== undefined) {
      if (
        typeof raw.previousReplicaId !== "number" ||
        !Number.isInteger(raw.previousReplicaId) ||
        raw.previousReplicaId <= 0 ||
        raw.previousReplicaId > Number.MAX_SAFE_INTEGER ||
        raw.previousReplicaId === PROVISIONAL_REPLICA_ID
      ) {
        return null
      }
      previousReplicaId = raw.previousReplicaId
    }
    return previousReplicaId !== undefined
      ? { type: "hello", syncState, previousReplicaId }
      : { type: "hello", syncState }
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
  opts: { maxOps?: number; allowLegacySurrogate?: boolean } = {},
): SyncServerMessage | null {
  if (!isPlainRecord(raw) || typeof raw.type !== "string") return null
  const maxOps = opts.maxOps ?? 100_000
  if (raw.type === "welcome") {
    const replicaId = raw.replicaId
    if (
      typeof replicaId !== "number" ||
      !Number.isInteger(replicaId) ||
      replicaId <= 0 ||
      replicaId === PROVISIONAL_REPLICA_ID
    ) {
      return null
    }
    const delta = parseFugueOps(raw.delta, {
      maxOps,
      allowLegacySurrogate: opts.allowLegacySurrogate ?? true,
    })
    const serverSyncState = parseSyncState(raw.serverSyncState)
    if (!delta || !serverSyncState) return null
    return { type: "welcome", replicaId, delta, serverSyncState }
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

function buildServerKnownChecker(serverState: SyncState): (op: FugueOp) => boolean {
  const totalEntries =
    Object.keys(serverState.vv).length +
    serverState.dots.length +
    serverState.deleted.length
  if (totalEntries <= 128) {
    // Delegate directly to Dafny-verified `isOpKnownInDvvFast` (Theorem 15a)
    const verified: VerifiedSyncState = fromWireSyncState(serverState)
    return (op) => isOpKnownInDvvFast(verified, op)
  }
  // Equivalent O(1) Set-backed fast path for large rooms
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

function remapUnsyncedWithMap(
  unsynced: FugueOp[],
  newReplicaId: number,
): { ops: FugueOp[]; idMap: Map<string, FugueId> } {
  const idMap = new Map<string, FugueId>()
  if (unsynced.length === 0) return { ops: [], idMap }

  if (unsynced.length <= 256) {
    // Delegate directly to Dafny-verified `remapUnsyncedOps` (Theorem 14)
    const res = remapUnsyncedOps(unsynced, newReplicaId)
    for (let i = 0; i < res.oldIds.length; i++) {
      idMap.set(idKey(res.oldIds[i]), res.newIds[i])
    }
    return { ops: res.ops, idMap }
  }

  // Equivalent O(N) Map-backed fast path for large offline pastes
  let nextCounter = 0
  const ops: FugueOp[] = new Array(unsynced.length)
  for (let i = 0; i < unsynced.length; i++) {
    const op = unsynced[i]
    if (op.tag === "insert") {
      nextCounter += 1
      const newId: FugueId = { replica: newReplicaId, counter: nextCounter }
      const newParent = idMap.get(idKey(op.parent)) ?? op.parent
      idMap.set(idKey(op.id), newId)
      ops[i] = {
        tag: "insert",
        id: newId,
        parent: newParent,
        side: op.side,
        value: op.value,
      }
    } else {
      const newTarget = idMap.get(idKey(op.target)) ?? op.target
      ops[i] = { tag: "delete", target: newTarget }
    }
  }
  return { ops, idMap }
}

function remapUndoEntries(
  entries: ClientUndoEntry[],
  idMap: Map<string, FugueId>,
): ClientUndoEntry[] {
  if (entries.length === 0 || idMap.size === 0) return entries
  const remap = (id: FugueId): FugueId => idMap.get(idKey(id)) ?? id
  return entries.map((e) => ({
    deleted: e.deleted.map((u) => ({ id: remap(u.id), value: u.value })),
    inserted: e.inserted.map((u) => ({ id: remap(u.id), value: u.value })),
    anchor: { id: remap(e.anchor.id), bias: e.anchor.bias },
  }))
}

/**
 * Transport-agnostic collaborative Fugue client controller.
 *
 * Guarantees (verified by Dafny + exhaustive TLC + 400-trace lossless MBT):
 *   1. Never persists or restores a server-assigned `replicaId` across reloads or
 *      duplicated browser tabs.
 *   2. Keeps all locally authored ops in `unsyncedOps` until explicitly `ack`ed
 *      so silent network drops never lose in-flight edits.
 *   3. Deduplicates reload-before-ack in-flight ops on `welcome` (server-assigned IDs
 *      already in `serverSyncState` are promoted to committed instead of resent).
 *   4. Supports Web Locks cloned-tab deduplication via `ownerTabId` + `dropUnsyncedOps()`.
 *   5. Remaps remaining unsynced ops at the CRDT op level (`remapUnsyncedOps`),
 *      preserving active `CursorAnchor`s and reconnect-surviving multi-step undo/redo.
 *   6. On `rejected`, rolls back strictly to `fullOps`, returns the copyable
 *      `rejectedText`, and clears `assignedReplicaId` so the next reconnect gets a fresh ID.
 */
export class SyncClient {
  private doc: FugueDoc
  private committedDoc: FugueDoc
  private ownerTabId: string
  private assignedReplicaId: number | null = null
  private lastAssignedReplicaId: number | null = null
  private unsyncedOps: FugueOp[] = []
  private undoStack: ClientUndoEntry[] = []
  private redoStack: ClientUndoEntry[] = []
  private connected = false
  private rejected = false
  private lastRejectReason: string | null = null
  private listeners = new Set<(client: SyncClient) => void>()

  constructor(
    committedOps: FugueOp[] = [],
    unsyncedOps: FugueOp[] = [],
    ownerTabId?: string,
  ) {
    this.ownerTabId = ownerTabId || makeTabId()
    this.committedDoc = new FugueDoc(1)
    if (committedOps.length > 0) {
      this.committedDoc.applyRemoteOps(committedOps)
    }
    this.doc = FugueDoc.cloneWithReplica(this.committedDoc, PROVISIONAL_REPLICA_ID)
    if (unsyncedOps.length > 0) {
      this.doc.applyRemoteOps(unsyncedOps)
      this.unsyncedOps = unsyncedOps.slice()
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

  getCommittedDoc(): FugueDoc {
    return this.committedDoc
  }

  getText(): string {
    return this.doc.toString()
  }

  getNodeCount(): number {
    return this.doc.nodeCount
  }

  getOwnerTabId(): string {
    return this.ownerTabId
  }

  setOwnerTabId(id: string): void {
    this.ownerTabId = id
  }

  getAssignedReplicaId(): number | null {
    return this.assignedReplicaId
  }

  getUnsyncedOps(): FugueOp[] {
    return this.unsyncedOps.slice()
  }

  hasUnsyncedOps(): boolean {
    return this.unsyncedOps.length > 0
  }

  isConnected(): boolean {
    return this.connected
  }

  wasRejected(): boolean {
    return this.rejected
  }

  getLastRejectReason(): string | null {
    return this.lastRejectReason
  }

  canUndo(): boolean {
    return this.undoStack.length > 0
  }

  canRedo(): boolean {
    return this.redoStack.length > 0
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

  /**
   * Dotted Version Vector of ONLY server-committed ops (never leaking provisional
   * or unconfirmed local ops into the `hello` handshake).
   */
  getSyncStateForHandshake(): SyncState {
    return this.committedDoc.getSyncState()
  }

  /**
   * Build the outbound `hello` handshake message for a fresh transport connection.
   * Includes `previousReplicaId` on reconnect so `SyncRoom` can immediately fence
   * any half-open old socket and prevent late packets from doubling text.
   */
  createHelloMessage(): Extract<SyncClientMessage, { type: "hello" }> {
    const msg: Extract<SyncClientMessage, { type: "hello" }> = {
      type: "hello",
      syncState: this.getSyncStateForHandshake(),
    }
    if (this.lastAssignedReplicaId !== null) {
      msg.previousReplicaId = this.lastAssignedReplicaId
    }
    return msg
  }

  /**
   * Drop restored or local unacknowledged ops (used when a live duplicated tab detects
   * via Web Locks that the original tab still owns those unsynced ops).
   * Preserves the monotonic counter floor when already welded to an `assignedReplicaId`
   * so calling `dropUnsyncedOps()` after `welcome` NEVER reuses a `(replica, counter)` ID!
   */
  dropUnsyncedOps(): void {
    if (this.unsyncedOps.length === 0) return
    const prevCounter = this.doc.getCounter()
    this.unsyncedOps = []
    this.undoStack = []
    this.redoStack = []
    const replicaId = this.assignedReplicaId ?? PROVISIONAL_REPLICA_ID
    this.doc = FugueDoc.cloneWithReplica(this.committedDoc, replicaId)
    if (this.assignedReplicaId !== null) {
      this.doc.setMinCounter(prevCounter)
    }
    this.notify()
  }

  private recordLocalOps(
    ops: FugueOp[],
    chunkSize = DEFAULT_OPS_CHUNK_SIZE,
  ): { opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    if (ops.length === 0) return { opsToSend: [], chunks: [] }
    // Always record into unsyncedOps (even while connected!) so a silent socket
    // drop before delivery never loses in-flight edits.
    this.unsyncedOps.push(...ops)
    if (this.connected && this.assignedReplicaId !== null) {
      this.rejected = false
      return { opsToSend: ops, chunks: chunkOps(ops, chunkSize) }
    }
    return { opsToSend: [], chunks: [] }
  }

  private pushUndoForOps(ops: FugueOp[]): void {
    if (ops.length === 0) return
    const deleted: UndoUnit[] = []
    const inserted: UndoUnit[] = []
    let tree: ReturnType<FugueDoc["getTree"]> | null = null

    for (const op of ops) {
      if (op.tag === "delete") {
        if (!tree) tree = this.doc.getTree()
        const idx = binaryFindNode(tree, op.target)
        if (idx >= 0) {
          deleted.push({ id: op.target, value: tree[idx].value })
        }
      } else {
        inserted.push({ id: op.id, value: op.value })
      }
    }

    if (deleted.length === 0 && inserted.length === 0) return
    // Anchor to the left neighbor (`bias: "right"`) — proved in Dafny Theorem 16c
    // (`UndoTwoConsecutiveDeletesRestoresExactOrder`) to preserve exact order!
    const firstId = inserted.length > 0 ? inserted[0].id : deleted[0].id
    const start = this.doc.resolveAnchor({ id: firstId, bias: "left" })
    const anchor = this.doc.createAnchor(start, "right")
    this.undoStack.push({ deleted, inserted, anchor })
    this.redoStack = []
  }

  insert(
    index: number,
    text: string,
    chunkSize = DEFAULT_OPS_CHUNK_SIZE,
  ): { opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    if (text.length === 0) return { opsToSend: [], chunks: [] }
    const clamped = Math.max(0, Math.min(index, this.doc.length))
    const ops = this.doc.insert(clamped, text, false)
    this.pushUndoForOps(ops)
    const out = this.recordLocalOps(ops, chunkSize)
    this.notify()
    return out
  }

  delete(
    index: number,
    count: number,
    chunkSize = DEFAULT_OPS_CHUNK_SIZE,
  ): { opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    if (count <= 0) return { opsToSend: [], chunks: [] }
    const ops = this.doc.delete(index, count, false)
    this.pushUndoForOps(ops)
    const out = this.recordLocalOps(ops, chunkSize)
    if (ops.length > 0) this.notify()
    return out
  }

  replace(
    index: number,
    deleteCount: number,
    text: string,
    chunkSize = DEFAULT_OPS_CHUNK_SIZE,
  ): { opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    const ops = this.doc.replace(index, deleteCount, text, false)
    this.pushUndoForOps(ops)
    const out = this.recordLocalOps(ops, chunkSize)
    if (ops.length > 0) this.notify()
    return out
  }

  applyLocalText(
    nextText: string,
    chunkSize = DEFAULT_OPS_CHUNK_SIZE,
  ): { opsToSend: FugueOp[]; chunks: FugueOp[][] } {
    const ops = applyTextDiff(this.doc, nextText)
    if (ops.length === 0) return { opsToSend: [], chunks: [] }
    this.pushUndoForOps(ops)
    const out = this.recordLocalOps(ops, chunkSize)
    this.notify()
    return out
  }

  private anchorAfterLocalOps(ops: FugueOp[]): CursorAnchor | null {
    if (ops.length === 0) return null
    let bestAnchor: CursorAnchor | null = null
    let bestOffset = -1
    let isInsertBatch = false

    for (const op of ops) {
      if (op.tag === "insert") {
        isInsertBatch = true
        const anchor: CursorAnchor = { id: op.id, bias: "right" }
        const offset = this.doc.resolveAnchor(anchor)
        if (bestAnchor === null || offset > bestOffset) {
          bestAnchor = anchor
          bestOffset = offset
        }
      }
    }
    if (isInsertBatch && bestAnchor) return bestAnchor

    for (const op of ops) {
      if (op.tag === "delete") {
        const anchor: CursorAnchor = { id: op.target, bias: "left" }
        const offset = this.doc.resolveAnchor(anchor)
        if (bestAnchor === null || offset < bestOffset) {
          bestAnchor = anchor
          bestOffset = offset
        }
      }
    }
    return bestAnchor
  }

  private applyUndoEntry(
    entry: ClientUndoEntry,
    restFrom: ClientUndoEntry[],
    otherStack: ClientUndoEntry[],
  ): {
    ops: FugueOp[]
    inverse: ClientUndoEntry
    nextFrom: ClientUndoEntry[]
    nextOther: ClientUndoEntry[]
  } {
    const ops: FugueOp[] = []
    const newlyDeleted: UndoUnit[] = []
    const newlyInserted: UndoUnit[] = []

    if (entry.inserted.length > 0) {
      const tree = this.doc.getTree()
      const delOps: FugueOp[] = []
      for (const u of entry.inserted) {
        if (binaryFindNode(tree, u.id) >= 0) {
          delOps.push({ tag: "delete", target: u.id })
          newlyDeleted.push(u)
        }
      }
      if (delOps.length > 0) {
        this.doc.applyRemoteOps(delOps)
        ops.push(...delOps)
      }
    }

    const idMap = new Map<string, FugueId>()
    if (entry.deleted.length > 0) {
      const pos = this.doc.resolveAnchor(entry.anchor)
      const insOps = this.doc.insert(
        pos,
        entry.deleted.map((u) => u.value).join(""),
        false,
      )
      ops.push(...insOps)
      let idx = 0
      for (const op of insOps) {
        if (op.tag === "insert") {
          newlyInserted.push({ id: op.id, value: op.value })
          if (idx < entry.deleted.length) {
            idMap.set(idKey(entry.deleted[idx].id), op.id)
          }
          idx += 1
        }
      }
    }

    const inverse: ClientUndoEntry = {
      deleted: newlyDeleted,
      inserted: newlyInserted,
      anchor: entry.anchor,
    }

    return {
      ops,
      inverse,
      nextFrom: remapUndoEntries(restFrom, idMap),
      nextOther: remapUndoEntries(otherStack, idMap),
    }
  }

  undo(chunkSize = DEFAULT_OPS_CHUNK_SIZE): {
    opsToSend: FugueOp[]
    chunks: FugueOp[][]
    caretAnchor: CursorAnchor | null
  } {
    if (this.undoStack.length === 0) {
      return { opsToSend: [], chunks: [], caretAnchor: null }
    }
    const entry = this.undoStack[this.undoStack.length - 1]
    const restUndo = this.undoStack.slice(0, -1)
    const { ops, inverse, nextFrom, nextOther } = this.applyUndoEntry(
      entry,
      restUndo,
      this.redoStack,
    )
    this.undoStack = nextFrom
    this.redoStack = [...nextOther, inverse]
    const { opsToSend, chunks } = this.recordLocalOps(ops, chunkSize)
    const caretAnchor = this.anchorAfterLocalOps(ops)
    if (ops.length > 0) this.notify()
    return { opsToSend, chunks, caretAnchor }
  }

  redo(chunkSize = DEFAULT_OPS_CHUNK_SIZE): {
    opsToSend: FugueOp[]
    chunks: FugueOp[][]
    caretAnchor: CursorAnchor | null
  } {
    if (this.redoStack.length === 0) {
      return { opsToSend: [], chunks: [], caretAnchor: null }
    }
    const entry = this.redoStack[this.redoStack.length - 1]
    const restRedo = this.redoStack.slice(0, -1)
    const { ops, inverse, nextFrom, nextOther } = this.applyUndoEntry(
      entry,
      restRedo,
      this.undoStack,
    )
    this.redoStack = nextFrom
    this.undoStack = [...nextOther, inverse]
    const { opsToSend, chunks } = this.recordLocalOps(ops, chunkSize)
    const caretAnchor = this.anchorAfterLocalOps(ops)
    if (ops.length > 0) this.notify()
    return { opsToSend, chunks, caretAnchor }
  }

  /** Called when the room confirms our ops were durably persisted. */
  onAck(keys: string[]): void {
    if (keys.length === 0) return
    const acked = new Set(keys)
    const newlyCommitted: FugueOp[] = []
    const remaining: FugueOp[] = []
    for (const op of this.unsyncedOps) {
      if (acked.has(fugueOpKey(op))) {
        newlyCommitted.push(op)
      } else {
        remaining.push(op)
      }
    }
    if (newlyCommitted.length > 0) {
      this.committedDoc.applyRemoteOps(newlyCommitted)
    }
    this.unsyncedOps = remaining
    this.notify()
  }

  /**
   * Handle `welcome` from `SyncRoom`:
   *   1. Promote any unsynced ops with a server-assigned ID (or `delete`) that
   *      already reached the server (eliminating reload-before-ack doubling).
   *   2. Apply `msg.delta` to `committedDoc`.
   *   3. Remap every remaining unsynced local op (IDs, parents, delete targets),
   *      active `CursorAnchor`s, AND local undo/redo stacks onto `msg.replicaId`
   *      using Dafny-verified `remapUnsyncedOps`.
   */
  onWelcome(
    msg: SyncWelcomeMessage,
    chunkSize = DEFAULT_OPS_CHUNK_SIZE,
  ): {
    opsToSend: FugueOp[]
    chunks: FugueOp[][]
    remapAnchor: (a: CursorAnchor) => CursorAnchor
  } {
    const isKnown = buildServerKnownChecker(msg.serverSyncState)
    const stillUnsynced: FugueOp[] = []
    const newlyConfirmed: FugueOp[] = []

    for (const op of this.unsyncedOps) {
      const hasServerAssignedId =
        op.tag === "delete" || op.id.replica !== PROVISIONAL_REPLICA_ID
      if (hasServerAssignedId && isKnown(op)) {
        newlyConfirmed.push(op)
      } else {
        stillUnsynced.push(op)
      }
    }

    if (newlyConfirmed.length > 0) {
      this.committedDoc.applyRemoteOps(newlyConfirmed)
    }
    if (msg.delta.length > 0) {
      this.committedDoc.applyDelta(msg.delta)
    }

    // Fast O(N) tree clone avoids O(N^2) op-log replay on 20k-char reconnects!
    const fresh = FugueDoc.cloneWithReplica(this.committedDoc, msg.replicaId)

    const { ops: remapped, idMap } = remapUnsyncedWithMap(stillUnsynced, msg.replicaId)
    if (remapped.length > 0) {
      fresh.applyRemoteOps(remapped)
    }

    this.doc = fresh
    this.assignedReplicaId = msg.replicaId
    this.lastAssignedReplicaId = msg.replicaId
    this.unsyncedOps = remapped
    this.undoStack = remapUndoEntries(this.undoStack, idMap)
    this.redoStack = remapUndoEntries(this.redoStack, idMap)
    this.connected = true
    this.rejected = false
    this.lastRejectReason = null

    const remapAnchor = (anchor: CursorAnchor): CursorAnchor => {
      const mappedId = idMap.get(idKey(anchor.id))
      return mappedId ? { id: mappedId, bias: anchor.bias } : anchor
    }

    this.notify()
    return {
      opsToSend: remapped,
      chunks: chunkOps(remapped, chunkSize),
      remapAnchor,
    }
  }

  /** Apply broadcast remote operations from `SyncRoom`. */
  onRemoteOps(ops: FugueOp[]): { applied: number } {
    if (ops.length === 0) return { applied: 0 }
    this.committedDoc.applyRemoteOps(ops)
    const res = this.doc.applyRemoteOps(ops)
    if (res.applied > 0) {
      this.notify()
    }
    return { applied: res.applied }
  }

  /**
   * Roll back strictly to canonical server state on rejection and clear
   * `assignedReplicaId` so the caller reconnects for a fresh replica ID.
   * Returns `rejectedText` so the UI can let the user copy unsynced work.
   */
  onRejected(msg: SyncRejectedMessage): RejectedRollbackResult {
    const previousText = this.doc.toString()
    const rejectedText = this.unsyncedOps
      .filter((op): op is Extract<FugueOp, { tag: "insert" }> => op.tag === "insert")
      .map((op) => op.value)
      .join("")

    this.rejected = true
    this.lastRejectReason = msg.reason
    this.unsyncedOps = []
    this.undoStack = []
    this.redoStack = []
    this.assignedReplicaId = null
    this.lastAssignedReplicaId = null
    this.connected = false

    this.committedDoc = new FugueDoc(1)
    if (msg.fullOps.length > 0) {
      this.committedDoc.applyRemoteOps(msg.fullOps)
    }
    this.doc = FugueDoc.cloneWithReplica(this.committedDoc, PROVISIONAL_REPLICA_ID)

    this.notify()
    return {
      reason: msg.reason,
      rejectedText,
      previousText,
      restoredText: this.doc.toString(),
    }
  }

  onDisconnect(): void {
    if (!this.connected) return
    this.connected = false
    this.notify()
  }

  /**
   * Serialize ONLY committed + unsynced ops + `ownerTabId` — NEVER `assignedReplicaId`,
   * so duplicated tabs copying storage never reuse a replica ID.
   */
  save(): string {
    const payload: SerializedSyncClient = {
      version: 3,
      ownerTabId: this.ownerTabId,
      committedOps: this.committedDoc.getOpLog(),
      unsyncedOps: this.unsyncedOps,
    }
    return JSON.stringify(payload)
  }

  static load(raw: string, options: { dropUnsynced?: boolean } = {}): SyncClient {
    const parsed = JSON.parse(raw) as Partial<SerializedSyncClient>
    if (
      parsed.version === 3 &&
      Array.isArray(parsed.committedOps) &&
      Array.isArray(parsed.unsyncedOps)
    ) {
      const committed = parseFugueOps(parsed.committedOps, {
        maxOps: 200_000,
        allowLegacySurrogate: true,
      })
      const unsynced = parseFugueOps(parsed.unsyncedOps, {
        maxOps: 200_000,
        allowLegacySurrogate: true,
      })
      if (!committed || !unsynced) {
        throw new Error("Invalid serialized SyncClient snapshot")
      }
      return new SyncClient(
        committed,
        options.dropUnsynced ? [] : unsynced,
        options.dropUnsynced ? undefined : parsed.ownerTabId,
      )
    }
    // Legacy v1/v2 FugueDoc snapshot fallback (never restores any replicaId)
    const legacy = FugueDoc.load(
      typeof (parsed as { docJson?: unknown }).docJson === "string"
        ? (parsed as { docJson: string }).docJson
        : raw,
      PROVISIONAL_REPLICA_ID,
    )
    return new SyncClient([], options.dropUnsynced ? [] : legacy.getOpLog())
  }
}

export interface SyncRoomOptions<TMeta = unknown> {
  /**
   * Optional explicit starting replica ID (e.g. loaded from a persisted counter in
   * Durable Objects / Postgres, or `2` for deterministic tests/MBT).
   * When omitted, `SyncRoom` automatically allocates from a fresh cryptographically
   * random 32-bit room epoch (`epoch * 2^20 + seq`) so room restarts NEVER recycle
   * previously issued replica IDs even if no ops were persisted before the restart!
   */
  initialReplicaId?: number
  /** Maximum total Fugue tree nodes including tombstones (default: 50_000). Deletes remain allowed at cap. */
  maxNodes?: number
  /** Maximum ops accepted in a single client message (default: 2_000). */
  maxOpsPerMessage?: number
  /** Optional write authorization hook (e.g. RBAC editor/owner check). */
  canWrite?: (sessionId: string, meta: TMeta | undefined) => boolean
  /** Allow legacy UTF-16 lone surrogate ops (default: false for live wire traffic). */
  allowLegacySurrogate?: boolean
}

export interface HandleHelloOptions {
  /** Client's previous `replicaId` on reconnect; fenced immediately to reject half-open old sockets. */
  previousReplicaId?: number
}

export type HandleHelloResult =
  | { ok: true; welcome: SyncWelcomeMessage }
  | { ok: false; reason: string }

export type HandleOpsResult =
  | {
      ok: true
      ack: Extract<SyncServerMessage, { type: "ack" }>
      /** Ops to broadcast to OTHER connected sessions (empty if all duplicates). */
      broadcast: Extract<SyncServerMessage, { type: "ops" }> | null
      /** Newly integrated ops to persist as a single batch row (empty if all duplicates). */
      persistedOps: FugueOp[]
    }
  | {
      ok: false
      rejected: SyncRejectedMessage
    }

export type HandleOpsAsyncResult =
  | Extract<HandleOpsResult, { ok: true }>
  | {
      ok: false
      rejected?: SyncRejectedMessage
      /** Present if `persistBatch` threw; transport should close the socket (1011) so the client reconnects and resends. */
      saveError?: unknown
      shouldCloseSocket?: boolean
    }

/**
 * Transport-agnostic authoritative room state machine.
 *
 * Enforces every assumption of the Dafny SEC proof on the server side:
 *   - Monotonically allocates a strictly fresh `replicaId` per connection (never recycled).
 *   - Strictly validates untrusted JSON ops & sync states (`parseFugueOps`, `parseSyncState`).
 *   - Enforces replica ownership (`op.id.replica === session.replicaId` on every insert).
 *   - Atomically validates causal batches via Dafny-verified `applyOpBatchChecked` (no orphan buffering).
 *   - Returns `persistedOps` per message so storage backends write 1 row per batch (not per char)
 *     and provides `handleOpsAsync` so failed writes never corrupt in-memory state.
 */
export class SyncRoom<TMeta = unknown> {
  private doc: FugueDoc
  private nextReplicaId: number
  private readonly epochMode: boolean
  private usedEpochs = new Set<number>()
  private epochRemaining = EPOCH_STRIDE - 1
  private readonly maxNodes: number
  private readonly maxOpsPerMessage: number
  private readonly canWrite?: (sessionId: string, meta: TMeta | undefined) => boolean
  private readonly allowLegacySurrogate: boolean
  private sessions = new Map<string, { replicaId: number; meta: TMeta | undefined }>()
  private revokedReplicas = new Set<number>()
  private writeQueue: Promise<unknown> = Promise.resolve()

  constructor(options: SyncRoomOptions<TMeta> = {}) {
    this.doc = new FugueDoc(1)
    if (options.initialReplicaId !== undefined) {
      this.epochMode = false
      this.nextReplicaId = Math.max(2, options.initialReplicaId)
    } else {
      this.epochMode = true
      const epoch = randomEpoch()
      this.usedEpochs.add(epoch)
      this.nextReplicaId = epoch * EPOCH_STRIDE + 1
      this.epochRemaining = EPOCH_STRIDE - 1
    }
    this.maxNodes = options.maxNodes ?? 50_000
    this.maxOpsPerMessage = options.maxOpsPerMessage ?? 2_000
    this.canWrite = options.canWrite
    this.allowLegacySurrogate = options.allowLegacySurrogate ?? false
  }

  /**
   * Rehydrate a `SyncRoom` from persisted op batches (e.g., SQLite / Postgres rows).
   *   - If `options.initialReplicaId` is provided (from a persisted `nextReplicaId` counter),
   *     advances `nextReplicaId` strictly past every replica ID seen in history.
   *   - If `options.initialReplicaId` is omitted, automatically picks a brand-new random
   *     32-bit room epoch disjoint from all epochs in `batches` so restarts NEVER recycle
   *     a previously issued replica ID (even when no ops were persisted before restart!).
   */
  static fromOpBatches<TMeta = unknown>(
    batches: Iterable<readonly FugueOp[]>,
    options: SyncRoomOptions<TMeta> = {},
  ): SyncRoom<TMeta> {
    const room = new SyncRoom<TMeta>(options)
    let maxReplica = Math.max(1, (options.initialReplicaId ?? 2) - 1)
    const seenEpochs = new Set<number>()
    const allOps: FugueOp[] = []
    for (const batch of batches) {
      for (const op of batch) {
        allOps.push(op)
        if (op.tag === "insert") {
          if (op.id.replica > maxReplica) maxReplica = op.id.replica
          const ep = Math.floor(op.id.replica / EPOCH_STRIDE)
          if (ep > 0) seenEpochs.add(ep)
        }
      }
    }
    if (allOps.length > 0) {
      room.doc.applyRemoteOps(allOps)
    }
    if (options.initialReplicaId !== undefined) {
      room.nextReplicaId = Math.max(room.nextReplicaId, maxReplica + 1)
      if (room.nextReplicaId === PROVISIONAL_REPLICA_ID) {
        room.nextReplicaId += 1
      }
    } else {
      const freshEpoch = randomEpoch(seenEpochs)
      room.usedEpochs = new Set([...seenEpochs, freshEpoch])
      room.nextReplicaId = freshEpoch * EPOCH_STRIDE + 1
      room.epochRemaining = EPOCH_STRIDE - 1
    }
    return room
  }

  getDoc(): FugueDoc {
    return this.doc
  }

  getText(): string {
    return this.doc.toString()
  }

  getOpLog(): FugueOp[] {
    return this.doc.getOpLog()
  }

  getNodeCount(): number {
    return this.doc.nodeCount
  }

  getNextReplicaId(): number {
    return this.nextReplicaId
  }

  getSessionReplicaId(sessionId: string): number | null {
    return this.sessions.get(sessionId)?.replicaId ?? null
  }

  getSessionIds(): string[] {
    return Array.from(this.sessions.keys())
  }

  private allocateReplicaId(): number {
    if (this.epochMode && this.epochRemaining <= 0) {
      const nextEpoch = randomEpoch(this.usedEpochs)
      this.usedEpochs.add(nextEpoch)
      this.nextReplicaId = nextEpoch * EPOCH_STRIDE + 1
      this.epochRemaining = EPOCH_STRIDE - 1
    }
    let replicaId = this.nextReplicaId
    this.nextReplicaId += 1
    if (this.epochMode) this.epochRemaining -= 1
    if (replicaId === PROVISIONAL_REPLICA_ID) {
      replicaId = this.nextReplicaId
      this.nextReplicaId += 1
      if (this.epochMode) this.epochRemaining -= 1
    }
    return replicaId
  }

  /** Register a newly connected session and allocate a strictly fresh `replicaId`. */
  connect(sessionId: string, meta?: TMeta): { replicaId: number } {
    const replicaId = this.allocateReplicaId()
    this.sessions.set(sessionId, { replicaId, meta })
    return { replicaId }
  }

  /**
   * Transactional async `connect`: persists the updated `nextReplicaId` to durable
   * storage BEFORE issuing `replicaId` to the client (for deterministic persisted
   * counters in Durable Objects, SQLite, or Postgres).
   */
  async connectAsync(
    sessionId: string,
    persistNextReplicaId: (nextReplicaId: number) => Promise<void> | void,
    meta?: TMeta,
  ): Promise<{ replicaId: number }> {
    const replicaId = this.allocateReplicaId()
    await persistNextReplicaId(this.nextReplicaId)
    this.sessions.set(sessionId, { replicaId, meta })
    return { replicaId }
  }

  /** Update session metadata (e.g. role change from editor to viewer). */
  updateSessionMeta(sessionId: string, meta: TMeta): void {
    const existing = this.sessions.get(sessionId)
    if (existing) {
      existing.meta = meta
    }
  }

  /** Disconnect a session (its `replicaId` is NEVER recycled). */
  disconnect(sessionId: string): void {
    const existing = this.sessions.get(sessionId)
    if (existing) {
      this.revokedReplicas.add(existing.replicaId)
      this.sessions.delete(sessionId)
    }
  }

  /**
   * Immediately fence a previous replica ID (disconnecting any half-open old socket
   * holding it and rejecting all future or queued ops from that replica).
   */
  fenceReplica(replicaId: number): void {
    if (!Number.isInteger(replicaId) || replicaId <= 0) return
    this.revokedReplicas.add(replicaId)
    for (const [sid, s] of this.sessions) {
      if (s.replicaId === replicaId) {
        this.sessions.delete(sid)
      }
    }
  }

  private extractHelloArgs(
    rawSyncStateOrHello: unknown,
    opts?: HandleHelloOptions,
  ): { rawSyncState: unknown; previousReplicaId?: number } {
    if (
      isPlainRecord(rawSyncStateOrHello) &&
      rawSyncStateOrHello.type === "hello" &&
      "syncState" in rawSyncStateOrHello
    ) {
      const prev =
        opts?.previousReplicaId ??
        (typeof rawSyncStateOrHello.previousReplicaId === "number"
          ? rawSyncStateOrHello.previousReplicaId
          : undefined)
      return { rawSyncState: rawSyncStateOrHello.syncState, previousReplicaId: prev }
    }
    return { rawSyncState: rawSyncStateOrHello, previousReplicaId: opts?.previousReplicaId }
  }

  /**
   * Synchronously process an incoming `hello` handshake from `sessionId`.
   * Accepts either `syncState` or a full `{ type: "hello", syncState, previousReplicaId }`
   * message, and fences `previousReplicaId` immediately so half-open old sockets cannot
   * double text. Servers using `handleOpsAsync` should use `handleHelloAsync` so `welcome`
   * waits behind any in-flight `persistBatch` write.
   */
  handleHello(
    sessionId: string,
    rawSyncStateOrHello: unknown,
    opts?: HandleHelloOptions,
  ): HandleHelloResult {
    const { rawSyncState, previousReplicaId } = this.extractHelloArgs(rawSyncStateOrHello, opts)
    const session = this.sessions.get(sessionId)
    if (!session) return { ok: false, reason: "unknown session" }
    if (previousReplicaId !== undefined && previousReplicaId !== session.replicaId) {
      this.fenceReplica(previousReplicaId)
    }
    const syncState = parseSyncState(rawSyncState)
    if (!syncState) return { ok: false, reason: "invalid syncState" }
    const delta = this.doc.exportDelta(syncState)
    const serverSyncState = this.doc.getSyncState()
    return {
      ok: true,
      welcome: {
        type: "welcome",
        replicaId: session.replicaId,
        delta,
        serverSyncState,
      },
    }
  }

  /**
   * Queue-serialized async `hello` handshake for servers using `handleOpsAsync`.
   *   1. Immediately fences `previousReplicaId` (shutting out any half-open old socket
   *      and aborting not-yet-started queued writes from it).
   *   2. Waits on `this.writeQueue` for any already-running `persistBatch` to finish
   *      committing (or failing) BEFORE computing `welcome.delta` & `serverSyncState`,
   *      so a reconnecting client NEVER misses an in-flight commit and doubles text!
   */
  handleHelloAsync(
    sessionId: string,
    rawSyncStateOrHello: unknown,
    opts?: HandleHelloOptions,
  ): Promise<HandleHelloResult> {
    const { rawSyncState, previousReplicaId } = this.extractHelloArgs(rawSyncStateOrHello, opts)
    const session = this.sessions.get(sessionId)
    if (session && previousReplicaId !== undefined && previousReplicaId !== session.replicaId) {
      this.fenceReplica(previousReplicaId)
    }
    const run = async (): Promise<HandleHelloResult> => {
      return this.handleHello(sessionId, rawSyncState, { previousReplicaId })
    }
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
    | { ok: true; ops: FugueOp[] }
    | { ok: false; rejected: SyncRejectedMessage } {
    const reject = (reason: string): { ok: false; rejected: SyncRejectedMessage } => ({
      ok: false,
      rejected: {
        type: "rejected",
        reason,
        fullOps: this.doc.getOpLog(),
      },
    })

    const session = this.sessions.get(sessionId)
    if (!session || this.revokedReplicas.has(session.replicaId)) {
      return reject("unknown or fenced session")
    }
    if (this.canWrite && !this.canWrite(sessionId, session.meta)) {
      return reject("write permission denied")
    }

    const ops = parseFugueOps(rawOps, {
      maxOps: this.maxOpsPerMessage,
      allowLegacySurrogate: this.allowLegacySurrogate,
    })
    if (!ops) return reject("invalid ops payload")

    // Enforce replica ownership on every insert op + check node cap (deletes always allowed!)
    const tree = this.doc.getTree()
    const seenNewInserts = new Set<string>()
    for (const op of ops) {
      if (op.tag === "insert") {
        if (op.id.replica !== session.replicaId) {
          return reject("replica ownership mismatch")
        }
        if (binaryFindNode(tree, op.id) < 0) {
          seenNewInserts.add(idKey(op.id))
        }
      }
    }

    if (seenNewInserts.size > 0 && this.doc.nodeCount + seenNewInserts.size > this.maxNodes) {
      return reject(`document size limit (${this.maxNodes} nodes) exceeded`)
    }

    return { ok: true, ops }
  }

  /**
   * Synchronously validate and integrate an ops batch from `sessionId`.
   * Uses Dafny-verified `applyOpBatchChecked` so invalid or non-causal batches
   * are rejected atomically without mutating room state.
   */
  handleOps(sessionId: string, rawOps: unknown): HandleOpsResult {
    const validated = this.validateOpsForSession(sessionId, rawOps)
    if (!validated.ok) return validated

    const applied = this.doc.applyBatchChecked(validated.ops)
    if (!applied.ok) {
      return {
        ok: false,
        rejected: {
          type: "rejected",
          reason: "non-causal or conflicting ops",
          fullOps: this.doc.getOpLog(),
        },
      }
    }

    const keys = validated.ops.map(fugueOpKey)
    return {
      ok: true,
      ack: { type: "ack", keys },
      broadcast: applied.applied.length > 0 ? { type: "ops", ops: applied.applied } : null,
      persistedOps: applied.applied,
    }
  }

  /**
   * Transactional async version of `handleOps`: serializes concurrent async writes
   * in FIFO arrival order (preventing back-to-back chunked paste messages or concurrent
   * clients from racing while `persistBatch` is awaiting storage!), validates causally
   * on the pure tree via Dafny-verified `applyOpBatchChecked` BEFORE mutating `this.doc`,
   * and if persistence throws, leaves `this.doc` untouched and signals `shouldCloseSocket: true`
   * (transport should close the socket with code `1011` so the client reconnects and resends).
   */
  handleOpsAsync(
    sessionId: string,
    rawOps: unknown,
    persistBatch: (ops: FugueOp[]) => Promise<void> | void,
  ): Promise<HandleOpsAsyncResult> {
    const run = async (): Promise<HandleOpsAsyncResult> => {
      const validated = this.validateOpsForSession(sessionId, rawOps)
      if (!validated.ok) return validated

      // Validate causally on the pure canonical tree WITHOUT mutating `this.doc`
      // until `persistBatch` succeeds (fast O((N+M) log(N+M)) path for large batches).
      const treeBefore = this.doc.getTree()
      let newlyApplied: FugueOp[]
      if (validated.ops.length <= 32) {
        const batchRes = applyOpBatchChecked(treeBefore, validated.ops)
        if (!batchRes.ok) {
          return {
            ok: false,
            rejected: {
              type: "rejected",
              reason: "non-causal or conflicting ops",
              fullOps: this.doc.getOpLog(),
            },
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
        const byId = new Map<string, FugueNode>()
        for (let i = 0; i < treeBefore.length; i++) {
          byId.set(idKey(treeBefore[i].id), treeBefore[i])
        }
        newlyApplied = []
        const seenKeys = new Set<string>()
        for (const op of validated.ops) {
          if (op.tag === "insert") {
            if (op.id.replica <= 0 || op.id.counter <= 0) {
              return {
                ok: false,
                rejected: {
                  type: "rejected",
                  reason: "non-causal or conflicting ops",
                  fullOps: this.doc.getOpLog(),
                },
              }
            }
            if (op.parent.replica === 0 && op.parent.counter === 0 && op.side === "left") {
              return {
                ok: false,
                rejected: {
                  type: "rejected",
                  reason: "non-causal or conflicting ops",
                  fullOps: this.doc.getOpLog(),
                },
              }
            }
            if (!byId.has(idKey(op.parent))) {
              return {
                ok: false,
                rejected: {
                  type: "rejected",
                  reason: "non-causal or conflicting ops",
                  fullOps: this.doc.getOpLog(),
                },
              }
            }
            const kId = idKey(op.id)
            const existing = byId.get(kId)
            if (existing) {
              if (
                !idEq(existing.parent, op.parent) ||
                existing.side !== op.side ||
                existing.value !== op.value
              ) {
                return {
                  ok: false,
                  rejected: {
                    type: "rejected",
                    reason: "non-causal or conflicting ops",
                    fullOps: this.doc.getOpLog(),
                  },
                }
              }
            } else {
              byId.set(kId, {
                id: op.id,
                parent: op.parent,
                side: op.side,
                value: op.value,
                deleted: false,
              })
              const k = fugueOpKey(op)
              if (!seenKeys.has(k)) {
                seenKeys.add(k)
                newlyApplied.push(op)
              }
            }
          } else {
            if (op.target.replica <= 0 || op.target.counter <= 0) {
              return {
                ok: false,
                rejected: {
                  type: "rejected",
                  reason: "non-causal or conflicting ops",
                  fullOps: this.doc.getOpLog(),
                },
              }
            }
            const kId = idKey(op.target)
            const existing = byId.get(kId)
            if (!existing) {
              return {
                ok: false,
                rejected: {
                  type: "rejected",
                  reason: "non-causal or conflicting ops",
                  fullOps: this.doc.getOpLog(),
                },
              }
            }
            if (!existing.deleted) {
              byId.set(kId, {
                id: existing.id,
                parent: existing.parent,
                side: existing.side,
                value: existing.value,
                deleted: true,
              })
              const k = fugueOpKey(op)
              if (!seenKeys.has(k)) {
                seenKeys.add(k)
                newlyApplied.push(op)
              }
            }
          }
        }
      }

      if (newlyApplied.length > 0) {
        try {
          await persistBatch(newlyApplied)
        } catch (saveError) {
          return { ok: false, saveError, shouldCloseSocket: true }
        }
        // Commit directly to live room doc (already validated!)
        this.doc.applyBatchChecked(validated.ops)
      }

      const keys = validated.ops.map(fugueOpKey)
      return {
        ok: true,
        ack: { type: "ack", keys },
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
