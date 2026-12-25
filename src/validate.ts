/**
 * Strict untrusted-wire validators, Dotted Version Vector conversions, and
 * chunking utilities for `fugue-lemmascript`.
 *
 * Designed to run cleanly in browsers, Node.js, and edge runtimes (Cloudflare
 * Workers / Durable Objects) with zero dependencies.
 */

import type { CursorAnchor, FugueId, FugueOp, Side, VerifiedSyncState } from "./fugue.js"
import type { SyncState } from "./doc.js"

const MAX_SAFE_ID = Number.MAX_SAFE_INTEGER

export interface ParseIdOptions {
  /** Allow the root sentinel `{ replica: 0, counter: 0 }` (e.g. for insert `parent`). */
  allowRoot?: boolean
}

export interface ParseOpOptions {
  /**
   * Allow a single UTF-16 lone surrogate code unit (`0xD800..0xDFFF`).
   * Keep `false` (default) for untrusted network input; set `true` only when
   * migrating legacy v1 snapshots that stored emoji as split surrogate pairs.
   */
  allowLegacySurrogate?: boolean
}

export interface ParseOpsOptions extends ParseOpOptions {
  /** Maximum number of ops allowed in one parsed batch (default: 50_000). */
  maxOps?: number
}

function isPlainRecord(raw: unknown): raw is Record<string, unknown> {
  return typeof raw === "object" && raw !== null && !Array.isArray(raw)
}

function isSafeNonNegInt(n: unknown): n is number {
  return typeof n === "number" && Number.isInteger(n) && n >= 0 && n <= MAX_SAFE_ID
}

function isSafePosInt(n: unknown): n is number {
  return typeof n === "number" && Number.isInteger(n) && n > 0 && n <= MAX_SAFE_ID
}

/**
 * Returns `true` iff `value` is a single valid Unicode scalar value (one code point,
 * never empty, never multiple code points, and never a lone UTF-16 surrogate).
 */
export function isSingleCodePoint(value: string): boolean {
  if (typeof value !== "string" || value.length === 0 || value.length > 2) {
    return false
  }
  const first = value.charCodeAt(0)
  if (value.length === 1) {
    // Reject lone high or low surrogates
    return first < 0xd800 || first > 0xdfff
  }
  // Length 2 must be a valid UTF-16 surrogate pair representing one astral code point
  const second = value.charCodeAt(1)
  return first >= 0xd800 && first <= 0xdbff && second >= 0xdc00 && second <= 0xdfff
}

/** Strict parser for a `FugueId` from untrusted JSON. */
export function parseFugueId(raw: unknown, opts: ParseIdOptions = {}): FugueId | null {
  if (!isPlainRecord(raw)) return null
  const replica = raw.replica
  const counter = raw.counter
  if (opts.allowRoot && replica === 0 && counter === 0) {
    return { replica: 0, counter: 0 }
  }
  if (!isSafePosInt(replica) || !isSafePosInt(counter)) {
    return null
  }
  return { replica, counter }
}

/** Strict parser for a `CursorAnchor` (`{ id, bias }`) from untrusted JSON. */
export function parseCursorAnchor(raw: unknown): CursorAnchor | null {
  if (!isPlainRecord(raw)) return null
  const id = parseFugueId(raw.id, { allowRoot: true })
  if (!id) return null
  if (raw.bias !== "left" && raw.bias !== "right") return null
  return { id, bias: raw.bias }
}

/** Strict parser for a single `FugueOp` from untrusted JSON. */
export function parseFugueOp(raw: unknown, opts: ParseOpOptions = {}): FugueOp | null {
  if (!isPlainRecord(raw)) return null
  if (raw.tag === "insert") {
    const id = parseFugueId(raw.id, { allowRoot: false })
    const parent = parseFugueId(raw.parent, { allowRoot: true })
    if (!id || !parent) return null
    const side = raw.side
    if (side !== "left" && side !== "right") return null
    if (parent.replica === 0 && parent.counter === 0 && side === "left") {
      return null
    }
    const value = raw.value
    if (typeof value !== "string") return null
    if (!isSingleCodePoint(value)) {
      if (!(opts.allowLegacySurrogate && value.length === 1)) {
        return null
      }
    }
    return { tag: "insert", id, parent, side: side as Side, value }
  }
  if (raw.tag === "delete") {
    const target = parseFugueId(raw.target, { allowRoot: false })
    if (!target) return null
    return { tag: "delete", target }
  }
  return null
}

/** Strict parser for an array of `FugueOp`s from untrusted JSON. */
export function parseFugueOps(raw: unknown, opts: ParseOpsOptions = {}): FugueOp[] | null {
  if (!Array.isArray(raw)) return null
  const maxOps = opts.maxOps ?? 50_000
  if (raw.length > maxOps) return null
  const out: FugueOp[] = new Array(raw.length)
  for (let i = 0; i < raw.length; i++) {
    const op = parseFugueOp(raw[i], opts)
    if (!op) return null
    out[i] = op
  }
  return out
}

function parseDotKey(raw: unknown): FugueId | null {
  if (typeof raw !== "string") return null
  const sep = raw.indexOf(":")
  if (sep <= 0 || sep !== raw.lastIndexOf(":")) return null
  const repStr = raw.slice(0, sep)
  const cntStr = raw.slice(sep + 1)
  if (!/^[1-9]\d*$/.test(repStr) || !/^[1-9]\d*$/.test(cntStr)) return null
  const replica = Number(repStr)
  const counter = Number(cntStr)
  if (!isSafePosInt(replica) || !isSafePosInt(counter)) return null
  return { replica, counter }
}

/** Strict parser for wire `SyncState` (`{ vv, dots, deleted }`) from untrusted JSON. */
export function parseSyncState(raw: unknown, maxEntries = 50_000): SyncState | null {
  if (!isPlainRecord(raw)) return null
  if (!isPlainRecord(raw.vv) || !Array.isArray(raw.dots) || !Array.isArray(raw.deleted)) {
    return null
  }
  const vvKeys = Object.keys(raw.vv)
  if (vvKeys.length > maxEntries || raw.dots.length > maxEntries || raw.deleted.length > maxEntries) {
    return null
  }
  const vv: Record<number, number> = Object.create(null) as Record<number, number>
  for (const key of vvKeys) {
    if (!/^[1-9]\d*$/.test(key)) return null
    const replica = Number(key)
    const prefix = raw.vv[key]
    if (!isSafePosInt(replica) || !isSafeNonNegInt(prefix)) return null
    if (prefix > 0) vv[replica] = prefix
  }
  const dots: string[] = new Array(raw.dots.length)
  for (let i = 0; i < raw.dots.length; i++) {
    const id = parseDotKey(raw.dots[i])
    if (!id) return null
    dots[i] = `${id.replica}:${id.counter}`
  }
  const deleted: string[] = new Array(raw.deleted.length)
  for (let i = 0; i < raw.deleted.length; i++) {
    const id = parseDotKey(raw.deleted[i])
    if (!id) return null
    deleted[i] = `${id.replica}:${id.counter}`
  }
  return { vv: { ...vv }, dots, deleted }
}

/** Strict parser for Dafny-verified `VerifiedSyncState` (`{ entries, dots, deleted }`). */
export function parseVerifiedSyncState(raw: unknown, maxEntries = 50_000): VerifiedSyncState | null {
  if (!isPlainRecord(raw)) return null
  if (
    !Array.isArray(raw.entries) ||
    !Array.isArray(raw.dots) ||
    !Array.isArray(raw.deleted)
  ) {
    return null
  }
  if (
    raw.entries.length > maxEntries ||
    raw.dots.length > maxEntries ||
    raw.deleted.length > maxEntries
  ) {
    return null
  }
  const entries: Array<{ replica: number; prefix: number }> = new Array(raw.entries.length)
  for (let i = 0; i < raw.entries.length; i++) {
    const e = raw.entries[i]
    if (!isPlainRecord(e) || !isSafePosInt(e.replica) || !isSafePosInt(e.prefix)) {
      return null
    }
    entries[i] = { replica: e.replica, prefix: e.prefix }
  }
  const dots: FugueId[] = new Array(raw.dots.length)
  for (let i = 0; i < raw.dots.length; i++) {
    const id = parseFugueId(raw.dots[i], { allowRoot: false })
    if (!id) return null
    dots[i] = id
  }
  const deleted: FugueId[] = new Array(raw.deleted.length)
  for (let i = 0; i < raw.deleted.length; i++) {
    const id = parseFugueId(raw.deleted[i], { allowRoot: false })
    if (!id) return null
    deleted[i] = id
  }
  return { entries, dots, deleted }
}

/** Convert Dafny-verified `VerifiedSyncState` to compact wire `SyncState`. */
export function toWireSyncState(state: VerifiedSyncState): SyncState {
  const vv: Record<number, number> = {}
  for (const e of state.entries) {
    if (e.replica > 0 && e.prefix > 0) {
      vv[e.replica] = e.prefix
    }
  }
  const dots = state.dots.map((d) => `${d.replica}:${d.counter}`)
  const deleted = state.deleted.map((d) => `${d.replica}:${d.counter}`)
  return { vv, dots, deleted }
}

/** Convert compact wire `SyncState` to Dafny-verified `VerifiedSyncState`. */
export function fromWireSyncState(state: SyncState): VerifiedSyncState {
  const entries = Object.entries(state.vv)
    .map(([r, p]) => ({ replica: Number(r), prefix: p }))
    .filter((e) => Number.isInteger(e.replica) && e.replica > 0 && Number.isInteger(e.prefix) && e.prefix > 0)
    .sort((a, b) => a.replica - b.replica)
  const dots: FugueId[] = []
  for (const s of state.dots) {
    const id = parseDotKey(s)
    if (id) dots.push(id)
  }
  const deleted: FugueId[] = []
  for (const s of state.deleted) {
    const id = parseDotKey(s)
    if (id) deleted.push(id)
  }
  return { entries, dots, deleted }
}

/**
 * Split an operation list into bounded chunks (default: 1,000 ops per message)
 * so large pastes and offline drafts never exceed WebSocket frame or server
 * batch-size limits and never get silently dropped or rolled back.
 */
export function chunkOps(ops: readonly FugueOp[], maxOpsPerChunk = 1000): FugueOp[][] {
  if (!Number.isInteger(maxOpsPerChunk) || maxOpsPerChunk <= 0) {
    throw new Error(`maxOpsPerChunk must be a positive integer (got ${maxOpsPerChunk})`)
  }
  if (ops.length === 0) return []
  const chunks: FugueOp[][] = []
  for (let i = 0; i < ops.length; i += maxOpsPerChunk) {
    chunks.push(ops.slice(i, i + maxOpsPerChunk))
  }
  return chunks
}
