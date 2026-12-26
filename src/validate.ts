/**
 * Strict untrusted-wire validators, Dotted Version Vector conversions, and
 * chunking utilities for `fugue-lemmascript`.
 *
 * Designed to run cleanly in browsers, Node.js, and edge runtimes (Cloudflare
 * Workers / Durable Objects) with zero dependencies.
 */

import type { CursorAnchor, FugueId, FugueOp, Side, VerifiedSyncState } from "./fugue.js"
import {
  idSpanLess,
  isValidIdSpan,
  isValidPackedOp,
  packedOpLogicalLen,
  type IdSpan,
  type PackedOp,
} from "./fugue_log.js"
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

/**
 * Strictly split a string into valid Unicode scalar values (1 code point per element).
 * Returns `null` if the string contains any lone UTF-16 surrogate (`0xD800..0xDFFF`).
 */
export function splitUnicodeScalarsStrict(text: string): string[] | null {
  if (typeof text !== "string") return null
  const out: string[] = []
  for (let i = 0; i < text.length; i++) {
    const code = text.charCodeAt(i)
    if (code >= 0xd800 && code <= 0xdbff) {
      if (i + 1 >= text.length) return null
      const low = text.charCodeAt(i + 1)
      if (low < 0xdc00 || low > 0xdfff) return null
      out.push(text.slice(i, i + 2))
      i += 1
    } else if (code >= 0xdc00 && code <= 0xdfff) {
      return null
    } else {
      out.push(text[i])
    }
  }
  return out
}

/** Compact JSON tuple encoding of an `IdSpan`: `[replica, start, len]`. */
export type WireIdSpan = [replica: number, start: number, len: number]

/** Compact pair of sorted, disjoint insert and delete `IdSpan` tuples. */
export interface WireIdSpanPair {
  i: WireIdSpan[]
  d: WireIdSpan[]
}

/**
 * Compact JSON tuple encoding of a `PackedOp` (`v3` / R1 format):
 *   - Insert run: `["i", replica, counter, parentReplica, parentCounter, "l" | "r", text]`
 *   - Delete run: `["d", replica, start, len, 1 | -1]`
 *
 * `text` is the concatenation of `values` as valid Unicode scalar values (lone surrogates
 * are strictly rejected on both encode and decode).
 */
export type WirePackedOp =
  | ["i", number, number, number, number, "l" | "r", string]
  | ["d", number, number, number, 1 | -1]

/** Encode a validated `IdSpan` as a compact `[replica, start, len]` tuple. */
export function encodeIdSpan(span: IdSpan): WireIdSpan {
  if (!isValidIdSpan(span)) {
    throw new Error(`Invalid IdSpan: ${JSON.stringify(span)}`)
  }
  return [span.replica, span.start, span.len]
}

/** Encode a list of validated `IdSpan`s as compact JSON tuples. */
export function encodeIdSpans(spans: readonly IdSpan[]): WireIdSpan[] {
  const out: WireIdSpan[] = new Array(spans.length)
  for (let i = 0; i < spans.length; i++) {
    out[i] = encodeIdSpan(spans[i])
  }
  return out
}

/** Encode a validated `PackedOp` as a compact `WirePackedOp` tuple (strict Unicode scalar values). */
export function encodePackedOp(op: PackedOp): WirePackedOp {
  if (!isValidPackedOp(op)) {
    throw new Error("Invalid PackedOp")
  }
  if (op.tag === "insertRun") {
    if (op.parent.replica === 0 && op.parent.counter === 0 && op.side === "left") {
      throw new Error("Invalid PackedOp: root cannot have a left child")
    }
    for (let i = 0; i < op.values.length; i++) {
      if (!isSingleCodePoint(op.values[i])) {
        throw new Error("Invalid PackedOp: insertRun requires valid Unicode scalar values")
      }
    }
    return [
      "i",
      op.id.replica,
      op.id.counter,
      op.parent.replica,
      op.parent.counter,
      op.side === "left" ? "l" : "r",
      op.values.join(""),
    ]
  }
  return ["d", op.replica, op.start, op.len, op.step as 1 | -1]
}

/** Encode a `PackedOp[]` log as compact `WirePackedOp[]` JSON tuples. */
export function encodePackedLog(log: readonly PackedOp[]): WirePackedOp[] {
  const out: WirePackedOp[] = new Array(log.length)
  for (let i = 0; i < log.length; i++) {
    out[i] = encodePackedOp(log[i])
  }
  return out
}

/** Strict parser for a single `[replica, start, len]` `WireIdSpan` tuple. */
export function parseIdSpan(raw: unknown): IdSpan | null {
  if (!Array.isArray(raw) || raw.length !== 3) return null
  const replica = raw[0]
  const start = raw[1]
  const len = raw[2]
  if (!isSafePosInt(replica) || !isSafePosInt(start) || !isSafePosInt(len)) {
    return null
  }
  const span: IdSpan = { replica, start, len }
  return isValidIdSpan(span) ? span : null
}

/**
 * Strict parser for a sorted, disjoint `WireIdSpan[]` array (`isValidSortedIdSpans`),
 * enforcing both span count and overflow-safe logical ID count bounds.
 */
export function parseSortedIdSpans(
  raw: unknown,
  opts: { maxLogicalIds?: number; maxSpans?: number } = {},
): { spans: IdSpan[]; totalLogicalIds: number } | null {
  if (!Array.isArray(raw)) return null
  const maxLogicalIds = opts.maxLogicalIds ?? 1_000_000
  const maxSpans = opts.maxSpans ?? maxLogicalIds
  if (raw.length > maxSpans) return null
  const spans: IdSpan[] = new Array(raw.length)
  let totalLogicalIds = 0
  for (let i = 0; i < raw.length; i++) {
    const sp = parseIdSpan(raw[i])
    if (!sp) return null
    if (sp.len > maxLogicalIds - totalLogicalIds) return null
    if (i > 0 && !idSpanLess(spans[i - 1], sp)) return null
    totalLogicalIds += sp.len
    spans[i] = sp
  }
  return { spans, totalLogicalIds }
}

/** Strict parser for a `{ i: WireIdSpan[], d: WireIdSpan[] }` pair. */
export function parseIdSpanPair(
  raw: unknown,
  opts: { maxLogicalIds?: number; maxSpans?: number } = {},
): { inserts: IdSpan[]; deletes: IdSpan[]; totalLogicalIds: number } | null {
  if (!isPlainRecord(raw)) return null
  const maxLogicalIds = opts.maxLogicalIds ?? 1_000_000
  const maxSpans = opts.maxSpans ?? maxLogicalIds
  const ins = parseSortedIdSpans(raw.i, { maxLogicalIds, maxSpans })
  if (!ins) return null
  const del = parseSortedIdSpans(raw.d, {
    maxLogicalIds: maxLogicalIds - ins.totalLogicalIds,
    maxSpans,
  })
  if (!del) return null
  return {
    inserts: ins.spans,
    deletes: del.spans,
    totalLogicalIds: ins.totalLogicalIds + del.totalLogicalIds,
  }
}

/** Strict parser for a single `WirePackedOp` tuple (validates scalar values, overflow bounds, and logical length). */
export function parsePackedOp(
  raw: unknown,
  opts: { maxLogicalOps?: number } = {},
): PackedOp | null {
  if (!Array.isArray(raw)) return null
  const maxLogicalOps = opts.maxLogicalOps ?? 1_000_000
  if (raw[0] === "i") {
    if (raw.length !== 7) return null
    const replica = raw[1]
    const counter = raw[2]
    const parentReplica = raw[3]
    const parentCounter = raw[4]
    const sideCode = raw[5]
    const text = raw[6]
    if (!isSafePosInt(replica) || !isSafePosInt(counter)) return null
    const parentIsRoot = parentReplica === 0 && parentCounter === 0
    if (!parentIsRoot && (!isSafePosInt(parentReplica) || !isSafePosInt(parentCounter))) {
      return null
    }
    if (sideCode !== "l" && sideCode !== "r") return null
    const side: Side = sideCode === "l" ? "left" : "right"
    if (parentIsRoot && side === "left") return null
    if (typeof text !== "string" || text.length === 0) return null
    // Reject oversized text before splitting into per-code-point strings
    if (text.length > maxLogicalOps * 2) return null
    const values = splitUnicodeScalarsStrict(text)
    if (!values || values.length === 0 || values.length > maxLogicalOps) return null
    const op: PackedOp = {
      tag: "insertRun",
      id: { replica, counter },
      parent: { replica: parentReplica, counter: parentCounter },
      side,
      values,
    }
    return isValidPackedOp(op) ? op : null
  }
  if (raw[0] === "d") {
    if (raw.length !== 5) return null
    const replica = raw[1]
    const start = raw[2]
    const len = raw[3]
    const step = raw[4]
    if (!isSafePosInt(replica) || !isSafePosInt(start) || !isSafePosInt(len)) return null
    if (step !== 1 && step !== -1) return null
    if (len > maxLogicalOps) return null
    const op: PackedOp = { tag: "deleteRun", replica, start, len, step }
    return isValidPackedOp(op) ? op : null
  }
  return null
}

/**
 * Strict parser for a `WirePackedOp[]` log enforcing the **logical** operation count limit
 * (`sum(packedOpLogicalLen(op)) <= maxOps`, independent of compression).
 */
export function parsePackedLog(
  raw: unknown,
  opts: { maxOps?: number } = {},
): PackedOp[] | null {
  if (!Array.isArray(raw)) return null
  const maxOps = opts.maxOps ?? 1_000_000
  if (raw.length > maxOps) return null
  const out: PackedOp[] = new Array(raw.length)
  let totalLogicalOps = 0
  for (let i = 0; i < raw.length; i++) {
    const remaining = maxOps - totalLogicalOps
    if (remaining <= 0) return null
    const op = parsePackedOp(raw[i], { maxLogicalOps: remaining })
    if (!op) return null
    totalLogicalOps += packedOpLogicalLen(op)
    out[i] = op
  }
  return out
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
