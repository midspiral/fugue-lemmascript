/**
 * `FugueDoc` — Ergonomic Local-First Collaborative Text Document (`v0.3` R4)
 * backed by the Dafny-verified RLE span-tree refinement (`src/fugue_rle.ts`, 872 VCs)
 * and verified operation-log / interval-DVV codec (`src/fugue_log.ts`, 149 VCs),
 * refining the untouched character-level verified Fugue CRDT core
 * (`src/fugue.ts`, 15,292 VCs, 0 errors, 0 axioms).
 *
 * Runtime representation (O(S) spans & O(R) runs instead of O(N) characters):
 *   - `spans: SpanNode[]`: canonical ID-sorted RLE span tree (`isSpanTreeValid`)
 *   - `packedOpLog: PackedOp[]`: compressed causal operation log with O(1) bounded tail coalescing
 *   - `undoStack` / `redoStack`: `CompactUndoEntry` storing `OrderedIdRun[]` + O(runs) remapping
 *   - Lazy `SpanLayout` (`buildSpanChildIndex`, explicit-stack `traverseSpansWithIndex`,
 *     `visibleSpanOrder`, lazy `text`, O(1) cursor locality hint)
 *   - O(1) incremental local edit fast paths (sequential append, sequential backspace into
 *     bounded adjacent tombstone span, whole-span delete) + lazy periodic `compactSpans`
 *   - Direct O(S) `computeSpanSyncStateFromSpans`, span-native `applyPackedBatchCheckedNative`,
 *     and O(1)-memory streaming `FugueDoc.treesEqual`.
 */

import {
  computeVerifiedSyncState,
  exportDeltaVerified as coreExportDeltaVerified,
  idEq,
  type AnchorBias,
  type ChildIndex,
  type CursorAnchor,
  type DvvEntry,
  type FugueId,
  type FugueNode,
  type FugueOp,
  type Side,
  type UndoEntry,
  type VerifiedSyncState,
} from "./fugue.js"
import {
  DEFAULT_MAX_RUN_LEN,
  exportSpanDelta,
  isSafeFugueOp,
  isValidPackedOp,
  MAX_SAFE_INT,
  packedLogLogicalLen,
  packedOpLogicalLen,
  packLog,
  unpackLog,
  unpackOp,
  type IdSpan,
  type PackedOp,
  type VerifiedSpanSyncState,
} from "./fugue_log.js"
import {
  applySpanDeleteChecked,
  applySpanInsertChecked,
  buildSpanChildIndex,
  compactSpans,
  DEFAULT_MAX_COALESCE_SPAN_LEN,
  expandSpans,
  findSpanContaining,
  findSpanInsertPos,
  makeInitialSpanTree,
  resolveSpanAnchor,
  RLE_MAX_SAFE_INT,
  rleIdLess,
  traverseSpansWithIndex,
  validateDeleteRunRange,
  validateInsertRunPrefix,
  visibleSpanOrder,
  type SpanNode,
} from "./fugue_rle.js"
import {
  encodePackedLog,
  fromWireSpanSyncState,
  isStrictPackedOp,
  parsePackedLog,
  splitUnicodeScalarsStrict,
  toWireSpanSyncState,
  type WireSpanSyncState,
} from "./validate.js"

export type { ChildIndex, CursorAnchor, UndoEntry }

/** Compact `v3` wire Dotted Version Vector (`{ vv, dots: WireIdSpan[], deleted: WireIdSpan[] }`). */
export type SyncState = WireSpanSyncState

/** Sorted, disjoint insert and delete ID spans (used for compact unacked & atomic-group metadata). */
export interface IdSpanPair {
  inserts: IdSpan[]
  deletes: IdSpan[]
}

/** Single-use handle. Each read of appliedPacked returns an independent copy. */
export interface StagedPackedBatch {
  readonly ok: boolean
  readonly appliedPacked: PackedOp[]
  readonly appliedLogicalCount: number
  readonly newNodeCount: number
  readonly maxLocalCounter: number
}

interface PreparedBatch extends StagedPackedBatch {
  baseSpans: SpanNode[]
  nextSpans: SpanNode[]
  baseOpCount: number
}

interface SpanLayout {
  /** Smallest-ID left child of each span that has >= 1 left child. */
  firstLeft: Map<SpanNode, SpanNode>
  /** Smallest-ID right child of each span that has >= 1 right child. */
  firstRight: Map<SpanNode, SpanNode>
  /** Spans with >= 2 right children (for O(1) exact single-right-child check in Fast Path 2). */
  multiRight: Set<SpanNode>
  /** Live (non-deleted) `SpanNode` references in exact Fugue document order. */
  visSpans: SpanNode[]
  /** Total visible characters across `visSpans`. */
  visCount: number
  /** Lazily materialized visible text (`null` until `toString()`). */
  text: string | null
  /** Lazily computed full DFS span-index order (`null` until `resolveAnchor` / `resolveAnchors`). */
  order: number[] | null
  /** Cached leftmost descendant of ROOT's first right child (O(1) prepend at index 0). */
  leftmostRoot: SpanNode | null
  /** O(1) cursor locality hint into `visSpans`. */
  hintIdx: number
  hintCum: number
}

interface OrderedIdRun {
  replica: number
  start: number
  len: number
  step: 1 | -1
}

interface CompactUndoEntry {
  kind: "insert" | "delete"
  runs: OrderedIdRun[]
  idCount: number
  text: string
  /** Populated ONLY when legacy 2-node lone UTF-16 surrogates are present in `values`. */
  legacyValues?: string[]
  anchor: CursorAnchor
}

function idKey(id: FugueId): string {
  return `${id.replica}:${id.counter}`
}

function opKey(op: FugueOp): string {
  return op.tag === "insert"
    ? `I:${op.id.replica}:${op.id.counter}`
    : `D:${op.target.replica}:${op.target.counter}`
}

function cloneFugueOp(op: FugueOp): FugueOp {
  if (op.tag === "insert") {
    return {
      tag: "insert",
      id: { replica: op.id.replica, counter: op.id.counter },
      parent: { replica: op.parent.replica, counter: op.parent.counter },
      side: op.side,
      value: op.value,
    }
  }
  return {
    tag: "delete",
    target: { replica: op.target.replica, counter: op.target.counter },
  }
}

function cloneFugueOpList(ops: readonly FugueOp[]): FugueOp[] {
  const out: FugueOp[] = new Array(ops.length)
  for (let i = 0; i < ops.length; i++) {
    out[i] = cloneFugueOp(ops[i])
  }
  return out
}

function cloneSpanNode(s: SpanNode): SpanNode {
  return {
    id: { replica: s.id.replica, counter: s.id.counter },
    len: s.len,
    parent: { replica: s.parent.replica, counter: s.parent.counter },
    side: s.side,
    values: s.values.slice(),
    deleted: s.deleted,
  }
}

function cloneSpanTree(spans: readonly SpanNode[]): SpanNode[] {
  const out: SpanNode[] = new Array(spans.length)
  for (let i = 0; i < spans.length; i++) {
    out[i] = cloneSpanNode(spans[i])
  }
  return out
}

function clonePackedOp(op: PackedOp): PackedOp {
  if (op.tag === "insertRun") {
    return {
      tag: "insertRun",
      id: { replica: op.id.replica, counter: op.id.counter },
      parent: { replica: op.parent.replica, counter: op.parent.counter },
      side: op.side,
      values: op.values.slice(),
    }
  }
  return {
    tag: "deleteRun",
    replica: op.replica,
    start: op.start,
    len: op.len,
    step: op.step,
  }
}

function clonePackedLog(log: readonly PackedOp[]): PackedOp[] {
  const out: PackedOp[] = new Array(log.length)
  for (let i = 0; i < log.length; i++) {
    out[i] = clonePackedOp(log[i])
  }
  return out
}

// ═══════════════════════════════════════════════════════════════
// Sorted-Disjoint IdSpan Set Algebra & PackedOp Helpers (O(S))
// ═══════════════════════════════════════════════════════════════

/** Sum logical IDs across sorted, disjoint `IdSpan[]` in O(S). */
export function countIdSpans(spans: readonly IdSpan[]): number {
  let total = 0
  for (let i = 0; i < spans.length; i++) {
    total += spans[i].len
  }
  return total
}

/** Sort and coalesce an unsorted list of valid `IdSpan`s into canonical sorted disjoint form. */
export function mergeUnsortedIdSpans(raw: readonly IdSpan[]): IdSpan[] {
  if (raw.length === 0) return []
  if (raw.length === 1) {
    const s = raw[0]
    return [{ replica: s.replica, start: s.start, len: s.len }]
  }
  const sorted = raw.map((s) => ({ replica: s.replica, start: s.start, len: s.len }))
  sorted.sort((a, b) => (a.replica !== b.replica ? a.replica - b.replica : a.start - b.start))
  const out: IdSpan[] = [sorted[0]]
  for (let i = 1; i < sorted.length; i++) {
    const prev = out[out.length - 1]
    const cur = sorted[i]
    if (cur.replica === prev.replica) {
      const prevEnd = prev.start + (prev.len - 1)
      const curEnd = cur.start + (cur.len - 1)
      if (cur.start - 1 <= prevEnd) {
        if (curEnd > prevEnd) {
          const mergedLen = curEnd - prev.start + 1
          if (mergedLen <= MAX_SAFE_INT) {
            prev.len = mergedLen
            continue
          }
        } else {
          continue
        }
      }
    }
    out.push(cur)
  }
  return out
}

/** O(|a| + |b|) set union of two canonical sorted, disjoint `IdSpan[]` lists. */
export function unionIdSpans(a: readonly IdSpan[], b: readonly IdSpan[]): IdSpan[] {
  if (a.length === 0) return b.map((s) => ({ replica: s.replica, start: s.start, len: s.len }))
  if (b.length === 0) return a.map((s) => ({ replica: s.replica, start: s.start, len: s.len }))
  const out: IdSpan[] = []
  let i = 0
  let j = 0
  const pushSpan = (s: IdSpan) => {
    if (out.length > 0) {
      const prev = out[out.length - 1]
      if (prev.replica === s.replica) {
        const prevEnd = prev.start + (prev.len - 1)
        const sEnd = s.start + (s.len - 1)
        if (s.start - 1 <= prevEnd) {
          if (sEnd > prevEnd) {
            const mergedLen = sEnd - prev.start + 1
            if (mergedLen <= MAX_SAFE_INT) {
              prev.len = mergedLen
              return
            }
          } else {
            return
          }
        }
      }
    }
    out.push({ replica: s.replica, start: s.start, len: s.len })
  }
  while (i < a.length && j < b.length) {
    const sa = a[i]
    const sb = b[j]
    if (sa.replica < sb.replica || (sa.replica === sb.replica && sa.start <= sb.start)) {
      pushSpan(sa)
      i += 1
    } else {
      pushSpan(sb)
      j += 1
    }
  }
  while (i < a.length) pushSpan(a[i++])
  while (j < b.length) pushSpan(b[j++])
  return out
}

/** O(|a| + |b|) set difference `a \ b` of two canonical sorted, disjoint `IdSpan[]` lists. */
export function subtractIdSpans(a: readonly IdSpan[], b: readonly IdSpan[]): IdSpan[] {
  if (a.length === 0) return []
  if (b.length === 0) return a.map((s) => ({ replica: s.replica, start: s.start, len: s.len }))
  const out: IdSpan[] = []
  let j = 0
  for (let i = 0; i < a.length; i++) {
    const sa = a[i]
    const r = sa.replica
    let curStart = sa.start
    const curEnd = sa.start + (sa.len - 1)
    while (
      j < b.length &&
      (b[j].replica < r || (b[j].replica === r && b[j].start + (b[j].len - 1) < curStart))
    ) {
      j += 1
    }
    let k = j
    while (k < b.length && b[k].replica === r && b[k].start <= curEnd) {
      const sb = b[k]
      const bEnd = sb.start + (sb.len - 1)
      if (sb.start > curStart) {
        out.push({ replica: r, start: curStart, len: sb.start - curStart })
      }
      if (bEnd >= curEnd) {
        curStart = curEnd + 1
        break
      }
      curStart = bEnd + 1
      k += 1
    }
    if (curStart <= curEnd) {
      out.push({ replica: r, start: curStart, len: curEnd - curStart + 1 })
    }
  }
  return out
}

/** O(|a| + |b|) set intersection `a ∩ b` of two canonical sorted, disjoint `IdSpan[]` lists. */
export function intersectIdSpans(a: readonly IdSpan[], b: readonly IdSpan[]): IdSpan[] {
  if (a.length === 0 || b.length === 0) return []
  const out: IdSpan[] = []
  let i = 0
  let j = 0
  while (i < a.length && j < b.length) {
    const sa = a[i]
    const sb = b[j]
    if (sa.replica < sb.replica) {
      i += 1
      continue
    }
    if (sb.replica < sa.replica) {
      j += 1
      continue
    }
    const aEnd = sa.start + (sa.len - 1)
    const bEnd = sb.start + (sb.len - 1)
    const lo = sa.start > sb.start ? sa.start : sb.start
    const hi = aEnd < bEnd ? aEnd : bEnd
    if (lo <= hi) {
      out.push({ replica: sa.replica, start: lo, len: hi - lo + 1 })
    }
    if (aEnd <= bEnd) i += 1
    else j += 1
  }
  return out
}

/** Check if any ID in `[start .. start + len - 1]` on `replica` overlaps sorted, disjoint `spans`. */
export function findFirstOverlappingIdSpan(
  spans: readonly IdSpan[],
  replica: number,
  lo: number,
  hi: number,
): number {
  let left = 0
  let right = spans.length
  while (left < right) {
    const mid = left + Math.floor((right - left) / 2)
    const sp = spans[mid]
    if (sp.replica < replica || (sp.replica === replica && sp.start + (sp.len - 1) < lo)) {
      left = mid + 1
    } else {
      right = mid
    }
  }
  if (left < spans.length && spans[left].replica === replica && spans[left].start <= hi) {
    return left
  }
  return -1
}

/** O(log |sorted| + hits) intersection of ONE `IdSpan` against canonical sorted `sorted`. */
export function intersectOneIdSpan(span: IdSpan, sorted: readonly IdSpan[]): IdSpan[] {
  const r = span.replica
  const lo = span.start
  const hi = lo + (span.len - 1)
  let k = findFirstOverlappingIdSpan(sorted, r, lo, hi)
  if (k < 0) return []
  const out: IdSpan[] = []
  while (k < sorted.length && sorted[k].replica === r && sorted[k].start <= hi) {
    const sb = sorted[k]
    const bEnd = sb.start + (sb.len - 1)
    const segLo = lo > sb.start ? lo : sb.start
    const segHi = hi < bEnd ? hi : bEnd
    if (segLo <= segHi) {
      out.push({ replica: r, start: segLo, len: segHi - segLo + 1 })
    }
    k += 1
  }
  return out
}

/** O(log |sorted| + hits) difference `span \ sorted` for ONE `IdSpan` against canonical sorted `sorted`. */
export function subtractOneIdSpan(span: IdSpan, sorted: readonly IdSpan[]): IdSpan[] {
  const r = span.replica
  const lo = span.start
  const hi = lo + (span.len - 1)
  let k = findFirstOverlappingIdSpan(sorted, r, lo, hi)
  if (k < 0) return [{ replica: r, start: lo, len: span.len }]
  const out: IdSpan[] = []
  let cur = lo
  while (k < sorted.length && sorted[k].replica === r && sorted[k].start <= hi) {
    const sb = sorted[k]
    const bEnd = sb.start + (sb.len - 1)
    if (sb.start > cur) {
      out.push({ replica: r, start: cur, len: sb.start - cur })
    }
    if (bEnd >= hi) {
      return out
    }
    cur = bEnd + 1
    k += 1
  }
  if (cur <= hi) {
    out.push({ replica: r, start: cur, len: hi - cur + 1 })
  }
  return out
}

/** Convert a single `PackedOp` into its covered `IdSpan`. */
export function packedOpToIdSpan(op: PackedOp): { kind: "I" | "D"; span: IdSpan } {
  if (op.tag === "insertRun") {
    return {
      kind: "I",
      span: { replica: op.id.replica, start: op.id.counter, len: op.values.length },
    }
  }
  const lo = op.step === 1 ? op.start : op.start - (op.len - 1)
  return {
    kind: "D",
    span: { replica: op.replica, start: lo, len: op.len },
  }
}

/** Collect canonical sorted, disjoint insert & delete `IdSpan`s covered by `log` in O(R log R). */
export function packedLogToIdSpanPair(log: readonly PackedOp[]): IdSpanPair {
  const ins: IdSpan[] = []
  const del: IdSpan[] = []
  for (let i = 0; i < log.length; i++) {
    const entry = packedOpToIdSpan(log[i])
    if (entry.kind === "I") ins.push(entry.span)
    else del.push(entry.span)
  }
  return {
    inserts: mergeUnsortedIdSpans(ins),
    deletes: mergeUnsortedIdSpans(del),
  }
}

/**
 * Append `op` into mutable `target: PackedOp[]` with O(1) amortized in-place bounded tail
 * coalescing (up to `maxRunLen`), splitting oversized incoming runs so every stored entry
 * has `packedOpLogicalLen <= maxRunLen` and owns freshly isolated arrays/IDs.
 */
export function appendPackedOpInPlace(
  target: PackedOp[],
  op: PackedOp,
  maxRunLen = DEFAULT_MAX_RUN_LEN,
): void {
  const cap = Math.max(1, maxRunLen)
  if (op.tag === "insertRun") {
    let offset = 0
    const total = op.values.length
    while (offset < total) {
      const rem = total - offset
      const take = rem > cap ? cap : rem
      const curCounter = op.id.counter + offset
      const curParent: FugueId =
        offset === 0
          ? { replica: op.parent.replica, counter: op.parent.counter }
          : { replica: op.id.replica, counter: curCounter - 1 }
      const curSide: Side = offset === 0 ? op.side : "right"

      const last = target.length > 0 ? target[target.length - 1] : null
      if (
        last &&
        last.tag === "insertRun" &&
        last.id.replica === op.id.replica &&
        last.values.length <= cap - take &&
        last.id.counter <= MAX_SAFE_INT - last.values.length &&
        curCounter === last.id.counter + last.values.length &&
        curSide === "right" &&
        curParent.replica === last.id.replica &&
        curParent.counter === last.id.counter + last.values.length - 1
      ) {
        for (let k = 0; k < take; k++) {
          last.values.push(op.values[offset + k])
        }
      } else {
        target.push({
          tag: "insertRun",
          id: { replica: op.id.replica, counter: curCounter },
          parent: curParent,
          side: curSide,
          values: op.values.slice(offset, offset + take),
        })
      }
      offset += take
    }
    return
  }

  let offset = 0
  const total = op.len
  const step = op.step === -1 ? -1 : 1
  while (offset < total) {
    const rem = total - offset
    const take = rem > cap ? cap : rem
    const curStart = op.start + offset * step
    const last = target.length > 0 ? target[target.length - 1] : null
    if (last && last.tag === "deleteRun" && last.replica === op.replica && last.len <= cap - take) {
      if (
        (last.len === 1 || last.step === 1) &&
        (take === 1 || step === 1) &&
        last.start <= MAX_SAFE_INT - last.len &&
        curStart === last.start + last.len
      ) {
        last.step = 1
        last.len += take
        offset += take
        continue
      }
      if (
        (last.len === 1 || last.step === -1) &&
        (take === 1 || step === -1) &&
        last.start >= last.len + take &&
        curStart === last.start - last.len
      ) {
        last.step = -1
        last.len += take
        offset += take
        continue
      }
    }
    target.push({
      tag: "deleteRun",
      replica: op.replica,
      start: curStart,
      len: take,
      step,
    })
    offset += take
  }
}

/** Slice a contiguous sub-range `[lo .. hi]` (inclusive counter bounds) out of `op`. */
export function slicePackedOpByCounterRange(op: PackedOp, lo: number, hi: number): PackedOp {
  if (op.tag === "insertRun") {
    const a = lo - op.id.counter
    const b = hi - op.id.counter
    if (a === 0 && b === op.values.length - 1) return clonePackedOp(op)
    return {
      tag: "insertRun",
      id: { replica: op.id.replica, counter: lo },
      parent:
        a === 0
          ? { replica: op.parent.replica, counter: op.parent.counter }
          : { replica: op.id.replica, counter: lo - 1 },
      side: a === 0 ? op.side : "right",
      values: op.values.slice(a, b + 1),
    }
  }
  const len = hi - lo + 1
  const step = op.step === -1 ? -1 : 1
  return {
    tag: "deleteRun",
    replica: op.replica,
    start: step === 1 ? lo : hi,
    len,
    step,
  }
}

/**
 * Filter `log`, removing every logical op whose ID falls in `remove` (`inserts` / `deletes`)
 * while preserving exact causal order and ascending/descending delete direction.
 */
export function filterPackedLogSubtract(
  log: readonly PackedOp[],
  remove: IdSpanPair,
  maxRunLen = DEFAULT_MAX_RUN_LEN,
): { log: PackedOp[]; removedAny: boolean } {
  if (log.length === 0 || (remove.inserts.length === 0 && remove.deletes.length === 0)) {
    return { log: clonePackedLog(log), removedAny: false }
  }
  const out: PackedOp[] = []
  let removedAny = false
  for (let i = 0; i < log.length; i++) {
    const op = log[i]
    const spansToRemove = op.tag === "insertRun" ? remove.inserts : remove.deletes
    const { span } = packedOpToIdSpan(op)
    const lo = span.start
    const hi = span.start + (span.len - 1)
    if (
      spansToRemove.length === 0 ||
      findFirstOverlappingIdSpan(spansToRemove, span.replica, lo, hi) < 0
    ) {
      appendPackedOpInPlace(out, op, maxRunLen)
      continue
    }
    const kept = subtractOneIdSpan(span, spansToRemove)
    if (kept.length === 1 && kept[0].start === lo && kept[0].len === span.len) {
      appendPackedOpInPlace(out, op, maxRunLen)
      continue
    }
    removedAny = true
    if (op.tag === "deleteRun" && op.step === -1) {
      for (let k = kept.length - 1; k >= 0; k--) {
        const sp = kept[k]
        appendPackedOpInPlace(
          out,
          slicePackedOpByCounterRange(op, sp.start, sp.start + (sp.len - 1)),
          maxRunLen,
        )
      }
    } else {
      for (let k = 0; k < kept.length; k++) {
        const sp = kept[k]
        appendPackedOpInPlace(
          out,
          slicePackedOpByCounterRange(op, sp.start, sp.start + (sp.len - 1)),
          maxRunLen,
        )
      }
    }
  }
  return { log: out, removedAny }
}

/**
 * Filter `log`, keeping ONLY logical ops whose ID falls in `keep` (`inserts` / `deletes`)
 * while preserving exact causal order and ascending/descending delete direction.
 */
export function filterPackedLogKeep(
  log: readonly PackedOp[],
  keep: IdSpanPair,
  maxRunLen = DEFAULT_MAX_RUN_LEN,
): PackedOp[] {
  if (log.length === 0 || (keep.inserts.length === 0 && keep.deletes.length === 0)) {
    return []
  }
  const out: PackedOp[] = []
  for (let i = 0; i < log.length; i++) {
    const op = log[i]
    const spansToKeep = op.tag === "insertRun" ? keep.inserts : keep.deletes
    const { span } = packedOpToIdSpan(op)
    const lo = span.start
    const hi = span.start + (span.len - 1)
    if (
      spansToKeep.length === 0 ||
      findFirstOverlappingIdSpan(spansToKeep, span.replica, lo, hi) < 0
    ) {
      continue
    }
    const matched = intersectOneIdSpan(span, spansToKeep)
    if (matched.length === 0) continue
    if (op.tag === "deleteRun" && op.step === -1) {
      for (let k = matched.length - 1; k >= 0; k--) {
        const sp = matched[k]
        appendPackedOpInPlace(
          out,
          slicePackedOpByCounterRange(op, sp.start, sp.start + (sp.len - 1)),
          maxRunLen,
        )
      }
    } else {
      for (let k = 0; k < matched.length; k++) {
        const sp = matched[k]
        appendPackedOpInPlace(
          out,
          slicePackedOpByCounterRange(op, sp.start, sp.start + (sp.len - 1)),
          maxRunLen,
        )
      }
    }
  }
  return out
}

/**
 * Direct O(S) computation of `VerifiedSpanSyncState` (interval DVV) directly from a valid
 * `SpanNode[]` without expanding to `FugueNode[]`.
 * Produces output bit-for-bit identical to `computeSpanSyncState(expandSpans(spans))`.
 */
export function computeSpanSyncStateFromSpans(spans: readonly SpanNode[]): VerifiedSpanSyncState {
  const entries: DvvEntry[] = []
  const dots: IdSpan[] = []
  const deleted: IdSpan[] = []

  // Pass 1: contiguous replica prefixes (`entries`) + coalesced out-of-order intervals (`dots`)
  let i = 1
  while (i < spans.length) {
    const r = spans[i].id.replica
    const start = spans[i].id.counter
    let len = spans[i].len
    let j = i + 1
    while (j < spans.length) {
      const nxt = spans[j]
      if (
        nxt.id.replica === r &&
        len <= MAX_SAFE_INT - nxt.len &&
        start <= MAX_SAFE_INT - len &&
        nxt.id.counter === start + len
      ) {
        len += nxt.len
        j += 1
      } else {
        break
      }
    }
    if (start === 1) {
      entries.push({ replica: r, prefix: len })
    } else {
      dots.push({ replica: r, start, len })
    }
    i = j
  }

  // Pass 2: coalesced deleted intervals (`deleted`)
  let d = 1
  while (d < spans.length) {
    if (!spans[d].deleted) {
      d += 1
    } else {
      const r = spans[d].id.replica
      const start = spans[d].id.counter
      let len = spans[d].len
      let j = d + 1
      while (j < spans.length) {
        const nxt = spans[j]
        if (
          nxt.deleted &&
          nxt.id.replica === r &&
          len <= MAX_SAFE_INT - nxt.len &&
          start <= MAX_SAFE_INT - len &&
          nxt.id.counter === start + len
        ) {
          len += nxt.len
          j += 1
        } else {
          break
        }
      }
      deleted.push({ replica: r, start, len })
      d = j
    }
  }

  return { entries, dots, deleted }
}

// ═══════════════════════════════════════════════════════════════
// Surrogate Handling & Compressed Undo Stack Remapping
// ═══════════════════════════════════════════════════════════════

function isHighSurrogate(code: number): boolean {
  return code >= 0xd800 && code <= 0xdbff
}

function isLowSurrogate(code: number): boolean {
  return code >= 0xdc00 && code <= 0xdfff
}

function isLoneHighSurrogate(s: string): boolean {
  return s.length === 1 && isHighSurrogate(s.charCodeAt(0))
}

function isLoneLowSurrogate(s: string): boolean {
  return s.length === 1 && isLowSurrogate(s.charCodeAt(0))
}

function hasLoneSurrogateUnit(s: string): boolean {
  if (s.length !== 1) return false
  const code = s.charCodeAt(0)
  return isHighSurrogate(code) || isLowSurrogate(code)
}

function pushOrderedIdRun(runs: OrderedIdRun[], next: OrderedIdRun): void {
  if (next.len <= 0) return
  if (runs.length > 0) {
    const prev = runs[runs.length - 1]
    if (prev.replica === next.replica) {
      if (
        (prev.len === 1 || prev.step === 1) &&
        (next.len === 1 || next.step === 1) &&
        prev.start <= MAX_SAFE_INT - prev.len &&
        next.start === prev.start + prev.len &&
        prev.len <= MAX_SAFE_INT - next.len
      ) {
        prev.step = 1
        prev.len += next.len
        return
      }
      if (
        (prev.len === 1 || prev.step === -1) &&
        (next.len === 1 || next.step === -1) &&
        prev.start >= prev.len + next.len &&
        next.start === prev.start - prev.len &&
        prev.len <= MAX_SAFE_INT - next.len
      ) {
        prev.step = -1
        prev.len += next.len
        return
      }
    }
  }
  runs.push({ replica: next.replica, start: next.start, len: next.len, step: next.step })
}

function expandOrderedRuns(runs: readonly OrderedIdRun[]): FugueId[] {
  let total = 0
  for (let i = 0; i < runs.length; i++) total += runs[i].len
  const out: FugueId[] = new Array(total)
  let pos = 0
  for (let i = 0; i < runs.length; i++) {
    const r = runs[i]
    for (let k = 0; k < r.len; k++) {
      out[pos++] = { replica: r.replica, counter: r.start + k * r.step }
    }
  }
  return out
}

function packIdsToOrderedRuns(ids: readonly FugueId[]): OrderedIdRun[] {
  const out: OrderedIdRun[] = []
  for (let i = 0; i < ids.length; i++) {
    pushOrderedIdRun(out, {
      replica: ids[i].replica,
      start: ids[i].counter,
      len: 1,
      step: 1,
    })
  }
  return out
}

function remapIdByRuns(
  id: FugueId,
  oldRuns: readonly OrderedIdRun[],
  newReplica: number,
  newStart: number,
): FugueId {
  let base = 0
  for (let i = 0; i < oldRuns.length; i++) {
    const r = oldRuns[i]
    if (r.replica === id.replica) {
      const off = r.step === 1 ? id.counter - r.start : r.start - id.counter
      if (off >= 0 && off < r.len) {
        return { replica: newReplica, counter: newStart + base + off }
      }
    }
    base += r.len
  }
  return id
}

function remapOrderedRunByRuns(
  target: OrderedIdRun,
  oldRuns: readonly OrderedIdRun[],
  newReplica: number,
  newStart: number,
): OrderedIdRun[] {
  let pieces: Array<{ run: OrderedIdRun; mapped: boolean }> = [{ run: target, mapped: false }]
  let base = 0
  for (let i = 0; i < oldRuns.length; i++) {
    const m = oldRuns[i]
    const mLo = m.step === 1 ? m.start : m.start - (m.len - 1)
    const mHi = m.step === 1 ? m.start + (m.len - 1) : m.start
    let touched = false
    const nextPieces: Array<{ run: OrderedIdRun; mapped: boolean }> = []
    for (let pIdx = 0; pIdx < pieces.length; pIdx++) {
      const piece = pieces[pIdx]
      const pr = piece.run
      if (piece.mapped || pr.replica !== m.replica) {
        nextPieces.push(piece)
        continue
      }
      const pLo = pr.step === 1 ? pr.start : pr.start - (pr.len - 1)
      const pHi = pr.step === 1 ? pr.start + (pr.len - 1) : pr.start
      const ovLo = pLo > mLo ? pLo : mLo
      const ovHi = pHi < mHi ? pHi : mHi
      if (ovLo > ovHi) {
        nextPieces.push(piece)
        continue
      }
      touched = true
      const ovLen = ovHi - ovLo + 1
      const firstC = pr.step === 1 ? ovLo : ovHi
      const kFirst = m.step === 1 ? firstC - m.start : m.start - firstC
      const mappedStep: 1 | -1 = pr.step === m.step ? 1 : -1
      const mappedRun: OrderedIdRun = {
        replica: newReplica,
        start: newStart + base + kFirst,
        len: ovLen,
        step: mappedStep,
      }
      if (pr.step === 1) {
        if (pLo < ovLo) {
          nextPieces.push({
            run: { replica: pr.replica, start: pLo, len: ovLo - pLo, step: 1 },
            mapped: false,
          })
        }
        nextPieces.push({ run: mappedRun, mapped: true })
        if (ovHi < pHi) {
          nextPieces.push({
            run: { replica: pr.replica, start: ovHi + 1, len: pHi - ovHi, step: 1 },
            mapped: false,
          })
        }
      } else {
        if (pHi > ovHi) {
          nextPieces.push({
            run: { replica: pr.replica, start: pHi, len: pHi - ovHi, step: -1 },
            mapped: false,
          })
        }
        nextPieces.push({ run: mappedRun, mapped: true })
        if (ovLo > pLo) {
          nextPieces.push({
            run: { replica: pr.replica, start: ovLo - 1, len: ovLo - pLo, step: -1 },
            mapped: false,
          })
        }
      }
    }
    if (touched) pieces = nextPieces
    base += m.len
  }
  const out: OrderedIdRun[] = []
  for (let i = 0; i < pieces.length; i++) {
    pushOrderedIdRun(out, pieces[i].run)
  }
  return out
}

function remapCompactEntryByRuns(
  entry: CompactUndoEntry,
  oldRuns: readonly OrderedIdRun[],
  newReplica: number,
  newStart: number,
): CompactUndoEntry {
  const nextRuns: OrderedIdRun[] = []
  for (let i = 0; i < entry.runs.length; i++) {
    const mapped = remapOrderedRunByRuns(entry.runs[i], oldRuns, newReplica, newStart)
    for (let j = 0; j < mapped.length; j++) {
      pushOrderedIdRun(nextRuns, mapped[j])
    }
  }
  const anchorMapped = remapIdByRuns(entry.anchor.id, oldRuns, newReplica, newStart)
  return {
    kind: entry.kind,
    runs: nextRuns,
    idCount: entry.idCount,
    text: entry.text,
    ...(entry.legacyValues !== undefined ? { legacyValues: entry.legacyValues } : {}),
    anchor: { id: anchorMapped, bias: entry.anchor.bias },
  }
}

function remapCompactStackByRuns(
  stack: CompactUndoEntry[],
  oldRuns: readonly OrderedIdRun[],
  newReplica: number,
  newStart: number,
): CompactUndoEntry[] {
  if (stack.length === 0 || oldRuns.length === 0) return stack
  const out: CompactUndoEntry[] = new Array(stack.length)
  for (let i = 0; i < stack.length; i++) {
    out[i] = remapCompactEntryByRuns(stack[i], oldRuns, newReplica, newStart)
  }
  return out
}

function remapGroupedCompactStackByRuns(
  stack: CompactUndoEntry[][],
  oldRuns: readonly OrderedIdRun[],
  newReplica: number,
  newStart: number,
): CompactUndoEntry[][] {
  if (stack.length === 0 || oldRuns.length === 0) return stack
  const out: CompactUndoEntry[][] = new Array(stack.length)
  for (let i = 0; i < stack.length; i++) {
    out[i] = remapCompactStackByRuns(stack[i], oldRuns, newReplica, newStart)
  }
  return out
}

/**
 * Normalize legacy 2-node UTF-16 surrogate pairs (e.g. `["\uD83D", "\uDE00"]`) into valid
 * single Unicode code points (`["😀"]`) before re-inserting on undo/redo so restored
 * insert ops always satisfy strict live wire parsing (`isSingleCodePoint`).
 */
function normalizeRestoredUnits(
  ids: FugueId[],
  values: string[],
): {
  units: string[]
  unitIndexForOld: number[]
  normalized: boolean
} {
  let needsNormalization = false
  for (let i = 0; i < values.length; i++) {
    if (hasLoneSurrogateUnit(values[i])) {
      needsNormalization = true
      break
    }
  }
  if (!needsNormalization) {
    return { units: values, unitIndexForOld: [], normalized: false }
  }

  const units: string[] = []
  const unitIndexForOld: number[] = new Array(ids.length)
  let i = 0
  while (i < values.length) {
    const v = values[i]
    if (isLoneHighSurrogate(v) && i + 1 < values.length && isLoneLowSurrogate(values[i + 1])) {
      const unitIdx = units.length
      units.push(v + values[i + 1])
      if (i < ids.length) unitIndexForOld[i] = unitIdx
      if (i + 1 < ids.length) unitIndexForOld[i + 1] = unitIdx
      i += 2
    } else if (isLoneHighSurrogate(v) || isLoneLowSurrogate(v)) {
      const unitIdx = units.length
      units.push("\uFFFD")
      if (i < ids.length) unitIndexForOld[i] = unitIdx
      i += 1
    } else {
      const unitIdx = units.length
      units.push(v)
      if (i < ids.length) unitIndexForOld[i] = unitIdx
      i += 1
    }
  }
  return { units, unitIndexForOld, normalized: true }
}

function remapCompactEntryWithMap(
  entry: CompactUndoEntry,
  idMap: Map<string, FugueId>,
  collapsedValueByNewId: Map<string, string>,
): CompactUndoEntry {
  const oldIds = expandOrderedRuns(entry.runs)
  const oldValues = entry.legacyValues ?? Array.from(entry.text)
  const nextIds: FugueId[] = []
  const nextValues: string[] = []
  let hasLegacy = false
  let j = 0
  while (j < oldIds.length) {
    const mapped = idMap.get(idKey(oldIds[j])) ?? oldIds[j]
    const mappedKey = idKey(mapped)
    const collapsedVal = collapsedValueByNewId.get(mappedKey)
    if (collapsedVal !== undefined) {
      if (j + 1 < oldIds.length) {
        const nextMapped = idMap.get(idKey(oldIds[j + 1])) ?? oldIds[j + 1]
        if (idEq(mapped, nextMapped)) {
          nextIds.push(mapped)
          nextValues.push(collapsedVal)
          if (hasLoneSurrogateUnit(collapsedVal)) hasLegacy = true
          j += 2
          continue
        }
      }
      if (nextIds.length === 0 || !idEq(nextIds[nextIds.length - 1], mapped)) {
        nextIds.push(mapped)
        nextValues.push(collapsedVal)
        if (hasLoneSurrogateUnit(collapsedVal)) hasLegacy = true
      }
      j += 1
      continue
    }
    const v = oldValues[j] ?? ""
    nextIds.push(mapped)
    nextValues.push(v)
    if (hasLoneSurrogateUnit(v)) hasLegacy = true
    j += 1
  }
  const anchorMapped = idMap.get(idKey(entry.anchor.id)) ?? entry.anchor.id
  return {
    kind: entry.kind,
    runs: packIdsToOrderedRuns(nextIds),
    idCount: nextIds.length,
    text: nextValues.join(""),
    ...(hasLegacy ? { legacyValues: nextValues } : {}),
    anchor: { id: anchorMapped, bias: entry.anchor.bias },
  }
}

function remapCompactStackWithMap(
  stack: CompactUndoEntry[],
  idMap: Map<string, FugueId>,
  collapsedValueByNewId: Map<string, string>,
): CompactUndoEntry[] {
  if (stack.length === 0 || idMap.size === 0) return stack
  return stack.map((entry) => remapCompactEntryWithMap(entry, idMap, collapsedValueByNewId))
}

function remapGroupedCompactStackWithMap(
  stack: CompactUndoEntry[][],
  idMap: Map<string, FugueId>,
  collapsedValueByNewId: Map<string, string>,
): CompactUndoEntry[][] {
  if (stack.length === 0 || idMap.size === 0) return stack
  return stack.map((group) => remapCompactStackWithMap(group, idMap, collapsedValueByNewId))
}

const COMPACT_DELETE_THRESHOLD = 4096

export class FugueDoc {
  readonly replicaId: number
  private spans: SpanNode[]
  private totalNodeCount = 1
  private counter = 0
  private pending: PackedOp[] = []
  private pendingInsSpans: IdSpan[] = []
  private pendingDelSpans: IdSpan[] = []
  private invalidPendingKeys = new Set<string>()
  private packedOpLog: PackedOp[] = []
  private logicalOpCount = 0
  private readonly stages = new WeakMap<StagedPackedBatch, PreparedBatch>()
  private undoStack: CompactUndoEntry[][] = []
  private redoStack: CompactUndoEntry[][] = []
  private listeners = new Set<(doc: FugueDoc) => void>()
  private pendingDeletesSinceCompact = 0

  // Lazily computed from Dafny-verified `buildSpanChildIndex` + `traverseSpansWithIndex` + `visibleSpanOrder`,
  // and maintained incrementally in O(log S) across local edits without rebuilding `SpanChildIndex`!
  private cachedLayout: SpanLayout | null = null

  constructor(replicaId: number) {
    if (!Number.isInteger(replicaId) || replicaId <= 0) {
      throw new Error(`replicaId must be a positive integer (got ${replicaId})`)
    }
    this.replicaId = replicaId
    this.spans = makeInitialSpanTree()
  }

  private invalidateCache(): void {
    this.cachedLayout = null
  }

  private ensureLayout(): SpanLayout {
    if (this.cachedLayout === null) {
      const index = buildSpanChildIndex(this.spans)
      const order = traverseSpansWithIndex(this.spans, index)
      const visIdxList = visibleSpanOrder(this.spans, order)
      const firstLeft = new Map<SpanNode, SpanNode>()
      const firstRight = new Map<SpanNode, SpanNode>()
      const multiRight = new Set<SpanNode>()
      for (let i = 0; i < this.spans.length; i++) {
        const l = index.lefts[i]
        if (l.length > 0) firstLeft.set(this.spans[i], this.spans[l[0]])
        const r = index.rights[i]
        if (r.length > 0) {
          firstRight.set(this.spans[i], this.spans[r[0]])
          if (r.length > 1) multiRight.add(this.spans[i])
        }
      }
      const visSpans: SpanNode[] = new Array(visIdxList.length)
      let visCount = 0
      for (let i = 0; i < visIdxList.length; i++) {
        const s = this.spans[visIdxList[i]]
        visSpans[i] = s
        visCount += s.len
      }
      const r0 = firstRight.get(this.spans[0])
      let leftmostRoot: SpanNode | null = null
      if (r0) {
        let cur = r0
        while (true) {
          const nxt = firstLeft.get(cur)
          if (!nxt) break
          cur = nxt
        }
        leftmostRoot = cur
      }
      this.cachedLayout = {
        firstLeft,
        firstRight,
        multiRight,
        visSpans,
        visCount,
        text: null,
        order,
        leftmostRoot,
        hintIdx: 0,
        hintCum: 0,
      }
    }
    return this.cachedLayout
  }

  private ensureOrder(layout: SpanLayout): number[] {
    if (layout.order === null) {
      const index = buildSpanChildIndex(this.spans)
      layout.order = traverseSpansWithIndex(this.spans, index)
    }
    return layout.order
  }

  private locateVisSpan(
    layout: SpanLayout,
    visPos: number,
  ): { visIdx: number; span: SpanNode; off: number; cum: number } {
    const visSpans = layout.visSpans
    let i = layout.hintIdx
    let cum = layout.hintCum
    if (i < 0 || i >= visSpans.length) {
      i = 0
      cum = 0
    }
    if (visPos >= cum) {
      while (i < visSpans.length && cum + visSpans[i].len <= visPos) {
        cum += visSpans[i].len
        i += 1
      }
    } else if (visPos < cum / 2) {
      i = 0
      cum = 0
      while (i < visSpans.length && cum + visSpans[i].len <= visPos) {
        cum += visSpans[i].len
        i += 1
      }
    } else {
      while (i > 0 && visPos < cum) {
        i -= 1
        cum -= visSpans[i].len
      }
    }
    layout.hintIdx = i
    layout.hintCum = cum
    const span = visSpans[i]
    return { visIdx: i, span, off: visPos - cum, cum }
  }

  private createAnchorOnLayout(layout: SpanLayout, visIdx: number, bias: AnchorBias): CursorAnchor {
    const totalVis = layout.visCount
    const clamped = visIdx < 0 ? 0 : visIdx > totalVis ? totalVis : visIdx
    if (totalVis === 0) {
      return { id: { replica: 0, counter: 0 }, bias: "right" }
    }
    if (bias === "right") {
      if (clamped === 0) {
        return { id: { replica: 0, counter: 0 }, bias: "right" }
      }
      const loc = this.locateVisSpan(layout, clamped - 1)
      const s = loc.span
      return { id: { replica: s.id.replica, counter: s.id.counter + loc.off }, bias: "right" }
    }
    if (clamped < totalVis) {
      const loc = this.locateVisSpan(layout, clamped)
      const s = loc.span
      return { id: { replica: s.id.replica, counter: s.id.counter + loc.off }, bias: "left" }
    }
    const lastSpan = layout.visSpans[layout.visSpans.length - 1]
    return {
      id: { replica: lastSpan.id.replica, counter: lastSpan.id.counter + (lastSpan.len - 1) },
      bias: "right",
    }
  }

  private leftmostSpanNode(layout: SpanLayout, start: SpanNode): SpanNode {
    let cur = start
    while (true) {
      const nxt = layout.firstLeft.get(cur)
      if (!nxt) return cur
      cur = nxt
    }
  }

  private planInsertOnLayout(
    layout: SpanLayout,
    clamped: number,
  ): {
    parent: FugueId
    parentSpan: SpanNode
    side: Side
    locVisIdx: number
    locOff: number
    splitOffset: number
  } {
    if (clamped === 0) {
      const ro = layout.leftmostRoot
      if (!ro) {
        return {
          parent: { replica: 0, counter: 0 },
          parentSpan: this.spans[0],
          side: "right",
          locVisIdx: -1,
          locOff: 0,
          splitOffset: 0,
        }
      }
      return {
        parent: { replica: ro.id.replica, counter: ro.id.counter },
        parentSpan: ro,
        side: "left",
        locVisIdx: -1,
        locOff: 0,
        splitOffset: 0,
      }
    }
    const loc = this.locateVisSpan(layout, clamped - 1)
    const leftSpan = loc.span
    if (loc.off < leftSpan.len - 1) {
      return {
        parent: { replica: leftSpan.id.replica, counter: leftSpan.id.counter + loc.off + 1 },
        parentSpan: leftSpan,
        side: "left",
        locVisIdx: loc.visIdx,
        locOff: loc.off,
        splitOffset: loc.off + 1,
      }
    }
    const rightChild = layout.firstRight.get(leftSpan)
    if (!rightChild) {
      return {
        parent: { replica: leftSpan.id.replica, counter: leftSpan.id.counter + (leftSpan.len - 1) },
        parentSpan: leftSpan,
        side: "right",
        locVisIdx: loc.visIdx,
        locOff: loc.off,
        splitOffset: 0,
      }
    }
    const ro = this.leftmostSpanNode(layout, rightChild)
    return {
      parent: { replica: ro.id.replica, counter: ro.id.counter },
      parentSpan: ro,
      side: "left",
      locVisIdx: loc.visIdx,
      locOff: loc.off,
      splitOffset: 0,
    }
  }

  /**
   * Split `this.spans[sIdx]` at interior `offset` while keeping `layout`'s `firstLeft`,
   * `firstRight`, `multiRight`, and `visSpans` 100% consistent in O(log S) without
   * rebuilding `SpanChildIndex`.
   */
  private splitSpanInLayout(
    layout: SpanLayout,
    sIdx: number,
    offset: number,
    visIdx: number,
  ): { left: SpanNode; right: SpanNode } {
    const s = this.spans[sIdx]
    const left: SpanNode = {
      id: { replica: s.id.replica, counter: s.id.counter },
      len: offset,
      parent: { replica: s.parent.replica, counter: s.parent.counter },
      side: s.side,
      values: s.values.slice(0, offset),
      deleted: s.deleted,
    }
    const right: SpanNode = {
      id: { replica: s.id.replica, counter: s.id.counter + offset },
      len: s.len - offset,
      parent: { replica: s.id.replica, counter: s.id.counter + offset - 1 },
      side: "right",
      values: s.values.slice(offset),
      deleted: s.deleted,
    }

    // Update parent's firstLeft/firstRight if it pointed to `s`
    const pIdx = findSpanContaining(this.spans, s.parent)
    const pSpan = this.spans[pIdx]
    if (s.side === "left") {
      if (layout.firstLeft.get(pSpan) === s) layout.firstLeft.set(pSpan, left)
    } else {
      if (layout.firstRight.get(pSpan) === s) layout.firstRight.set(pSpan, left)
    }

    // Transfer `s`'s children to `left` / `right`
    const fl = layout.firstLeft.get(s)
    if (fl !== undefined) {
      layout.firstLeft.delete(s)
      layout.firstLeft.set(left, fl)
    }
    const fr = layout.firstRight.get(s)
    layout.firstRight.delete(s)
    layout.firstRight.set(left, right)
    if (fr !== undefined) {
      layout.firstRight.set(right, fr)
    }
    if (layout.multiRight.has(s)) {
      layout.multiRight.delete(s)
      layout.multiRight.add(right)
    }

    if (layout.leftmostRoot === s) {
      layout.leftmostRoot = left
    }
    this.spans.splice(sIdx, 1, left, right)
    if (visIdx >= 0) {
      layout.visSpans.splice(visIdx, 1, left, right)
    }
    layout.order = null
    return { left, right }
  }

  private maybeCompact(): void {
    if (this.pendingDeletesSinceCompact >= COMPACT_DELETE_THRESHOLD) {
      this.pendingDeletesSinceCompact = 0
      const compacted = compactSpans(this.spans, DEFAULT_MAX_COALESCE_SPAN_LEN)
      if (compacted.length !== this.spans.length) {
        this.spans = compacted
        this.invalidateCache()
      }
    }
  }

  private notify(): void {
    for (const listener of this.listeners) {
      listener(this)
    }
  }

  /**
   * Subscribe to document mutations (local edits, undo/redo, and applied remote ops).
   * Returns an unsubscribe function.
   */
  subscribe(listener: (doc: FugueDoc) => void): () => void {
    this.listeners.add(listener)
    return () => {
      this.listeners.delete(listener)
    }
  }

  private recordPackedOp(op: PackedOp): void {
    appendPackedOpInPlace(this.packedOpLog, op, DEFAULT_MAX_RUN_LEN)
    this.logicalOpCount += packedOpLogicalLen(op)
  }

  /** Visible node count (code points for newly inserted text; excludes tombstones). */
  get length(): number {
    return this.ensureLayout().visCount
  }

  /** Number of buffered out-of-order logical operations awaiting causal parents. */
  get pendingCount(): number {
    return (
      countIdSpans(this.pendingInsSpans) +
      countIdSpans(this.pendingDelSpans) +
      this.invalidPendingKeys.size
    )
  }

  /** Total internal logical Fugue tree nodes (including root sentinel & tombstones). */
  get nodeCount(): number {
    return this.totalNodeCount
  }

  /** Number of compressed `SpanNode` records in the in-memory span tree (including root). */
  get spanCount(): number {
    return this.spans.length
  }

  /** Number of compressed `PackedOp` runs in the internal causal operation log. */
  getPackedOpLogLength(): number {
    return this.packedOpLog.length
  }

  /** Current visible document text (lazily materialized from visible spans). */
  toString(): string {
    const layout = this.ensureLayout()
    if (layout.text === null) {
      if (layout.visSpans.length === 0) {
        layout.text = ""
      } else {
        const parts: string[] = new Array(layout.visSpans.length)
        for (let i = 0; i < layout.visSpans.length; i++) {
          parts[i] = layout.visSpans[i].values.join("")
        }
        layout.text = parts.join("")
      }
    }
    return layout.text
  }

  /** Returns the ordered array of visible node values (1 element per visible Fugue node). */
  getVisibleValues(): string[] {
    const layout = this.ensureLayout()
    const out: string[] = new Array(layout.visCount)
    let k = 0
    for (let i = 0; i < layout.visSpans.length; i++) {
      const vals = layout.visSpans[i].values
      for (let j = 0; j < vals.length; j++) {
        out[k++] = vals[j]
      }
    }
    return out
  }

  /**
   * Convert a UTF-16 code-unit offset (e.g. HTML `<textarea>` `selectionStart`)
   * to a visible node offset on this document. Works identically for both new
   * 1-node-per-code-point emoji and legacy 2-node-surrogate documents.
   */
  utf16ToOffset(utf16Index: number): number {
    const layout = this.ensureLayout()
    const clamped = Math.max(0, utf16Index)
    let utf16 = 0
    let nodeOffset = 0
    for (let i = 0; i < layout.visSpans.length; i++) {
      const vals = layout.visSpans[i].values
      for (let j = 0; j < vals.length; j++) {
        if (utf16 >= clamped) return nodeOffset
        utf16 += vals[j].length
        nodeOffset += 1
      }
    }
    return layout.visCount
  }

  /**
   * Convert a visible node offset (e.g. from `resolveAnchor`) back to a UTF-16
   * code-unit offset for HTML `<textarea>` `setSelectionRange`.
   */
  offsetToUtf16(nodeOffset: number): number {
    const layout = this.ensureLayout()
    const clamped = Math.max(0, Math.min(nodeOffset, layout.visCount))
    let utf16 = 0
    let remaining = clamped
    for (let i = 0; i < layout.visSpans.length && remaining > 0; i++) {
      const vals = layout.visSpans[i].values
      const take = remaining < vals.length ? remaining : vals.length
      for (let j = 0; j < take; j++) {
        utf16 += vals[j].length
      }
      remaining -= take
    }
    return utf16
  }

  /** Returns the current monotonic local counter for `this.replicaId`. */
  getCounter(): number {
    return this.counter
  }

  /** Advance the local counter floor (never moving backward) so dropped ops never reuse IDs. */
  setMinCounter(minCounter: number): void {
    if (Number.isInteger(minCounter) && minCounter > this.counter) {
      this.counter = minCounter
    }
  }

  /** Run Dafny-verified O(S log S + N) span compaction on the internal span tree. */
  compact(maxCoalesceLen = DEFAULT_MAX_COALESCE_SPAN_LEN): void {
    this.pendingDeletesSinceCompact = 0
    const compacted = compactSpans(this.spans, maxCoalesceLen)
    if (compacted.length !== this.spans.length) {
      this.spans = compacted
      this.invalidateCache()
    }
  }

  /** O(log S) check whether a character ID exists in this document (live or tombstoned). */
  hasId(id: FugueId): boolean {
    return findSpanContaining(this.spans, id) >= 0
  }

  /** O(log S) check whether a character ID exists AND is deleted (tombstoned). */
  isIdDeleted(id: FugueId): boolean {
    const idx = findSpanContaining(this.spans, id)
    return idx >= 0 && this.spans[idx].deleted
  }

  /** O(log S + spans) check whether every counter in `span` exists in this document. */
  isSpanRangeInserted(span: IdSpan): boolean {
    const check = validateDeleteRunRange(
      this.spans,
      span.replica,
      span.start,
      span.start + (span.len - 1),
    )
    return check.ok
  }

  /** O(log S + spans) check whether every counter in `span` exists AND is tombstoned. */
  isSpanRangeDeleted(span: IdSpan): boolean {
    const check = validateDeleteRunRange(
      this.spans,
      span.replica,
      span.start,
      span.start + (span.len - 1),
    )
    return check.ok && check.allDeleted
  }

  /**
   * Extract visible characters in canonical document order whose IDs belong to sorted,
   * disjoint `idSpans` without expanding `getVisibleNodes()`.
   */
  extractVisibleTextInIdSpans(idSpans: readonly IdSpan[]): string {
    if (idSpans.length === 0) return ""
    const layout = this.ensureLayout()
    const parts: string[] = []
    for (let i = 0; i < layout.visSpans.length; i++) {
      const s = layout.visSpans[i]
      const sLo = s.id.counter
      const sHi = sLo + (s.len - 1)
      let k = findFirstOverlappingIdSpan(idSpans, s.id.replica, sLo, sHi)
      if (k < 0) continue
      while (k < idSpans.length && idSpans[k].replica === s.id.replica && idSpans[k].start <= sHi) {
        const sp = idSpans[k]
        const spHi = sp.start + (sp.len - 1)
        const lo = sLo > sp.start ? sLo : sp.start
        const hi = sHi < spHi ? sHi : spHi
        if (lo <= hi) {
          const a = lo - sLo
          const b = hi - sLo + 1
          if (a === 0 && b === s.len) {
            parts.push(s.values.join(""))
          } else {
            parts.push(s.values.slice(a, b).join(""))
          }
        }
        k += 1
      }
    }
    return parts.join("")
  }

  /**
   * Fast O(S + R) clone of an existing `FugueDoc` under a (possibly new) `replicaId`,
   * avoiding op-log replay on reconnect / staging.
   */
  static cloneWithReplica(
    source: FugueDoc,
    replicaId: number,
    preserveCounter = false,
  ): FugueDoc {
    const doc = new FugueDoc(replicaId)
    doc.spans = cloneSpanTree(source.spans)
    doc.totalNodeCount = source.totalNodeCount
    doc.packedOpLog = clonePackedLog(source.packedOpLog)
    doc.logicalOpCount = source.logicalOpCount
    if (source.pending.length > 0) {
      doc.pending = clonePackedLog(source.pending)
      doc.pendingInsSpans = source.pendingInsSpans.map((s) => ({ ...s }))
      doc.pendingDelSpans = source.pendingDelSpans.map((s) => ({ ...s }))
    }
    if (source.invalidPendingKeys.size > 0) {
      doc.invalidPendingKeys = new Set(source.invalidPendingKeys)
    }
    let maxForReplica = preserveCounter ? source.counter : 0
    for (let i = 1; i < doc.spans.length; i++) {
      const s = doc.spans[i]
      if (s.id.replica === replicaId) {
        const endC = s.id.counter + (s.len - 1)
        if (endC > maxForReplica) maxForReplica = endC
      }
    }
    doc.counter = maxForReplica
    return doc
  }

  /** Returns a deep defensive copy of the canonical ID-sorted RLE span tree. */
  getSpanTree(): SpanNode[] {
    return cloneSpanTree(this.spans)
  }

  /** Returns a defensive copy of the canonical ID-sorted expanded character Fugue tree. */
  getTree(): FugueNode[] {
    const expanded = expandSpans(this.spans)
    const out: FugueNode[] = new Array(expanded.length)
    for (let i = 0; i < expanded.length; i++) {
      const n = expanded[i]
      out[i] = {
        id: { replica: n.id.replica, counter: n.id.counter },
        parent: { replica: n.parent.replica, counter: n.parent.counter },
        side: n.side,
        value: n.value,
        deleted: n.deleted,
      }
    }
    return out
  }

  /** Returns defensive copies of all visible (non-deleted) Fugue nodes in canonical document order. */
  getVisibleNodes(): FugueNode[] {
    const layout = this.ensureLayout()
    const out: FugueNode[] = new Array(layout.visCount)
    let pos = 0
    for (let i = 0; i < layout.visSpans.length; i++) {
      const s = layout.visSpans[i]
      for (let k = 0; k < s.len; k++) {
        out[pos++] =
          k === 0
            ? {
                id: { replica: s.id.replica, counter: s.id.counter },
                parent: { replica: s.parent.replica, counter: s.parent.counter },
                side: s.side,
                value: s.values[0],
                deleted: false,
              }
            : {
                id: { replica: s.id.replica, counter: s.id.counter + k },
                parent: { replica: s.id.replica, counter: s.id.counter + k - 1 },
                side: "right",
                value: s.values[k],
                deleted: false,
              }
      }
    }
    return out
  }

  /** Returns a defensive copy of the full operation log in causal application order (for sync/inspection). */
  getOpLog(): FugueOp[] {
    return cloneFugueOpList(unpackLog(this.packedOpLog))
  }

  /** Returns the current logical length of the applied operation log in O(1). */
  getOpLogLength(): number {
    return this.logicalOpCount
  }

  /** Returns defensive copies of applied operations from logical index `start` onward. */
  getOpLogSlice(start: number): FugueOp[] {
    const begin = Math.max(0, start)
    if (begin >= this.logicalOpCount) return []
    const out: FugueOp[] = []
    let seen = 0
    for (let i = 0; i < this.packedOpLog.length; i++) {
      const op = this.packedOpLog[i]
      const len = packedOpLogicalLen(op)
      if (seen + len <= begin) {
        seen += len
        continue
      }
      const u = unpackOp(op)
      const firstK = begin > seen ? begin - seen : 0
      for (let k = firstK; k < u.length; k++) {
        out.push(cloneFugueOp(u[k]))
      }
      seen += len
    }
    return out
  }

  /**
   * Purely prepare a local insertion batch on `this.spans` without mutating `this` until committed.
   */
  private prepareInsertSpan(
    index: number,
    units: string[],
  ): {
    packedOp: PackedOp
    firstCounter: number
    anchor: CursorAnchor
    nextSpans: SpanNode[]
    nextCounter: number
  } {
    const layout = this.ensureLayout()
    const clamped = Math.max(0, Math.min(index, layout.visCount))
    if (this.counter > RLE_MAX_SAFE_INT - units.length) {
      throw new Error("Replica counter overflow")
    }
    const anchor = this.createAnchorOnLayout(layout, clamped, "right")
    const firstPlan = this.planInsertOnLayout(layout, clamped)
    const firstCounter = this.counter + 1
    const packedOp: PackedOp = {
      tag: "insertRun",
      id: { replica: this.replicaId, counter: firstCounter },
      parent: firstPlan.parent,
      side: firstPlan.side,
      values: units.slice(),
    }
    const res = applySpanInsertChecked(this.spans, packedOp, DEFAULT_MAX_COALESCE_SPAN_LEN)
    if (!res.ok) {
      throw new Error("Internal span insert failed invariant validation")
    }
    return {
      packedOp,
      firstCounter,
      anchor,
      nextSpans: res.spans,
      nextCounter: this.counter + units.length,
    }
  }

  private insertInternal(
    index: number,
    text: string,
    units: string[],
    recordUndo: boolean,
  ): { packedOps: PackedOp[]; entry: CompactUndoEntry } {
    const layout = this.ensureLayout()
    const clamped = Math.max(0, Math.min(index, layout.visCount))
    if (this.counter > RLE_MAX_SAFE_INT - units.length) {
      throw new Error("Replica counter overflow")
    }

    // Fast Path 1: O(1) sequential append onto own-replica live span tail (no child-index rebuild!)
    if (clamped > 0) {
      const loc = this.locateVisSpan(layout, clamped - 1)
      const s = loc.span
      if (
        loc.off === s.len - 1 &&
        !layout.firstRight.has(s) &&
        s.id.replica === this.replicaId &&
        !s.deleted &&
        s.id.counter + s.len === this.counter + 1 &&
        s.len <= DEFAULT_MAX_RUN_LEN - units.length
      ) {
        const isLastSpan = this.spans[this.spans.length - 1] === s
        let safeNext = isLastSpan
        if (!safeNext) {
          const sIdx = findSpanContaining(this.spans, s.id)
          safeNext =
            sIdx + 1 === this.spans.length ||
            this.spans[sIdx + 1].id.replica !== this.replicaId ||
            this.spans[sIdx + 1].id.counter > this.counter + units.length
        }
        if (safeNext) {
          const prevCounter = this.counter
          const firstCounter = prevCounter + 1
          const anchor: CursorAnchor = {
            id: { replica: this.replicaId, counter: prevCounter },
            bias: "right",
          }
          for (let i = 0; i < units.length; i++) {
            s.values.push(units[i])
          }
          s.len += units.length
          this.totalNodeCount += units.length
          this.counter = prevCounter + units.length
          layout.visCount += units.length
          layout.text = null
          layout.hintIdx = loc.visIdx
          layout.hintCum = loc.cum

          const packedOp: PackedOp = {
            tag: "insertRun",
            id: { replica: this.replicaId, counter: firstCounter },
            parent: { replica: this.replicaId, counter: prevCounter },
            side: "right",
            values: units.slice(),
          }
          this.recordPackedOp(packedOp)
          const entry: CompactUndoEntry = {
            kind: "insert",
            runs: [{ replica: this.replicaId, start: firstCounter, len: units.length, step: 1 }],
            idCount: units.length,
            text,
            anchor,
          }
          if (recordUndo) {
            this.undoStack.push([entry])
            this.redoStack = []
          }
          return { packedOps: [packedOp], entry }
        }
      }
    }

    // Incremental O(log S) local span insertion (keeps `layout.firstLeft`/`firstRight`/`visSpans` live!)
    const anchor = this.createAnchorOnLayout(layout, clamped, "right")
    const plan = this.planInsertOnLayout(layout, clamped)
    const firstCounter = this.counter + 1
    let parentSpan = plan.parentSpan
    let visInsertIdx = clamped === 0 ? 0 : plan.locVisIdx + 1

    if (plan.splitOffset > 0) {
      const pIdx = findSpanContaining(this.spans, parentSpan.id)
      const split = this.splitSpanInLayout(layout, pIdx, plan.splitOffset, plan.locVisIdx)
      parentSpan = split.right
      visInsertIdx = plan.locVisIdx + 1
    }

    const newSpan: SpanNode = {
      id: { replica: this.replicaId, counter: firstCounter },
      len: units.length,
      parent: { replica: plan.parent.replica, counter: plan.parent.counter },
      side: plan.side,
      values: units.slice(),
      deleted: false,
    }

    if (rleIdLess(this.spans[this.spans.length - 1].id, newSpan.id)) {
      this.spans.push(newSpan)
    } else {
      const insPos = findSpanInsertPos(this.spans, newSpan.id)
      this.spans.splice(insPos, 0, newSpan)
    }

    if (plan.side === "left") {
      const cur = layout.firstLeft.get(parentSpan)
      if (!cur || rleIdLess(newSpan.id, cur.id)) {
        layout.firstLeft.set(parentSpan, newSpan)
        if (parentSpan === layout.leftmostRoot) {
          layout.leftmostRoot = newSpan
        }
      }
    } else {
      const cur = layout.firstRight.get(parentSpan)
      if (cur) {
        layout.multiRight.add(parentSpan)
        if (rleIdLess(newSpan.id, cur.id)) {
          layout.firstRight.set(parentSpan, newSpan)
          if (parentSpan === this.spans[0]) {
            layout.leftmostRoot = this.leftmostSpanNode(layout, newSpan)
          }
        }
      } else {
        layout.firstRight.set(parentSpan, newSpan)
        if (parentSpan === this.spans[0]) {
          layout.leftmostRoot = newSpan
        }
      }
    }

    if (visInsertIdx === layout.visSpans.length) {
      layout.visSpans.push(newSpan)
    } else {
      layout.visSpans.splice(visInsertIdx, 0, newSpan)
    }
    layout.visCount += units.length
    layout.text = null
    layout.order = null
    layout.hintIdx = visInsertIdx
    layout.hintCum = clamped

    this.totalNodeCount += units.length
    this.counter = firstCounter + units.length - 1

    const packedOp: PackedOp = {
      tag: "insertRun",
      id: { replica: this.replicaId, counter: firstCounter },
      parent: { replica: plan.parent.replica, counter: plan.parent.counter },
      side: plan.side,
      values: units.slice(),
    }
    this.recordPackedOp(packedOp)

    const entry: CompactUndoEntry = {
      kind: "insert",
      runs: [{ replica: this.replicaId, start: firstCounter, len: units.length, step: 1 }],
      idCount: units.length,
      text,
      anchor,
    }
    if (recordUndo) {
      this.undoStack.push([entry])
      this.redoStack = []
    }
    return { packedOps: [packedOp], entry }
  }

  /**
   * Insert `text` at visible node offset `index` (`0 <= index <= this.length`).
   * Splits `text` by Unicode scalar value (rejecting lone UTF-16 surrogates so
   * invalid values can never enter history or break subsequent `save()` calls).
   */
  insert(index: number, text: string, recordUndo = true): FugueOp[] {
    return this.insertWithPacked(index, text, recordUndo).ops
  }

  /** Span-native variant of `insert` returning both `FugueOp[]` and compressed `PackedOp[]`. */
  insertWithPacked(
    index: number,
    text: string,
    recordUndo = true,
  ): { ops: FugueOp[]; packedOps: PackedOp[] } {
    if (!Number.isInteger(index)) throw new RangeError("Expected an integer insert index")
    const units = splitUnicodeScalarsStrict(text)
    if (!units) {
      throw new Error("Invalid Unicode string: lone UTF-16 surrogates are not allowed")
    }
    if (units.length === 0) return { ops: [], packedOps: [] }
    const res = this.insertInternal(index, text, units, recordUndo)
    this.notify()
    return { ops: unpackLog(res.packedOps), packedOps: res.packedOps }
  }

  /** Delete `count` visible nodes starting at `index`. */
  delete(index: number, count = 1, recordUndo = true): FugueOp[] {
    return this.deleteWithPacked(index, count, recordUndo).ops
  }

  /** Span-native variant of `delete` returning both `FugueOp[]` and compressed `PackedOp[]`. */
  deleteWithPacked(
    index: number,
    count = 1,
    recordUndo = true,
  ): { ops: FugueOp[]; packedOps: PackedOp[] } {
    if (!Number.isInteger(index) || !Number.isInteger(count)) {
      throw new RangeError("Expected an integer delete index and count")
    }
    const res = this.deleteInternal(index, count)
    if (res.packedOps.length === 0) return { ops: [], packedOps: [] }
    if (recordUndo && res.entry) {
      this.undoStack.push([res.entry])
      this.redoStack = []
    }
    this.notify()
    return { ops: unpackLog(res.packedOps), packedOps: res.packedOps }
  }

  private deleteInternal(
    index: number,
    count: number,
  ): { packedOps: PackedOp[]; entry: CompactUndoEntry | null } {
    const layout = this.ensureLayout()
    const len = layout.visCount
    if (index < 0 || index >= len || count <= 0) return { packedOps: [], entry: null }
    const actualCount = Math.min(count, len - index)
    const loc = this.locateVisSpan(layout, index)
    const s = loc.span

    // Fast Path 2: O(1) single-char Backspace at end of live span into bounded adjacent tombstone!
    if (actualCount === 1 && s.len > 1 && loc.off === s.len - 1 && !layout.multiRight.has(s)) {
      const t = layout.firstRight.get(s)
      if (
        t &&
        t.deleted &&
        t.id.replica === s.id.replica &&
        t.id.counter === s.id.counter + s.len &&
        t.side === "right" &&
        t.parent.replica === s.id.replica &&
        t.parent.counter === s.id.counter + (s.len - 1) &&
        !layout.firstLeft.has(t) &&
        t.len < DEFAULT_MAX_COALESCE_SPAN_LEN
      ) {
        const delCounter = s.id.counter + (s.len - 1)
        const anchor: CursorAnchor = {
          id: { replica: s.id.replica, counter: delCounter - 1 },
          bias: "right",
        }
        const ch = s.values.pop()!
        s.len -= 1
        t.id = { replica: t.id.replica, counter: delCounter }
        t.parent = { replica: s.id.replica, counter: delCounter - 1 }
        t.values.unshift(ch)
        t.len += 1
        layout.visCount -= 1
        layout.text = null
        layout.hintIdx = loc.visIdx
        layout.hintCum = loc.cum

        const delOp: PackedOp = {
          tag: "deleteRun",
          replica: s.id.replica,
          start: delCounter,
          len: 1,
          step: -1,
        }
        this.recordPackedOp(delOp)
        const hasLegacy = hasLoneSurrogateUnit(ch)
        return {
          packedOps: [delOp],
          entry: {
            kind: "delete",
            runs: [{ replica: s.id.replica, start: delCounter, len: 1, step: 1 }],
            idCount: 1,
            text: ch,
            ...(hasLegacy ? { legacyValues: [ch] } : {}),
            anchor,
          },
        }
      }
    }

    // Fast Path 2b: O(1) single-char Forward Delete from start of small live span into left tombstone!
    if (
      actualCount === 1 &&
      s.len > 1 &&
      s.len <= DEFAULT_MAX_COALESCE_SPAN_LEN &&
      loc.off === 0 &&
      s.side === "right" &&
      !layout.firstLeft.has(s)
    ) {
      const sIdx = findSpanContaining(this.spans, s.id)
      if (sIdx > 1) {
        const p = this.spans[sIdx - 1]
        if (
          p.deleted &&
          p.id.replica === s.id.replica &&
          p.id.counter + p.len === s.id.counter &&
          s.parent.replica === p.id.replica &&
          s.parent.counter === p.id.counter + (p.len - 1) &&
          layout.firstRight.get(p) === s &&
          !layout.multiRight.has(p) &&
          p.len < DEFAULT_MAX_COALESCE_SPAN_LEN
        ) {
          const anchor = this.createAnchorOnLayout(layout, index, "right")
          const delCounter = s.id.counter
          const ch = s.values.shift()!
          p.values.push(ch)
          p.len += 1
          s.id = { replica: s.id.replica, counter: delCounter + 1 }
          s.parent = { replica: p.id.replica, counter: delCounter }
          s.len -= 1
          layout.visCount -= 1
          layout.text = null
          layout.hintIdx = loc.visIdx
          layout.hintCum = loc.cum

          const delOp: PackedOp = {
            tag: "deleteRun",
            replica: s.id.replica,
            start: delCounter,
            len: 1,
            step: 1,
          }
          this.recordPackedOp(delOp)
          const hasLegacy = hasLoneSurrogateUnit(ch)
          return {
            packedOps: [delOp],
            entry: {
              kind: "delete",
              runs: [{ replica: s.id.replica, start: delCounter, len: 1, step: 1 }],
              idCount: 1,
              text: ch,
              ...(hasLegacy ? { legacyValues: [ch] } : {}),
              anchor,
            },
          }
        }
      }
    }

    const anchor = this.createAnchorOnLayout(layout, index, "right")

    // Fast Path 3: Whole-span delete of 1 exact span (keeps layout live!)
    if (loc.off === 0 && actualCount === s.len) {
      s.deleted = true
      layout.visSpans.splice(loc.visIdx, 1)
      layout.visCount -= s.len
      layout.text = null
      if (loc.visIdx < layout.visSpans.length) {
        layout.hintIdx = loc.visIdx
        layout.hintCum = loc.cum
      } else {
        layout.hintIdx = 0
        layout.hintCum = 0
      }

      const packedOps: PackedOp[] = []
      const delOp: PackedOp = {
        tag: "deleteRun",
        replica: s.id.replica,
        start: s.id.counter,
        len: s.len,
        step: 1,
      }
      appendPackedOpInPlace(packedOps, delOp, DEFAULT_MAX_RUN_LEN)
      this.recordPackedOp(delOp)

      let hasLegacy = false
      for (let i = 0; i < s.values.length; i++) {
        if (hasLoneSurrogateUnit(s.values[i])) {
          hasLegacy = true
          break
        }
      }
      const text = s.values.join("")
      this.pendingDeletesSinceCompact += 1
      this.maybeCompact()
      return {
        packedOps,
        entry: {
          kind: "delete",
          runs: [{ replica: s.id.replica, start: s.id.counter, len: s.len, step: 1 }],
          idCount: s.len,
          text,
          ...(hasLegacy ? { legacyValues: s.values.slice() } : {}),
          anchor,
        },
      }
    }

    // Incremental O(log S) range delete keeping `layout` live (zero `buildSpanChildIndex` rebuilds!)
    const packedOps: PackedOp[] = []
    const runs: OrderedIdRun[] = []
    const textParts: string[] = []
    let legacyValues: string[] | undefined
    let visI = loc.visIdx
    let curOff = loc.off
    let remaining = actualCount

    while (remaining > 0 && visI < layout.visSpans.length) {
      const curSpan = layout.visSpans[visI]
      const avail = curSpan.len - curOff
      const take = remaining < avail ? remaining : avail
      const startCounter = curSpan.id.counter + curOff
      const delOp: PackedOp = {
        tag: "deleteRun",
        replica: curSpan.id.replica,
        start: startCounter,
        len: take,
        step: 1,
      }
      appendPackedOpInPlace(packedOps, delOp, DEFAULT_MAX_RUN_LEN)
      this.recordPackedOp(delOp)
      pushOrderedIdRun(runs, {
        replica: curSpan.id.replica,
        start: startCounter,
        len: take,
        step: 1,
      })

      let sliceHasLegacy = false
      for (let k = curOff; k < curOff + take; k++) {
        if (hasLoneSurrogateUnit(curSpan.values[k])) {
          sliceHasLegacy = true
          break
        }
      }
      if (sliceHasLegacy && legacyValues === undefined) {
        legacyValues = []
        for (let t = 0; t < textParts.length; t++) {
          const prevUnits = Array.from(textParts[t])
          for (let u = 0; u < prevUnits.length; u++) legacyValues.push(prevUnits[u])
        }
      }
      const sliceText =
        curOff === 0 && take === curSpan.len
          ? curSpan.values.join("")
          : curSpan.values.slice(curOff, curOff + take).join("")
      textParts.push(sliceText)
      if (legacyValues !== undefined) {
        for (let k = curOff; k < curOff + take; k++) {
          legacyValues.push(curSpan.values[k])
        }
      }

      if (curOff === 0 && take === curSpan.len) {
        curSpan.deleted = true
        layout.visSpans.splice(visI, 1)
      } else if (curOff > 0 && curOff + take === curSpan.len) {
        const sIdx = findSpanContaining(this.spans, curSpan.id)
        const { right } = this.splitSpanInLayout(layout, sIdx, curOff, visI)
        right.deleted = true
        layout.visSpans.splice(visI + 1, 1)
        visI += 1
      } else if (curOff === 0 && take < curSpan.len) {
        const sIdx = findSpanContaining(this.spans, curSpan.id)
        const { left } = this.splitSpanInLayout(layout, sIdx, take, visI)
        left.deleted = true
        layout.visSpans.splice(visI, 1)
      } else {
        const sIdx = findSpanContaining(this.spans, curSpan.id)
        this.splitSpanInLayout(layout, sIdx, curOff, visI)
        const { left: mid } = this.splitSpanInLayout(layout, sIdx + 1, take, visI + 1)
        mid.deleted = true
        layout.visSpans.splice(visI + 1, 1)
        visI += 2
      }

      remaining -= take
      curOff = 0
    }

    layout.visCount -= actualCount
    layout.text = null
    if (loc.visIdx < layout.visSpans.length) {
      layout.hintIdx = loc.visIdx
      layout.hintCum = loc.cum
    } else {
      layout.hintIdx = 0
      layout.hintCum = 0
    }
    this.pendingDeletesSinceCompact += packedOps.length
    this.maybeCompact()

    return {
      packedOps,
      entry: {
        kind: "delete",
        runs,
        idCount: actualCount,
        text: textParts.join(""),
        ...(legacyValues !== undefined ? { legacyValues } : {}),
        anchor,
      },
    }
  }

  /**
   * Atomically replace `deleteCount` visible nodes at `index` with `text`.
   * Emits inserts BEFORE deletes so servers enforcing `maxNodes` reject over-capacity
   * replacements before committing any destructive deletion, and records a single
   * compound undo entry so Cmd/Ctrl+Z restores the replaced selection in ONE press.
   */
  replace(index: number, deleteCount: number, text: string, recordUndo = true): FugueOp[] {
    return this.replaceWithPacked(index, deleteCount, text, recordUndo).ops
  }

  /** Span-native variant of `replace` returning both `FugueOp[]` and compressed `PackedOp[]`. */
  replaceWithPacked(
    index: number,
    deleteCount: number,
    text: string,
    recordUndo = true,
  ): { ops: FugueOp[]; packedOps: PackedOp[] } {
    if (!Number.isInteger(index) || !Number.isInteger(deleteCount)) {
      throw new RangeError("Expected an integer replacement index and count")
    }
    const units = splitUnicodeScalarsStrict(text)
    if (!units) {
      throw new Error("Invalid Unicode string: lone UTF-16 surrogates are not allowed")
    }
    if (deleteCount <= 0 && units.length === 0) return { ops: [], packedOps: [] }
    if (deleteCount <= 0) return this.insertWithPacked(index, text, recordUndo)
    if (units.length === 0) return this.deleteWithPacked(index, deleteCount, recordUndo)

    const clamped = Math.max(0, Math.min(index, this.length))
    const insRes = this.insertInternal(clamped, text, units, false)
    const delRes = this.deleteInternal(clamped + units.length, deleteCount)

    if (recordUndo) {
      const group: CompactUndoEntry[] = [insRes.entry]
      if (delRes.entry) group.push(delRes.entry)
      this.undoStack.push(group)
      this.redoStack = []
    }
    const packedOps: PackedOp[] = []
    for (let i = 0; i < insRes.packedOps.length; i++) {
      appendPackedOpInPlace(packedOps, insRes.packedOps[i], DEFAULT_MAX_RUN_LEN)
    }
    for (let i = 0; i < delRes.packedOps.length; i++) {
      appendPackedOpInPlace(packedOps, delRes.packedOps[i], DEFAULT_MAX_RUN_LEN)
    }
    if (packedOps.length > 0) this.notify()
    return { ops: unpackLog(packedOps), packedOps }
  }

  /**
   * Create a tombstone-safe cursor anchor at visible node offset `index` (matches Dafny-verified `createSpanAnchor`).
   */
  createAnchor(index: number, bias: AnchorBias = "right"): CursorAnchor {
    const layout = this.ensureLayout()
    return this.createAnchorOnLayout(layout, index, bias)
  }

  /** Resolve a cursor anchor using Dafny-verified `resolveSpanAnchor`. */
  resolveAnchor(anchor: CursorAnchor): number {
    const layout = this.ensureLayout()
    const order = this.ensureOrder(layout)
    return resolveSpanAnchor(this.spans, order, anchor.id, anchor.bias)
  }

  /** Resolve a group against one layout in O(S + K log S). */
  resolveAnchors(anchors: readonly CursorAnchor[]): number[] {
    if (anchors.length <= 32) return anchors.map((anchor) => this.resolveAnchor(anchor))
    const layout = this.ensureLayout()
    const order = this.ensureOrder(layout)
    const { visCount } = layout
    const before = new Array<number>(this.spans.length)
    let visible = 0
    for (let k = 0; k < order.length; k++) {
      const i = order[k]
      before[i] = visible
      if (!this.spans[i].deleted) visible += this.spans[i].len
    }
    return anchors.map(({ id, bias }) => {
      const i = findSpanContaining(this.spans, id)
      if (i < 0 || before[i] === undefined) return visCount
      const s = this.spans[i]
      if (s.deleted) return before[i]
      const off = id.counter - s.id.counter
      return before[i] + off + (bias === "right" ? 1 : 0)
    })
  }

  /**
   * Collect one representative `"left"` cursor anchor per span covered by a `deleteRun`
   * (in exact `op.step` order) so caret selection after huge undo/redo is O(spans) instead of O(N).
   */
  getDeleteRunAnchorCandidates(op: Extract<PackedOp, { tag: "deleteRun" }>): CursorAnchor[] {
    const lo = op.step === 1 ? op.start : op.start - (op.len - 1)
    const hi = op.step === 1 ? op.start + (op.len - 1) : op.start
    let sIdx = findSpanContaining(this.spans, { replica: op.replica, counter: lo })
    if (sIdx < 0) {
      sIdx = findSpanInsertPos(this.spans, { replica: op.replica, counter: lo })
    }
    const covered: Array<{ lo: number; hi: number }> = []
    while (
      sIdx < this.spans.length &&
      this.spans[sIdx].id.replica === op.replica &&
      this.spans[sIdx].id.counter <= hi
    ) {
      const s = this.spans[sIdx]
      const segLo = lo > s.id.counter ? lo : s.id.counter
      const sHi = s.id.counter + (s.len - 1)
      const segHi = hi < sHi ? hi : sHi
      if (segLo <= segHi) covered.push({ lo: segLo, hi: segHi })
      sIdx += 1
    }
    if (op.step === -1) covered.reverse()
    const out: CursorAnchor[] = new Array(covered.length)
    for (let i = 0; i < covered.length; i++) {
      out[i] = {
        id: { replica: op.replica, counter: op.step === 1 ? covered[i].lo : covered[i].hi },
        bias: "left",
      }
    }
    return out
  }

  // ── Core Span-Native Remote & Transactional Batch Application ──────────────

  private collectNewlyDeletedRuns(
    curSpans: readonly SpanNode[],
    replica: number,
    lo: number,
    hi: number,
    step: number,
    firstIdx: number,
    lastIdx: number,
    appliedOut: PackedOp[],
  ): number {
    let newlyDeletedCount = 0
    if (step === -1) {
      for (let i = lastIdx; i >= firstIdx; i--) {
        const s = curSpans[i]
        if (s.deleted) continue
        const sLo = s.id.counter
        const sHi = sLo + (s.len - 1)
        const segLo = lo > sLo ? lo : sLo
        const segHi = hi < sHi ? hi : sHi
        if (segLo <= segHi) {
          const len = segHi - segLo + 1
          appendPackedOpInPlace(
            appliedOut,
            { tag: "deleteRun", replica, start: segHi, len, step: -1 },
            DEFAULT_MAX_RUN_LEN,
          )
          newlyDeletedCount += len
        }
      }
    } else {
      for (let i = firstIdx; i <= lastIdx; i++) {
        const s = curSpans[i]
        if (s.deleted) continue
        const sLo = s.id.counter
        const sHi = sLo + (s.len - 1)
        const segLo = lo > sLo ? lo : sLo
        const segHi = hi < sHi ? hi : sHi
        if (segLo <= segHi) {
          const len = segHi - segLo + 1
          appendPackedOpInPlace(
            appliedOut,
            { tag: "deleteRun", replica, start: segLo, len, step: 1 },
            DEFAULT_MAX_RUN_LEN,
          )
          newlyDeletedCount += len
        }
      }
    }
    return newlyDeletedCount
  }

  /**
   * Apply a validated fresh suffix directly on a mutable working `SpanNode[]` copy
   * (used only for bulk batches `batch.length > 64` to avoid O(S) array-copy per op
   * while validating every single precondition with Dafny-verified `validateInsertRunPrefix`).
   */
  private static spliceFreshSpanInPlace(
    work: SpanNode[],
    sufId: FugueId,
    sufParent: FugueId,
    sufSide: Side,
    sufValues: string[],
  ): void {
    const pIdx = findSpanContaining(work, sufParent)
    const pSpan = work[pIdx]
    if (sufSide === "left" && sufParent.counter > pSpan.id.counter) {
      const off = sufParent.counter - pSpan.id.counter
      const left: SpanNode = {
        id: { replica: pSpan.id.replica, counter: pSpan.id.counter },
        len: off,
        parent: { replica: pSpan.parent.replica, counter: pSpan.parent.counter },
        side: pSpan.side,
        values: pSpan.values.slice(0, off),
        deleted: pSpan.deleted,
      }
      const right: SpanNode = {
        id: { replica: pSpan.id.replica, counter: pSpan.id.counter + off },
        len: pSpan.len - off,
        parent: { replica: pSpan.id.replica, counter: pSpan.id.counter + off - 1 },
        side: "right",
        values: pSpan.values.slice(off),
        deleted: pSpan.deleted,
      }
      work.splice(pIdx, 1, left, right)
    } else if (sufSide === "right" && sufParent.counter < pSpan.id.counter + (pSpan.len - 1)) {
      const off = sufParent.counter - pSpan.id.counter + 1
      const left: SpanNode = {
        id: { replica: pSpan.id.replica, counter: pSpan.id.counter },
        len: off,
        parent: { replica: pSpan.parent.replica, counter: pSpan.parent.counter },
        side: pSpan.side,
        values: pSpan.values.slice(0, off),
        deleted: pSpan.deleted,
      }
      const right: SpanNode = {
        id: { replica: pSpan.id.replica, counter: pSpan.id.counter + off },
        len: pSpan.len - off,
        parent: { replica: pSpan.id.replica, counter: pSpan.id.counter + off - 1 },
        side: "right",
        values: pSpan.values.slice(off),
        deleted: pSpan.deleted,
      }
      work.splice(pIdx, 1, left, right)
    }

    const newSpan: SpanNode = {
      id: { replica: sufId.replica, counter: sufId.counter },
      len: sufValues.length,
      parent: { replica: sufParent.replica, counter: sufParent.counter },
      side: sufSide,
      values: sufValues.slice(),
      deleted: false,
    }
    const insPos = findSpanInsertPos(work, sufId)
    if (insPos === work.length) {
      work.push(newSpan)
    } else {
      work.splice(insPos, 0, newSpan)
    }
  }

  /**
   * Apply a validated `deleteRun` range `[lo .. hi]` directly on a mutable working `SpanNode[]`
   * copy (used only for bulk batches `batch.length > 64`).
   */
  private static markDeleteRangeInPlace(
    work: SpanNode[],
    firstIdx: number,
    lastIdx: number,
    lo: number,
    hi: number,
  ): void {
    let sFirst = firstIdx
    let sLast = lastIdx
    const firstSpan = work[sFirst]
    if (firstSpan.id.counter < lo) {
      const off = lo - firstSpan.id.counter
      const left: SpanNode = {
        id: { replica: firstSpan.id.replica, counter: firstSpan.id.counter },
        len: off,
        parent: { replica: firstSpan.parent.replica, counter: firstSpan.parent.counter },
        side: firstSpan.side,
        values: firstSpan.values.slice(0, off),
        deleted: firstSpan.deleted,
      }
      const right: SpanNode = {
        id: { replica: firstSpan.id.replica, counter: firstSpan.id.counter + off },
        len: firstSpan.len - off,
        parent: { replica: firstSpan.id.replica, counter: firstSpan.id.counter + off - 1 },
        side: "right",
        values: firstSpan.values.slice(off),
        deleted: firstSpan.deleted,
      }
      work.splice(sFirst, 1, left, right)
      sFirst += 1
      sLast += 1
    }
    const lastSpan = work[sLast]
    if (lastSpan.id.counter + (lastSpan.len - 1) > hi) {
      const off = hi - lastSpan.id.counter + 1
      const left: SpanNode = {
        id: { replica: lastSpan.id.replica, counter: lastSpan.id.counter },
        len: off,
        parent: { replica: lastSpan.parent.replica, counter: lastSpan.parent.counter },
        side: lastSpan.side,
        values: lastSpan.values.slice(0, off),
        deleted: lastSpan.deleted,
      }
      const right: SpanNode = {
        id: { replica: lastSpan.id.replica, counter: lastSpan.id.counter + off },
        len: lastSpan.len - off,
        parent: { replica: lastSpan.id.replica, counter: lastSpan.id.counter + off - 1 },
        side: "right",
        values: lastSpan.values.slice(off),
        deleted: lastSpan.deleted,
      }
      work.splice(sLast, 1, left, right)
    }
    for (let i = sFirst; i <= sLast; i++) {
      const cur = work[i]
      if (!cur.deleted) {
        work[i] = {
          id: cur.id,
          len: cur.len,
          parent: cur.parent,
          side: cur.side,
          values: cur.values,
          deleted: true,
        }
      }
    }
  }

  /**
   * Apply sorted, disjoint `delSpans` across `curSpans` in ONE single O(S + D) linear pass
   * (zero `Array.splice` shifts, so 20,000+ alternating deletes on a single span finish in milliseconds).
   */
  private static applyDisjointDeletesLinear(
    curSpans: readonly SpanNode[],
    delSpans: readonly IdSpan[],
  ): SpanNode[] {
    if (delSpans.length === 0) return curSpans.slice()
    const out: SpanNode[] = [curSpans[0]]
    let di = 0
    for (let si = 1; si < curSpans.length; si++) {
      const s = curSpans[si]
      const r = s.id.replica
      const sLo = s.id.counter
      const sHi = sLo + (s.len - 1)
      while (
        di < delSpans.length &&
        (delSpans[di].replica < r ||
          (delSpans[di].replica === r && delSpans[di].start + (delSpans[di].len - 1) < sLo))
      ) {
        di += 1
      }
      if (
        s.deleted ||
        di >= delSpans.length ||
        delSpans[di].replica !== r ||
        delSpans[di].start > sHi
      ) {
        out.push(s)
        continue
      }
      let cur = sLo
      let k = di
      while (k < delSpans.length && delSpans[k].replica === r && delSpans[k].start <= sHi) {
        const d = delSpans[k]
        const dLo = d.start > sLo ? d.start : sLo
        const dHi = d.start + (d.len - 1) < sHi ? d.start + (d.len - 1) : sHi
        if (cur < dLo) {
          const off = cur - sLo
          const segLen = dLo - cur
          out.push({
            id: { replica: r, counter: cur },
            len: segLen,
            parent:
              off === 0
                ? { replica: s.parent.replica, counter: s.parent.counter }
                : { replica: r, counter: cur - 1 },
            side: off === 0 ? s.side : "right",
            values: s.values.slice(off, off + segLen),
            deleted: false,
          })
        }
        const delOff = dLo - sLo
        const delLen = dHi - dLo + 1
        out.push({
          id: { replica: r, counter: dLo },
          len: delLen,
          parent:
            delOff === 0
              ? { replica: s.parent.replica, counter: s.parent.counter }
              : { replica: r, counter: dLo - 1 },
          side: delOff === 0 ? s.side : "right",
          values: s.values.slice(delOff, delOff + delLen),
          deleted: true,
        })
        cur = dHi + 1
        if (d.start + (d.len - 1) <= sHi) {
          k += 1
        } else {
          break
        }
      }
      di = k
      if (cur <= sHi) {
        const off = cur - sLo
        const segLen = sHi - cur + 1
        out.push({
          id: { replica: r, counter: cur },
          len: segLen,
          parent: { replica: r, counter: cur - 1 },
          side: "right",
          values: s.values.slice(off, off + segLen),
          deleted: false,
        })
      }
    }
    return out
  }

  /**
   * Stage an atomic `PackedOp[]` batch without mutating `this` (used by `SyncRoom.handleOpsAsync`
   * to validate and compute `persistedOps` before async persistence, with zero `getTree()` expansion).
   */
  stagePackedBatchChecked(batch: readonly PackedOp[]): StagedPackedBatch {
    const prepared = this.preparePackedBatch(batch)
    const { ok, appliedPacked, appliedLogicalCount, newNodeCount, maxLocalCounter } = prepared
    const handle = {
      ok,
      appliedLogicalCount,
      newNodeCount,
      maxLocalCounter,
      get appliedPacked() {
        return clonePackedLog(appliedPacked)
      },
    }
    if (ok) this.stages.set(handle, prepared)
    return handle
  }

  private preparePackedBatch(batch: readonly PackedOp[]): PreparedBatch {
    const emptyFail: PreparedBatch = {
      ok: false,
      baseOpCount: this.logicalOpCount,
      baseSpans: this.spans,
      nextSpans: this.spans,
      appliedPacked: [],
      appliedLogicalCount: 0,
      newNodeCount: 0,
      maxLocalCounter: this.counter,
    }
    if (!Array.isArray(batch)) return emptyFail
    for (let i = 0; i < batch.length; i++) {
      if (!isStrictPackedOp(batch[i]) || !isValidPackedOp(batch[i])) return emptyFail
    }

    const useBulkInPlace = batch.length > 64
    let curSpans: SpanNode[] = useBulkInPlace ? this.spans.slice() : this.spans
    const appliedPacked: PackedOp[] = []
    let appliedLogicalCount = 0
    let newNodeCount = 0
    let maxLocalCounter = this.counter
    let mutated = false

    let i = 0
    while (i < batch.length) {
      const op = batch[i]
      if (op.tag === "insertRun") {
        const p = validateInsertRunPrefix(curSpans, op)
        if (p < 0) return emptyFail
        if (op.id.replica === this.replicaId) {
          const endC = op.id.counter + (op.values.length - 1)
          if (endC > maxLocalCounter) maxLocalCounter = endC
        }
        if (p < op.values.length) {
          const sufId: FugueId = { replica: op.id.replica, counter: op.id.counter + p }
          const sufParent: FugueId =
            p === 0
              ? { replica: op.parent.replica, counter: op.parent.counter }
              : { replica: op.id.replica, counter: op.id.counter + p - 1 }
          const sufSide: Side = p === 0 ? op.side : "right"
          const sufValues = op.values.slice(p)
          const sufOp: PackedOp = {
            tag: "insertRun",
            id: sufId,
            parent: sufParent,
            side: sufSide,
            values: sufValues,
          }
          appendPackedOpInPlace(appliedPacked, sufOp, DEFAULT_MAX_RUN_LEN)
          appliedLogicalCount += sufValues.length
          newNodeCount += sufValues.length
          mutated = true
          if (useBulkInPlace) {
            FugueDoc.spliceFreshSpanInPlace(curSpans, sufId, sufParent, sufSide, sufValues)
          } else {
            const step = applySpanInsertChecked(curSpans, op, DEFAULT_MAX_COALESCE_SPAN_LEN)
            if (!step.ok) return emptyFail
            curSpans = step.spans
          }
        }
        i += 1
      } else if (useBulkInPlace) {
        // Coalesce consecutive `deleteRun`s into ONE O(S + D log D) linear pass (zero `splice` shifts!)
        let endDel = i
        while (endDel < batch.length && batch[endDel].tag === "deleteRun") {
          endDel += 1
        }
        if (endDel - i >= 16) {
          const blockDelSpans: IdSpan[] = []
          let sortedSeenSpans: IdSpan[] = []
          let lastRep = -1
          let lastHi = -1
          let monotonicAsc = true

          for (let j = i; j < endDel; j++) {
            const dop = batch[j] as Extract<PackedOp, { tag: "deleteRun" }>
            const lo = dop.step === 1 ? dop.start : dop.start - (dop.len - 1)
            const hi = dop.step === 1 ? dop.start + (dop.len - 1) : dop.start
            const check = validateDeleteRunRange(curSpans, dop.replica, lo, hi)
            if (!check.ok) return emptyFail
            if (check.allDeleted) continue

            const isDisjointAsc =
              monotonicAsc && (dop.replica > lastRep || (dop.replica === lastRep && lo > lastHi))
            if (isDisjointAsc) {
              const delCount = this.collectNewlyDeletedRuns(
                curSpans,
                dop.replica,
                lo,
                hi,
                dop.step,
                check.firstIdx,
                check.lastIdx,
                appliedPacked,
              )
              if (delCount > 0) {
                appliedLogicalCount += delCount
                blockDelSpans.push({ replica: dop.replica, start: lo, len: hi - lo + 1 })
              }
              lastRep = dop.replica
              lastHi = hi
            } else {
              if (monotonicAsc) {
                monotonicAsc = false
                sortedSeenSpans = mergeUnsortedIdSpans(blockDelSpans)
              }
              const rawRuns: PackedOp[] = []
              this.collectNewlyDeletedRuns(
                curSpans,
                dop.replica,
                lo,
                hi,
                dop.step,
                check.firstIdx,
                check.lastIdx,
                rawRuns,
              )
              if (rawRuns.length > 0) {
                const { log: novelRuns } = filterPackedLogSubtract(
                  rawRuns,
                  { inserts: [], deletes: sortedSeenSpans },
                  DEFAULT_MAX_RUN_LEN,
                )
                for (let u = 0; u < novelRuns.length; u++) {
                  appendPackedOpInPlace(appliedPacked, novelRuns[u], DEFAULT_MAX_RUN_LEN)
                  appliedLogicalCount += packedOpLogicalLen(novelRuns[u])
                  const { span } = packedOpToIdSpan(novelRuns[u])
                  blockDelSpans.push(span)
                  sortedSeenSpans = unionIdSpans(sortedSeenSpans, [span])
                }
              }
            }
          }
          if (blockDelSpans.length > 0) {
            const mergedDel = monotonicAsc ? mergeUnsortedIdSpans(blockDelSpans) : sortedSeenSpans
            curSpans = FugueDoc.applyDisjointDeletesLinear(curSpans, mergedDel)
            mutated = true
          }
          i = endDel
          continue
        }

        const lo = op.step === 1 ? op.start : op.start - (op.len - 1)
        const hi = op.step === 1 ? op.start + (op.len - 1) : op.start
        const check = validateDeleteRunRange(curSpans, op.replica, lo, hi)
        if (!check.ok) return emptyFail
        if (!check.allDeleted) {
          const delCount = this.collectNewlyDeletedRuns(
            curSpans,
            op.replica,
            lo,
            hi,
            op.step,
            check.firstIdx,
            check.lastIdx,
            appliedPacked,
          )
          appliedLogicalCount += delCount
          mutated = true
          FugueDoc.markDeleteRangeInPlace(curSpans, check.firstIdx, check.lastIdx, lo, hi)
        }
        i += 1
      } else {
        const lo = op.step === 1 ? op.start : op.start - (op.len - 1)
        const hi = op.step === 1 ? op.start + (op.len - 1) : op.start
        const check = validateDeleteRunRange(curSpans, op.replica, lo, hi)
        if (!check.ok) return emptyFail
        if (!check.allDeleted) {
          const delCount = this.collectNewlyDeletedRuns(
            curSpans,
            op.replica,
            lo,
            hi,
            op.step,
            check.firstIdx,
            check.lastIdx,
            appliedPacked,
          )
          appliedLogicalCount += delCount
          mutated = true
          const step = applySpanDeleteChecked(curSpans, op)
          if (!step.ok) return emptyFail
          curSpans = step.spans
        }
        i += 1
      }
    }

    if (useBulkInPlace && mutated) {
      curSpans = compactSpans(curSpans, DEFAULT_MAX_COALESCE_SPAN_LEN)
    }

    return {
      ok: true,
      baseOpCount: this.logicalOpCount,
      baseSpans: this.spans,
      nextSpans: mutated ? curSpans : this.spans,
      appliedPacked,
      appliedLogicalCount,
      newNodeCount,
      maxLocalCounter,
    }
  }

  /** Reject stale, foreign and already consumed handles without touching the document. */
  commitStagedPackedBatch(handle: StagedPackedBatch): boolean {
    const staged = this.stages.get(handle)
    if (!staged) return false
    this.stages.delete(handle)
    return this.commitPreparedBatch(staged)
  }

  private commitPreparedBatch(staged: PreparedBatch): boolean {
    // Local edits can change spans in place. The causal log only grows.
    if (!staged.ok || staged.baseSpans !== this.spans || staged.baseOpCount !== this.logicalOpCount) {
      return false
    }
    if (staged.maxLocalCounter > this.counter) {
      this.counter = staged.maxLocalCounter
    }
    if (staged.appliedLogicalCount > 0) {
      this.spans = staged.nextSpans
      this.totalNodeCount += staged.newNodeCount
      for (let i = 0; i < staged.appliedPacked.length; i++) {
        this.recordPackedOp(staged.appliedPacked[i])
      }
      this.invalidateCache()
      if (staged.appliedLogicalCount > staged.newNodeCount) {
        this.pendingDeletesSinceCompact += staged.appliedPacked.length
        this.maybeCompact()
      }
      this.notify()
    }
    return true
  }

  /**
   * Count exact unique new inserts and their replica IDs that `batch` would introduce
   * against `this.spans`, in O(runs * log S) with zero `getTree()` expansion.
   */
  checkPackedBatchImpact(batch: readonly PackedOp[]): {
    newInsertCount: number
    newInsertReplicas: Set<number>
  } {
    const newSpans: IdSpan[] = []
    const newInsertReplicas = new Set<number>()
    for (let i = 0; i < batch.length; i++) {
      const op = batch[i]
      if (op.tag !== "insertRun") continue
      const r = op.id.replica
      const lo = op.id.counter
      const hi = lo + (op.values.length - 1)
      let cur = lo
      let sIdx = findSpanContaining(this.spans, op.id)
      if (sIdx < 0) {
        sIdx = findSpanInsertPos(this.spans, op.id)
      }
      while (cur <= hi) {
        if (sIdx >= this.spans.length || this.spans[sIdx].id.replica !== r) {
          newSpans.push({ replica: r, start: cur, len: hi - cur + 1 })
          newInsertReplicas.add(r)
          break
        }
        const s = this.spans[sIdx]
        const sLo = s.id.counter
        const sHi = sLo + (s.len - 1)
        if (sLo > hi) {
          newSpans.push({ replica: r, start: cur, len: hi - cur + 1 })
          newInsertReplicas.add(r)
          break
        }
        if (cur < sLo) {
          newSpans.push({ replica: r, start: cur, len: sLo - cur })
          newInsertReplicas.add(r)
        }
        if (sHi >= hi) break
        cur = sHi + 1
        sIdx += 1
      }
    }
    if (newSpans.length === 0) {
      return { newInsertCount: 0, newInsertReplicas }
    }
    const merged = mergeUnsortedIdSpans(newSpans)
    return { newInsertCount: countIdSpans(merged), newInsertReplicas }
  }

  /**
   * Atomically validate and apply a causal `PackedOp[]` batch directly on `SpanNode[]`,
   * returning only newly integrated compressed runs (never unpacking to `FugueOp[]`).
   */
  applyPackedBatchCheckedNative(batch: readonly PackedOp[]): {
    ok: boolean
    appliedPacked: PackedOp[]
    appliedLogicalCount: number
  } {
    const staged = this.preparePackedBatch(batch)
    if (!this.commitPreparedBatch(staged)) {
      return { ok: false, appliedPacked: [], appliedLogicalCount: 0 }
    }
    return {
      ok: true,
      appliedPacked: staged.appliedPacked,
      appliedLogicalCount: staged.appliedLogicalCount,
    }
  }

  /** Atomically validate and apply a compressed `PackedOp[]` batch. */
  applyPackedBatchChecked(batch: PackedOp[]): { ok: boolean; applied: FugueOp[] } {
    const res = this.applyPackedBatchCheckedNative(batch)
    if (!res.ok) return { ok: false, applied: [] }
    return { ok: true, applied: unpackLog(res.appliedPacked) }
  }

  /** Atomically validate and apply a causally ordered batch of `FugueOp`s. */
  applyBatchChecked(ops: FugueOp[]): { ok: boolean; applied: FugueOp[] } {
    if (!Array.isArray(ops)) return { ok: false, applied: [] }
    for (let i = 0; i < ops.length; i++) {
      const op = ops[i]
      if (!op || !isSafeFugueOp(op)) return { ok: false, applied: [] }
      if (op.tag === "insert") {
        if (
          !Number.isSafeInteger(op.id.replica) ||
          !Number.isSafeInteger(op.id.counter) ||
          !Number.isSafeInteger(op.parent.replica) ||
          !Number.isSafeInteger(op.parent.counter)
        ) {
          return { ok: false, applied: [] }
        }
      } else {
        if (
          !Number.isSafeInteger(op.target.replica) ||
          !Number.isSafeInteger(op.target.counter)
        ) {
          return { ok: false, applied: [] }
        }
      }
    }
    if (ops.length === 0) return { ok: true, applied: [] }
    const packed = packLog(ops, DEFAULT_MAX_RUN_LEN)
    return this.applyPackedBatchChecked(packed)
  }

  private enqueuePendingPackedOp(op: PackedOp): void {
    const { kind, span } = packedOpToIdSpan(op)
    const existingSpans = kind === "I" ? this.pendingInsSpans : this.pendingDelSpans
    const lo = span.start
    const hi = span.start + (span.len - 1)
    if (findFirstOverlappingIdSpan(existingSpans, span.replica, lo, hi) < 0) {
      this.pending.push(clonePackedOp(op))
      if (kind === "I") {
        this.pendingInsSpans = unionIdSpans(this.pendingInsSpans, [span])
      } else {
        this.pendingDelSpans = unionIdSpans(this.pendingDelSpans, [span])
      }
      return
    }
    const missing = subtractOneIdSpan(span, existingSpans)
    if (missing.length === 0) return
    if (op.tag === "deleteRun" && op.step === -1) {
      for (let k = missing.length - 1; k >= 0; k--) {
        const sp = missing[k]
        this.pending.push(slicePackedOpByCounterRange(op, sp.start, sp.start + (sp.len - 1)))
      }
    } else {
      for (let k = 0; k < missing.length; k++) {
        const sp = missing[k]
        this.pending.push(slicePackedOpByCounterRange(op, sp.start, sp.start + (sp.len - 1)))
      }
    }
    if (kind === "I") {
      this.pendingInsSpans = unionIdSpans(this.pendingInsSpans, missing)
    } else {
      this.pendingDelSpans = unionIdSpans(this.pendingDelSpans, missing)
    }
  }

  private tryApplySinglePackedOp(
    op: PackedOp,
    useInPlaceWork: SpanNode[] | null,
  ): { appliedCount: number; newNodes: number; progressed: boolean; stillPending: PackedOp[] } {
    const curSpans = useInPlaceWork ?? this.spans
    if (op.tag === "insertRun") {
      const p = validateInsertRunPrefix(curSpans, op)
      if (p < 0) {
        return { appliedCount: 0, newNodes: 0, progressed: false, stillPending: [op] }
      }
      if (op.id.replica === this.replicaId) {
        const endC = op.id.counter + (op.values.length - 1)
        if (endC > this.counter) this.counter = endC
      }
      if (p === op.values.length) {
        return { appliedCount: 0, newNodes: 0, progressed: true, stillPending: [] }
      }
      const sufId: FugueId = { replica: op.id.replica, counter: op.id.counter + p }
      const sufParent: FugueId =
        p === 0
          ? { replica: op.parent.replica, counter: op.parent.counter }
          : { replica: op.id.replica, counter: op.id.counter + p - 1 }
      const sufSide: Side = p === 0 ? op.side : "right"
      const sufValues = op.values.slice(p)
      const sufOp: PackedOp = {
        tag: "insertRun",
        id: sufId,
        parent: sufParent,
        side: sufSide,
        values: sufValues,
      }
      if (useInPlaceWork) {
        FugueDoc.spliceFreshSpanInPlace(useInPlaceWork, sufId, sufParent, sufSide, sufValues)
      } else {
        const res = applySpanInsertChecked(this.spans, op, DEFAULT_MAX_COALESCE_SPAN_LEN)
        if (!res.ok) {
          return { appliedCount: 0, newNodes: 0, progressed: false, stillPending: [op] }
        }
        this.spans = res.spans
      }
      this.totalNodeCount += sufValues.length
      this.recordPackedOp(sufOp)
      return {
        appliedCount: sufValues.length,
        newNodes: sufValues.length,
        progressed: true,
        stillPending: [],
      }
    }

    // deleteRun
    const lo = op.step === 1 ? op.start : op.start - (op.len - 1)
    const hi = op.step === 1 ? op.start + (op.len - 1) : op.start
    const check = validateDeleteRunRange(curSpans, op.replica, lo, hi)
    if (check.ok) {
      if (check.allDeleted) {
        return { appliedCount: 0, newNodes: 0, progressed: true, stillPending: [] }
      }
      const appliedRuns: PackedOp[] = []
      const delCount = this.collectNewlyDeletedRuns(
        curSpans,
        op.replica,
        lo,
        hi,
        op.step,
        check.firstIdx,
        check.lastIdx,
        appliedRuns,
      )
      if (useInPlaceWork) {
        FugueDoc.markDeleteRangeInPlace(useInPlaceWork, check.firstIdx, check.lastIdx, lo, hi)
      } else {
        const res = applySpanDeleteChecked(this.spans, op)
        if (!res.ok) {
          return { appliedCount: 0, newNodes: 0, progressed: false, stillPending: [op] }
        }
        this.spans = res.spans
      }
      for (let i = 0; i < appliedRuns.length; i++) {
        this.recordPackedOp(appliedRuns[i])
      }
      return { appliedCount: delCount, newNodes: 0, progressed: true, stillPending: [] }
    }

    // Partial-readiness partition for out-of-order multi-op `deleteRun`
    if (op.len === 1) {
      return { appliedCount: 0, newNodes: 0, progressed: false, stillPending: [op] }
    }
    const existingSubSpans: IdSpan[] = []
    const missingSubSpans: IdSpan[] = []
    let cur = lo
    let sIdx = findSpanContaining(curSpans, { replica: op.replica, counter: lo })
    if (sIdx < 0) sIdx = findSpanInsertPos(curSpans, { replica: op.replica, counter: lo })
    while (cur <= hi) {
      if (sIdx >= curSpans.length || curSpans[sIdx].id.replica !== op.replica) {
        missingSubSpans.push({ replica: op.replica, start: cur, len: hi - cur + 1 })
        break
      }
      const s = curSpans[sIdx]
      const sLo = s.id.counter
      const sHi = sLo + (s.len - 1)
      if (sLo > hi) {
        missingSubSpans.push({ replica: op.replica, start: cur, len: hi - cur + 1 })
        break
      }
      if (cur < sLo) {
        missingSubSpans.push({ replica: op.replica, start: cur, len: sLo - cur })
        cur = sLo
      }
      const takeHi = hi < sHi ? hi : sHi
      existingSubSpans.push({ replica: op.replica, start: cur, len: takeHi - cur + 1 })
      if (takeHi >= hi) break
      cur = takeHi + 1
      sIdx += 1
    }
    if (existingSubSpans.length === 0) {
      return { appliedCount: 0, newNodes: 0, progressed: false, stillPending: [op] }
    }
    const mergedExisting = mergeUnsortedIdSpans(existingSubSpans)
    let totalApplied = 0
    const orderedExisting = op.step === -1 ? mergedExisting.reverse() : mergedExisting
    for (let i = 0; i < orderedExisting.length; i++) {
      const sp = orderedExisting[i]
      const subOp = slicePackedOpByCounterRange(op, sp.start, sp.start + (sp.len - 1))
      const subRes = this.tryApplySinglePackedOp(subOp, useInPlaceWork)
      totalApplied += subRes.appliedCount
    }
    const orderedMissing = op.step === -1 ? missingSubSpans.reverse() : missingSubSpans
    const stillPending: PackedOp[] = orderedMissing.map((sp) =>
      slicePackedOpByCounterRange(op, sp.start, sp.start + (sp.len - 1)),
    )
    return { appliedCount: totalApplied, newNodes: 0, progressed: true, stillPending }
  }

  /** Apply a compressed `PackedOp[]` delta in ANY causal/out-of-order sequence. */
  applyPackedDelta(delta: readonly PackedOp[]): { applied: number; pending: number } {
    if (delta.length === 0 && this.pending.length === 0) {
      return { applied: 0, pending: this.pendingCount }
    }

    const totalWork = delta.length + this.pending.length
    const useBulkInPlace = totalWork > 64
    const work: SpanNode[] | null = useBulkInPlace ? this.spans.slice() : null

    let applied = 0
    let appliedDeletes = 0

    // Pass 1: apply incoming `delta` directly (fast path for causal deltas!)
    for (let i = 0; i < delta.length; i++) {
      const op = delta[i]
      if (!op || !isValidPackedOp(op)) {
        continue
      }
      if (op.tag === "insertRun") {
        if (
          !Number.isSafeInteger(op.id.replica) ||
          !Number.isSafeInteger(op.id.counter) ||
          !Number.isSafeInteger(op.parent.replica) ||
          !Number.isSafeInteger(op.parent.counter)
        ) {
          continue
        }
      } else if (
        !Number.isSafeInteger(op.replica) ||
        !Number.isSafeInteger(op.start) ||
        !Number.isSafeInteger(op.len)
      ) {
        continue
      }
      const step = this.tryApplySinglePackedOp(op, work)
      applied += step.appliedCount
      if (step.appliedCount > step.newNodes) appliedDeletes += 1
      for (let k = 0; k < step.stillPending.length; k++) {
        this.enqueuePendingPackedOp(step.stillPending[k])
      }
    }

    // Pass 2: drain `this.pending` (alternating forward/backward so reversed causal logs finish in 2 passes!)
    // A checked batch or local edit may have supplied a parent since the last delivery.
    if (this.pending.length > 0) {
      let progressed = true
      let reversePass = false
      while (progressed && this.pending.length > 0) {
        progressed = false
        const current = this.pending
        this.pending = []
        this.pendingInsSpans = []
        this.pendingDelSpans = []
        if (!reversePass) {
          for (let i = 0; i < current.length; i++) {
            const step = this.tryApplySinglePackedOp(current[i], work)
            applied += step.appliedCount
            if (step.appliedCount > step.newNodes) appliedDeletes += 1
            if (step.progressed) progressed = true
            for (let k = 0; k < step.stillPending.length; k++) {
              this.enqueuePendingPackedOp(step.stillPending[k])
            }
          }
        } else {
          for (let i = current.length - 1; i >= 0; i--) {
            const step = this.tryApplySinglePackedOp(current[i], work)
            applied += step.appliedCount
            if (step.appliedCount > step.newNodes) appliedDeletes += 1
            if (step.progressed) progressed = true
            for (let k = 0; k < step.stillPending.length; k++) {
              this.enqueuePendingPackedOp(step.stillPending[k])
            }
          }
        }
        reversePass = !reversePass
      }
    }

    if (applied > 0) {
      if (work) {
        this.spans = compactSpans(work, DEFAULT_MAX_COALESCE_SPAN_LEN)
      } else if (appliedDeletes > 0) {
        this.pendingDeletesSinceCompact += appliedDeletes
        this.maybeCompact()
      }
      this.invalidateCache()
      this.notify()
    }
    return { applied, pending: this.pendingCount }
  }

  /**
   * Apply remote `FugueOp[]` in ANY order (including duplicates or out-of-order ops
   * whose causal parents have not yet arrived).
   */
  applyRemoteOps(ops: FugueOp[]): { applied: number; pending: number } {
    if (ops.length === 0) return this.applyPackedDelta([])
    const packed: PackedOp[] = []
    let curSafe: FugueOp[] = []
    const flushSafe = () => {
      if (curSafe.length === 0) return
      const chunk = packLog(curSafe, DEFAULT_MAX_RUN_LEN)
      for (let j = 0; j < chunk.length; j++) packed.push(chunk[j])
      curSafe = []
    }
    for (let i = 0; i < ops.length; i++) {
      const op = ops[i]
      if (op && isSafeFugueOp(op)) {
        curSafe.push(op)
      } else {
        flushSafe()
        if (op) this.invalidPendingKeys.add(opKey(op))
      }
    }
    flushSafe()
    return this.applyPackedDelta(packed)
  }

  /**
   * Return a fresh deep copy of the document's causal op log compressed via `PackedOp[]`
   * (mutating the returned array, runs, or IDs cannot corrupt internal document state).
   */
  getPackedOpLog(maxRunLen = DEFAULT_MAX_RUN_LEN): PackedOp[] {
    if (maxRunLen === DEFAULT_MAX_RUN_LEN) {
      return clonePackedLog(this.packedOpLog)
    }
    const out: PackedOp[] = []
    for (let i = 0; i < this.packedOpLog.length; i++) {
      appendPackedOpInPlace(out, this.packedOpLog[i], maxRunLen)
    }
    return out
  }

  /** Dafny-verified character-level DVV reference oracle (`computeVerifiedSyncState`, Theorem 15a). */
  getVerifiedSyncState(): VerifiedSyncState {
    return computeVerifiedSyncState(expandSpans(this.spans))
  }

  /** Direct O(S) interval DVV summary matching `computeSpanSyncState(expandSpans(spans))`. */
  getSpanSyncState(): VerifiedSpanSyncState {
    return computeSpanSyncStateFromSpans(this.spans)
  }

  /** Compact `v3` wire interval DVV sync summary computed in O(S) directly on `SpanNode[]`. */
  getSyncState(): SyncState {
    return toWireSpanSyncState(computeSpanSyncStateFromSpans(this.spans))
  }

  /**
   * Export only the operations missing from a Dafny-verified `VerifiedSyncState`
   * using Dafny-verified `exportDeltaVerified` (Theorem 15b reference oracle).
   */
  exportDeltaVerified(remoteState: VerifiedSyncState): FugueOp[] {
    return cloneFugueOpList(coreExportDeltaVerified(unpackLog(this.packedOpLog), remoteState))
  }

  /**
   * Export only the operations missing from `remoteState` as a fresh compressed `PackedOp[]`
   * in exact causal order, backed directly by Dafny-verified `exportSpanDelta` (Theorem R2.3).
   */
  exportPackedDelta(remoteState: SyncState, maxRunLen = DEFAULT_MAX_RUN_LEN): PackedOp[] {
    const source =
      maxRunLen === DEFAULT_MAX_RUN_LEN
        ? this.packedOpLog
        : this.getPackedOpLog(maxRunLen)
    return clonePackedLog(exportSpanDelta(source, fromWireSpanSyncState(remoteState), maxRunLen))
  }

  /**
   * Export only the operations missing from `remoteState` in causal order!
   * Backed by Dafny-verified `exportSpanDelta` + `unpackLog`, returning defensive copies.
   */
  exportDelta(remoteState: SyncState): FugueOp[] {
    return cloneFugueOpList(
      unpackLog(
        exportSpanDelta(
          this.packedOpLog,
          fromWireSpanSyncState(remoteState),
          DEFAULT_MAX_RUN_LEN,
        ),
      ),
    )
  }

  /** Apply an exported delta from another peer. */
  applyDelta(delta: FugueOp[]): { applied: number; pending: number } {
    return this.applyRemoteOps(delta)
  }

  canUndo(): boolean {
    return this.undoStack.length > 0
  }

  canRedo(): boolean {
    return this.redoStack.length > 0
  }

  private static countRestoredNodes(
    group: CompactUndoEntry[] | undefined,
    mode: "undo" | "redo",
  ): number {
    if (!group) return 0
    let count = 0
    for (let i = 0; i < group.length; i++) {
      const entry = group[i]
      const willInsert = mode === "undo" ? entry.kind === "delete" : entry.kind === "insert"
      if (willInsert) {
        if (entry.legacyValues === undefined) {
          count += entry.idCount
        } else {
          count += normalizeRestoredUnits(expandOrderedRuns(entry.runs), entry.legacyValues).units
            .length
        }
      }
    }
    return count
  }

  /** Number of new CRDT nodes the next `undo()` call would insert (for capacity preflight). */
  peekUndoInsertCount(): number {
    return FugueDoc.countRestoredNodes(this.undoStack[this.undoStack.length - 1], "undo")
  }

  /** Number of new CRDT nodes the next `redo()` call would insert (for capacity preflight). */
  peekRedoInsertCount(): number {
    return FugueDoc.countRestoredNodes(this.redoStack[this.redoStack.length - 1], "redo")
  }

  private applyInverseEntry(
    entry: CompactUndoEntry,
    mode: "undo" | "redo",
    otherUndo: CompactUndoEntry[][],
    otherRedo: CompactUndoEntry[][],
    extraEntries: CompactUndoEntry[],
  ): {
    packedOps: PackedOp[]
    inverse: CompactUndoEntry
    nextUndo: CompactUndoEntry[][]
    nextRedo: CompactUndoEntry[][]
    nextExtra: CompactUndoEntry[]
  } {
    const isDeleteAction =
      (mode === "undo" && entry.kind === "insert") ||
      (mode === "redo" && entry.kind === "delete")

    if (isDeleteAction) {
      const delPackedOps: PackedOp[] = []
      const removedRuns: OrderedIdRun[] = []
      const removedTextParts: string[] = []
      let removedLegacy: string[] | undefined
      let removedCount = 0
      let firstRemovedId: FugueId | null = null

      // Pass 1: inspect live sub-slices in exact `entry.runs` order BEFORE mutating `this.spans`
      for (let rIdx = 0; rIdx < entry.runs.length; rIdx++) {
        const run = entry.runs[rIdx]
        const lo = run.step === 1 ? run.start : run.start - (run.len - 1)
        const hi = run.step === 1 ? run.start + (run.len - 1) : run.start
        const sFirst = findSpanContaining(this.spans, { replica: run.replica, counter: lo })
        let startIdx = sFirst >= 0 ? sFirst : findSpanInsertPos(this.spans, { replica: run.replica, counter: lo })
        const coveredSpans: number[] = []
        while (
          startIdx < this.spans.length &&
          this.spans[startIdx].id.replica === run.replica &&
          this.spans[startIdx].id.counter <= hi
        ) {
          coveredSpans.push(startIdx)
          startIdx += 1
        }
        if (run.step === -1) coveredSpans.reverse()

        for (let c = 0; c < coveredSpans.length; c++) {
          const s = this.spans[coveredSpans[c]]
          if (s.deleted) continue
          const sLo = s.id.counter
          const sHi = sLo + (s.len - 1)
          const segLo = lo > sLo ? lo : sLo
          const segHi = hi < sHi ? hi : sHi
          if (segLo > segHi) continue
          const segLen = segHi - segLo + 1
          const segStart = run.step === 1 ? segLo : segHi
          if (firstRemovedId === null) {
            firstRemovedId = { replica: run.replica, counter: segStart }
          }
          appendPackedOpInPlace(
            delPackedOps,
            { tag: "deleteRun", replica: run.replica, start: segStart, len: segLen, step: run.step },
            DEFAULT_MAX_RUN_LEN,
          )
          pushOrderedIdRun(removedRuns, {
            replica: run.replica,
            start: segStart,
            len: segLen,
            step: run.step,
          })
          removedCount += segLen

          const a = segLo - sLo
          const b = segHi - sLo
          let segHasLegacy = false
          for (let k = a; k <= b; k++) {
            if (hasLoneSurrogateUnit(s.values[k])) {
              segHasLegacy = true
              break
            }
          }
          if (segHasLegacy && removedLegacy === undefined) {
            removedLegacy = []
            for (let t = 0; t < removedTextParts.length; t++) {
              const prevUnits = Array.from(removedTextParts[t])
              for (let u = 0; u < prevUnits.length; u++) removedLegacy.push(prevUnits[u])
            }
          }
          if (run.step === 1) {
            const sliceText =
              a === 0 && segLen === s.len ? s.values.join("") : s.values.slice(a, b + 1).join("")
            removedTextParts.push(sliceText)
            if (removedLegacy !== undefined) {
              for (let k = a; k <= b; k++) removedLegacy.push(s.values[k])
            }
          } else {
            const revChars: string[] = new Array(segLen)
            let p = 0
            for (let k = b; k >= a; k--) {
              revChars[p++] = s.values[k]
              if (removedLegacy !== undefined) removedLegacy.push(s.values[k])
            }
            removedTextParts.push(revChars.join(""))
          }
        }
      }

      // Capture the current gap BEFORE removal
      let inverseAnchor = entry.anchor
      if (firstRemovedId !== null) {
        const firstIdx = this.resolveAnchor({ id: firstRemovedId, bias: "left" })
        inverseAnchor = this.createAnchor(firstIdx, "right")
      }

      if (delPackedOps.length > 0) {
        if (delPackedOps.length === 1) {
          const step = applySpanDeleteChecked(this.spans, delPackedOps[0])
          if (!step.ok) {
            throw new Error("Internal undo/redo span delete failed invariant validation")
          }
          this.spans = step.spans
        } else {
          // Pass 1 collected only live ranges. Sort for the tree pass, retain causal log order.
          const ranges = packedLogToIdSpanPair(delPackedOps).deletes
          this.spans = FugueDoc.applyDisjointDeletesLinear(this.spans, ranges)
        }
        for (const op of delPackedOps) this.recordPackedOp(op)
        this.invalidateCache()
        this.pendingDeletesSinceCompact += delPackedOps.length
        this.maybeCompact()
      }

      return {
        packedOps: delPackedOps,
        inverse: {
          kind: entry.kind,
          runs: removedRuns,
          idCount: removedCount,
          text: removedTextParts.join(""),
          ...(removedLegacy !== undefined ? { legacyValues: removedLegacy } : {}),
          anchor: inverseAnchor,
        },
        nextUndo: otherUndo,
        nextRedo: otherRedo,
        nextExtra: extraEntries,
      }
    }

    // Re-insert using left-neighbor "right" anchor and remap stale IDs in O(runs)
    if (entry.idCount === 0) {
      return {
        packedOps: [],
        inverse: entry,
        nextUndo: otherUndo,
        nextRedo: otherRedo,
        nextExtra: extraEntries,
      }
    }

    if (entry.legacyValues === undefined) {
      const units = splitUnicodeScalarsStrict(entry.text)
      if (!units) {
        throw new Error("Invalid Unicode string in undo entry")
      }
      const pos = this.resolveAnchor(entry.anchor)
      const prepared = this.prepareInsertSpan(pos, units)
      const nextUndo = remapGroupedCompactStackByRuns(
        otherUndo,
        entry.runs,
        this.replicaId,
        prepared.firstCounter,
      )
      const nextRedo = remapGroupedCompactStackByRuns(
        otherRedo,
        entry.runs,
        this.replicaId,
        prepared.firstCounter,
      )
      const nextExtra = remapCompactStackByRuns(
        extraEntries,
        entry.runs,
        this.replicaId,
        prepared.firstCounter,
      )
      const remappedAnchor: CursorAnchor = {
        id: remapIdByRuns(entry.anchor.id, entry.runs, this.replicaId, prepared.firstCounter),
        bias: entry.anchor.bias,
      }

      this.spans = prepared.nextSpans
      this.totalNodeCount += units.length
      this.counter = prepared.nextCounter
      this.recordPackedOp(prepared.packedOp)
      this.invalidateCache()

      return {
        packedOps: [prepared.packedOp],
        inverse: {
          kind: entry.kind,
          runs: [
            { replica: this.replicaId, start: prepared.firstCounter, len: units.length, step: 1 },
          ],
          idCount: units.length,
          text: entry.text,
          anchor: remappedAnchor,
        },
        nextUndo,
        nextRedo,
        nextExtra,
      }
    }

    // Rare legacy 2-node UTF-16 surrogate pair compatibility path (Wave 3)
    const oldIds = expandOrderedRuns(entry.runs)
    const norm = normalizeRestoredUnits(oldIds, entry.legacyValues)
    const pos = this.resolveAnchor(entry.anchor)
    const prepared = this.prepareInsertSpan(pos, norm.units)
    const newIds: FugueId[] = new Array(norm.units.length)
    for (let i = 0; i < norm.units.length; i++) {
      newIds[i] = { replica: this.replicaId, counter: prepared.firstCounter + i }
    }

    const idMap = new Map<string, FugueId>()
    const collapsedValueByNewId = new Map<string, string>()
    for (let i = 0; i < oldIds.length; i++) {
      const unitIdx = norm.unitIndexForOld[i]
      if (unitIdx !== undefined && unitIdx < newIds.length) {
        const newId = newIds[unitIdx]
        idMap.set(idKey(oldIds[i]), newId)
        if (
          (i + 1 < oldIds.length && norm.unitIndexForOld[i + 1] === unitIdx) ||
          norm.units[unitIdx] !== entry.legacyValues[i]
        ) {
          collapsedValueByNewId.set(idKey(newId), norm.units[unitIdx])
        }
      }
    }

    const nextUndo = remapGroupedCompactStackWithMap(otherUndo, idMap, collapsedValueByNewId)
    const nextRedo = remapGroupedCompactStackWithMap(otherRedo, idMap, collapsedValueByNewId)
    const nextExtra = remapCompactStackWithMap(extraEntries, idMap, collapsedValueByNewId)
    const remappedAnchor: CursorAnchor = {
      id: idMap.get(idKey(entry.anchor.id)) ?? entry.anchor.id,
      bias: entry.anchor.bias,
    }

    this.spans = prepared.nextSpans
    this.totalNodeCount += norm.units.length
    this.counter = prepared.nextCounter
    this.recordPackedOp(prepared.packedOp)
    this.invalidateCache()

    return {
      packedOps: [prepared.packedOp],
      inverse: {
        kind: entry.kind,
        runs: [
          {
            replica: this.replicaId,
            start: prepared.firstCounter,
            len: norm.units.length,
            step: 1,
          },
        ],
        idCount: norm.units.length,
        text: norm.units.join(""),
        anchor: remappedAnchor,
      },
      nextUndo,
      nextRedo,
      nextExtra,
    }
  }

  /**
   * Atomic, stack-safe local-only collaborative Undo.
   */
  undo(): FugueOp[] {
    return this.undoWithPacked().ops
  }

  /** Span-native variant of `undo` returning both `FugueOp[]` and compressed `PackedOp[]`. */
  undoWithPacked(): { ops: FugueOp[]; packedOps: PackedOp[] } {
    if (this.undoStack.length === 0) return { ops: [], packedOps: [] }
    const group = this.undoStack[this.undoStack.length - 1]
    let nextUndo = this.undoStack.slice(0, -1)
    let nextRedo = this.redoStack
    let remaining = group.slice()
    const inverseReversed: CompactUndoEntry[] = []
    const allPacked: PackedOp[] = []

    while (remaining.length > 0) {
      const entry = remaining[remaining.length - 1]
      const tail = remaining.slice(0, -1)
      const step = this.applyInverseEntry(entry, "undo", nextUndo, nextRedo, [
        ...tail,
        ...inverseReversed,
      ])
      for (let i = 0; i < step.packedOps.length; i++) {
        appendPackedOpInPlace(allPacked, step.packedOps[i], DEFAULT_MAX_RUN_LEN)
      }
      nextUndo = step.nextUndo
      nextRedo = step.nextRedo
      remaining = step.nextExtra.slice(0, tail.length)
      inverseReversed.splice(
        0,
        inverseReversed.length,
        ...step.nextExtra.slice(tail.length),
        ...(step.inverse.idCount > 0 ? [step.inverse] : []),
      )
    }

    this.undoStack = nextUndo
    this.redoStack =
      inverseReversed.length > 0 ? [...nextRedo, inverseReversed.reverse()] : nextRedo
    this.notify()
    return { ops: unpackLog(allPacked), packedOps: allPacked }
  }

  /** Atomic, stack-safe local-only collaborative Redo. */
  redo(): FugueOp[] {
    return this.redoWithPacked().ops
  }

  /** Span-native variant of `redo` returning both `FugueOp[]` and compressed `PackedOp[]`. */
  redoWithPacked(): { ops: FugueOp[]; packedOps: PackedOp[] } {
    if (this.redoStack.length === 0) return { ops: [], packedOps: [] }
    const group = this.redoStack[this.redoStack.length - 1]
    let nextUndo = this.undoStack
    let nextRedo = this.redoStack.slice(0, -1)
    let remaining = group.slice()
    const inverseForward: CompactUndoEntry[] = []
    const allPacked: PackedOp[] = []

    while (remaining.length > 0) {
      const entry = remaining[0]
      const tail = remaining.slice(1)
      const step = this.applyInverseEntry(entry, "redo", nextUndo, nextRedo, [
        ...tail,
        ...inverseForward,
      ])
      for (let i = 0; i < step.packedOps.length; i++) {
        appendPackedOpInPlace(allPacked, step.packedOps[i], DEFAULT_MAX_RUN_LEN)
      }
      nextUndo = step.nextUndo
      nextRedo = step.nextRedo
      remaining = step.nextExtra.slice(0, tail.length)
      inverseForward.splice(
        0,
        inverseForward.length,
        ...step.nextExtra.slice(tail.length),
        ...(step.inverse.idCount > 0 ? [step.inverse] : []),
      )
    }

    this.undoStack =
      inverseForward.length > 0 ? [...nextUndo, inverseForward] : nextUndo
    this.redoStack = nextRedo
    this.notify()
    return { ops: unpackLog(allPacked), packedOps: allPacked }
  }

  /** Serialize document state cleanly to compressed RLE JSON (`version: 2`) for storage/disk. */
  save(): string {
    return JSON.stringify({
      version: 2,
      replicaId: this.replicaId,
      counter: this.counter,
      ops: encodePackedLog(this.packedOpLog),
      ...(this.pending.length > 0 ? { pending: encodePackedLog(this.pending) } : {}),
    })
  }

  /** Restore a `FugueDoc` from a saved compressed JSON snapshot (`version: 2`). */
  static load(json: string, overrideReplicaId?: number, maxOps = 1_000_000): FugueDoc {
    const parsed = JSON.parse(json) as {
      version?: unknown
      replicaId?: unknown
      counter?: unknown
      ops?: unknown
      pending?: unknown
    }
    if (
      typeof parsed !== "object" ||
      parsed === null ||
      Array.isArray(parsed) ||
      parsed.version !== 2 ||
      typeof parsed.replicaId !== "number" ||
      !Number.isSafeInteger(parsed.replicaId) ||
      parsed.replicaId <= 0 ||
      typeof parsed.counter !== "number" ||
      !Number.isSafeInteger(parsed.counter) ||
      parsed.counter < 0
    ) {
      throw new Error("Invalid serialized FugueDoc snapshot (expected version 2)")
    }
    const packedOps = parsePackedLog(parsed.ops, { maxOps })
    if (!packedOps) {
      throw new Error("Invalid serialized FugueDoc snapshot")
    }
    const packedPending =
      parsed.pending === undefined ? [] : parsePackedLog(parsed.pending, { maxOps })
    if (!packedPending) {
      throw new Error("Invalid serialized FugueDoc snapshot")
    }
    const doc = new FugueDoc(overrideReplicaId ?? parsed.replicaId)
    if (packedOps.length > 0) {
      const checked = doc.applyPackedBatchCheckedNative(packedOps)
      if (!checked.ok) {
        throw new Error("Invalid serialized FugueDoc snapshot: non-causal or conflicting ops")
      }
    }
    if (packedPending.length > 0) {
      doc.applyPackedDelta(packedPending)
    }
    if (overrideReplicaId === undefined || overrideReplicaId === parsed.replicaId) {
      doc.counter = Math.max(doc.counter, parsed.counter)
    }
    return doc
  }

  /**
   * Compare exact canonical expanded Fugue trees between two docs in O(N) time and
   * O(1) extra memory (handles differing span boundaries between converged replicas).
   */
  static treesEqual(a: FugueDoc, b: FugueDoc): boolean {
    if (a.totalNodeCount !== b.totalNodeCount) return false
    const sa = a.spans
    const sb = b.spans
    let ia = 0
    let ka = 0
    let ib = 0
    let kb = 0
    while (ia < sa.length && ib < sb.length) {
      const spanA = sa[ia]
      const spanB = sb[ib]
      if (spanA.id.replica !== spanB.id.replica) return false
      if (spanA.id.counter + ka !== spanB.id.counter + kb) return false
      if (spanA.deleted !== spanB.deleted) return false

      if (ka === 0 || kb === 0) {
        const sideA = ka === 0 ? spanA.side : "right"
        const sideB = kb === 0 ? spanB.side : "right"
        if (sideA !== sideB) return false
        const parRepA = ka === 0 ? spanA.parent.replica : spanA.id.replica
        const parCntA = ka === 0 ? spanA.parent.counter : spanA.id.counter + ka - 1
        const parRepB = kb === 0 ? spanB.parent.replica : spanB.id.replica
        const parCntB = kb === 0 ? spanB.parent.counter : spanB.id.counter + kb - 1
        if (parRepA !== parRepB || parCntA !== parCntB) return false
        if (spanA.values[ka] !== spanB.values[kb]) return false
        ka += 1
        kb += 1
      } else {
        // Both cursors are interior: parents and sides are guaranteed identical across the shared slice
        const remA = spanA.len - ka
        const remB = spanB.len - kb
        const step = remA < remB ? remA : remB
        for (let t = 0; t < step; t++) {
          if (spanA.values[ka + t] !== spanB.values[kb + t]) return false
        }
        ka += step
        kb += step
      }

      if (ka === spanA.len) {
        ia += 1
        ka = 0
      }
      if (kb === spanB.len) {
        ib += 1
        kb = 0
      }
    }
    return ia === sa.length && ib === sb.length
  }
}

/** Convert a UTF-16 code-unit offset (e.g. HTML `<textarea>` `selectionStart`) to a code-point offset. */
export function utf16ToCodePointOffset(text: string, utf16Offset: number): number {
  const clamped = Math.max(0, Math.min(utf16Offset, text.length))
  let cp = 0
  let i = 0
  while (i < clamped) {
    const code = text.codePointAt(i)!
    i += code > 0xffff ? 2 : 1
    cp += 1
  }
  return cp
}

/** Convert a code-point offset back to a UTF-16 code-unit offset. */
export function codePointToUtf16Offset(text: string, cpOffset: number): number {
  let cp = 0
  let i = 0
  while (i < text.length && cp < cpOffset) {
    const code = text.codePointAt(i)!
    i += code > 0xffff ? 2 : 1
    cp += 1
  }
  return i
}

/**
 * Minimal prefix / suffix diff over `doc`'s actual visible node values, translating
 * a controlled `<textarea>` or `<input>` update (`nextText`) into exact Fugue CRDT ops.
 *
 * Works seamlessly on BOTH:
 *   - New 1-node-per-code-point documents (concurrent emoji edits never split surrogates)
 *   - Legacy v1 snapshots where an emoji was stored as two UTF-16 surrogate nodes
 */
export function applyTextDiff(doc: FugueDoc, nextText: string): FugueOp[] {
  const prevText = doc.toString()
  if (prevText === nextText) return []

  const prevUnits = doc.getVisibleValues()
  let start = 0
  let nextStart = 0
  while (
    start < prevUnits.length &&
    nextStart + prevUnits[start].length <= nextText.length &&
    nextText.startsWith(prevUnits[start], nextStart)
  ) {
    nextStart += prevUnits[start].length
    start += 1
  }

  let prevEnd = prevUnits.length
  let nextEnd = nextText.length
  while (
    prevEnd > start &&
    nextEnd - prevUnits[prevEnd - 1].length >= nextStart &&
    nextText.endsWith(prevUnits[prevEnd - 1], nextEnd)
  ) {
    nextEnd -= prevUnits[prevEnd - 1].length
    prevEnd -= 1
  }

  // Never split a UTF-16 surrogate pair in either `prevUnits` (legacy 2-node emoji) or `nextText`
  if (start > 0 && nextStart > 0) {
    const prevCh = prevUnits[start - 1]
    const prevEndsHigh =
      prevCh.length > 0 && isHighSurrogate(prevCh.charCodeAt(prevCh.length - 1))
    const prevStartsLow =
      start < prevUnits.length &&
      prevUnits[start].length > 0 &&
      isLowSurrogate(prevUnits[start].charCodeAt(0))
    const nextStartsLow =
      nextStart < nextText.length && isLowSurrogate(nextText.charCodeAt(nextStart))
    if (prevEndsHigh && (prevStartsLow || nextStartsLow)) {
      start -= 1
      nextStart -= prevCh.length
    }
  }

  if (prevEnd < prevUnits.length && nextEnd < nextText.length) {
    const nextCh = prevUnits[prevEnd]
    const nextStartsLow = nextCh.length > 0 && isLowSurrogate(nextCh.charCodeAt(0))
    const prevEndsHigh =
      prevEnd > start &&
      prevUnits[prevEnd - 1].length > 0 &&
      isHighSurrogate(prevUnits[prevEnd - 1].charCodeAt(prevUnits[prevEnd - 1].length - 1))
    const nextEndsHigh =
      nextEnd > nextStart && isHighSurrogate(nextText.charCodeAt(nextEnd - 1))
    if (nextStartsLow && (prevEndsHigh || nextEndsHigh)) {
      nextEnd += nextCh.length
      prevEnd += 1
    }
  }

  const delCount = prevEnd - start
  const insText = nextText.slice(nextStart, nextEnd)
  return doc.replace(start, delCount, insText)
}

export interface TextEditHint {
  /** UTF-16 `selectionStart` captured immediately BEFORE the browser mutated the editor. */
  prevSelectionStart: number
  /** UTF-16 `selectionEnd` captured immediately BEFORE the browser mutated the editor. */
  prevSelectionEnd: number
  /** Optional `InputEvent.inputType` (e.g. `"insertText"`, `"deleteContentBackward"`, `"deleteContentForward"`). */
  inputType?: string
  /** Optional UTF-16 `selectionStart` observed immediately AFTER the browser mutated the editor. */
  nextSelectionStart?: number
  /** Optional UTF-16 `selectionEnd` observed immediately AFTER the browser mutated the editor. */
  nextSelectionEnd?: number
}

export interface PlannedTextEdit {
  /** UTF-16 start offset in `prevText` where the splice begins. */
  utf16Start: number
  /** UTF-16 end offset in `prevText` (exclusive) where the deleted range ends. */
  utf16End: number
  /** Replacement text inserted at `utf16Start`. */
  insertText: string
  /** Whether the plan came from the selection/input hint (`"selection"`) or prefix/suffix fallback (`"diff"`). */
  source: "selection" | "diff"
}

function isMidSurrogatePair(text: string, utf16Offset: number): boolean {
  return (
    utf16Offset > 0 &&
    utf16Offset < text.length &&
    isHighSurrogate(text.charCodeAt(utf16Offset - 1)) &&
    isLowSurrogate(text.charCodeAt(utf16Offset))
  )
}

function clampUtf16(n: number, max: number): number {
  if (!Number.isFinite(n)) return 0
  return Math.max(0, Math.min(Math.trunc(n), max))
}

function isBackwardDeleteInputType(inputType?: string): boolean {
  return (
    inputType === "deleteContentBackward" ||
    inputType === "deleteWordBackward" ||
    inputType === "deleteSoftLineBackward" ||
    inputType === "deleteHardLineBackward" ||
    inputType === "deleteByCut"
  )
}

function isForwardDeleteInputType(inputType?: string): boolean {
  return (
    inputType === "deleteContentForward" ||
    inputType === "deleteWordForward" ||
    inputType === "deleteSoftLineForward" ||
    inputType === "deleteHardLineForward"
  )
}

/**
 * Pure, selection-aware browser edit planner connecting a textarea/input state
 * transition `(prevText -> nextText)` + optional pre/post-edit selection & `inputType`
 * to an exact UTF-16 splice `(utf16Start, utf16End, insertText)`.
 *
 * Explicit specification:
 *   1. Returns `null` iff `prevText === nextText`.
 *   2. Soundness: whenever it returns `p`, `0 <= p.utf16Start <= p.utf16End <= prevText.length`
 *      and `prevText.slice(0, p.utf16Start) + p.insertText + prevText.slice(p.utf16End) === nextText`.
 *   3. Surrogate safety: `p.utf16Start` and `p.utf16End` never bisect a valid UTF-16 surrogate pair
 *      in `prevText` or `nextText`.
 *   4. Disambiguation: when a browser selection / `inputType` explains `nextText` (e.g. typing `a`
 *      at `c|apple` -> `caapple`, or deleting opposite characters of `aa`), returns the user's exact
 *      splice position rather than shifting into identical neighboring characters (preserving Fugue's
 *      non-interleaving guarantee). Falls back to minimal prefix/suffix diff for unknown edits.
 */
export function planTextEdit(
  prevText: string,
  nextText: string,
  hint?: TextEditHint,
): PlannedTextEdit | null {
  if (prevText === nextText) return null

  const verifySplice = (uStart: number, uEnd: number): PlannedTextEdit | null => {
    if (uStart < 0 || uEnd < uStart || uEnd > prevText.length) return null
    const suffixLen = prevText.length - uEnd
    const insEnd = nextText.length - suffixLen
    if (insEnd < uStart || insEnd > nextText.length) return null
    if (
      isMidSurrogatePair(prevText, uStart) ||
      isMidSurrogatePair(prevText, uEnd) ||
      isMidSurrogatePair(nextText, uStart) ||
      isMidSurrogatePair(nextText, insEnd)
    ) {
      return null
    }
    if (prevText.slice(0, uStart) !== nextText.slice(0, uStart)) return null
    if (prevText.slice(uEnd) !== nextText.slice(insEnd)) return null
    return {
      utf16Start: uStart,
      utf16End: uEnd,
      insertText: nextText.slice(uStart, insEnd),
      source: "selection",
    }
  }

  if (hint && hint.inputType !== "historyUndo" && hint.inputType !== "historyRedo") {
    const rawStart = clampUtf16(hint.prevSelectionStart, prevText.length)
    const rawEnd = clampUtf16(hint.prevSelectionEnd, prevText.length)
    const selStart = Math.min(rawStart, rawEnd)
    const selEnd = Math.max(rawStart, rawEnd)
    const hasNextSel =
      typeof hint.nextSelectionStart === "number" && Number.isFinite(hint.nextSelectionStart)
    const nextSelStart = hasNextSel
      ? clampUtf16(hint.nextSelectionStart!, nextText.length)
      : undefined
    const nextSelEnd =
      typeof hint.nextSelectionEnd === "number" && Number.isFinite(hint.nextSelectionEnd)
        ? clampUtf16(hint.nextSelectionEnd, nextText.length)
        : nextSelStart

    if (selStart < selEnd) {
      // Non-collapsed selection replaced, deleted, cut, or pasted over
      const direct = verifySplice(selStart, selEnd)
      if (direct) return direct
    } else if (nextText.length >= prevText.length) {
      // Collapsed caret insertion (including paste & IME composition commit)
      const direct = verifySplice(selStart, selStart)
      if (direct) return direct
    } else {
      // Collapsed caret deletion (Backspace vs Delete disambiguated via inputType & nextSelectionStart)
      const delLen = prevText.length - nextText.length
      const wantBackward =
        isBackwardDeleteInputType(hint.inputType) ||
        (!isForwardDeleteInputType(hint.inputType) &&
          nextSelStart !== undefined &&
          nextSelStart === selStart - delLen)
      const wantForward =
        isForwardDeleteInputType(hint.inputType) ||
        (!isBackwardDeleteInputType(hint.inputType) &&
          nextSelStart !== undefined &&
          nextSelStart === selStart)

      if (wantBackward && !wantForward) {
        const back = verifySplice(selStart - delLen, selStart)
        if (back) return back
      } else if (wantForward && !wantBackward) {
        const fwd = verifySplice(selStart, selStart + delLen)
        if (fwd) return fwd
      } else {
        const back = verifySplice(selStart - delLen, selStart)
        if (back) return back
        const fwd = verifySplice(selStart, selStart + delLen)
        if (fwd) return fwd
      }
    }

    // Secondary anchor using observed post-edit caret when pre-edit selection was stale
    if (nextSelStart !== undefined && nextSelStart === nextSelEnd) {
      if (nextText.length > prevText.length) {
        const insLen = nextText.length - prevText.length
        const byNext = verifySplice(nextSelStart - insLen, nextSelStart - insLen)
        if (byNext) return byNext
      } else if (nextText.length < prevText.length) {
        const delLen = prevText.length - nextText.length
        const byNext = verifySplice(nextSelStart, nextSelStart + delLen)
        if (byNext) return byNext
      }
    }
  }

  // Fallback: minimal prefix / suffix diff (surrogate-safe)
  let start = 0
  const minLen = Math.min(prevText.length, nextText.length)
  while (start < minLen && prevText.charCodeAt(start) === nextText.charCodeAt(start)) {
    start += 1
  }
  let prevEnd = prevText.length
  let nextEnd = nextText.length
  while (
    prevEnd > start &&
    nextEnd > start &&
    prevText.charCodeAt(prevEnd - 1) === nextText.charCodeAt(nextEnd - 1)
  ) {
    prevEnd -= 1
    nextEnd -= 1
  }
  if (isMidSurrogatePair(prevText, start) || isMidSurrogatePair(nextText, start)) {
    start -= 1
  }
  if (isMidSurrogatePair(prevText, prevEnd) || isMidSurrogatePair(nextText, nextEnd)) {
    prevEnd += 1
    nextEnd += 1
  }
  return {
    utf16Start: start,
    utf16End: prevEnd,
    insertText: nextText.slice(start, nextEnd),
    source: "diff",
  }
}

/**
 * Selection-aware replacement for `applyTextDiff`: uses `planTextEdit` to convert the
 * browser's actual pre/post-edit selection and `inputType` into exact node offsets via
 * `doc.utf16ToOffset` and `doc.replace`, preserving Fugue's non-interleaving guarantee
 * on identical neighboring characters. Falls back cleanly to `applyTextDiff` if no
 * selection hint explains the mutation or if legacy surrogate nodes don't align.
 */
export function applyTextEdit(
  doc: FugueDoc,
  nextText: string,
  hint?: TextEditHint,
): FugueOp[] {
  const prevText = doc.toString()
  if (prevText === nextText) return []

  const plan = planTextEdit(prevText, nextText, hint)
  if (!plan) return []

  if (plan.source === "selection") {
    const nodeStart = doc.utf16ToOffset(plan.utf16Start)
    const nodeEnd = doc.utf16ToOffset(plan.utf16End)
    if (
      doc.offsetToUtf16(nodeStart) === plan.utf16Start &&
      doc.offsetToUtf16(nodeEnd) === plan.utf16End
    ) {
      return doc.replace(nodeStart, nodeEnd - nodeStart, plan.insertText)
    }
  }

  return applyTextDiff(doc, nextText)
}
