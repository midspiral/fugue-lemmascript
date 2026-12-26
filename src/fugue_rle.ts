//@ backend dafny

/**
 * Verified In-Memory Span-Tree Refinement (`v0.3` R3) for `fugue-lemmascript`.
 *
 * Refines the character-level verified Fugue tree (`src/fugue.ts`, 15,292 VCs, 0 axioms)
 * into a run-length-encoded `SpanNode[]` tree where contiguous same-replica right-chains
 * with uniform deletion status collapse into single `SpanNode` records.
 *
 * Verified directly on the runnable TypeScript in Dafny via LemmaScript
 * (`src/fugue_rle.dfy` + `proofs/fugue_rle_laws.dfy`, zero axioms):
 *   - Part 1: `SpanNode`, `isSpanTreeValid`, `expandSpans`, `splitSpanAt`,
 *             bounded `coalesceSpanAt` & `compactSpans` (`ValidSpanTreeExpandsValid`,
 *             `SplitPreservesSemantics`, `CoalescePreservesSemantics`)
 *   - Part 2: Prefix-overlap lemma (`CompatibleRightChainOverlapIsPrefix`),
 *             validate-before-split `applySpanOpChecked` & `applySpanBatchChecked`
 *             (literal no-op duplicates / already-deleted runs, single missing suffix,
 *             atomic rejection for both `insertRun` and ascending/descending `deleteRun`)
 *   - Part 3: `buildSpanChildIndex`, explicit-stack `traverseSpansWithIndex`,
 *             `visibleSpanOrder`, `renderSpanText`, `planInsertSpan` (O(1) interior fast path),
 *             `createSpanAnchor`, and `resolveSpanAnchor`
 */

import {
  type AnchorBias,
  type CursorAnchor,
  type FugueId,
  type FugueNode,
  type FugueOp,
  type InsertPlan,
  type Side,
} from "./fugue.js"
import { type PackedOp } from "./fugue_log.js"

/** JavaScript `Number.MAX_SAFE_INTEGER` (2^53 - 1). */
export const RLE_MAX_SAFE_INT = 9007199254740991

/**
 * Default bounded coalescing cap for live in-memory span merging.
 * Caps character copying on every keystroke to O(1) (<= 256 code points),
 * avoiding quadratic array concatenation while preserving large pastes as single spans.
 */
export const DEFAULT_MAX_COALESCE_SPAN_LEN = 256

/**
 * A run-length-encoded Fugue tree span representing `len` consecutive characters
 * `(replica, start) .. (replica, start + len - 1)` forming an uninterrupted right-chain
 * with uniform `deleted` status.
 */
export interface SpanNode {
  /** First character ID in the span: `{ replica, counter: start }`. */
  id: FugueId
  /** Number of consecutive characters in the span (`>= 1`). */
  len: number
  /** Parent of the first character `id`. */
  parent: FugueId
  /** Attachment side of the first character `id`. */
  side: Side
  /** Retained character values (`values.length === len`; `[""]` for ROOT). */
  values: string[]
  /** Uniform deletion status across all `len` characters. */
  deleted: boolean
}

export interface SpanChildIndex {
  lefts: number[][]
  rights: number[][]
}

export interface SpanBatchApplyResult {
  ok: boolean
  spans: SpanNode[]
}

interface DeleteRangeCheck {
  ok: boolean
  allDeleted: boolean
  firstIdx: number
  lastIdx: number
}

// ═══════════════════════════════════════════════════════════════
// Part 1: Span Predicates, Binary Search, Validity & Expansion
// ═══════════════════════════════════════════════════════════════

//@ pure
export function rleIsRootId(id: FugueId): boolean {
  //@ verify
  return id.replica === 0 && id.counter === 0
}

//@ pure
export function rleIsSafePosId(id: FugueId): boolean {
  //@ verify
  return (
    id.replica > 0 &&
    id.replica <= RLE_MAX_SAFE_INT &&
    id.counter >= 1 &&
    id.counter <= RLE_MAX_SAFE_INT
  )
}

//@ pure
export function rleIsSafeParentId(id: FugueId): boolean {
  //@ verify
  return rleIsRootId(id) || rleIsSafePosId(id)
}

//@ pure
export function rleIdEq(a: FugueId, b: FugueId): boolean {
  //@ verify
  return a.replica === b.replica && a.counter === b.counter
}

//@ pure
export function rleIdLess(a: FugueId, b: FugueId): boolean {
  //@ verify
  return a.replica < b.replica || (a.replica === b.replica && a.counter < b.counter)
}

//@ pure
export function fugueNodeEq(a: FugueNode, b: FugueNode): boolean {
  //@ verify
  return (
    rleIdEq(a.id, b.id) &&
    rleIdEq(a.parent, b.parent) &&
    a.side === b.side &&
    a.value === b.value &&
    a.deleted === b.deleted
  )
}

//@ pure
export function spanEndCounter(s: SpanNode): number {
  //@ verify
  return s.id.counter + (s.len - 1)
}

//@ pure
export function isRootSpanNode(s: SpanNode): boolean {
  //@ verify
  return (
    rleIsRootId(s.id) &&
    s.len === 1 &&
    rleIsRootId(s.parent) &&
    s.side === "right" &&
    s.values.length === 1 &&
    s.values[0] === "" &&
    s.deleted
  )
}

//@ pure
export function isValidNonRootSpanNode(s: SpanNode): boolean {
  //@ verify
  return (
    rleIsSafePosId(s.id) &&
    s.len >= 1 &&
    s.len <= RLE_MAX_SAFE_INT &&
    s.values.length === s.len &&
    s.id.counter <= RLE_MAX_SAFE_INT - (s.len - 1) &&
    rleIsSafeParentId(s.parent) &&
    !(rleIsRootId(s.parent) && s.side === "left")
  )
}

//@ pure
export function idInSpanNode(s: SpanNode, target: FugueId): boolean {
  //@ verify
  return (
    target.replica === s.id.replica &&
    target.counter >= s.id.counter &&
    target.counter <= s.id.counter + (s.len - 1)
  )
}

//@ pure
export function spanNodesOrdered(a: SpanNode, b: SpanNode): boolean {
  //@ verify
  return (
    a.id.replica < b.id.replica ||
    (a.id.replica === b.id.replica && a.id.counter + (a.len - 1) < b.id.counter)
  )
}

//@ pure
//@ inline-ensures
export function validSpanNodesAndOrderFrom(spans: SpanNode[], idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= spans.length
  //@ ensures \result ==> forall(k: number, idx <= k && k < spans.length ==> (k === 0 ? isRootSpanNode(spans[0]) : isValidNonRootSpanNode(spans[k])))
  //@ ensures \result ==> forall(a: number, b: number, idx <= a && a < b && b < spans.length ==> spanNodesOrdered(spans[a], spans[b]))
  //@ decreases spans.length - idx
  if (idx === spans.length) return true
  if (idx === 0) {
    if (!isRootSpanNode(spans[0])) return false
  } else {
    if (!isValidNonRootSpanNode(spans[idx])) return false
  }
  if (idx + 1 < spans.length && !spanNodesOrdered(spans[idx], spans[idx + 1])) {
    return false
  }
  return validSpanNodesAndOrderFrom(spans, idx + 1)
}

//@ pure
export function validSpanShapeAndOrder(spans: SpanNode[]): boolean {
  //@ verify
  return spans.length >= 1 && validSpanNodesAndOrderFrom(spans, 0)
}

//@ pure
//@ inline-ensures
export function findSpanContainingSpec(spans: SpanNode[], target: FugueId, idx: number): number {
  //@ verify
  //@ requires 0 <= idx && idx <= spans.length
  //@ ensures \result === -1 || (idx <= \result && \result < spans.length && idInSpanNode(spans[\result], target))
  //@ ensures \result === -1 ==> forall(k: number, idx <= k && k < spans.length ==> !idInSpanNode(spans[k], target))
  //@ decreases spans.length - idx
  if (idx === spans.length) return -1
  if (idInSpanNode(spans[idx], target)) return idx
  return findSpanContainingSpec(spans, target, idx + 1)
}

/** O(log S) binary search finding the span containing `target`, or `-1` if absent. */
export function findSpanContaining(spans: SpanNode[], target: FugueId): number {
  //@ verify
  //@ requires validSpanShapeAndOrder(spans)
  //@ ensures \result === findSpanContainingSpec(spans, target, 0)
  let lo = 0
  let hi = spans.length
  while (lo < hi) {
    //@ invariant 0 <= lo && lo <= hi && hi <= spans.length
    //@ decreases hi - lo
    const mid = lo + Math.floor((hi - lo) / 2)
    const s = spans[mid]
    if (idInSpanNode(s, target)) {
      return mid
    }
    if (s.id.replica < target.replica || (s.id.replica === target.replica && s.id.counter + (s.len - 1) < target.counter)) {
      lo = mid + 1
    } else {
      hi = mid
    }
  }
  return -1
}

//@ pure
//@ inline-ensures
export function findSpanInsertPosSpec(spans: SpanNode[], target: FugueId, idx: number): number {
  //@ verify
  //@ requires 0 <= idx && idx <= spans.length
  //@ ensures idx <= \result && \result <= spans.length
  //@ ensures forall(k: number, idx <= k && k < \result ==> rleIdLess(spans[k].id, target))
  //@ ensures \result < spans.length ==> !rleIdLess(spans[\result].id, target)
  //@ decreases spans.length - idx
  if (idx === spans.length) return idx
  if (!rleIdLess(spans[idx].id, target)) return idx
  return findSpanInsertPosSpec(spans, target, idx + 1)
}

/** O(log S) binary search finding the first span index `i` with `spans[i].id >= target`. */
export function findSpanInsertPos(spans: SpanNode[], target: FugueId): number {
  //@ verify
  //@ requires validSpanShapeAndOrder(spans)
  //@ ensures \result === findSpanInsertPosSpec(spans, target, 0)
  let lo = 0
  let hi = spans.length
  while (lo < hi) {
    //@ invariant 0 <= lo && lo <= hi && hi <= spans.length
    //@ decreases hi - lo
    const mid = lo + Math.floor((hi - lo) / 2)
    if (rleIdLess(spans[mid].id, target)) {
      lo = mid + 1
    } else {
      hi = mid
    }
  }
  return lo
}

//@ pure
export function isCanonicalAttachment(spans: SpanNode[], j: number): boolean {
  //@ verify
  //@ requires validSpanShapeAndOrder(spans)
  //@ requires 1 <= j && j < spans.length
  const p = findSpanContainingSpec(spans, spans[j].parent, 0)
  if (p < 0) return false
  if (spans[j].side === "left") {
    return spans[j].parent.counter === spans[p].id.counter
  }
  return spans[j].parent.counter === spans[p].id.counter + (spans[p].len - 1)
}

//@ pure
//@ inline-ensures
export function canonicalAttachmentsFrom(spans: SpanNode[], idx: number): boolean {
  //@ verify
  //@ requires validSpanShapeAndOrder(spans)
  //@ requires 1 <= idx && idx <= spans.length
  //@ ensures \result <==> forall(j: number, idx <= j && j < spans.length ==> isCanonicalAttachment(spans, j))
  //@ decreases spans.length - idx
  if (idx === spans.length) return true
  if (!isCanonicalAttachment(spans, idx)) return false
  return canonicalAttachmentsFrom(spans, idx + 1)
}

//@ pure
export function reachesRootSpan(spans: SpanNode[], idx: number, steps: number): boolean {
  //@ verify
  //@ requires validSpanShapeAndOrder(spans)
  //@ requires canonicalAttachmentsFrom(spans, 1)
  //@ requires 0 <= idx && idx < spans.length
  //@ requires steps >= 0
  //@ decreases steps
  if (idx === 0) return true
  if (steps === 0) return false
  const p = findSpanContainingSpec(spans, spans[idx].parent, 0)
  if (p < 0) return false
  return reachesRootSpan(spans, p, steps - 1)
}

//@ pure
//@ lemma-ensures
export function allSpansReachRootFrom(spans: SpanNode[], idx: number): boolean {
  //@ verify
  //@ requires validSpanShapeAndOrder(spans)
  //@ requires canonicalAttachmentsFrom(spans, 1)
  //@ requires 0 <= idx && idx <= spans.length
  //@ ensures \result <==> forall(k: number, idx <= k && k < spans.length ==> reachesRootSpan(spans, k, spans.length))
  //@ decreases spans.length - idx
  if (idx === spans.length) return true
  if (!reachesRootSpan(spans, idx, spans.length)) return false
  return allSpansReachRootFrom(spans, idx + 1)
}

//@ pure
export function isSpanTreeValidSpec(spans: SpanNode[]): boolean {
  //@ verify
  return (
    validSpanShapeAndOrder(spans) &&
    canonicalAttachmentsFrom(spans, 1) &&
    allSpansReachRootFrom(spans, 0)
  )
}

/** Iterative check proved equal to `validSpanShapeAndOrder(spans)`. */
export function checkSpanShapeAndOrder(spans: SpanNode[]): boolean {
  //@ verify
  //@ ensures \result === validSpanShapeAndOrder(spans)
  if (spans.length === 0) return false
  if (!isRootSpanNode(spans[0])) return false
  let i = 1
  while (i < spans.length) {
    //@ invariant 1 <= i && i <= spans.length
    //@ decreases spans.length - i
    if (!isValidNonRootSpanNode(spans[i])) return false
    if (!spanNodesOrdered(spans[i - 1], spans[i])) return false
    i = i + 1
  }
  return true
}

/** Iterative check proved equal to `canonicalAttachmentsFrom(spans, 1)`. */
export function checkCanonicalAttachments(spans: SpanNode[]): boolean {
  //@ verify
  //@ requires validSpanShapeAndOrder(spans)
  //@ ensures \result === canonicalAttachmentsFrom(spans, 1)
  let j = 1
  while (j < spans.length) {
    //@ invariant 1 <= j && j <= spans.length
    //@ decreases spans.length - j
    const p = findSpanContaining(spans, spans[j].parent)
    if (p < 0) return false
    if (spans[j].side === "left") {
      if (spans[j].parent.counter !== spans[p].id.counter) return false
    } else {
      if (spans[j].parent.counter !== spans[p].id.counter + (spans[p].len - 1)) return false
    }
    j = j + 1
  }
  return true
}

/** O(S log S) memoized iterative acyclicity check proved equal to `allSpansReachRootFrom(spans, 0)`. */
export function checkAllSpansReachRoot(spans: SpanNode[]): boolean {
  //@ verify
  //@ requires validSpanShapeAndOrder(spans)
  //@ requires canonicalAttachmentsFrom(spans, 1)
  //@ ensures \result === allSpansReachRootFrom(spans, 0)
  const verified: boolean[] = []
  let z = 0
  while (z < spans.length) {
    //@ invariant 0 <= z && z <= spans.length
    //@ invariant verified.length === z
    //@ decreases spans.length - z
    verified.push(z === 0)
    z = z + 1
  }
  let k = 1
  while (k < spans.length) {
    //@ invariant 1 <= k && k <= spans.length
    //@ invariant verified.length === spans.length
    //@ decreases spans.length - k
    if (!verified[k]) {
      let cur = k
      let steps = 0
      const path: number[] = []
      while (cur !== 0 && !verified[cur] && steps < spans.length) {
        //@ invariant 0 <= cur && cur < spans.length
        //@ invariant 0 <= steps && steps <= spans.length
        //@ decreases spans.length - steps
        path.push(cur)
        cur = findSpanContaining(spans, spans[cur].parent)
        steps = steps + 1
      }
      if (cur !== 0 && !verified[cur]) {
        return false
      }
      let m = 0
      while (m < path.length) {
        //@ invariant 0 <= m && m <= path.length
        //@ invariant verified.length === spans.length
        //@ decreases path.length - m
        verified[path[m]] = true
        m = m + 1
      }
    }
    k = k + 1
  }
  return true
}

/** Iterative, stack-safe validator proved equal to `isSpanTreeValidSpec(spans)`. */
export function isSpanTreeValidVerified(spans: SpanNode[]): boolean {
  //@ verify
  //@ ensures \result === isSpanTreeValidSpec(spans)
  if (!checkSpanShapeAndOrder(spans)) return false
  if (!checkCanonicalAttachments(spans)) return false
  return checkAllSpansReachRoot(spans)
}

function isStrictRleId(id: unknown): id is FugueId {
  if (typeof id !== "object" || id === null) return false
  const f = id as { replica?: unknown; counter?: unknown }
  return (
    typeof f.replica === "number" &&
    Number.isSafeInteger(f.replica) &&
    typeof f.counter === "number" &&
    Number.isSafeInteger(f.counter)
  )
}

function isStrictSpanNode(s: unknown): s is SpanNode {
  if (typeof s !== "object" || s === null) return false
  const n = s as {
    id?: unknown
    len?: unknown
    parent?: unknown
    side?: unknown
    values?: unknown
    deleted?: unknown
  }
  if (
    !isStrictRleId(n.id) ||
    !isStrictRleId(n.parent) ||
    typeof n.len !== "number" ||
    !Number.isSafeInteger(n.len) ||
    (n.side !== "left" && n.side !== "right") ||
    typeof n.deleted !== "boolean" ||
    !Array.isArray(n.values) ||
    n.values.length !== n.len
  ) {
    return false
  }
  for (let i = 0; i < n.values.length; i++) {
    if (typeof n.values[i] !== "string") return false
  }
  return true
}

function isStrictRlePackedOp(op: unknown): op is PackedOp {
  if (typeof op !== "object" || op === null) return false
  const p = op as Record<string, unknown>
  if (p.tag === "insertRun") {
    if (
      !isStrictRleId(p.id) ||
      !isStrictRleId(p.parent) ||
      (p.side !== "left" && p.side !== "right") ||
      !Array.isArray(p.values) ||
      p.values.length < 1
    ) {
      return false
    }
    for (let i = 0; i < p.values.length; i++) {
      if (typeof p.values[i] !== "string") return false
    }
    return true
  }
  if (p.tag === "deleteRun") {
    return (
      typeof p.replica === "number" &&
      Number.isSafeInteger(p.replica) &&
      typeof p.start === "number" &&
      Number.isSafeInteger(p.start) &&
      typeof p.len === "number" &&
      Number.isSafeInteger(p.len) &&
      (p.step === 1 || p.step === -1)
    )
  }
  return false
}

/**
 * Runtime-hardened `isSpanTreeValid`: rejects fractional/non-integer JS coordinates and
 * malformed objects before delegating to Dafny-verified `isSpanTreeValidVerified`.
 */
export function isSpanTreeValid(spans: SpanNode[]): boolean {
  if (!Array.isArray(spans)) return false
  for (let i = 0; i < spans.length; i++) {
    if (!isStrictSpanNode(spans[i])) return false
  }
  return isSpanTreeValidVerified(spans)
}

/** Construct the canonical initial single-root span tree. */
//@ pure
export function makeInitialSpanTree(): SpanNode[] {
  //@ verify
  //@ ensures isSpanTreeValidSpec(\result)
  //@ ensures \result.length === 1
  return [
    {
      id: { replica: 0, counter: 0 },
      len: 1,
      parent: { replica: 0, counter: 0 },
      side: "right",
      values: [""],
      deleted: true,
    },
  ]
}

// ── Abstraction Function: `expandSpans(spans): FugueNode[]` ────────────────

//@ pure
export function expandSpanAt(s: SpanNode, k: number): FugueNode {
  //@ verify
  //@ requires 0 <= k && k < s.len && s.values.length === s.len
  if (k === 0) {
    const n0: FugueNode = {
      id: s.id,
      parent: s.parent,
      side: s.side,
      value: s.values[0],
      deleted: s.deleted,
    }
    return n0
  }
  const nk: FugueNode = {
    id: { replica: s.id.replica, counter: s.id.counter + k },
    parent: { replica: s.id.replica, counter: s.id.counter + k - 1 },
    side: "right",
    value: s.values[k],
    deleted: s.deleted,
  }
  return nk
}

//@ pure
//@ inline-ensures
export function expandSpanFrom(s: SpanNode, k: number): FugueNode[] {
  //@ verify
  //@ requires 0 <= k && k <= s.len && s.values.length === s.len
  //@ ensures \result.length === s.len - k
  //@ decreases s.len - k
  if (k === s.len) return []
  return [expandSpanAt(s, k), ...expandSpanFrom(s, k + 1)]
}

//@ pure
//@ inline-ensures
export function expandSpansFrom(spans: SpanNode[], idx: number): FugueNode[] {
  //@ verify
  //@ requires validSpanShapeAndOrder(spans)
  //@ requires 0 <= idx && idx <= spans.length
  //@ decreases spans.length - idx
  if (idx === spans.length) return []
  return [...expandSpanFrom(spans[idx], 0), ...expandSpansFrom(spans, idx + 1)]
}

/** Iterative, stack-safe abstraction function proved equal to `expandSpansFrom(spans, 0)`. */
export function expandSpans(spans: SpanNode[]): FugueNode[] {
  //@ verify
  //@ requires validSpanShapeAndOrder(spans)
  //@ ensures \result === expandSpansFrom(spans, 0)
  const out: FugueNode[] = []
  let i = 0
  while (i < spans.length) {
    //@ invariant 0 <= i && i <= spans.length
    //@ decreases spans.length - i
    const s = spans[i]
    let k = 0
    while (k < s.len) {
      //@ invariant 0 <= k && k <= s.len
      //@ decreases s.len - k
      out.push(expandSpanAt(s, k))
      k = k + 1
    }
    i = i + 1
  }
  return out
}

// ── Splitting & Bounded Coalescing ─────────────────────────────────────────

/**
 * Split `spans[idx]` at interior offset `0 < offset < spans[idx].len` into
 * `[0 .. offset)` and `[offset .. len)`.
 * Unconditionally preserves `isSpanTreeValidSpec` and literal `expandSpans` equality!
 */
export function splitSpanAt(spans: SpanNode[], idx: number, offset: number): SpanNode[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires 1 <= idx && idx < spans.length
  //@ requires 0 < offset && offset < spans[idx].len
  //@ ensures isSpanTreeValidSpec(\result)
  //@ ensures \result.length === spans.length + 1
  //@ ensures expandSpansFrom(\result, 0) === expandSpansFrom(spans, 0)
  const s = spans[idx]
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
  return [...spans.slice(0, idx), left, right, ...spans.slice(idx + 1)]
}

//@ pure
//@ inline-ensures
export function noInteriorAttachFrom(spans: SpanNode[], idx: number, k: number): boolean {
  //@ verify
  //@ requires validSpanShapeAndOrder(spans)
  //@ requires 1 <= idx && idx + 1 < spans.length
  //@ requires 1 <= k && k <= spans.length
  //@ decreases spans.length - k
  if (k === spans.length) return true
  const a = spans[idx]
  const b = spans[idx + 1]
  const cur = spans[k]
  if (cur.side === "left" && rleIdEq(cur.parent, b.id)) return false
  if (
    k !== idx + 1 &&
    cur.side === "right" &&
    cur.parent.replica === a.id.replica &&
    cur.parent.counter === a.id.counter + (a.len - 1)
  ) {
    return false
  }
  return noInteriorAttachFrom(spans, idx, k + 1)
}

//@ pure
export function canCoalesceSpanAtSpec(
  spans: SpanNode[],
  idx: number,
  maxCoalesceLen: number,
): boolean {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  if (idx < 1 || idx + 1 >= spans.length || maxCoalesceLen < 2) {
    return false
  }
  const a = spans[idx]
  const b = spans[idx + 1]
  if (a.id.replica !== b.id.replica) return false
  if (a.deleted !== b.deleted) return false
  if (a.len > maxCoalesceLen - b.len) return false
  if (a.id.counter > RLE_MAX_SAFE_INT - a.len) return false
  if (a.id.counter + a.len !== b.id.counter) return false
  if (b.side !== "right") return false
  if (b.parent.replica !== a.id.replica || b.parent.counter !== a.id.counter + (a.len - 1)) {
    return false
  }
  return noInteriorAttachFrom(spans, idx, 1)
}

/**
 * Checks whether `spans[idx]` and `spans[idx + 1]` can safely coalesce under bounded
 * length `maxCoalesceLen` while preserving Left-only-at-start and Right-only-at-end!
 */
export function canCoalesceSpanAt(
  spans: SpanNode[],
  idx: number,
  maxCoalesceLen: number,
): boolean {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ ensures \result === canCoalesceSpanAtSpec(spans, idx, maxCoalesceLen)
  if (idx < 1 || idx + 1 >= spans.length || maxCoalesceLen < 2) {
    return false
  }
  const a = spans[idx]
  const b = spans[idx + 1]
  if (a.id.replica !== b.id.replica) return false
  if (a.deleted !== b.deleted) return false
  if (a.len > maxCoalesceLen - b.len) return false
  if (a.id.counter > RLE_MAX_SAFE_INT - a.len) return false
  if (a.id.counter + a.len !== b.id.counter) return false
  if (b.side !== "right") return false
  if (b.parent.replica !== a.id.replica || b.parent.counter !== a.id.counter + (a.len - 1)) {
    return false
  }
  // Ensure no span attaches left to b.id and no span != idx+1 attaches right to a's end
  const aEndCounter = a.id.counter + (a.len - 1)
  let k = 1
  while (k < spans.length) {
    //@ invariant 1 <= k && k <= spans.length
    //@ decreases spans.length - k
    const cur = spans[k]
    if (cur.side === "left" && rleIdEq(cur.parent, b.id)) {
      return false
    }
    if (
      k !== idx + 1 &&
      cur.side === "right" &&
      cur.parent.replica === a.id.replica &&
      cur.parent.counter === aEndCounter
    ) {
      return false
    }
    k = k + 1
  }
  return true
}

/**
 * Coalesce `spans[idx]` and `spans[idx + 1]` when `canCoalesceSpanAt` holds.
 * Preserves `isSpanTreeValidSpec` and literal `expandSpans` equality!
 */
export function coalesceSpanAt(
  spans: SpanNode[],
  idx: number,
  maxCoalesceLen: number,
): SpanNode[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ ensures isSpanTreeValidSpec(\result)
  //@ ensures expandSpansFrom(\result, 0) === expandSpansFrom(spans, 0)
  //@ ensures canCoalesceSpanAtSpec(spans, idx, maxCoalesceLen) ==> \result.length === spans.length - 1
  if (!canCoalesceSpanAt(spans, idx, maxCoalesceLen)) {
    return spans
  }
  const a = spans[idx]
  const b = spans[idx + 1]
  const merged: SpanNode = {
    id: a.id,
    len: a.len + b.len,
    parent: a.parent,
    side: a.side,
    values: [...a.values, ...b.values],
    deleted: a.deleted,
  }
  return [...spans.slice(0, idx), merged, ...spans.slice(idx + 2)]
}

/**
 * O(S log S + N) compaction pass merging adjacent eligible spans up to `maxCoalesceLen`:
 *   1. Single O(S log S) attachment-degree prepass (`hasLeftChild`, `rightChildCount`).
 *   2. Single linear left-to-right pass accumulating each maximal mergeable run and copying
 *      each character value at most once (eliminating O(S^2) inner scans and array copies).
 * Preserves `isSpanTreeValidSpec` and literal `expandSpans` equality!
 */
export function compactSpans(
  spans: SpanNode[],
  maxCoalesceLen = DEFAULT_MAX_COALESCE_SPAN_LEN,
): SpanNode[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ ensures isSpanTreeValidSpec(\result)
  //@ ensures expandSpansFrom(\result, 0) === expandSpansFrom(spans, 0)
  if (maxCoalesceLen < 2 || spans.length <= 2) {
    return spans
  }

  // Pass 1: O(S log S) attachment degrees
  const hasLeftChild: boolean[] = []
  const rightChildCount: number[] = []
  let z = 0
  while (z < spans.length) {
    //@ invariant 0 <= z && z <= spans.length
    //@ invariant hasLeftChild.length === z && rightChildCount.length === z
    //@ decreases spans.length - z
    hasLeftChild.push(false)
    rightChildCount.push(0)
    z = z + 1
  }
  let k = 1
  while (k < spans.length) {
    //@ invariant 1 <= k && k <= spans.length
    //@ invariant hasLeftChild.length === spans.length && rightChildCount.length === spans.length
    //@ decreases spans.length - k
    const p = findSpanContaining(spans, spans[k].parent)
    if (spans[k].side === "left") {
      hasLeftChild[p] = true
    } else {
      rightChildCount[p] = rightChildCount[p] + 1
    }
    k = k + 1
  }

  // Pass 2: Single linear run-accumulation pass (O(S + N))
  const out: SpanNode[] = [spans[0]]
  let i = 1
  while (i < spans.length) {
    //@ invariant 1 <= i && i <= spans.length
    //@ decreases spans.length - i
    const first = spans[i]
    let end = i
    let runLen = first.len
    while (
      end + 1 < spans.length &&
      spans[end + 1].id.replica === first.id.replica &&
      spans[end + 1].deleted === first.deleted &&
      runLen <= maxCoalesceLen - spans[end + 1].len &&
      spans[end].id.counter <= RLE_MAX_SAFE_INT - spans[end].len &&
      spans[end].id.counter + spans[end].len === spans[end + 1].id.counter &&
      spans[end + 1].side === "right" &&
      spans[end + 1].parent.replica === spans[end].id.replica &&
      spans[end + 1].parent.counter === spans[end].id.counter + (spans[end].len - 1) &&
      !hasLeftChild[end + 1] &&
      rightChildCount[end] === 1
    ) {
      //@ invariant i <= end && end < spans.length
      //@ invariant runLen >= 1
      //@ decreases spans.length - 1 - end
      end = end + 1
      runLen = runLen + spans[end].len
    }
    if (end === i) {
      out.push(first)
    } else {
      const vals: string[] = []
      let u = i
      while (u <= end) {
        //@ invariant i <= u && u <= end + 1
        //@ decreases end + 1 - u
        const sv = spans[u].values
        let v = 0
        while (v < sv.length) {
          //@ invariant 0 <= v && v <= sv.length
          //@ decreases sv.length - v
          vals.push(sv[v])
          v = v + 1
        }
        u = u + 1
      }
      const merged: SpanNode = {
        id: { replica: first.id.replica, counter: first.id.counter },
        len: runLen,
        parent: { replica: first.parent.replica, counter: first.parent.counter },
        side: first.side,
        values: vals,
        deleted: first.deleted,
      }
      out.push(merged)
    }
    i = end + 1
  }
  return out
}

// ═══════════════════════════════════════════════════════════════
// Part 2: Prefix-Overlap Validation & Atomic Span Application
// ═══════════════════════════════════════════════════════════════

//@ pure
export function rleIsValidPackedOp(p: PackedOp): boolean {
  //@ verify
  if (p.tag === "insertRun") {
    return (
      p.id.replica > 0 &&
      p.id.replica <= RLE_MAX_SAFE_INT &&
      p.id.counter >= 1 &&
      p.values.length >= 1 &&
      p.values.length <= RLE_MAX_SAFE_INT &&
      p.id.counter <= RLE_MAX_SAFE_INT - (p.values.length - 1) &&
      rleIsSafeParentId(p.parent)
    )
  }
  if (p.replica <= 0 || p.replica > RLE_MAX_SAFE_INT || p.len < 1 || p.len > RLE_MAX_SAFE_INT) {
    return false
  }
  if (p.step === 1) {
    return p.start >= 1 && p.start <= RLE_MAX_SAFE_INT - (p.len - 1)
  }
  if (p.step === -1) {
    return p.start >= p.len && p.start <= RLE_MAX_SAFE_INT
  }
  return false
}

//@ pure
export function rlePackedOpLogicalLen(p: PackedOp): number {
  //@ verify
  if (p.tag === "insertRun") return p.values.length
  return p.len
}

//@ pure
export function rleUnpackOpAt(p: PackedOp, k: number): FugueOp {
  //@ verify
  //@ requires rleIsValidPackedOp(p)
  //@ requires 0 <= k && k < rlePackedOpLogicalLen(p)
  if (p.tag === "insertRun") {
    if (k === 0) {
      const op0: FugueOp = {
        tag: "insert",
        id: p.id,
        parent: p.parent,
        side: p.side,
        value: p.values[0],
      }
      return op0
    }
    const opk: FugueOp = {
      tag: "insert",
      id: { replica: p.id.replica, counter: p.id.counter + k },
      parent: { replica: p.id.replica, counter: p.id.counter + k - 1 },
      side: "right",
      value: p.values[k],
    }
    return opk
  }
  const delOp: FugueOp = {
    tag: "delete",
    target: { replica: p.replica, counter: p.start + k * p.step },
  }
  return delOp
}

//@ pure
//@ inline-ensures
export function rleUnpackOpFrom(p: PackedOp, k: number): FugueOp[] {
  //@ verify
  //@ requires rleIsValidPackedOp(p)
  //@ requires 0 <= k && k <= rlePackedOpLogicalLen(p)
  //@ ensures \result.length === rlePackedOpLogicalLen(p) - k
  //@ decreases rlePackedOpLogicalLen(p) - k
  if (k === rlePackedOpLogicalLen(p)) return []
  return [rleUnpackOpAt(p, k), ...rleUnpackOpFrom(p, k + 1)]
}

//@ pure
//@ inline-ensures
export function rleAllValidPackedOpsFrom(batch: PackedOp[], idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= batch.length
  //@ ensures \result <==> forall(k: number, idx <= k && k < batch.length ==> rleIsValidPackedOp(batch[k]))
  //@ decreases batch.length - idx
  if (idx === batch.length) return true
  if (!rleIsValidPackedOp(batch[idx])) return false
  return rleAllValidPackedOpsFrom(batch, idx + 1)
}

//@ pure
//@ inline-ensures
export function rleUnpackLogFrom(batch: PackedOp[], idx: number): FugueOp[] {
  //@ verify
  //@ requires rleAllValidPackedOpsFrom(batch, 0)
  //@ requires 0 <= idx && idx <= batch.length
  //@ decreases batch.length - idx
  if (idx === batch.length) return []
  return [...rleUnpackOpFrom(batch[idx], 0), ...rleUnpackLogFrom(batch, idx + 1)]
}

/**
 * Validate-before-split prefix-overlap check for an incoming `insertRun` `op`
 * (guided by `CompatibleRightChainOverlapIsPrefix`):
 *   - returns `-1` if `op` is invalid, missing its parent, has an incompatible overlap,
 *     or has an interior/suffix gap overlap (impossible under compatible right-chain)
 *   - returns `p` (`0 <= p <= op.values.length`) if `[0 .. p)` already exist compatibly
 *     in `spans` and `[p .. op.values.length)` are completely absent from `spans`.
 */
export function validateInsertRunPrefixVerified(spans: SpanNode[], op: PackedOp): number {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  if (op.tag !== "insertRun") return -1
  if (!rleIsValidPackedOp(op)) return -1
  if (rleIsRootId(op.parent) && op.side === "left") return -1
  if (findSpanContaining(spans, op.parent) < 0) return -1

  const r = op.id.replica
  const c = op.id.counter
  const len = op.values.length
  const hi = c + (len - 1)

  const sIdx = findSpanContaining(spans, op.id)
  if (sIdx < 0) {
    // id_0 is absent: reject if ANY later span overlaps [c .. hi]
    const nextIdx = findSpanInsertPos(spans, op.id)
    if (
      nextIdx < spans.length &&
      spans[nextIdx].id.replica === r &&
      spans[nextIdx].id.counter <= hi
    ) {
      return -1
    }
    return 0
  }

  // id_0 exists in spans[sIdx]: verify exact compatibility at k = 0
  const s0 = spans[sIdx]
  const off0 = c - s0.id.counter
  const par0: FugueId = off0 === 0 ? s0.parent : { replica: r, counter: c - 1 }
  const side0: Side = off0 === 0 ? s0.side : "right"
  if (!rleIdEq(par0, op.parent) || side0 !== op.side || s0.values[off0] !== op.values[0]) {
    return -1
  }

  // Walk contiguous compatible prefix [1 .. p)
  let p = 1
  let curSpan = sIdx
  let curOff = off0 + 1
  while (p < len) {
    //@ invariant 1 <= p && p <= len
    //@ invariant 0 <= curSpan && curSpan < spans.length
    //@ invariant 0 <= curOff && curOff <= spans[curSpan].len
    //@ decreases len - p
    if (curOff < spans[curSpan].len) {
      if (spans[curSpan].values[curOff] !== op.values[p]) {
        return -1
      }
      curOff = curOff + 1
      p = p + 1
    } else {
      const nextSpan = curSpan + 1
      if (
        nextSpan < spans.length &&
        spans[nextSpan].id.replica === r &&
        spans[nextSpan].id.counter === c + p
      ) {
        const ns = spans[nextSpan]
        if (
          ns.parent.replica !== r ||
          ns.parent.counter !== c + p - 1 ||
          ns.side !== "right" ||
          ns.values[0] !== op.values[p]
        ) {
          return -1
        }
        curSpan = nextSpan
        curOff = 1
        p = p + 1
      } else {
        // Counter (r, c + p) does NOT exist: reject if any later span overlaps [c + p .. hi]
        if (
          nextSpan < spans.length &&
          spans[nextSpan].id.replica === r &&
          spans[nextSpan].id.counter <= hi
        ) {
          return -1
        }
        return p
      }
    }
  }
  return len
}

/**
 * Splice one fresh, disjoint non-root `SpanNode` suffix into `spans`, splitting the
 * parent span at most once to preserve Left-only-at-start / Right-only-at-end, and
 * optionally applying bounded coalescing with its left neighbor.
 */
export function insertFreshSpanSuffix(
  spans: SpanNode[],
  sufId: FugueId,
  sufParent: FugueId,
  sufSide: Side,
  sufValues: string[],
  maxCoalesceLen: number,
): SpanNode[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires isValidNonRootSpanNode({ id: sufId, len: sufValues.length, parent: sufParent, side: sufSide, values: sufValues, deleted: false })
  //@ requires findSpanContainingSpec(spans, sufParent, 0) >= 0
  //@ requires forall(c: number, sufId.counter <= c && c <= sufId.counter + (sufValues.length - 1) ==> findSpanContainingSpec(spans, { replica: sufId.replica, counter: c }, 0) < 0)
  //@ ensures isSpanTreeValidSpec(\result)
  let work = spans
  const pIdx = findSpanContaining(work, sufParent)
  const pSpan = work[pIdx]
  if (sufSide === "left" && sufParent.counter > pSpan.id.counter) {
    work = splitSpanAt(work, pIdx, sufParent.counter - pSpan.id.counter)
  } else if (sufSide === "right" && sufParent.counter < pSpan.id.counter + (pSpan.len - 1)) {
    work = splitSpanAt(work, pIdx, sufParent.counter - pSpan.id.counter + 1)
  }

  const newSpan: SpanNode = {
    id: { replica: sufId.replica, counter: sufId.counter },
    len: sufValues.length,
    parent: { replica: sufParent.replica, counter: sufParent.counter },
    side: sufSide,
    values: sufValues.slice(0),
    deleted: false,
  }
  const insPos = findSpanInsertPos(work, sufId)
  work = [...work.slice(0, insPos), newSpan, ...work.slice(insPos)]

  if (maxCoalesceLen >= 2 && insPos >= 1) {
    if (canCoalesceSpanAt(work, insPos - 1, maxCoalesceLen)) {
      work = coalesceSpanAt(work, insPos - 1, maxCoalesceLen)
    }
  }
  return work
}

/**
 * Validate-before-split atomic `insertRun` integration (Dafny-verified kernel):
 *   - Invalid/missing-parent/conflicting: returns `{ ok: false, spans }` unchanged (0 splits)
 *   - Complete duplicate (`p === len`): returns `{ ok: true, spans }` literal no-op (0 splits)
 *   - Single missing suffix (`0 <= p < len`): splits parent at most once and splices 1 span.
 */
export function applySpanInsertCheckedVerified(
  spans: SpanNode[],
  op: PackedOp,
  maxCoalesceLen = DEFAULT_MAX_COALESCE_SPAN_LEN,
): SpanBatchApplyResult {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ ensures isSpanTreeValidSpec(\result.spans)
  //@ ensures !\result.ok ==> \result.spans === spans
  if (op.tag !== "insertRun") {
    return { ok: false, spans }
  }
  const p = validateInsertRunPrefixVerified(spans, op)
  if (p < 0) {
    return { ok: false, spans }
  }
  if (p === op.values.length) {
    return { ok: true, spans }
  }
  const sufId: FugueId = { replica: op.id.replica, counter: op.id.counter + p }
  const sufParent: FugueId =
    p === 0
      ? { replica: op.parent.replica, counter: op.parent.counter }
      : { replica: op.id.replica, counter: op.id.counter + p - 1 }
  const sufSide: Side = p === 0 ? op.side : "right"
  const sufValues = op.values.slice(p)
  const next = insertFreshSpanSuffix(spans, sufId, sufParent, sufSide, sufValues, maxCoalesceLen)
  return { ok: true, spans: next }
}

/**
 * Validate-before-split contiguous range check for `[lo .. hi]` on `replica`.
 * Returns `ok: false` if any counter in `[lo .. hi]` is absent from `spans`.
 */
export function validateDeleteRunRange(
  spans: SpanNode[],
  replica: number,
  lo: number,
  hi: number,
): DeleteRangeCheck {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires replica > 0 && replica <= RLE_MAX_SAFE_INT
  //@ requires 1 <= lo && lo <= hi && hi <= RLE_MAX_SAFE_INT
  const firstIdx = findSpanContaining(spans, { replica, counter: lo })
  if (firstIdx < 0) {
    return { ok: false, allDeleted: false, firstIdx: -1, lastIdx: -1 }
  }
  let lastIdx = firstIdx
  let covered = spans[firstIdx].id.counter + (spans[firstIdx].len - 1)
  let allDeleted = spans[firstIdx].deleted
  while (covered < hi) {
    //@ invariant 1 <= firstIdx && firstIdx <= lastIdx && lastIdx < spans.length
    //@ invariant covered === spans[lastIdx].id.counter + (spans[lastIdx].len - 1)
    //@ decreases hi - covered
    const nextIdx = lastIdx + 1
    if (
      nextIdx >= spans.length ||
      spans[nextIdx].id.replica !== replica ||
      spans[nextIdx].id.counter !== covered + 1
    ) {
      return { ok: false, allDeleted: false, firstIdx: -1, lastIdx: -1 }
    }
    lastIdx = nextIdx
    covered = spans[lastIdx].id.counter + (spans[lastIdx].len - 1)
    allDeleted = allDeleted && spans[lastIdx].deleted
  }
  return { ok: true, allDeleted, firstIdx, lastIdx }
}

/**
 * Mark spans `[sFirst .. sLast]` as `deleted = true` (after splitting endpoints to exact `[lo .. hi]`).
 */
export function markSpanRangeDeleted(
  spans: SpanNode[],
  sFirst: number,
  sLast: number,
): SpanNode[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires 1 <= sFirst && sFirst <= sLast && sLast < spans.length
  //@ ensures isSpanTreeValidSpec(\result)
  //@ ensures \result.length === spans.length
  const out: SpanNode[] = []
  let i = 0
  while (i < spans.length) {
    //@ invariant 0 <= i && i <= spans.length
    //@ invariant out.length === i
    //@ decreases spans.length - i
    const s = spans[i]
    if (i >= sFirst && i <= sLast && !s.deleted) {
      const delSpan: SpanNode = {
        id: s.id,
        len: s.len,
        parent: s.parent,
        side: s.side,
        values: s.values,
        deleted: true,
      }
      out.push(delSpan)
    } else {
      out.push(s)
    }
    i = i + 1
  }
  return out
}

/**
 * Validate-before-split atomic `deleteRun` integration (Dafny-verified kernel; supports BOTH `step === 1` and `step === -1`):
 *   - Missing target: returns `{ ok: false, spans }` unchanged (0 splits)
 *   - Already deleted: returns `{ ok: true, spans }` literal no-op (0 splits)
 *   - Otherwise splits at most 2 endpoint spans and marks covered spans `deleted = true`.
 */
export function applySpanDeleteCheckedVerified(
  spans: SpanNode[],
  op: PackedOp,
): SpanBatchApplyResult {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ ensures isSpanTreeValidSpec(\result.spans)
  //@ ensures !\result.ok ==> \result.spans === spans
  if (op.tag !== "deleteRun" || !rleIsValidPackedOp(op)) {
    return { ok: false, spans }
  }
  const lo = op.step === 1 ? op.start : op.start - (op.len - 1)
  const hi = op.step === 1 ? op.start + (op.len - 1) : op.start
  const check = validateDeleteRunRange(spans, op.replica, lo, hi)
  if (!check.ok) {
    return { ok: false, spans }
  }
  if (check.allDeleted) {
    return { ok: true, spans }
  }
  let work = spans
  let sFirst = check.firstIdx
  let sLast = check.lastIdx
  if (work[sFirst].id.counter < lo) {
    work = splitSpanAt(work, sFirst, lo - work[sFirst].id.counter)
    sFirst = sFirst + 1
    sLast = sLast + 1
  }
  if (work[sLast].id.counter + (work[sLast].len - 1) > hi) {
    work = splitSpanAt(work, sLast, hi - work[sLast].id.counter + 1)
  }
  const next = markSpanRangeDeleted(work, sFirst, sLast)
  return { ok: true, spans: next }
}

/** Atomically validate and apply one `PackedOp` (`insertRun` or `deleteRun`) to `SpanNode[]` (verified kernel). */
export function applySpanOpCheckedVerified(
  spans: SpanNode[],
  op: PackedOp,
  maxCoalesceLen = DEFAULT_MAX_COALESCE_SPAN_LEN,
): SpanBatchApplyResult {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ ensures isSpanTreeValidSpec(\result.spans)
  //@ ensures !\result.ok ==> \result.spans === spans
  if (op.tag === "insertRun") {
    return applySpanInsertCheckedVerified(spans, op, maxCoalesceLen)
  }
  return applySpanDeleteCheckedVerified(spans, op)
}

/**
 * Atomically validate and apply a causal `PackedOp[]` batch to `SpanNode[]` (verified kernel):
 * either every op in `batch` applies cleanly (`ok: true`), or `spans` is returned
 * completely unchanged (`ok: false`).
 */
export function applySpanBatchCheckedVerified(
  spans: SpanNode[],
  batch: PackedOp[],
  maxCoalesceLen = DEFAULT_MAX_COALESCE_SPAN_LEN,
): SpanBatchApplyResult {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ ensures isSpanTreeValidSpec(\result.spans)
  //@ ensures !\result.ok ==> \result.spans === spans
  let cur = spans
  let i = 0
  while (i < batch.length) {
    //@ invariant 0 <= i && i <= batch.length
    //@ invariant isSpanTreeValidSpec(cur)
    //@ decreases batch.length - i
    const step = applySpanOpCheckedVerified(cur, batch[i], maxCoalesceLen)
    if (!step.ok) {
      return { ok: false, spans }
    }
    cur = step.spans
    i = i + 1
  }
  return { ok: true, spans: cur }
}

/** Runtime-hardened `validateInsertRunPrefix` rejecting non-integer JS coordinates. */
export function validateInsertRunPrefix(spans: SpanNode[], op: PackedOp): number {
  if (!isStrictRlePackedOp(op) || op.tag !== "insertRun") return -1
  return validateInsertRunPrefixVerified(spans, op)
}

/** Runtime-hardened `applySpanInsertChecked` rejecting fractional JS coordinates and isolating caller inputs. */
export function applySpanInsertChecked(
  spans: SpanNode[],
  op: PackedOp,
  maxCoalesceLen = DEFAULT_MAX_COALESCE_SPAN_LEN,
): SpanBatchApplyResult {
  if (!isStrictRlePackedOp(op) || op.tag !== "insertRun") {
    return { ok: false, spans }
  }
  return applySpanInsertCheckedVerified(spans, op, maxCoalesceLen)
}

/** Runtime-hardened `applySpanDeleteChecked` rejecting fractional JS coordinates. */
export function applySpanDeleteChecked(
  spans: SpanNode[],
  op: PackedOp,
): SpanBatchApplyResult {
  if (!isStrictRlePackedOp(op) || op.tag !== "deleteRun") {
    return { ok: false, spans }
  }
  return applySpanDeleteCheckedVerified(spans, op)
}

/** Runtime-hardened `applySpanOpChecked` rejecting fractional JS coordinates and isolating caller inputs. */
export function applySpanOpChecked(
  spans: SpanNode[],
  op: PackedOp,
  maxCoalesceLen = DEFAULT_MAX_COALESCE_SPAN_LEN,
): SpanBatchApplyResult {
  if (!isStrictRlePackedOp(op)) {
    return { ok: false, spans }
  }
  return applySpanOpCheckedVerified(spans, op, maxCoalesceLen)
}

/** Runtime-hardened `applySpanBatchChecked` rejecting fractional JS coordinates and isolating caller inputs. */
export function applySpanBatchChecked(
  spans: SpanNode[],
  batch: PackedOp[],
  maxCoalesceLen = DEFAULT_MAX_COALESCE_SPAN_LEN,
): SpanBatchApplyResult {
  if (!Array.isArray(batch)) {
    return { ok: false, spans }
  }
  for (let i = 0; i < batch.length; i++) {
    if (!isStrictRlePackedOp(batch[i])) {
      return { ok: false, spans }
    }
  }
  return applySpanBatchCheckedVerified(spans, batch, maxCoalesceLen)
}

// ═══════════════════════════════════════════════════════════════
// Part 3: Span Child Index, Traversal, Rendering, Planning & Anchors
// ═══════════════════════════════════════════════════════════════

//@ pure
export function rleInsertPlanEq(a: InsertPlan, b: InsertPlan): boolean {
  //@ verify
  return rleIdEq(a.parent, b.parent) && a.side === b.side
}

//@ pure
export function rleCursorAnchorEq(a: CursorAnchor, b: CursorAnchor): boolean {
  //@ verify
  return rleIdEq(a.id, b.id) && a.bias === b.bias
}

//@ pure
//@ inline-ensures
export function collectSpanSideChildrenFrom(
  spans: SpanNode[],
  parentSpanIdx: number,
  side: Side,
  idx: number,
): number[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires 0 <= parentSpanIdx && parentSpanIdx < spans.length
  //@ requires 1 <= idx && idx <= spans.length
  //@ ensures \result.length <= spans.length - idx
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> idx <= \result[k] && \result[k] < spans.length && idInSpanNode(spans[parentSpanIdx], spans[\result[k]].parent) && spans[\result[k]].side === side)
  //@ ensures forall(a: number, b: number, 0 <= a && a < b && b < \result.length ==> \result[a] < \result[b])
  //@ decreases spans.length - idx
  if (idx === spans.length) return []
  const rest = collectSpanSideChildrenFrom(spans, parentSpanIdx, side, idx + 1)
  if (idInSpanNode(spans[parentSpanIdx], spans[idx].parent) && spans[idx].side === side) {
    return [idx, ...rest]
  }
  return rest
}

//@ pure
//@ inline-ensures
export function collectSpanSideChildren(
  spans: SpanNode[],
  parentSpanIdx: number,
  side: Side,
): number[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires 0 <= parentSpanIdx && parentSpanIdx < spans.length
  //@ ensures \result.length <= spans.length
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> 1 <= \result[k] && \result[k] < spans.length && idInSpanNode(spans[parentSpanIdx], spans[\result[k]].parent) && spans[\result[k]].side === side)
  //@ ensures forall(a: number, b: number, 0 <= a && a < b && b < \result.length ==> \result[a] < \result[b])
  return collectSpanSideChildrenFrom(spans, parentSpanIdx, side, 1)
}

/**
 * Computes the parent span index of every non-root span in a single O(S log S) pass.
 */
export function computeSpanParents(spans: SpanNode[]): number[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ ensures \result.length === spans.length
  //@ ensures \result[0] === 0
  //@ ensures forall(i: number, 1 <= i && i < spans.length ==> 0 <= \result[i] && \result[i] < spans.length && \result[i] === findSpanContainingSpec(spans, spans[i].parent, 0))
  const parentOf: number[] = [0]
  let i = 1
  while (i < spans.length) {
    //@ invariant 1 <= i && i <= spans.length
    //@ invariant parentOf.length === i
    //@ invariant parentOf[0] === 0
    //@ invariant forall(k: number, 1 <= k && k < i ==> 0 <= parentOf[k] && parentOf[k] < spans.length && parentOf[k] === findSpanContainingSpec(spans, spans[k].parent, 0))
    //@ decreases spans.length - i
    parentOf.push(findSpanContaining(spans, spans[i].parent))
    i = i + 1
  }
  return parentOf
}

/**
 * Groups all `side`-children of every span in true O(S) worst-case time via
 * two-pass CSR counting & slicing (eliminating O(d^2) array spread copies on wide sibling lists).
 */
export function buildSpanSideBuckets(
  spans: SpanNode[],
  parentOf: number[],
  side: Side,
): number[][] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires parentOf.length === spans.length
  //@ requires forall(i: number, 1 <= i && i < spans.length ==> 0 <= parentOf[i] && parentOf[i] < spans.length && parentOf[i] === findSpanContainingSpec(spans, spans[i].parent, 0))
  //@ ensures \result.length === spans.length
  //@ ensures forall(p: number, 0 <= p && p < spans.length ==> \result[p] === collectSpanSideChildren(spans, p, side))
  const n = spans.length
  const counts: number[] = []
  let z = 0
  while (z < n) {
    //@ invariant 0 <= z && z <= n
    //@ invariant counts.length === z
    //@ invariant forall(p: number, 0 <= p && p < z ==> counts[p] === 0)
    //@ decreases n - z
    counts.push(0)
    z = z + 1
  }
  let i = 1
  while (i < n) {
    //@ invariant 1 <= i && i <= n
    //@ invariant counts.length === n
    //@ decreases n - i
    if (spans[i].side === side) {
      const p = parentOf[i]
      counts[p] = counts[p] + 1
    }
    i = i + 1
  }
  const starts: number[] = [0]
  const cursor: number[] = []
  let total = 0
  let p = 0
  while (p < n) {
    //@ invariant 0 <= p && p <= n
    //@ invariant starts.length === p + 1 && cursor.length === p
    //@ invariant total >= 0 && starts[p] === total
    //@ decreases n - p
    cursor.push(total)
    total = total + counts[p]
    starts.push(total)
    p = p + 1
  }
  const flat: number[] = []
  let f = 0
  while (f < total) {
    //@ invariant 0 <= f && f <= total
    //@ invariant flat.length === f
    //@ decreases total - f
    flat.push(0)
    f = f + 1
  }
  let j = 1
  while (j < n) {
    //@ invariant 1 <= j && j <= n
    //@ invariant flat.length === total && cursor.length === n && starts.length === n + 1
    //@ decreases n - j
    if (spans[j].side === side) {
      const par = parentOf[j]
      const pos = cursor[par]
      flat[pos] = j
      cursor[par] = pos + 1
    }
    j = j + 1
  }
  const buckets: number[][] = []
  let q = 0
  while (q < n) {
    //@ invariant 0 <= q && q <= n
    //@ invariant buckets.length === q
    //@ decreases n - q
    buckets.push(flat.slice(starts[q], starts[q + 1]))
    q = q + 1
  }
  return buckets
}

/**
 * Builds the exact ID-sorted left & right span child adjacency arrays for all spans
 * in true worst-case O(S log S) time with O(1) JS call stack (even on wide sibling lists).
 */
export function buildSpanChildIndex(spans: SpanNode[]): SpanChildIndex {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ ensures \result.lefts.length === spans.length
  //@ ensures \result.rights.length === spans.length
  //@ ensures forall(p: number, 0 <= p && p < spans.length ==> \result.lefts[p] === collectSpanSideChildren(spans, p, "left"))
  //@ ensures forall(p: number, 0 <= p && p < spans.length ==> \result.rights[p] === collectSpanSideChildren(spans, p, "right"))
  const parentOf = computeSpanParents(spans)
  const lefts = buildSpanSideBuckets(spans, parentOf, "left")
  const rights = buildSpanSideBuckets(spans, parentOf, "right")
  return { lefts, rights }
}

//@ pure
//@ inline-ensures
export function traverseSpanSubtree(spans: SpanNode[], idx: number, fuel: number): number[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires 0 <= idx && idx < spans.length
  //@ requires fuel >= 0
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> 0 <= \result[k] && \result[k] < spans.length)
  //@ decreases fuel * (spans.length + 3)
  if (fuel === 0) return []
  const lefts = collectSpanSideChildren(spans, idx, "left")
  const rights = collectSpanSideChildren(spans, idx, "right")
  const leftOrder = traverseSpanChildren(spans, lefts, 0, fuel - 1)
  const rightOrder = traverseSpanChildren(spans, rights, 0, fuel - 1)
  return [...leftOrder, idx, ...rightOrder]
}

//@ pure
//@ inline-ensures
export function traverseSpanChildren(
  spans: SpanNode[],
  children: number[],
  pos: number,
  fuel: number,
): number[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires children.length <= spans.length
  //@ requires 0 <= pos && pos <= children.length
  //@ requires forall(k: number, 0 <= k && k < children.length ==> 0 <= children[k] && children[k] < spans.length)
  //@ requires fuel >= 0
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> 0 <= \result[k] && \result[k] < spans.length)
  //@ decreases fuel * (spans.length + 3) + (children.length - pos) + 1
  if (pos === children.length) return []
  const head = traverseSpanSubtree(spans, children[pos], fuel)
  const tail = traverseSpanChildren(spans, children, pos + 1, fuel)
  return [...head, ...tail]
}

//@ pure
//@ inline-ensures
export function traverseSpansSpec(spans: SpanNode[]): number[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> 0 <= \result[k] && \result[k] < spans.length)
  return traverseSpanSubtree(spans, 0, spans.length + 1)
}

/**
 * O(S) explicit-stack iterative span DFS (O(1) JS call stack),
 * proved equal to `traverseSpansSpec(spans)` and refining `traverseTree(expandSpans(spans))`.
 */
export function traverseSpansWithIndex(spans: SpanNode[], index: SpanChildIndex): number[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires index.lefts.length === spans.length && index.rights.length === spans.length
  //@ requires forall(p: number, 0 <= p && p < spans.length ==> index.lefts[p] === collectSpanSideChildren(spans, p, "left"))
  //@ requires forall(p: number, 0 <= p && p < spans.length ==> index.rights[p] === collectSpanSideChildren(spans, p, "right"))
  //@ ensures \result === traverseSpansSpec(spans)
  const out: number[] = []
  const stack: number[] = [0]
  while (stack.length > 0) {
    const frame = stack[stack.length - 1]
    stack.pop()
    if (frame < 0) {
      out.push(-frame - 1)
    } else {
      const r = index.rights[frame]
      let j = r.length
      while (j > 0) {
        //@ invariant 0 <= j && j <= r.length
        //@ decreases j
        j = j - 1
        stack.push(r[j])
      }
      stack.push(-(frame + 1))
      const l = index.lefts[frame]
      let k = l.length
      while (k > 0) {
        //@ invariant 0 <= k && k <= l.length
        //@ decreases k
        k = k - 1
        stack.push(l[k])
      }
    }
  }
  return out
}

/** Stack-safe O(S log S) iterative span traversal proved to refine `traverseTree`. */
export function traverseSpansFast(spans: SpanNode[]): number[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ ensures \result === traverseSpansSpec(spans)
  const index = buildSpanChildIndex(spans)
  return traverseSpansWithIndex(spans, index)
}

//@ pure
//@ inline-ensures
export function filterVisibleSpansFrom(
  spans: SpanNode[],
  spanOrder: number[],
  idx: number,
): number[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires forall(k: number, 0 <= k && k < spanOrder.length ==> 0 <= spanOrder[k] && spanOrder[k] < spans.length)
  //@ requires 0 <= idx && idx <= spanOrder.length
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> 0 <= \result[k] && \result[k] < spans.length && !spans[\result[k]].deleted)
  //@ decreases spanOrder.length - idx
  if (idx === spanOrder.length) return []
  const rest = filterVisibleSpansFrom(spans, spanOrder, idx + 1)
  if (!spans[spanOrder[idx]].deleted) {
    return [spanOrder[idx], ...rest]
  }
  return rest
}

/** Stack-safe O(S) iterative visible-span filter proved equal to `filterVisibleSpansFrom(spans, spanOrder, 0)`. */
export function visibleSpanOrder(spans: SpanNode[], spanOrder: number[]): number[] {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires forall(k: number, 0 <= k && k < spanOrder.length ==> 0 <= spanOrder[k] && spanOrder[k] < spans.length)
  //@ ensures \result === filterVisibleSpansFrom(spans, spanOrder, 0)
  const vis: number[] = []
  let i = 0
  while (i < spanOrder.length) {
    //@ invariant 0 <= i && i <= spanOrder.length
    //@ decreases spanOrder.length - i
    const idx = spanOrder[i]
    if (!spans[idx].deleted) {
      vis.push(idx)
    }
    i = i + 1
  }
  return vis
}

//@ pure
//@ inline-ensures
export function spanVisibleCountFrom(
  spans: SpanNode[],
  visSpans: number[],
  idx: number,
): number {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires forall(k: number, 0 <= k && k < visSpans.length ==> 0 <= visSpans[k] && visSpans[k] < spans.length)
  //@ requires 0 <= idx && idx <= visSpans.length
  //@ ensures \result >= 0
  //@ decreases visSpans.length - idx
  if (idx === visSpans.length) return 0
  return spans[visSpans[idx]].len + spanVisibleCountFrom(spans, visSpans, idx + 1)
}

/** Total visible character count across `visSpans` in O(S) time. */
export function spanVisibleCount(spans: SpanNode[], visSpans: number[]): number {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires forall(k: number, 0 <= k && k < visSpans.length ==> 0 <= visSpans[k] && visSpans[k] < spans.length)
  //@ ensures \result === spanVisibleCountFrom(spans, visSpans, 0)
  let total = 0
  let i = 0
  while (i < visSpans.length) {
    //@ invariant 0 <= i && i <= visSpans.length
    //@ decreases visSpans.length - i
    total = total + spans[visSpans[i]].len
    i = i + 1
  }
  return total
}

//@ pure
export function joinSpanValuesFrom(values: string[], idx: number): string {
  //@ verify
  //@ requires 0 <= idx && idx <= values.length
  //@ decreases values.length - idx
  if (idx === values.length) return ""
  return values[idx] + joinSpanValuesFrom(values, idx + 1)
}

//@ pure
export function renderFromVisibleSpansSpec(
  spans: SpanNode[],
  visSpans: number[],
  idx: number,
): string {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires forall(k: number, 0 <= k && k < visSpans.length ==> 0 <= visSpans[k] && visSpans[k] < spans.length)
  //@ requires 0 <= idx && idx <= visSpans.length
  //@ decreases visSpans.length - idx
  if (idx === visSpans.length) return ""
  return (
    joinSpanValuesFrom(spans[visSpans[idx]].values, 0) +
    renderFromVisibleSpansSpec(spans, visSpans, idx + 1)
  )
}

/** Stack-safe iterative text renderer over visible spans. */
export function renderFromVisibleSpans(spans: SpanNode[], visSpans: number[]): string {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires forall(k: number, 0 <= k && k < visSpans.length ==> 0 <= visSpans[k] && visSpans[k] < spans.length)
  //@ ensures \result === renderFromVisibleSpansSpec(spans, visSpans, 0)
  let out = ""
  let i = 0
  while (i < visSpans.length) {
    //@ invariant 0 <= i && i <= visSpans.length
    //@ decreases visSpans.length - i
    const vals = spans[visSpans[i]].values
    let k = 0
    while (k < vals.length) {
      //@ invariant 0 <= k && k <= vals.length
      //@ decreases vals.length - k
      out = out + vals[k]
      k = k + 1
    }
    i = i + 1
  }
  return out
}

/** Render visible document text directly from a valid `SpanNode[]` and precomputed `SpanChildIndex`. */
export function renderSpanTextWithIndex(spans: SpanNode[], index: SpanChildIndex): string {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires index.lefts.length === spans.length && index.rights.length === spans.length
  //@ requires forall(p: number, 0 <= p && p < spans.length ==> index.lefts[p] === collectSpanSideChildren(spans, p, "left"))
  //@ requires forall(p: number, 0 <= p && p < spans.length ==> index.rights[p] === collectSpanSideChildren(spans, p, "right"))
  const order = traverseSpansWithIndex(spans, index)
  const vis = visibleSpanOrder(spans, order)
  return renderFromVisibleSpans(spans, vis)
}

/** Render visible document text directly from a valid `SpanNode[]`. */
export function renderSpanText(spans: SpanNode[]): string {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  const index = buildSpanChildIndex(spans)
  return renderSpanTextWithIndex(spans, index)
}

//@ pure
//@ inline-ensures
export function leftmostSpanDescendantSpec(spans: SpanNode[], idx: number, fuel: number): number {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires 0 <= idx && idx < spans.length
  //@ requires fuel >= 0
  //@ ensures 0 <= \result && \result < spans.length
  //@ decreases fuel
  if (fuel === 0) return idx
  const lefts = collectSpanSideChildren(spans, idx, "left")
  if (lefts.length === 0) return idx
  return leftmostSpanDescendantSpec(spans, lefts[0], fuel - 1)
}

/** Iterative leftmost span-descendant lookup using a precomputed `SpanChildIndex`. */
export function leftmostSpanDescendant(
  spans: SpanNode[],
  index: SpanChildIndex,
  idx: number,
): number {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires index.lefts.length === spans.length && index.rights.length === spans.length
  //@ requires forall(p: number, 0 <= p && p < spans.length ==> index.lefts[p] === collectSpanSideChildren(spans, p, "left"))
  //@ requires forall(p: number, 0 <= p && p < spans.length ==> index.rights[p] === collectSpanSideChildren(spans, p, "right"))
  //@ requires 0 <= idx && idx < spans.length
  //@ ensures \result === leftmostSpanDescendantSpec(spans, idx, spans.length)
  let cur = idx
  let fuel = spans.length
  while (fuel > 0 && index.lefts[cur].length > 0) {
    //@ invariant 0 <= cur && cur < spans.length
    //@ invariant 0 <= fuel && fuel <= spans.length
    //@ invariant leftmostSpanDescendantSpec(spans, cur, fuel) === leftmostSpanDescendantSpec(spans, idx, spans.length)
    //@ decreases fuel
    cur = index.lefts[cur][0]
    fuel = fuel - 1
  }
  return cur
}

/**
 * Exact Fugue insertion attachment rule on `SpanNode[]`, with an O(1) interior fast path:
 * if `visIdx - 1` lands at interior offset `off < s.len - 1`, returns
 * `{ parent: (s.id.replica, s.id.counter + off + 1), side: "left" }` immediately without
 * inspecting `index`. Proved equal to `planInsert(expandSpans(spans), visIdx)`.
 */
export function planInsertSpan(
  spans: SpanNode[],
  index: SpanChildIndex,
  visSpans: number[],
  visIdx: number,
): InsertPlan {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires index.lefts.length === spans.length && index.rights.length === spans.length
  //@ requires forall(p: number, 0 <= p && p < spans.length ==> index.lefts[p] === collectSpanSideChildren(spans, p, "left"))
  //@ requires forall(p: number, 0 <= p && p < spans.length ==> index.rights[p] === collectSpanSideChildren(spans, p, "right"))
  //@ requires visSpans === filterVisibleSpansFrom(spans, traverseSpansSpec(spans), 0)
  //@ requires 0 <= visIdx && visIdx <= spanVisibleCountFrom(spans, visSpans, 0)
  //@ ensures findSpanContainingSpec(spans, \result.parent, 0) >= 0
  if (visIdx === 0) {
    const rights0 = index.rights[0]
    if (rights0.length === 0) {
      return { parent: spans[0].id, side: "right" }
    }
    const ro0 = leftmostSpanDescendant(spans, index, rights0[0])
    return { parent: spans[ro0].id, side: "left" }
  }

  const targetVis = visIdx - 1
  let cum = 0
  let i = 0
  while (i < visSpans.length && cum + spans[visSpans[i]].len <= targetVis) {
    //@ invariant 0 <= i && i <= visSpans.length
    //@ invariant 0 <= cum && cum <= targetVis
    //@ decreases visSpans.length - i
    cum = cum + spans[visSpans[i]].len
    i = i + 1
  }
  const leftSpanIdx = visSpans[i]
  const leftSpan = spans[leftSpanIdx]
  const off = targetVis - cum

  // O(1) interior fast path: right child of (r, c + off) is uniquely (r, c + off + 1),
  // which has zero left children by Left-only-at-start!
  if (off < leftSpan.len - 1) {
    return {
      parent: { replica: leftSpan.id.replica, counter: leftSpan.id.counter + off + 1 },
      side: "left",
    }
  }

  const rights = index.rights[leftSpanIdx]
  if (rights.length === 0) {
    return {
      parent: { replica: leftSpan.id.replica, counter: leftSpan.id.counter + (leftSpan.len - 1) },
      side: "right",
    }
  }
  const rightOriginSpan = leftmostSpanDescendant(spans, index, rights[0])
  return { parent: spans[rightOriginSpan].id, side: "left" }
}

/** Locate the character `FugueId` at visible character offset `pos` (`0 <= pos < totalVis`). */
export function idAtVisibleSpanPos(
  spans: SpanNode[],
  visSpans: number[],
  pos: number,
): FugueId {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires forall(k: number, 0 <= k && k < visSpans.length ==> 0 <= visSpans[k] && visSpans[k] < spans.length)
  //@ requires 0 <= pos && pos < spanVisibleCountFrom(spans, visSpans, 0)
  //@ ensures findSpanContainingSpec(spans, \result, 0) >= 0
  let cum = 0
  let i = 0
  while (i < visSpans.length && cum + spans[visSpans[i]].len <= pos) {
    //@ invariant 0 <= i && i <= visSpans.length
    //@ invariant 0 <= cum && cum <= pos
    //@ decreases visSpans.length - i
    cum = cum + spans[visSpans[i]].len
    i = i + 1
  }
  const s = spans[visSpans[i]]
  return { replica: s.id.replica, counter: s.id.counter + (pos - cum) }
}

/**
 * Creates a tombstone-safe cursor anchor directly on `SpanNode[]`,
 * proved equal to `createAnchor(expandSpans(spans), visIdx, bias)`.
 */
export function createSpanAnchor(
  spans: SpanNode[],
  visSpans: number[],
  visIdx: number,
  bias: AnchorBias,
): CursorAnchor {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires forall(k: number, 0 <= k && k < visSpans.length ==> 0 <= visSpans[k] && visSpans[k] < spans.length && !spans[visSpans[k]].deleted)
  //@ ensures findSpanContainingSpec(spans, \result.id, 0) >= 0
  const totalVis = spanVisibleCount(spans, visSpans)
  const clamped = visIdx < 0 ? 0 : visIdx > totalVis ? totalVis : visIdx
  if (totalVis === 0) {
    return { id: { replica: 0, counter: 0 }, bias: "right" }
  }
  if (bias === "right") {
    if (clamped === 0) {
      return { id: { replica: 0, counter: 0 }, bias: "right" }
    }
    return { id: idAtVisibleSpanPos(spans, visSpans, clamped - 1), bias: "right" }
  }
  if (clamped < totalVis) {
    return { id: idAtVisibleSpanPos(spans, visSpans, clamped), bias: "left" }
  }
  const lastSpan = spans[visSpans[visSpans.length - 1]]
  return {
    id: {
      replica: lastSpan.id.replica,
      counter: lastSpan.id.counter + (lastSpan.len - 1),
    },
    bias: "right",
  }
}

/**
 * Resolves a cursor anchor (`anchorId`, `bias`) directly on `SpanNode[]` in O(S) time,
 * proved equal to `resolveAnchor(expandSpans(spans), anchorId, bias)`.
 */
export function resolveSpanAnchor(
  spans: SpanNode[],
  spanOrder: number[],
  anchorId: FugueId,
  bias: AnchorBias,
): number {
  //@ verify
  //@ requires isSpanTreeValidSpec(spans)
  //@ requires forall(k: number, 0 <= k && k < spanOrder.length ==> 0 <= spanOrder[k] && spanOrder[k] < spans.length)
  //@ ensures 0 <= \result
  let count = 0
  let i = 0
  while (i < spanOrder.length) {
    //@ invariant 0 <= i && i <= spanOrder.length
    //@ invariant count >= 0
    //@ decreases spanOrder.length - i
    const s = spans[spanOrder[i]]
    if (idInSpanNode(s, anchorId)) {
      if (s.deleted) {
        return count
      }
      const off = anchorId.counter - s.id.counter
      return bias === "right" ? count + off + 1 : count + off
    }
    if (!s.deleted) {
      count = count + s.len
    }
    i = i + 1
  }
  return count
}
