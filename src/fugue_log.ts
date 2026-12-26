//@ backend dafny

/**
 * Verified Operation-Log Compression & Interval Membership (`fugue-lemmascript` v0.3, R1).
 *
 * Pure, overflow-safe, zero-dependency operation-log codec verified directly in Dafny
 * via LemmaScript (`src/fugue_log.dfy` + `proofs/fugue_log_laws.dfy`, zero axioms):
 *   - `PackedOp` (`insertRun` + bidirectional `deleteRun` with `step: 1 | -1`)
 *   - `packLog` / `unpackLog` (`UnpackPackRoundTrip`: `unpackLog(packLog(ops)) == ops`)
 *   - `appendPackedOp` (`AppendPackedOpRefinesConcat`, bounded character-payload copy)
 *   - `compactPackedLog` (`CompactPackedLogPreservesUnpack`)
 *   - `packedLogLogicalLen` (`PackedLogLogicalLenExact`)
 *   - `IdSpan` interval packing & O(log S) binary search membership (`packSortedIdsToSpans`, `isIdInIdSpans`)
 *
 * Connects to the untouched verified core (`src/fugue.ts`) via exact unpacked op sequence
 * identity (`unpackLog(batch)`), transferring `ApplyOpBatchCheckedExact` and
 * `StrongEventualConsistency` without modifying `src/fugue.ts` or `proofs/fugue_laws.dfy`.
 */

import {
  applyOpBatchChecked,
  type BatchApplyResult,
  type DvvEntry,
  type FugueId,
  type FugueNode,
  type FugueOp,
  type Side,
  type VerifiedSyncState,
} from "./fugue.js"

export const MAX_SAFE_INT = 9_007_199_254_740_991
export const DEFAULT_MAX_COALESCE_LEN = 256
export const DEFAULT_MAX_RUN_LEN = 10_000

export interface IdSpan {
  replica: number
  start: number
  len: number
}

export interface VerifiedSpanSyncState {
  /** Strictly replica-sorted contiguous prefix entries (`replica > 0`, `prefix >= 1`). */
  entries: DvvEntry[]
  /** Sorted, disjoint out-of-order integrated intervals above `entries[r].prefix`. */
  dots: IdSpan[]
  /** Sorted, disjoint deleted ID intervals. */
  deleted: IdSpan[]
}

export type PackedOp =
  | {
      tag: "insertRun"
      id: FugueId
      parent: FugueId
      side: Side
      values: string[]
    }
  | {
      tag: "deleteRun"
      replica: number
      start: number
      len: number
      /** +1 for ascending deletes (selection delete), -1 for descending deletes (repeated Backspace). */
      step: number
    }

// ═══════════════════════════════════════════════════════════════
// Part 1: Overflow-Safe Predicates & Interval Membership
// ═══════════════════════════════════════════════════════════════

//@ pure
export function isRootFugueId(id: FugueId): boolean {
  //@ verify
  return id.replica === 0 && id.counter === 0
}

//@ pure
export function isSafePositiveId(id: FugueId): boolean {
  //@ verify
  return (
    id.replica > 0 &&
    id.replica <= MAX_SAFE_INT &&
    id.counter >= 1 &&
    id.counter <= MAX_SAFE_INT
  )
}

//@ pure
export function isSafeParentId(id: FugueId): boolean {
  //@ verify
  return isRootFugueId(id) || isSafePositiveId(id)
}

//@ pure
export function isSafeFugueOp(op: FugueOp): boolean {
  //@ verify
  if (op.tag === "insert") {
    return isSafePositiveId(op.id) && isSafeParentId(op.parent)
  }
  return isSafePositiveId(op.target)
}

//@ pure
export function fugueIdEq(a: FugueId, b: FugueId): boolean {
  //@ verify
  return a.replica === b.replica && a.counter === b.counter
}

//@ pure
export function fugueIdLess(a: FugueId, b: FugueId): boolean {
  //@ verify
  return a.replica < b.replica || (a.replica === b.replica && a.counter < b.counter)
}

//@ pure
export function isValidIdSpan(span: IdSpan): boolean {
  //@ verify
  return (
    span.replica > 0 &&
    span.replica <= MAX_SAFE_INT &&
    span.start >= 1 &&
    span.len >= 1 &&
    span.len <= MAX_SAFE_INT &&
    span.start <= MAX_SAFE_INT - (span.len - 1)
  )
}

//@ pure
export function idInSpan(span: IdSpan, id: FugueId): boolean {
  //@ verify
  return (
    id.replica === span.replica &&
    id.counter >= span.start &&
    id.counter <= span.start + (span.len - 1)
  )
}

//@ pure
export function idSpanLess(a: IdSpan, b: IdSpan): boolean {
  //@ verify
  return (
    a.replica < b.replica ||
    (a.replica === b.replica && a.start + (a.len - 1) < b.start)
  )
}

//@ pure
//@ inline-ensures
export function validSortedIdSpansFrom(spans: IdSpan[], idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= spans.length
  //@ decreases spans.length - idx
  if (idx === spans.length) return true
  if (!isValidIdSpan(spans[idx])) return false
  if (idx + 1 < spans.length) {
    if (!isValidIdSpan(spans[idx + 1])) return false
    if (!idSpanLess(spans[idx], spans[idx + 1])) return false
  }
  return validSortedIdSpansFrom(spans, idx + 1)
}

//@ pure
export function isValidSortedIdSpansSpec(spans: IdSpan[]): boolean {
  //@ verify
  return validSortedIdSpansFrom(spans, 0)
}

/** Iterative, stack-safe validator proved equal to `isValidSortedIdSpansSpec(spans)`. */
export function isValidSortedIdSpans(spans: IdSpan[]): boolean {
  //@ verify
  //@ ensures \result === isValidSortedIdSpansSpec(spans)
  let i = 0
  while (i < spans.length) {
    //@ invariant 0 <= i && i <= spans.length
    //@ decreases spans.length - i
    if (!isValidIdSpan(spans[i])) return false
    if (i + 1 < spans.length) {
      if (!isValidIdSpan(spans[i + 1])) return false
      if (!idSpanLess(spans[i], spans[i + 1])) return false
    }
    i = i + 1
  }
  return true
}

//@ pure
//@ inline-ensures
export function idInSpansLinearFrom(spans: IdSpan[], target: FugueId, idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= spans.length
  //@ decreases spans.length - idx
  if (idx === spans.length) return false
  if (idInSpan(spans[idx], target)) return true
  return idInSpansLinearFrom(spans, target, idx + 1)
}

//@ pure
//@ inline-ensures
export function validSortedIdsFrom(ids: FugueId[], idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= ids.length
  //@ decreases ids.length - idx
  if (idx === ids.length) return true
  if (!isSafePositiveId(ids[idx])) return false
  if (idx + 1 < ids.length && !fugueIdLess(ids[idx], ids[idx + 1])) return false
  return validSortedIdsFrom(ids, idx + 1)
}

//@ pure
export function isValidSortedIdsSpec(ids: FugueId[]): boolean {
  //@ verify
  return validSortedIdsFrom(ids, 0)
}

/** Iterative, stack-safe validator proved equal to `isValidSortedIdsSpec(ids)`. */
export function isValidSortedIds(ids: FugueId[]): boolean {
  //@ verify
  //@ ensures \result === isValidSortedIdsSpec(ids)
  let i = 0
  while (i < ids.length) {
    //@ invariant 0 <= i && i <= ids.length
    //@ decreases ids.length - i
    if (!isSafePositiveId(ids[i])) return false
    if (i + 1 < ids.length && !fugueIdLess(ids[i], ids[i + 1])) return false
    i = i + 1
  }
  return true
}

//@ pure
//@ inline-ensures
export function idInIdsLinearFrom(ids: FugueId[], target: FugueId, idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= ids.length
  //@ decreases ids.length - idx
  if (idx === ids.length) return false
  if (fugueIdEq(ids[idx], target)) return true
  return idInIdsLinearFrom(ids, target, idx + 1)
}

/** O(log S) binary search membership over sorted, disjoint `IdSpan[]`. */
export function isIdInIdSpans(spans: IdSpan[], target: FugueId): boolean {
  //@ verify
  //@ requires isValidSortedIdSpansSpec(spans)
  //@ ensures \result === idInSpansLinearFrom(spans, target, 0)
  let lo = 0
  let hi = spans.length
  while (lo < hi) {
    //@ invariant 0 <= lo && lo <= hi && hi <= spans.length
    //@ decreases hi - lo
    const mid = lo + Math.floor((hi - lo) / 2)
    const sp = spans[mid]
    if (idInSpan(sp, target)) {
      return true
    }
    if (
      sp.replica < target.replica ||
      (sp.replica === target.replica && sp.start + (sp.len - 1) < target.counter)
    ) {
      lo = mid + 1
    } else {
      hi = mid
    }
  }
  return false
}

/**
 * Coalesce a strictly sorted list of valid `FugueId[]` into sorted, disjoint `IdSpan[]`.
 * Proved membership-equivalent: `forall id :: idInSpansLinearFrom(res, id, 0) <==> idInIdsLinearFrom(ids, id, 0)`.
 */
export function packSortedIdsToSpans(ids: FugueId[]): IdSpan[] {
  //@ verify
  //@ requires isValidSortedIdsSpec(ids)
  //@ ensures isValidSortedIdSpansSpec(\result)
  //@ ensures forall(x: FugueId, idInSpansLinearFrom(\result, x, 0) <==> idInIdsLinearFrom(ids, x, 0))
  const out: IdSpan[] = []
  let i = 0
  while (i < ids.length) {
    //@ invariant 0 <= i && i <= ids.length
    //@ invariant isValidSortedIdSpansSpec(out)
    //@ decreases ids.length - i
    const r = ids[i].replica
    const start = ids[i].counter
    let len = 1
    let j = i + 1
    while (j < ids.length && len < MAX_SAFE_INT) {
      //@ invariant i + 1 <= j && j <= ids.length
      //@ invariant len === j - i
      //@ decreases ids.length - j
      const nxt = ids[j]
      if (nxt.replica === r && start <= MAX_SAFE_INT - len && nxt.counter === start + len) {
        len = len + 1
        j = j + 1
      } else {
        break
      }
    }
    out.push({ replica: r, start, len })
    i = j
  }
  return out
}

// ═══════════════════════════════════════════════════════════════
// Part 2: PackedOp Validity & Exact Unpacking Specification
// ═══════════════════════════════════════════════════════════════

//@ pure
export function isValidPackedOp(p: PackedOp): boolean {
  //@ verify
  if (p.tag === "insertRun") {
    return (
      p.id.replica > 0 &&
      p.id.replica <= MAX_SAFE_INT &&
      p.id.counter >= 1 &&
      p.values.length >= 1 &&
      p.values.length <= MAX_SAFE_INT &&
      p.id.counter <= MAX_SAFE_INT - (p.values.length - 1) &&
      isSafeParentId(p.parent)
    )
  }
  if (p.replica <= 0 || p.replica > MAX_SAFE_INT || p.len < 1 || p.len > MAX_SAFE_INT) {
    return false
  }
  if (p.step === 1) {
    return p.start >= 1 && p.start <= MAX_SAFE_INT - (p.len - 1)
  }
  if (p.step === -1) {
    return p.start >= p.len && p.start <= MAX_SAFE_INT
  }
  return false
}

//@ pure
export function packedOpLogicalLen(p: PackedOp): number {
  //@ verify
  if (p.tag === "insertRun") return p.values.length
  return p.len
}

//@ pure
export function unpackOpAt(p: PackedOp, k: number): FugueOp {
  //@ verify
  //@ requires isValidPackedOp(p)
  //@ requires 0 <= k && k < packedOpLogicalLen(p)
  //@ ensures isSafeFugueOp(\result)
  if (p.tag === "insertRun") {
    if (k === 0) {
      return {
        tag: "insert",
        id: p.id,
        parent: p.parent,
        side: p.side,
        value: p.values[0],
      }
    }
    return {
      tag: "insert",
      id: { replica: p.id.replica, counter: p.id.counter + k },
      parent: { replica: p.id.replica, counter: p.id.counter + k - 1 },
      side: "right",
      value: p.values[k],
    }
  }
  return {
    tag: "delete",
    target: { replica: p.replica, counter: p.start + k * p.step },
  }
}

//@ pure
//@ inline-ensures
export function unpackOpFrom(p: PackedOp, k: number): FugueOp[] {
  //@ verify
  //@ requires isValidPackedOp(p)
  //@ requires 0 <= k && k <= packedOpLogicalLen(p)
  //@ ensures \result.length === packedOpLogicalLen(p) - k
  //@ decreases packedOpLogicalLen(p) - k
  if (k === packedOpLogicalLen(p)) return []
  return [unpackOpAt(p, k), ...unpackOpFrom(p, k + 1)]
}

/** Iterative, stack-safe unpacking of a single `PackedOp`. */
export function unpackOp(p: PackedOp): FugueOp[] {
  //@ verify
  //@ requires isValidPackedOp(p)
  //@ ensures \result === unpackOpFrom(p, 0)
  //@ ensures \result.length === packedOpLogicalLen(p)
  const out: FugueOp[] = []
  const n = packedOpLogicalLen(p)
  let k = 0
  while (k < n) {
    //@ invariant 0 <= k && k <= n
    //@ invariant out.length === k
    //@ decreases n - k
    out.push(unpackOpAt(p, k))
    k = k + 1
  }
  return out
}

//@ pure
//@ inline-ensures
export function allValidPackedOpsFrom(log: PackedOp[], idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= log.length
  //@ decreases log.length - idx
  if (idx === log.length) return true
  return isValidPackedOp(log[idx]) && allValidPackedOpsFrom(log, idx + 1)
}

//@ pure
export function isValidPackedLogSpec(log: PackedOp[]): boolean {
  //@ verify
  return allValidPackedOpsFrom(log, 0)
}

/** Iterative, stack-safe validator proved equal to `isValidPackedLogSpec(log)`. */
export function isValidPackedLog(log: PackedOp[]): boolean {
  //@ verify
  //@ ensures \result === isValidPackedLogSpec(log)
  let i = 0
  while (i < log.length) {
    //@ invariant 0 <= i && i <= log.length
    //@ decreases log.length - i
    if (!isValidPackedOp(log[i])) return false
    i = i + 1
  }
  return true
}

//@ pure
//@ inline-ensures
export function allSafeFugueOpsFrom(ops: FugueOp[], idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= ops.length
  //@ decreases ops.length - idx
  if (idx === ops.length) return true
  return isSafeFugueOp(ops[idx]) && allSafeFugueOpsFrom(ops, idx + 1)
}

//@ pure
export function allSafeFugueOpsSpec(ops: FugueOp[]): boolean {
  //@ verify
  return allSafeFugueOpsFrom(ops, 0)
}

/** Iterative, stack-safe validator proved equal to `allSafeFugueOpsSpec(ops)`. */
export function allSafeFugueOps(ops: FugueOp[]): boolean {
  //@ verify
  //@ ensures \result === allSafeFugueOpsSpec(ops)
  let i = 0
  while (i < ops.length) {
    //@ invariant 0 <= i && i <= ops.length
    //@ decreases ops.length - i
    if (!isSafeFugueOp(ops[i])) return false
    i = i + 1
  }
  return true
}

//@ pure
//@ inline-ensures
export function unpackLogSpec(log: PackedOp[], idx: number): FugueOp[] {
  //@ verify
  //@ requires 0 <= idx && idx <= log.length
  //@ requires allValidPackedOpsFrom(log, idx)
  //@ decreases log.length - idx
  if (idx === log.length) return []
  return [...unpackOpFrom(log[idx], 0), ...unpackLogSpec(log, idx + 1)]
}

/** Iterative, stack-safe unpacking of a `PackedOp[]` log in exact causal order. */
export function unpackLog(log: PackedOp[]): FugueOp[] {
  //@ verify
  //@ requires isValidPackedLogSpec(log)
  //@ ensures \result === unpackLogSpec(log, 0)
  const out: FugueOp[] = []
  let i = 0
  while (i < log.length) {
    //@ invariant 0 <= i && i <= log.length
    //@ decreases log.length - i
    const p = log[i]
    const n = packedOpLogicalLen(p)
    let k = 0
    while (k < n) {
      //@ invariant 0 <= k && k <= n
      //@ decreases n - k
      out.push(unpackOpAt(p, k))
      k = k + 1
    }
    i = i + 1
  }
  return out
}

/** Exact logical operation count of a `PackedOp[]` (proved equal to `unpackLog(log).length`). */
export function packedLogLogicalLen(log: PackedOp[]): number {
  //@ verify
  //@ requires isValidPackedLogSpec(log)
  //@ ensures \result === unpackLogSpec(log, 0).length
  let total = 0
  let i = 0
  while (i < log.length) {
    //@ invariant 0 <= i && i <= log.length
    //@ decreases log.length - i
    total = total + packedOpLogicalLen(log[i])
    i = i + 1
  }
  return total
}

// ═══════════════════════════════════════════════════════════════
// Part 3: Packing, Bounded Append, and Linear Compaction
// ═══════════════════════════════════════════════════════════════

//@ pure
export function singletonPackedOp(op: FugueOp): PackedOp {
  //@ verify
  //@ requires isSafeFugueOp(op)
  //@ ensures isValidPackedOp(\result)
  //@ ensures unpackOpFrom(\result, 0) === [op]
  if (op.tag === "insert") {
    return {
      tag: "insertRun",
      id: op.id,
      parent: op.parent,
      side: op.side,
      values: [op.value],
    }
  }
  return {
    tag: "deleteRun",
    replica: op.target.replica,
    start: op.target.counter,
    len: 1,
    step: 1,
  }
}

//@ pure
export function canExtendPackedOp(prev: PackedOp, op: FugueOp, maxRunLen: number): boolean {
  //@ verify
  if (prev.tag === "insertRun") {
    if (op.tag !== "insert") return false
    const n = prev.values.length
    if (n >= maxRunLen || n >= MAX_SAFE_INT) return false
    if (prev.id.counter > MAX_SAFE_INT - n) return false
    return (
      op.id.replica === prev.id.replica &&
      op.id.counter === prev.id.counter + n &&
      op.parent.replica === prev.id.replica &&
      op.parent.counter === prev.id.counter + n - 1 &&
      op.side === "right"
    )
  }
  if (op.tag !== "delete") return false
  if (prev.len >= maxRunLen || prev.len >= MAX_SAFE_INT) return false
  if (op.target.replica !== prev.replica) return false
  if (prev.len === 1) {
    const ascOk = prev.start <= MAX_SAFE_INT - 1 && op.target.counter === prev.start + 1
    const descOk = prev.start >= 2 && op.target.counter === prev.start - 1
    return ascOk || descOk
  }
  if (prev.step === 1) {
    return prev.start <= MAX_SAFE_INT - prev.len && op.target.counter === prev.start + prev.len
  }
  return prev.start > prev.len && op.target.counter === prev.start - prev.len
}

//@ pure
export function extendPackedOp(prev: PackedOp, op: FugueOp, maxRunLen: number): PackedOp {
  //@ verify
  if (prev.tag === "insertRun" && op.tag === "insert") {
    return {
      tag: "insertRun",
      id: prev.id,
      parent: prev.parent,
      side: prev.side,
      values: [...prev.values, op.value],
    }
  }
  if (prev.tag === "deleteRun" && op.tag === "delete") {
    const nextStep =
      prev.len === 1
        ? op.target.counter === prev.start + 1
          ? 1
          : -1
        : prev.step
    return {
      tag: "deleteRun",
      replica: prev.replica,
      start: prev.start,
      len: prev.len + 1,
      step: nextStep,
    }
  }
  return prev
}

/**
 * Bounded incremental append onto a `PackedOp[]` log.
 * Coalesces into the last run only while `last.len < maxCoalesceLen` (default 256),
 * bounding per-keystroke character-payload (`values`) copying to O(1).
 */
export function appendPackedOp(
  log: PackedOp[],
  op: FugueOp,
  maxCoalesceLen: number = DEFAULT_MAX_COALESCE_LEN,
): PackedOp[] {
  //@ verify
  //@ requires isValidPackedLogSpec(log) && isSafeFugueOp(op) && maxCoalesceLen >= 1
  //@ ensures isValidPackedLogSpec(\result)
  //@ ensures unpackLogSpec(\result, 0) === unpackLogSpec(log, 0).concat([op])
  if (log.length > 0) {
    const last = log[log.length - 1]
    if (canExtendPackedOp(last, op, maxCoalesceLen)) {
      const updated = extendPackedOp(last, op, maxCoalesceLen)
      return [...log.slice(0, log.length - 1), updated]
    }
  }
  return [...log, singletonPackedOp(op)]
}

/**
 * Single linear O(N) pass packing `ops` into `PackedOp[]` (ascending right-chain inserts
 * plus both ascending and descending delete runs) up to `maxRunLen`.
 * Proved lossless: `unpackLogSpec(packLog(ops, maxRunLen), 0) === ops`.
 */
export function packLog(
  ops: FugueOp[],
  maxRunLen: number = DEFAULT_MAX_RUN_LEN,
): PackedOp[] {
  //@ verify
  //@ requires allSafeFugueOpsSpec(ops) && maxRunLen >= 1
  //@ ensures isValidPackedLogSpec(\result)
  //@ ensures unpackLogSpec(\result, 0) === ops
  const out: PackedOp[] = []
  let i = 0
  while (i < ops.length) {
    //@ invariant 0 <= i && i <= ops.length
    //@ invariant isValidPackedLogSpec(out)
    //@ decreases ops.length - i
    const op = ops[i]
    if (op.tag === "insert") {
      const r = op.id.replica
      const startC = op.id.counter
      const vals: string[] = [op.value]
      let j = i + 1
      while (j < ops.length && vals.length < maxRunLen && vals.length < MAX_SAFE_INT) {
        //@ invariant i + 1 <= j && j <= ops.length
        //@ invariant vals.length === j - i
        //@ decreases ops.length - j
        const nxt = ops[j]
        if (
          nxt.tag === "insert" &&
          nxt.id.replica === r &&
          startC <= MAX_SAFE_INT - vals.length &&
          nxt.id.counter === startC + vals.length &&
          nxt.parent.replica === r &&
          nxt.parent.counter === startC + vals.length - 1 &&
          nxt.side === "right"
        ) {
          vals.push(nxt.value)
          j = j + 1
        } else {
          break
        }
      }
      out.push({
        tag: "insertRun",
        id: op.id,
        parent: op.parent,
        side: op.side,
        values: vals,
      })
      i = j
    } else {
      const r = op.target.replica
      const startC = op.target.counter
      let len = 1
      let step = 1
      let j = i + 1
      if (j < ops.length && len < maxRunLen && len < MAX_SAFE_INT) {
        const nxt = ops[j]
        if (nxt.tag === "delete" && nxt.target.replica === r) {
          if (startC <= MAX_SAFE_INT - 1 && nxt.target.counter === startC + 1) {
            step = 1
            len = 2
            j = j + 1
            while (j < ops.length && len < maxRunLen && len < MAX_SAFE_INT) {
              //@ invariant i + 2 <= j && j <= ops.length
              //@ invariant len === j - i
              //@ decreases ops.length - j
              const m = ops[j]
              if (
                m.tag === "delete" &&
                m.target.replica === r &&
                startC <= MAX_SAFE_INT - len &&
                m.target.counter === startC + len
              ) {
                len = len + 1
                j = j + 1
              } else {
                break
              }
            }
          } else if (startC >= 2 && nxt.target.counter === startC - 1) {
            step = -1
            len = 2
            j = j + 1
            while (j < ops.length && len < maxRunLen && len < MAX_SAFE_INT) {
              //@ invariant i + 2 <= j && j <= ops.length
              //@ invariant len === j - i
              //@ decreases ops.length - j
              const m = ops[j]
              if (
                m.tag === "delete" &&
                m.target.replica === r &&
                startC > len &&
                m.target.counter === startC - len
              ) {
                len = len + 1
                j = j + 1
              } else {
                break
              }
            }
          }
        }
      }
      out.push({
        tag: "deleteRun",
        replica: r,
        start: startC,
        len,
        step,
      })
      i = j
    }
  }
  return out
}

/** Re-pack an existing `PackedOp[]` log in linear time up to `maxRunLen`, preserving exact unpacked ops. */
export function compactPackedLog(
  log: PackedOp[],
  maxRunLen: number = DEFAULT_MAX_RUN_LEN,
): PackedOp[] {
  //@ verify
  //@ requires isValidPackedLogSpec(log) && maxRunLen >= 1
  //@ ensures isValidPackedLogSpec(\result)
  //@ ensures unpackLogSpec(\result, 0) === unpackLogSpec(log, 0)
  return packLog(unpackLog(log), maxRunLen)
}

/**
 * Atomic causal batch application over `PackedOp[]`, delegating directly to the
 * Dafny-verified `unpackLog` (`src/fugue_log.dfy`) + `applyOpBatchChecked` (`src/fugue.dfy`).
 */
export function applyPackedBatchChecked(
  nodes: FugueNode[],
  batch: PackedOp[],
): BatchApplyResult {
  return applyOpBatchChecked(nodes, unpackLog(batch))
}

// ═══════════════════════════════════════════════════════════════
// Part 4 (R2): Verified Interval DVV & Compressed Causal Delta Export
// ═══════════════════════════════════════════════════════════════

//@ pure
export function isValidDvvEntry(e: DvvEntry): boolean {
  //@ verify
  return (
    e.replica > 0 &&
    e.replica <= MAX_SAFE_INT &&
    e.prefix >= 1 &&
    e.prefix <= MAX_SAFE_INT
  )
}

//@ pure
//@ inline-ensures
export function validDvvEntriesFrom(entries: DvvEntry[], idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= entries.length
  //@ decreases entries.length - idx
  if (idx === entries.length) return true
  if (!isValidDvvEntry(entries[idx])) return false
  if (idx + 1 < entries.length && entries[idx].replica >= entries[idx + 1].replica) return false
  return validDvvEntriesFrom(entries, idx + 1)
}

//@ pure
export function isValidDvvEntriesSpec(entries: DvvEntry[]): boolean {
  //@ verify
  return validDvvEntriesFrom(entries, 0)
}

/** Iterative, stack-safe validator proved equal to `isValidDvvEntriesSpec(entries)`. */
export function isValidDvvEntries(entries: DvvEntry[]): boolean {
  //@ verify
  //@ ensures \result === isValidDvvEntriesSpec(entries)
  let i = 0
  while (i < entries.length) {
    //@ invariant 0 <= i && i <= entries.length
    //@ decreases entries.length - i
    if (!isValidDvvEntry(entries[i])) return false
    if (i + 1 < entries.length && entries[i].replica >= entries[i + 1].replica) return false
    i = i + 1
  }
  return true
}

//@ pure
export function isValidSpanSyncStateSpec(state: VerifiedSpanSyncState): boolean {
  //@ verify
  return (
    isValidDvvEntriesSpec(state.entries) &&
    isValidSortedIdSpansSpec(state.dots) &&
    isValidSortedIdSpansSpec(state.deleted)
  )
}

/** Iterative, stack-safe validator proved equal to `isValidSpanSyncStateSpec(state)`. */
export function isValidSpanSyncState(state: VerifiedSpanSyncState): boolean {
  //@ verify
  //@ ensures \result === isValidSpanSyncStateSpec(state)
  return (
    isValidDvvEntries(state.entries) &&
    isValidSortedIdSpans(state.dots) &&
    isValidSortedIdSpans(state.deleted)
  )
}

//@ pure
//@ inline-ensures
export function lookupDvvPrefixSpec(entries: DvvEntry[], replica: number, idx: number): number {
  //@ verify
  //@ requires 0 <= idx && idx <= entries.length
  //@ decreases entries.length - idx
  if (idx === entries.length) return 0
  if (entries[idx].replica === replica) return entries[idx].prefix
  return lookupDvvPrefixSpec(entries, replica, idx + 1)
}

/** O(log R) binary search prefix lookup proved equal to `lookupDvvPrefixSpec(entries, replica, 0)`. */
export function lookupDvvPrefixBinary(entries: DvvEntry[], replica: number): number {
  //@ verify
  //@ requires isValidDvvEntriesSpec(entries)
  //@ ensures \result === lookupDvvPrefixSpec(entries, replica, 0)
  let lo = 0
  let hi = entries.length
  while (lo < hi) {
    //@ invariant 0 <= lo && lo <= hi && hi <= entries.length
    //@ decreases hi - lo
    const mid = lo + Math.floor((hi - lo) / 2)
    const e = entries[mid]
    if (e.replica === replica) return e.prefix
    if (e.replica < replica) {
      lo = mid + 1
    } else {
      hi = mid
    }
  }
  return 0
}

//@ pure
export function isOpKnownInSpanDvvSpec(state: VerifiedSpanSyncState, op: FugueOp): boolean {
  //@ verify
  if (op.tag === "insert") {
    const prefix = lookupDvvPrefixSpec(state.entries, op.id.replica, 0)
    if (op.id.counter > 0 && op.id.counter <= prefix) return true
    return idInSpansLinearFrom(state.dots, op.id, 0)
  }
  return idInSpansLinearFrom(state.deleted, op.target, 0)
}

/** O(log R + log S) membership check against `VerifiedSpanSyncState`. */
export function isOpKnownInSpanDvv(state: VerifiedSpanSyncState, op: FugueOp): boolean {
  //@ verify
  //@ requires isValidSpanSyncStateSpec(state)
  //@ ensures \result === isOpKnownInSpanDvvSpec(state, op)
  if (op.tag === "insert") {
    const prefix = lookupDvvPrefixBinary(state.entries, op.id.replica)
    if (op.id.counter > 0 && op.id.counter <= prefix) return true
    return isIdInIdSpans(state.dots, op.id)
  }
  return isIdInIdSpans(state.deleted, op.target)
}

//@ pure
export function isOpKnownInFlatDvvSpec(flat: VerifiedSyncState, op: FugueOp): boolean {
  //@ verify
  if (op.tag === "insert") {
    const prefix = lookupDvvPrefixSpec(flat.entries, op.id.replica, 0)
    if (op.id.counter > 0 && op.id.counter <= prefix) return true
    return idInIdsLinearFrom(flat.dots, op.id, 0)
  }
  return idInIdsLinearFrom(flat.deleted, op.target, 0)
}

/**
 * Compress a flat `VerifiedSyncState` (with sorted `dots` and `deleted`) into a
 * membership-equivalent `VerifiedSpanSyncState`.
 */
export function compressSyncState(flat: VerifiedSyncState): VerifiedSpanSyncState {
  //@ verify
  //@ requires isValidDvvEntriesSpec(flat.entries) && isValidSortedIdsSpec(flat.dots) && isValidSortedIdsSpec(flat.deleted)
  //@ ensures isValidSpanSyncStateSpec(\result)
  //@ ensures forall(op: FugueOp, isOpKnownInSpanDvvSpec(\result, op) === isOpKnownInFlatDvvSpec(flat, op))
  return {
    entries: flat.entries,
    dots: packSortedIdsToSpans(flat.dots),
    deleted: packSortedIdsToSpans(flat.deleted),
  }
}

//@ pure
//@ inline-ensures
export function validSafeSortedTreeNodesFrom(nodes: FugueNode[], idx: number): boolean {
  //@ verify
  //@ requires 1 <= idx && idx <= nodes.length
  //@ decreases nodes.length - idx
  if (idx === nodes.length) return true
  if (!isSafePositiveId(nodes[idx].id)) return false
  if (idx + 1 < nodes.length && !fugueIdLess(nodes[idx].id, nodes[idx + 1].id)) return false
  return validSafeSortedTreeNodesFrom(nodes, idx + 1)
}

//@ pure
export function isSafeSortedTreeNodesSpec(nodes: FugueNode[]): boolean {
  //@ verify
  return (
    nodes.length >= 1 &&
    isRootFugueId(nodes[0].id) &&
    validSafeSortedTreeNodesFrom(nodes, 1)
  )
}

/** Iterative, stack-safe tree-order predicate proved equal to `isSafeSortedTreeNodesSpec(nodes)`. */
export function isSafeSortedTreeNodes(nodes: FugueNode[]): boolean {
  //@ verify
  //@ ensures \result === isSafeSortedTreeNodesSpec(nodes)
  if (nodes.length < 1 || !isRootFugueId(nodes[0].id)) return false
  let i = 1
  while (i < nodes.length) {
    //@ invariant 1 <= i && i <= nodes.length
    //@ decreases nodes.length - i
    if (!isSafePositiveId(nodes[i].id)) return false
    if (i + 1 < nodes.length && !fugueIdLess(nodes[i].id, nodes[i + 1].id)) return false
    i = i + 1
  }
  return true
}

//@ pure
//@ inline-ensures
export function nodeIdInTreeFrom(nodes: FugueNode[], target: FugueId, idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= nodes.length
  //@ decreases nodes.length - idx
  if (idx === nodes.length) return false
  if (fugueIdEq(nodes[idx].id, target)) return true
  return nodeIdInTreeFrom(nodes, target, idx + 1)
}

//@ pure
//@ inline-ensures
export function nodeDeletedInTreeFrom(nodes: FugueNode[], target: FugueId, idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= nodes.length
  //@ decreases nodes.length - idx
  if (idx === nodes.length) return false
  if (fugueIdEq(nodes[idx].id, target) && nodes[idx].deleted) return true
  return nodeDeletedInTreeFrom(nodes, target, idx + 1)
}

/**
 * Direct O(N) computation of `VerifiedSpanSyncState` (interval DVV) from a canonical
 * `idLess`-sorted Fugue tree without allocating intermediate flat `dots`/`deleted` arrays.
 *
 * Proved membership-equivalent to exact tree node / tombstone membership (and therefore to
 * `computeVerifiedSyncState` via `DvvExactMembership` in `proofs/fugue_laws.dfy`).
 */
export function computeSpanSyncState(nodes: FugueNode[]): VerifiedSpanSyncState {
  //@ verify
  //@ requires isSafeSortedTreeNodesSpec(nodes)
  //@ ensures isValidSpanSyncStateSpec(\result)
  //@ ensures forall(op: FugueOp, isSafeFugueOp(op) ==> (isOpKnownInSpanDvvSpec(\result, op) <==> (op.tag === "insert" ? nodeIdInTreeFrom(nodes, op.id, 1) : nodeDeletedInTreeFrom(nodes, op.target, 1))))
  const entries: DvvEntry[] = []
  const dots: IdSpan[] = []
  const deleted: IdSpan[] = []

  // Pass 1: contiguous replica prefixes (`entries`) + coalesced out-of-order intervals (`dots`)
  let i = 1
  while (i < nodes.length) {
    //@ invariant 1 <= i && i <= nodes.length
    //@ invariant isValidDvvEntriesSpec(entries)
    //@ invariant isValidSortedIdSpansSpec(dots)
    //@ decreases nodes.length - i
    const r = nodes[i].id.replica
    const start = nodes[i].id.counter
    let len = 1
    let j = i + 1
    while (j < nodes.length && len < MAX_SAFE_INT) {
      //@ invariant i + 1 <= j && j <= nodes.length
      //@ invariant len === j - i
      //@ decreases nodes.length - j
      const nxt = nodes[j].id
      if (nxt.replica === r && start <= MAX_SAFE_INT - len && nxt.counter === start + len) {
        len = len + 1
        j = j + 1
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
  while (d < nodes.length) {
    //@ invariant 1 <= d && d <= nodes.length
    //@ invariant isValidSortedIdSpansSpec(deleted)
    //@ decreases nodes.length - d
    if (!nodes[d].deleted) {
      d = d + 1
    } else {
      const r = nodes[d].id.replica
      const start = nodes[d].id.counter
      let len = 1
      let j = d + 1
      while (j < nodes.length && len < MAX_SAFE_INT) {
        //@ invariant d + 1 <= j && j <= nodes.length
        //@ invariant len === j - d
        //@ decreases nodes.length - j
        const nxt = nodes[j]
        if (
          nxt.deleted &&
          nxt.id.replica === r &&
          start <= MAX_SAFE_INT - len &&
          nxt.id.counter === start + len
        ) {
          len = len + 1
          j = j + 1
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

/**
 * O(log S) interval containment/disjointness probe over sorted, disjoint `IdSpan[]`:
 *   - returns `1`  iff a single span covers the entire closed counter range `[lo .. hi]` on `replica`
 *   - returns `-1` iff NO span intersects `[lo .. hi]` on `replica`
 *   - returns `0`  otherwise (partial overlap)
 */
export function rangeStatusInIdSpans(
  spans: IdSpan[],
  replica: number,
  lo: number,
  hi: number,
): number {
  //@ verify
  //@ requires isValidSortedIdSpansSpec(spans)
  //@ requires replica > 0 && replica <= MAX_SAFE_INT && lo >= 1 && lo <= hi && hi <= MAX_SAFE_INT
  //@ ensures \result === 1 ==> forall(c: number, lo <= c && c <= hi ==> idInSpansLinearFrom(spans, { replica, counter: c }, 0))
  //@ ensures \result === -1 ==> forall(c: number, lo <= c && c <= hi ==> !idInSpansLinearFrom(spans, { replica, counter: c }, 0))
  let left = 0
  let right = spans.length
  while (left < right) {
    //@ invariant 0 <= left && left <= right && right <= spans.length
    //@ decreases right - left
    const mid = left + Math.floor((right - left) / 2)
    const sp = spans[mid]
    if (
      sp.replica < replica ||
      (sp.replica === replica && sp.start + (sp.len - 1) < lo)
    ) {
      left = mid + 1
    } else {
      right = mid
    }
  }
  if (left === spans.length) return -1
  const sp = spans[left]
  if (sp.replica > replica || sp.start > hi) return -1
  if (sp.replica === replica && sp.start <= lo && hi <= sp.start + (sp.len - 1)) return 1
  return 0
}

//@ pure
//@ inline-ensures
export function filterUnpackedDeltaSpec(
  ops: FugueOp[],
  remote: VerifiedSpanSyncState,
  idx: number,
): FugueOp[] {
  //@ verify
  //@ requires 0 <= idx && idx <= ops.length
  //@ decreases ops.length - idx
  if (idx === ops.length) return []
  const rest = filterUnpackedDeltaSpec(ops, remote, idx + 1)
  if (!isOpKnownInSpanDvvSpec(remote, ops[idx])) {
    return [ops[idx], ...rest]
  }
  return rest
}

/**
 * Compressed causal delta export over `PackedOp[]` against `VerifiedSpanSyncState`.
 *
 * Skips 100%-known runs and emits 100%-unknown runs in O(log R + log S) without per-character
 * scanning; splits partially overlapped runs cleanly while preserving exact causal order and
 * delete direction (`step`).
 *
 * Proved exact (`ExportSpanDeltaExact`):
 *   `unpackLogSpec(exportSpanDelta(log, remote, maxRunLen), 0) === filterUnpackedDeltaSpec(unpackLogSpec(log, 0), remote, 0)`
 */
export function exportSpanDelta(
  log: PackedOp[],
  remote: VerifiedSpanSyncState,
  maxRunLen: number = DEFAULT_MAX_RUN_LEN,
): PackedOp[] {
  //@ verify
  //@ requires isValidPackedLogSpec(log) && isValidSpanSyncStateSpec(remote) && maxRunLen >= 1
  //@ ensures isValidPackedLogSpec(\result)
  //@ ensures unpackLogSpec(\result, 0) === filterUnpackedDeltaSpec(unpackLogSpec(log, 0), remote, 0)
  const out: PackedOp[] = []
  let i = 0
  while (i < log.length) {
    //@ invariant 0 <= i && i <= log.length
    //@ invariant isValidPackedLogSpec(out)
    //@ decreases log.length - i
    const p = log[i]
    let status = 0
    if (p.tag === "insertRun") {
      const r = p.id.replica
      const lo = p.id.counter
      const hi = p.id.counter + (p.values.length - 1)
      const prefix = lookupDvvPrefixBinary(remote.entries, r)
      if (hi <= prefix) {
        status = 1
      } else {
        const dotSt = rangeStatusInIdSpans(remote.dots, r, lo, hi)
        if (dotSt === 1) {
          status = 1
        } else if (lo > prefix && dotSt === -1 && p.values.length <= maxRunLen) {
          status = -1
        }
      }
    } else {
      const lo = p.step === 1 ? p.start : p.start - (p.len - 1)
      const hi = p.step === 1 ? p.start + (p.len - 1) : p.start
      const delSt = rangeStatusInIdSpans(remote.deleted, p.replica, lo, hi)
      if (delSt === 1) {
        status = 1
      } else if (delSt === -1 && p.len <= maxRunLen) {
        status = -1
      }
    }

    if (status === 1) {
      // Entire run is already known by `remote`
    } else if (status === -1) {
      // Entire run is unknown by `remote` and fits `maxRunLen`
      out.push(p)
    } else {
      // Partial overlap or run length > maxRunLen: filter element-wise and re-pack
      const n = packedOpLogicalLen(p)
      const missing: FugueOp[] = []
      let k = 0
      while (k < n) {
        //@ invariant 0 <= k && k <= n
        //@ decreases n - k
        const op = unpackOpAt(p, k)
        if (!isOpKnownInSpanDvv(remote, op)) {
          missing.push(op)
        }
        k = k + 1
      }
      if (missing.length > 0) {
        const sub = packLog(missing, maxRunLen)
        let s = 0
        while (s < sub.length) {
          //@ invariant 0 <= s && s <= sub.length
          //@ invariant isValidPackedLogSpec(out)
          //@ decreases sub.length - s
          out.push(sub[s])
          s = s + 1
        }
      }
    }
    i = i + 1
  }
  return out
}
