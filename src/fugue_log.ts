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
  type FugueId,
  type FugueNode,
  type FugueOp,
  type Side,
} from "./fugue.js"

export const MAX_SAFE_INT = 9_007_199_254_740_991
export const DEFAULT_MAX_COALESCE_LEN = 256
export const DEFAULT_MAX_RUN_LEN = 10_000

export interface IdSpan {
  replica: number
  start: number
  len: number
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
