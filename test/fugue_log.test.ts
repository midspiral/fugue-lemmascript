/**
 * Unit, differential, boundary, and codec tests for `src/fugue_log.ts`
 * and `v0.3` R1 compact snapshot codecs in `src/validate.ts`.
 */

import test from "node:test"
import assert from "node:assert/strict"
import {
  applyOpBatchChecked,
  computeVerifiedSyncState,
  exportDeltaVerified,
  isOpKnownInDvvFast,
  makeInitialTree,
  type FugueId,
  type FugueOp,
} from "../src/fugue.js"
import {
  allSafeFugueOps,
  appendPackedOp,
  applyPackedBatchChecked,
  compactPackedLog,
  compressSyncState,
  computeSpanSyncState,
  DEFAULT_MAX_COALESCE_LEN,
  DEFAULT_MAX_RUN_LEN,
  exportSpanDelta,
  fugueIdLess,
  idInSpansLinearFrom,
  isIdInIdSpans,
  isOpKnownInSpanDvv,
  isValidDvvEntries,
  isValidIdSpan,
  isValidPackedLog,
  isValidPackedOp,
  isValidSortedIds,
  isValidSortedIdSpans,
  isValidSpanSyncState,
  lookupDvvPrefixBinary,
  MAX_SAFE_INT,
  packedLogLogicalLen,
  packLog,
  packSortedIdsToSpans,
  rangeStatusInIdSpans,
  unpackLog,
  unpackOp,
  type IdSpan,
  type PackedOp,
} from "../src/fugue_log.js"
import {
  encodeIdSpans,
  encodePackedLog,
  encodePackedOp,
  fromWireSpanSyncState,
  parseIdSpan,
  parseIdSpanPair,
  parsePackedLog,
  parsePackedOp,
  parseSortedIdSpans,
  parseSpanSyncState,
  splitUnicodeScalarsStrict,
  toWireSpanSyncState,
} from "../src/validate.js"

function mulberry32(seed: number): () => number {
  let a = seed >>> 0
  return () => {
    a |= 0
    a = (a + 0x6d2b79f5) | 0
    let t = Math.imul(a ^ (a >>> 15), 1 | a)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

test("R1 fugue_log: packLog/unpackLog handles inserts, ascending/descending deletes, emoji, and maxRunLen", () => {
  // Empty log
  assert.deepEqual(packLog([]), [])
  assert.deepEqual(unpackLog([]), [])
  assert.equal(packedLogLogicalLen([]), 0)

  // Right-chain insert with astral emoji code points + repeated Backspace (step = -1) + selection delete (step = +1)
  const ops: FugueOp[] = [
    { tag: "insert", id: { replica: 1, counter: 1 }, parent: { replica: 0, counter: 0 }, side: "right", value: "a" },
    { tag: "insert", id: { replica: 1, counter: 2 }, parent: { replica: 1, counter: 1 }, side: "right", value: "😀" },
    { tag: "insert", id: { replica: 1, counter: 3 }, parent: { replica: 1, counter: 2 }, side: "right", value: "🚀" },
    { tag: "insert", id: { replica: 1, counter: 4 }, parent: { replica: 1, counter: 3 }, side: "right", value: "z" },
    // Left-attached insert breaks the insertRun
    { tag: "insert", id: { replica: 1, counter: 5 }, parent: { replica: 1, counter: 1 }, side: "left", value: "!" },
    // Repeated Backspace: counters 4, 3, 2 -> ONE descending deleteRun (step: -1)
    { tag: "delete", target: { replica: 1, counter: 4 } },
    { tag: "delete", target: { replica: 1, counter: 3 } },
    { tag: "delete", target: { replica: 1, counter: 2 } },
    // Selection delete: counters 1, 2, 3 -> ONE ascending deleteRun (step: +1)
    { tag: "delete", target: { replica: 2, counter: 10 } },
    { tag: "delete", target: { replica: 2, counter: 11 } },
    { tag: "delete", target: { replica: 2, counter: 12 } },
  ]

  const packed = packLog(ops)
  assert.equal(packed.length, 4)
  assert.equal(packed[0].tag, "insertRun")
  assert.deepEqual(packed[0].values, ["a", "😀", "🚀", "z"])
  assert.equal(packed[1].tag, "insertRun")
  assert.equal(packed[1].side, "left")
  assert.deepEqual(packed[1].values, ["!"])
  assert.deepEqual(packed[2], { tag: "deleteRun", replica: 1, start: 4, len: 3, step: -1 })
  assert.deepEqual(packed[3], { tag: "deleteRun", replica: 2, start: 10, len: 3, step: 1 })

  assert.equal(isValidPackedLog(packed), true)
  assert.equal(packedLogLogicalLen(packed), ops.length)
  assert.deepEqual(unpackLog(packed), ops)
  assert.deepEqual(unpackOp(packed[2]), ops.slice(5, 8))

  // Respects small maxRunLen (e.g. 2) and preserves exact round-trip
  const split = packLog(ops, 2)
  assert.equal(isValidPackedLog(split), true)
  assert.ok(split.every((p) => (p.tag === "insertRun" ? p.values.length <= 2 : p.len <= 2)))
  assert.deepEqual(unpackLog(split), ops)

  // compactPackedLog re-merges runs cleanly
  const compacted = compactPackedLog(split, DEFAULT_MAX_RUN_LEN)
  assert.equal(compacted.length, 4)
  assert.deepEqual(unpackLog(compacted), ops)
})

test("R1 fugue_log: MAX_SAFE_INT overflow boundaries stay exact without integer overflow", () => {
  // Insert run reaching exact MAX_SAFE_INT
  const hiOps: FugueOp[] = [
    {
      tag: "insert",
      id: { replica: MAX_SAFE_INT, counter: MAX_SAFE_INT - 1 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      value: "x",
    },
    {
      tag: "insert",
      id: { replica: MAX_SAFE_INT, counter: MAX_SAFE_INT },
      parent: { replica: MAX_SAFE_INT, counter: MAX_SAFE_INT - 1 },
      side: "right",
      value: "y",
    },
    // Ascending delete reaching MAX_SAFE_INT
    { tag: "delete", target: { replica: MAX_SAFE_INT, counter: MAX_SAFE_INT - 1 } },
    { tag: "delete", target: { replica: MAX_SAFE_INT, counter: MAX_SAFE_INT } },
    // Descending delete starting at MAX_SAFE_INT
    { tag: "delete", target: { replica: 1, counter: MAX_SAFE_INT } },
    { tag: "delete", target: { replica: 1, counter: MAX_SAFE_INT - 1 } },
    // Descending delete ending at counter 1
    { tag: "delete", target: { replica: 2, counter: 2 } },
    { tag: "delete", target: { replica: 2, counter: 1 } },
  ]

  const packed = packLog(hiOps)
  assert.equal(packed.length, 4)
  assert.equal(isValidPackedLog(packed), true)
  assert.deepEqual(unpackLog(packed), hiOps)

  // Wire round-trip at MAX_SAFE_INT
  const encoded = encodePackedLog(packed)
  const parsed = parsePackedLog(encoded)
  assert.notEqual(parsed, null)
  assert.deepEqual(unpackLog(parsed!), hiOps)

  // IdSpan at MAX_SAFE_INT
  const ids: FugueId[] = [
    { replica: 1, counter: MAX_SAFE_INT - 1 },
    { replica: 1, counter: MAX_SAFE_INT },
    { replica: MAX_SAFE_INT, counter: MAX_SAFE_INT },
  ]
  const spans = packSortedIdsToSpans(ids)
  assert.equal(isValidSortedIdSpans(spans), true)
  assert.deepEqual(spans, [
    { replica: 1, start: MAX_SAFE_INT - 1, len: 2 },
    { replica: MAX_SAFE_INT, start: MAX_SAFE_INT, len: 1 },
  ])
  for (const id of ids) {
    assert.equal(isIdInIdSpans(spans, id), true)
  }
  assert.equal(isIdInIdSpans(spans, { replica: 1, counter: MAX_SAFE_INT - 2 }), false)

  // Overflowing PackedOp / IdSpan rejected by validators
  assert.equal(
    isValidIdSpan({ replica: 1, start: MAX_SAFE_INT, len: 2 }),
    false,
  )
  assert.equal(
    isValidPackedOp({
      tag: "insertRun",
      id: { replica: 1, counter: MAX_SAFE_INT },
      parent: { replica: 0, counter: 0 },
      side: "right",
      values: ["a", "b"],
    }),
    false,
  )
  assert.equal(
    isValidPackedOp({ tag: "deleteRun", replica: 1, start: MAX_SAFE_INT, len: 2, step: 1 }),
    false,
  )
  assert.equal(
    isValidPackedOp({ tag: "deleteRun", replica: 1, start: 2, len: 3, step: -1 }),
    false,
  )
})

test("R1 fugue_log: appendPackedOp bounded coalescing & applyPackedBatchChecked refinement", () => {
  // Bounded coalescing caps run lengths at maxCoalesceLen (3)
  let log: PackedOp[] = []
  const expected: FugueOp[] = []
  for (let c = 1; c <= 10; c++) {
    const op: FugueOp = {
      tag: "insert",
      id: { replica: 7, counter: c },
      parent: c === 1 ? { replica: 0, counter: 0 } : { replica: 7, counter: c - 1 },
      side: "right",
      value: String.fromCharCode(96 + c),
    }
    expected.push(op)
    log = appendPackedOp(log, op, 3)
  }
  assert.equal(log.length, 4) // 3 + 3 + 3 + 1
  assert.deepEqual(unpackLog(log), expected)

  // Descending backspace coalescing via appendPackedOp
  for (let c = 10; c >= 4; c--) {
    const op: FugueOp = { tag: "delete", target: { replica: 7, counter: c } }
    expected.push(op)
    log = appendPackedOp(log, op, 4)
  }
  assert.deepEqual(unpackLog(log), expected)
  assert.equal(packedLogLogicalLen(log), expected.length)

  // applyPackedBatchChecked matches applyOpBatchChecked (accept, reject missing parent, reject conflict)
  const root = makeInitialTree()
  const okRes = applyPackedBatchChecked(root, log)
  const refRes = applyOpBatchChecked(root, expected)
  assert.equal(okRes.ok, true)
  assert.deepEqual(okRes, refRes)

  // Missing parent -> rejected, state unchanged
  const badBatch = packLog([
    { tag: "insert", id: { replica: 1, counter: 1 }, parent: { replica: 0, counter: 0 }, side: "right", value: "a" },
    { tag: "insert", id: { replica: 1, counter: 2 }, parent: { replica: 9, counter: 99 }, side: "right", value: "b" },
  ])
  const failRes = applyPackedBatchChecked(root, badBatch)
  assert.equal(failRes.ok, false)
  assert.deepEqual(failRes.nodes, root)

  // Conflict against existing node -> rejected, state unchanged
  const conflictBatch = packLog([
    { tag: "insert", id: { replica: 7, counter: 1 }, parent: { replica: 0, counter: 0 }, side: "right", value: "Z" },
  ])
  const confRes = applyPackedBatchChecked(okRes.nodes, conflictBatch)
  assert.equal(confRes.ok, false)
  assert.deepEqual(confRes.nodes, okRes.nodes)
})

test("R1 fugue_log: 500-seed randomized differential fuzzer for packLog, appendPackedOp, compactPackedLog, and IdSpan binary search", () => {
  for (let seed = 1; seed <= 500; seed++) {
    const rand = mulberry32(seed * 2654435761)
    const n = Math.floor(rand() * 80)
    const ops: FugueOp[] = []
    const counters = new Map<number, number>()
    const alphabet = ["a", "b", "c", "😀", "🎉", "\n"]

    for (let i = 0; i < n; i++) {
      const r = 1 + Math.floor(rand() * 4)
      const prevC = counters.get(r) ?? 0
      if (rand() < 0.6) {
        const nextC = prevC + 1
        counters.set(r, nextC)
        const chain = prevC > 0 && rand() < 0.7
        const parent: FugueId = chain
          ? { replica: r, counter: prevC }
          : rand() < 0.3
            ? { replica: 0, counter: 0 }
            : { replica: 1 + Math.floor(rand() * 4), counter: 1 + Math.floor(rand() * 20) }
        const side = parent.replica === 0 && parent.counter === 0 ? "right" : rand() < 0.8 ? "right" : "left"
        const value = alphabet[Math.floor(rand() * alphabet.length)]
        ops.push({ tag: "insert", id: { replica: r, counter: nextC }, parent, side, value })
      } else {
        // Generate clustered ascending, descending, or random deletes
        const last = ops.length > 0 ? ops[ops.length - 1] : null
        let target: FugueId
        if (last && last.tag === "delete" && rand() < 0.7) {
          const dir = rand() < 0.5 ? 1 : -1
          const nextCounter = Math.max(1, last.target.counter + dir)
          target = { replica: last.target.replica, counter: nextCounter }
        } else {
          target = { replica: r, counter: 1 + Math.floor(rand() * 25) }
        }
        ops.push({ tag: "delete", target })
      }
    }

    const maxRun = 1 + Math.floor(rand() * 12)
    const packed = packLog(ops, maxRun)
    assert.equal(isValidPackedLog(packed), true)
    assert.equal(packedLogLogicalLen(packed), ops.length)
    assert.deepEqual(unpackLog(packed), ops)

    // Incremental appendPackedOp matches packLog unpacked output
    let inc: PackedOp[] = []
    const maxCoal = 1 + Math.floor(rand() * 8)
    for (const op of ops) {
      inc = appendPackedOp(inc, op, maxCoal)
    }
    assert.equal(isValidPackedLog(inc), true)
    assert.deepEqual(unpackLog(inc), ops)

    // compactPackedLog preserves unpacked output
    const comp = compactPackedLog(inc, DEFAULT_MAX_COALESCE_LEN)
    assert.deepEqual(unpackLog(comp), ops)

    // Wire round-trip preserves exact ops
    const wire = encodePackedLog(packed)
    const decoded = parsePackedLog(wire, { maxOps: Math.max(1, ops.length) })
    assert.notEqual(decoded, null)
    assert.deepEqual(unpackLog(decoded!), ops)

    // IdSpan packing & O(log S) binary search match linear lookup identically
    const rawIds: FugueId[] = []
    const idCount = Math.floor(rand() * 40)
    for (let i = 0; i < idCount; i++) {
      rawIds.push({ replica: 1 + Math.floor(rand() * 4), counter: 1 + Math.floor(rand() * 20) })
    }
    rawIds.sort((a, b) => (fugueIdLess(a, b) ? -1 : a.replica === b.replica && a.counter === b.counter ? 0 : 1))
    const dedupIds: FugueId[] = []
    for (const id of rawIds) {
      const prev = dedupIds[dedupIds.length - 1]
      if (!prev || prev.replica !== id.replica || prev.counter !== id.counter) {
        dedupIds.push(id)
      }
    }
    const spans = packSortedIdsToSpans(dedupIds)
    assert.equal(isValidSortedIdSpans(spans), true)

    const wireSpans = encodeIdSpans(spans)
    const parsedSpans = parseSortedIdSpans(wireSpans)
    assert.notEqual(parsedSpans, null)
    assert.equal(parsedSpans!.totalLogicalIds, dedupIds.length)
    assert.deepEqual(parsedSpans!.spans, spans)

    const idSet = new Set(dedupIds.map((id) => `${id.replica}:${id.counter}`))
    for (let r = 1; r <= 5; r++) {
      for (let c = 1; c <= 22; c++) {
        const probe = { replica: r, counter: c }
        const expectedHas = idSet.has(`${r}:${c}`)
        assert.equal(isIdInIdSpans(spans, probe), expectedHas)
        assert.equal(idInSpansLinearFrom(spans, probe, 0), expectedHas)
      }
    }
  }
})

test("R1 validate codecs: strict Unicode scalars, sorted disjoint IdSpans, and logical maxOps enforcement", () => {
  // splitUnicodeScalarsStrict rejects lone high and low surrogates, accepts astral pairs
  assert.deepEqual(splitUnicodeScalarsStrict("a😀b"), ["a", "😀", "b"])
  assert.equal(splitUnicodeScalarsStrict("\uD83D"), null)
  assert.equal(splitUnicodeScalarsStrict("\uDE00"), null)
  assert.equal(splitUnicodeScalarsStrict("a\uD83Db"), null)
  assert.equal(splitUnicodeScalarsStrict("\uDE00\uD83D"), null)

  // encodePackedOp rejects lone surrogates and root-left
  assert.throws(() =>
    encodePackedOp({
      tag: "insertRun",
      id: { replica: 1, counter: 1 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      values: ["\uD83D"],
    }),
  )
  assert.throws(() =>
    encodePackedOp({
      tag: "insertRun",
      id: { replica: 1, counter: 1 },
      parent: { replica: 0, counter: 0 },
      side: "left",
      values: ["a"],
    }),
  )

  // parsePackedOp rejects malformed tuples, lone surrogates, root-left, invalid step, overflow
  assert.equal(parsePackedOp(["i", 1, 1, 0, 0, "r", ""]), null)
  assert.equal(parsePackedOp(["i", 1, 1, 0, 0, "l", "a"]), null)
  assert.equal(parsePackedOp(["i", 1, 1, 0, 0, "r", "a\uD83Db"]), null)
  assert.equal(parsePackedOp(["i", 1, MAX_SAFE_INT, 0, 0, "r", "ab"]), null)
  assert.equal(parsePackedOp(["d", 1, 5, 3, 0]), null)
  assert.equal(parsePackedOp(["d", 1, 5, 3, 2]), null)
  assert.equal(parsePackedOp(["d", 1, 2, 3, -1]), null)
  assert.equal(parsePackedOp(["d", 1, MAX_SAFE_INT, 2, 1]), null)
  assert.equal(parsePackedOp(["x", 1, 1, 1, 1]), null)

  // Logical maxOps cap CANNOT be bypassed by packing giant runs!
  assert.equal(parsePackedLog([["d", 1, 1, 1001, 1]], { maxOps: 1000 }), null)
  assert.equal(parsePackedLog([["i", 1, 1, 0, 0, "r", "a".repeat(1001)]], { maxOps: 1000 }), null)
  assert.equal(
    parsePackedLog(
      [
        ["d", 1, 1, 600, 1],
        ["d", 2, 1, 401, 1],
      ],
      { maxOps: 1000 },
    ),
    null,
  )
  assert.notEqual(
    parsePackedLog(
      [
        ["d", 1, 1, 600, 1],
        ["d", 2, 1, 400, 1],
      ],
      { maxOps: 1000 },
    ),
    null,
  )

  // parseIdSpan / parseSortedIdSpans / parseIdSpanPair reject unsorted, overlapping, or oversized spans
  assert.equal(parseIdSpan([1, 1, 0]), null)
  assert.equal(parseIdSpan([0, 1, 1]), null)
  assert.equal(parseIdSpan([1, MAX_SAFE_INT, 2]), null)
  assert.equal(
    parseSortedIdSpans([
      [1, 5, 3],
      [1, 4, 1],
    ]),
    null,
  )
  assert.equal(
    parseSortedIdSpans([
      [1, 1, 5],
      [1, 5, 2],
    ]),
    null,
  )
  assert.equal(
    parseSortedIdSpans(
      [
        [1, 1, 50],
        [1, 60, 51],
      ],
      { maxLogicalIds: 100 },
    ),
    null,
  )
  assert.equal(
    parseIdSpanPair({ i: [[1, 1, 60]], d: [[1, 1, 41]] }, { maxLogicalIds: 100 }),
    null,
  )
  const validPair = parseIdSpanPair({ i: [[1, 1, 60]], d: [[1, 1, 40]] }, { maxLogicalIds: 100 })
  assert.notEqual(validPair, null)
  assert.equal(validPair!.totalLogicalIds, 100)
})

test("R1.1 fugue_log: iterative validators handle 40,000+ entries without stack overflow", () => {
  const count = 40_000
  const ids: FugueId[] = new Array(count)
  const spans: IdSpan[] = new Array(count)
  const ops: FugueOp[] = new Array(count)
  const packed: PackedOp[] = new Array(count)
  for (let i = 0; i < count; i++) {
    const c = i * 2 + 1 // alternating counters -> non-coalescable 40,000 spans / runs
    ids[i] = { replica: 1, counter: c }
    spans[i] = { replica: 1, start: c, len: 1 }
    ops[i] = { tag: "delete", target: { replica: 1, counter: c } }
    packed[i] = { tag: "deleteRun", replica: 1, start: c, len: 1, step: 1 }
  }

  assert.equal(isValidSortedIds(ids), true)
  assert.equal(isValidSortedIdSpans(spans), true)
  assert.equal(allSafeFugueOps(ops), true)
  assert.equal(isValidPackedLog(packed), true)

  // Also catches an invalid entry at the very end of a 40,000-element input without stack overflow
  const badSpans = spans.slice()
  badSpans[count - 1] = { replica: 1, start: 1, len: 1 }
  assert.equal(isValidSortedIdSpans(badSpans), false)

  const badPacked = packed.slice()
  badPacked[count - 1] = { tag: "deleteRun", replica: 1, start: 1, len: 2, step: -1 }
  assert.equal(isValidPackedLog(badPacked), false)
})

test("R2 fugue_log: 500-seed differential fuzzing of computeSpanSyncState, compressSyncState, isOpKnownInSpanDvv, and exportSpanDelta against untouched v0.2 verified reference", () => {
  for (let seed = 1; seed <= 500; seed++) {
    const rand = mulberry32(seed * 0x9e3779b1)
    const replicaCount = 1 + Math.floor(rand() * 4)
    const counters = new Map<number, number>()
    const allOps: FugueOp[] = []
    const insertedIds: FugueId[] = []
    const alphabet = ["a", "b", "c", "😀", "z"]

    // Build a valid causal op log with multi-char chains, out-of-order candidates,
    // ascending deletes, and descending backspace deletes
    const totalSteps = 10 + Math.floor(rand() * 70)
    for (let s = 0; s < totalSteps; s++) {
      const r = 1 + Math.floor(rand() * replicaCount)
      if (insertedIds.length === 0 || rand() < 0.62) {
        const runLen = 1 + Math.floor(rand() * 5)
        let parent: FugueId =
          insertedIds.length === 0 || rand() < 0.25
            ? { replica: 0, counter: 0 }
            : insertedIds[Math.floor(rand() * insertedIds.length)]
        let side: "left" | "right" =
          parent.replica === 0 && parent.counter === 0 ? "right" : rand() < 0.75 ? "right" : "left"
        for (let k = 0; k < runLen; k++) {
          const nextC = (counters.get(r) ?? 0) + 1
          counters.set(r, nextC)
          const id = { replica: r, counter: nextC }
          const val = alphabet[Math.floor(rand() * alphabet.length)]
          allOps.push({ tag: "insert", id, parent, side, value: val })
          insertedIds.push(id)
          parent = id
          side = "right"
        }
      } else {
        // Delete a contiguous ascending OR descending slice of existing IDs from one replica
        const base = insertedIds[Math.floor(rand() * insertedIds.length)]
        const dir: 1 | -1 = rand() < 0.5 ? 1 : -1
        const runLen = 1 + Math.floor(rand() * 5)
        for (let k = 0; k < runLen; k++) {
          const c = base.counter + dir * k
          if (c < 1) break
          if (c > (counters.get(base.replica) ?? 0)) break
          allOps.push({ tag: "delete", target: { replica: base.replica, counter: c } })
        }
      }
    }

    // Build peer A (full causal tree) and peer B (random causally-closed OR out-of-order partial subset
    // so dots, prefixes, partial insertRun overlaps, and partial deleteRun overlaps are all exercised!)
    const treeARes = applyOpBatchChecked(makeInitialTree(), allOps)
    assert.equal(treeARes.ok, true)
    const treeA = treeARes.nodes

    // Construct peer B by keeping a random subset of ops whose parents exist (creating both
    // partial prefixes AND out-of-order counter gaps -> dots!)
    const presentInB = new Set<string>(["0:0"])
    const opsB: FugueOp[] = []
    for (const op of allOps) {
      if (op.tag === "insert") {
        const pk = `${op.parent.replica}:${op.parent.counter}`
        if (presentInB.has(pk) && rand() < 0.55) {
          opsB.push(op)
          presentInB.add(`${op.id.replica}:${op.id.counter}`)
        }
      } else {
        const tk = `${op.target.replica}:${op.target.counter}`
        if (presentInB.has(tk) && rand() < 0.5) {
          opsB.push(op)
        }
      }
    }
    const treeBRes = applyOpBatchChecked(makeInitialTree(), opsB)
    assert.equal(treeBRes.ok, true)
    const treeB = treeBRes.nodes

    // 1. computeSpanSyncState vs. compressSyncState vs. untouched computeVerifiedSyncState
    const flatB = computeVerifiedSyncState(treeB)
    const spanB = computeSpanSyncState(treeB)
    const compressedB = compressSyncState(flatB)
    assert.equal(isValidSpanSyncState(spanB), true)
    assert.equal(isValidSpanSyncState(compressedB), true)
    assert.deepEqual(spanB, compressedB)

    // Wire round-trip preserves VerifiedSpanSyncState bit-for-bit
    const wireB = toWireSpanSyncState(spanB)
    const parsedWireB = parseSpanSyncState(JSON.parse(JSON.stringify(wireB)))
    assert.notEqual(parsedWireB, null)
    assert.deepEqual(fromWireSpanSyncState(parsedWireB!), spanB)

    // 2. Exact op membership equivalence across EVERY op in allOps plus absent probe ops
    for (const op of allOps) {
      assert.equal(isOpKnownInSpanDvv(spanB, op), isOpKnownInDvvFast(flatB, op))
    }
    for (let r = 1; r <= replicaCount + 1; r++) {
      for (let c = 1; c <= 12; c++) {
        const probeIns: FugueOp = {
          tag: "insert",
          id: { replica: r, counter: c },
          parent: { replica: 0, counter: 0 },
          side: "right",
          value: "a",
        }
        const probeDel: FugueOp = { tag: "delete", target: { replica: r, counter: c } }
        assert.equal(isOpKnownInSpanDvv(spanB, probeIns), isOpKnownInDvvFast(flatB, probeIns))
        assert.equal(isOpKnownInSpanDvv(spanB, probeDel), isOpKnownInDvvFast(flatB, probeDel))
      }
    }

    // 3. exportSpanDelta exact equivalence to untouched exportDeltaVerified
    const maxRun = 1 + Math.floor(rand() * 10)
    const packedLogA = packLog(allOps, maxRun)
    const spanDelta = exportSpanDelta(packedLogA, spanB, maxRun)
    assert.equal(isValidPackedLog(spanDelta), true)
    const refDelta = exportDeltaVerified(allOps, flatB)
    assert.deepEqual(unpackLog(spanDelta), refDelta)

    // 4. Applying spanDelta to treeB converges bit-for-bit to treeA!
    const mergedRes = applyPackedBatchChecked(treeB, spanDelta)
    assert.equal(mergedRes.ok, true)
    assert.deepEqual(mergedRes.nodes, treeA)
  }
})

test("R2 fugue_log: rangeStatusInIdSpans, lookupDvvPrefixBinary, MAX_SAFE_INT, and strict parseSpanSyncState", () => {
  const spans: IdSpan[] = [
    { replica: 1, start: 2, len: 4 }, // 2..5
    { replica: 1, start: 8, len: 3 }, // 8..10
    { replica: 3, start: MAX_SAFE_INT - 2, len: 3 }, // MAX-2..MAX
  ]
  assert.equal(isValidSortedIdSpans(spans), true)
  // Covered (1) — rangeStatusInIdSpans takes inclusive [lo .. hi]
  assert.equal(rangeStatusInIdSpans(spans, 1, 2, 5), 1)
  assert.equal(rangeStatusInIdSpans(spans, 1, 3, 4), 1)
  assert.equal(rangeStatusInIdSpans(spans, 3, MAX_SAFE_INT - 2, MAX_SAFE_INT), 1)
  assert.equal(rangeStatusInIdSpans(spans, 3, MAX_SAFE_INT, MAX_SAFE_INT), 1)
  // Disjoint (-1)
  assert.equal(rangeStatusInIdSpans(spans, 1, 1, 1), -1)
  assert.equal(rangeStatusInIdSpans(spans, 1, 6, 7), -1)
  assert.equal(rangeStatusInIdSpans(spans, 1, 11, 15), -1)
  assert.equal(rangeStatusInIdSpans(spans, 2, 1, 100), -1)
  assert.equal(rangeStatusInIdSpans(spans, 4, 1, 1), -1)
  // Partial overlap (0)
  assert.equal(rangeStatusInIdSpans(spans, 1, 1, 3), 0)
  assert.equal(rangeStatusInIdSpans(spans, 1, 4, 6), 0)
  assert.equal(rangeStatusInIdSpans(spans, 1, 2, 10), 0)
  assert.equal(rangeStatusInIdSpans(spans, 3, MAX_SAFE_INT - 3, MAX_SAFE_INT - 2), 0)

  // DVV prefix binary lookup
  const entries = [
    { replica: 1, prefix: 10 },
    { replica: 5, prefix: MAX_SAFE_INT },
  ]
  assert.equal(isValidDvvEntries(entries), true)
  assert.equal(lookupDvvPrefixBinary(entries, 1), 10)
  assert.equal(lookupDvvPrefixBinary(entries, 3), 0)
  assert.equal(lookupDvvPrefixBinary(entries, 5), MAX_SAFE_INT)
  assert.equal(lookupDvvPrefixBinary(entries, 9), 0)

  // Export partial overlap on ascending AND descending deleteRuns preserves exact order & step
  const log = packLog([
    { tag: "insert", id: { replica: 1, counter: 1 }, parent: { replica: 0, counter: 0 }, side: "right", value: "a" },
    { tag: "insert", id: { replica: 1, counter: 2 }, parent: { replica: 1, counter: 1 }, side: "right", value: "b" },
    { tag: "insert", id: { replica: 1, counter: 3 }, parent: { replica: 1, counter: 2 }, side: "right", value: "c" },
    { tag: "insert", id: { replica: 1, counter: 4 }, parent: { replica: 1, counter: 3 }, side: "right", value: "d" },
    { tag: "insert", id: { replica: 1, counter: 5 }, parent: { replica: 1, counter: 4 }, side: "right", value: "e" },
    // Descending delete run: 5, 4, 3, 2, 1
    { tag: "delete", target: { replica: 1, counter: 5 } },
    { tag: "delete", target: { replica: 1, counter: 4 } },
    { tag: "delete", target: { replica: 1, counter: 3 } },
    { tag: "delete", target: { replica: 1, counter: 2 } },
    { tag: "delete", target: { replica: 1, counter: 1 } },
  ])
  const remoteState = {
    entries: [{ replica: 1, prefix: 2 }], // already knows inserts 1..2
    dots: [],
    deleted: [{ replica: 1, start: 3, len: 1 }], // already knows delete 3
  }
  const delta = exportSpanDelta(log, remoteState)
  assert.equal(delta.length, 3) // insertRun(3..5="cde"), deleteRun(5,4,step=-1), deleteRun(2,1,step=-1)
  assert.equal(delta[0].tag, "insertRun")
  assert.deepEqual(delta[0].values, ["c", "d", "e"])
  assert.deepEqual(delta[0].parent, { replica: 1, counter: 2 })
  assert.deepEqual(delta[1], { tag: "deleteRun", replica: 1, start: 5, len: 2, step: -1 })
  assert.deepEqual(delta[2], { tag: "deleteRun", replica: 1, start: 2, len: 2, step: -1 })

  // Strict parseSpanSyncState rejections
  assert.equal(parseSpanSyncState(null), null)
  assert.equal(parseSpanSyncState({ vv: {}, dots: ["1:5"], deleted: [] }), null) // legacy string dots
  assert.equal(parseSpanSyncState({ vv: {}, dots: [], deleted: ["1:5"] }), null) // legacy string deleted
  assert.equal(parseSpanSyncState({ vv: { "1": 5 }, dots: [[1, 5, 1]], deleted: [] }), null) // dot <= prefix!
  assert.equal(parseSpanSyncState({ vv: { "1": 5 }, dots: [[1, 4, 3]], deleted: [] }), null) // dot starts <= prefix!
  assert.equal(
    parseSpanSyncState({ vv: {}, dots: [[1, 1, 3], [1, 3, 2]], deleted: [] }),
    null,
  ) // overlapping dot spans
  assert.notEqual(
    parseSpanSyncState({ vv: {}, dots: [[1, 1, 2], [1, 3, 2]], deleted: [] }),
    null,
  ) // adjacent disjoint spans are valid sorted IdSpans
  assert.equal(
    parseSpanSyncState({ vv: {}, dots: [], deleted: [[1, MAX_SAFE_INT, 2]] }),
    null,
  ) // safe-int overflow
  assert.equal(
    parseSpanSyncState({ vv: {}, dots: [[1, 1, 60]], deleted: [] }, { maxEntries: 50 }),
    null,
  ) // exceeds maxEntries on logical span count
  assert.equal(
    parseSpanSyncState({ vv: {}, dots: [], deleted: [[1, 1, 60]] }, { maxEntries: 50 }),
    null,
  ) // exceeds maxEntries on logical deleted count
})

test("R2.1 review regressions: encodeIdSpan/encodePackedOp reject fractional IDs and malformed shapes", () => {
  assert.throws(() => encodeIdSpans([{ replica: 1.5, start: 1, len: 1 }]))
  assert.throws(() => encodeIdSpans([{ replica: 1, start: 1.5, len: 1 }]))
  assert.throws(() => encodeIdSpans([{ replica: 1, start: 1, len: 1.5 }]))
  assert.throws(() =>
    encodePackedOp({
      tag: "insertRun",
      id: { replica: 1.5, counter: 1 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      values: ["a"],
    }),
  )
  assert.throws(() =>
    encodePackedOp({
      tag: "insertRun",
      id: { replica: 1, counter: 1 },
      parent: { replica: 1.5, counter: 1 },
      side: "right",
      values: ["a"],
    }),
  )
  assert.throws(() =>
    encodePackedOp({
      tag: "deleteRun",
      replica: 1,
      start: 1.5,
      len: 1,
      step: 1,
    }),
  )
  assert.throws(() =>
    encodePackedOp({
      tag: "deleteRun",
      replica: 1,
      start: 1,
      len: 1.5,
      step: 1,
    }),
  )
})
