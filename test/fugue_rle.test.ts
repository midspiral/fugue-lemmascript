/**
 * Unit, boundary, stack-safety, and 500-seed multi-replica differential tests
 * for `src/fugue_rle.ts` (Milestone R3 verified in-memory span-tree refinement)
 * directly against the untouched character-level reference core (`src/fugue.ts`).
 */

import test from "node:test"
import assert from "node:assert/strict"
import {
  applyOpBatchChecked,
  buildChildIndex,
  createAnchor,
  isValidTree,
  makeInitialTree,
  planInsertFast,
  renderText,
  resolveAnchorFast,
  traverseTreeFast,
  visibleOrderFast,
  type AnchorBias,
  type FugueId,
  type FugueNode,
} from "../src/fugue.js"
import {
  computeSpanSyncStateFromSpans,
  countIdSpans,
  FugueDoc,
  intersectIdSpans,
  intersectOneIdSpan,
  mergeUnsortedIdSpans,
  subtractIdSpans,
  subtractOneIdSpan,
  unionIdSpans,
} from "../src/doc.js"
import { computeSpanSyncState, packLog, unpackLog, unpackOp, type IdSpan, type PackedOp } from "../src/fugue_log.js"
import {
  applySpanBatchChecked,
  applySpanDeleteChecked,
  applySpanInsertChecked,
  applySpanOpChecked,
  buildSpanChildIndex,
  canCoalesceSpanAt,
  coalesceSpanAt,
  compactSpans,
  createSpanAnchor,
  DEFAULT_MAX_COALESCE_SPAN_LEN,
  expandSpans,
  findSpanContaining,
  findSpanInsertPos,
  idAtVisibleSpanPos,
  isSpanTreeValid,
  makeInitialSpanTree,
  planInsertSpan,
  renderFromVisibleSpans,
  renderSpanText,
  renderSpanTextWithIndex,
  resolveSpanAnchor,
  RLE_MAX_SAFE_INT,
  spanVisibleCount,
  splitSpanAt,
  traverseSpansFast,
  traverseSpansWithIndex,
  validateInsertRunPrefix,
  visibleSpanOrder,
  type SpanNode,
} from "../src/fugue_rle.js"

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

/** Expand a span traversal order into character-level expanded node indices. */
function expandSpanOrderJS(spans: SpanNode[], spanOrder: number[]): number[] {
  const prefix = new Array<number>(spans.length + 1)
  prefix[0] = 0
  for (let i = 0; i < spans.length; i++) {
    prefix[i + 1] = prefix[i] + spans[i].len
  }
  const out: number[] = []
  for (const sIdx of spanOrder) {
    const base = prefix[sIdx]
    const len = spans[sIdx].len
    for (let k = 0; k < len; k++) {
      out.push(base + k)
    }
  }
  return out
}

function assertSpanRefinesCore(spans: SpanNode[], nodes: FugueNode[], checkAllPositions = true): void {
  assert.equal(isSpanTreeValid(spans), true)
  assert.equal(isValidTree(nodes), true)
  assert.deepEqual(expandSpans(spans), nodes)

  const spanIndex = buildSpanChildIndex(spans)
  const spanOrder = traverseSpansWithIndex(spans, spanIndex)
  assert.deepEqual(spanOrder, traverseSpansFast(spans))
  const visSpans = visibleSpanOrder(spans, spanOrder)
  const visCount = spanVisibleCount(spans, visSpans)

  const coreIndex = buildChildIndex(nodes)
  const coreOrder = traverseTreeFast(nodes)
  const coreVis = visibleOrderFast(nodes, coreOrder)

  assert.deepEqual(expandSpanOrderJS(spans, spanOrder), coreOrder)
  assert.deepEqual(expandSpanOrderJS(spans, visSpans), coreVis)
  assert.equal(visCount, coreVis.length)
  assert.equal(renderSpanText(spans), renderText(nodes))
  assert.equal(renderSpanTextWithIndex(spans, spanIndex), renderText(nodes))
  assert.equal(renderFromVisibleSpans(spans, visSpans), renderText(nodes))

  if (checkAllPositions) {
    for (let v = 0; v <= visCount; v++) {
      assert.deepEqual(
        planInsertSpan(spans, spanIndex, visSpans, v),
        planInsertFast(nodes, coreIndex, coreVis, v),
      )
      for (const bias of ["left", "right"] as AnchorBias[]) {
        assert.deepEqual(
          createSpanAnchor(spans, visSpans, v, bias),
          createAnchor(nodes, v, bias),
        )
      }
    }
    // Check out-of-bounds clamping on createSpanAnchor
    for (const v of [-5, visCount + 7]) {
      for (const bias of ["left", "right"] as AnchorBias[]) {
        assert.deepEqual(
          createSpanAnchor(spans, visSpans, v, bias),
          createAnchor(nodes, v, bias),
        )
      }
    }
    // Check resolveSpanAnchor on every node ID + absent ID
    const probeIds: FugueId[] = [
      { replica: 0, counter: 0 },
      { replica: 999, counter: 999 },
    ]
    for (const s of spans) {
      probeIds.push(s.id)
      if (s.len > 1) {
        probeIds.push({ replica: s.id.replica, counter: s.id.counter + Math.floor(s.len / 2) })
        probeIds.push({ replica: s.id.replica, counter: s.id.counter + s.len - 1 })
      }
    }
    for (const id of probeIds) {
      for (const bias of ["left", "right"] as AnchorBias[]) {
        assert.equal(
          resolveSpanAnchor(spans, spanOrder, id, bias),
          resolveAnchorFast(nodes, coreOrder, id, bias),
        )
      }
    }
  }
}

test("R3 fugue_rle: initial tree, validator rejects malformed span trees, split and bounded coalesce", () => {
  const initSpans = makeInitialSpanTree()
  const initNodes = makeInitialTree()
  assertSpanRefinesCore(initSpans, initNodes)

  // Malformed trees rejected by isSpanTreeValid
  assert.equal(isSpanTreeValid([]), false)
  // Non-deleted root
  assert.equal(
    isSpanTreeValid([{ ...initSpans[0], deleted: false }]),
    false,
  )
  // Left child of root forbidden
  assert.equal(
    isSpanTreeValid([
      initSpans[0],
      {
        id: { replica: 1, counter: 1 },
        len: 1,
        parent: { replica: 0, counter: 0 },
        side: "left",
        values: ["a"],
        deleted: false,
      },
    ]),
    false,
  )
  // Overlapping spans
  assert.equal(
    isSpanTreeValid([
      initSpans[0],
      {
        id: { replica: 1, counter: 1 },
        len: 3,
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["a", "b", "c"],
        deleted: false,
      },
      {
        id: { replica: 1, counter: 3 },
        len: 1,
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["x"],
        deleted: false,
      },
    ]),
    false,
  )
  // Unsorted spans
  assert.equal(
    isSpanTreeValid([
      initSpans[0],
      {
        id: { replica: 2, counter: 1 },
        len: 1,
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["b"],
        deleted: false,
      },
      {
        id: { replica: 1, counter: 1 },
        len: 1,
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["a"],
        deleted: false,
      },
    ]),
    false,
  )
  // Interior left attachment violates Left-only-at-start
  assert.equal(
    isSpanTreeValid([
      initSpans[0],
      {
        id: { replica: 1, counter: 1 },
        len: 3,
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["a", "b", "c"],
        deleted: false,
      },
      {
        id: { replica: 2, counter: 1 },
        len: 1,
        parent: { replica: 1, counter: 2 },
        side: "left",
        values: ["X"],
        deleted: false,
      },
    ]),
    false,
  )
  // Interior right attachment violates Right-only-at-end
  assert.equal(
    isSpanTreeValid([
      initSpans[0],
      {
        id: { replica: 1, counter: 1 },
        len: 3,
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["a", "b", "c"],
        deleted: false,
      },
      {
        id: { replica: 2, counter: 1 },
        len: 1,
        parent: { replica: 1, counter: 1 },
        side: "right",
        values: ["Y"],
        deleted: false,
      },
    ]),
    false,
  )
  // Parent cycle rejected
  assert.equal(
    isSpanTreeValid([
      initSpans[0],
      {
        id: { replica: 1, counter: 1 },
        len: 1,
        parent: { replica: 2, counter: 1 },
        side: "right",
        values: ["a"],
        deleted: false,
      },
      {
        id: { replica: 2, counter: 1 },
        len: 1,
        parent: { replica: 1, counter: 1 },
        side: "right",
        values: ["b"],
        deleted: false,
      },
    ]),
    false,
  )
  // Overflowing counter + len - 1 > MAX_SAFE_INT rejected
  assert.equal(
    isSpanTreeValid([
      initSpans[0],
      {
        id: { replica: 1, counter: RLE_MAX_SAFE_INT },
        len: 2,
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["a", "b"],
        deleted: false,
      },
    ]),
    false,
  )
  // Values length mismatch rejected
  assert.equal(
    isSpanTreeValid([
      initSpans[0],
      {
        id: { replica: 1, counter: 1 },
        len: 2,
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["a"],
        deleted: false,
      },
    ]),
    false,
  )

  // Split & bounded coalesce
  const ins: PackedOp = {
    tag: "insertRun",
    id: { replica: 1, counter: 1 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    values: ["a", "b", "c", "d", "e"],
  }
  const r1 = applySpanInsertChecked(initSpans, ins)
  assert.equal(r1.ok, true)
  assert.equal(r1.spans.length, 2)
  assert.equal(findSpanContaining(r1.spans, { replica: 1, counter: 3 }), 1)
  assert.equal(findSpanInsertPos(r1.spans, { replica: 1, counter: 1 }), 1)

  const split = splitSpanAt(r1.spans, 1, 2)
  assert.equal(split.length, 3)
  assert.equal(isSpanTreeValid(split), true)
  assert.deepEqual(expandSpans(split), expandSpans(r1.spans))

  // Respects maxCoalesceLen cap
  assert.equal(canCoalesceSpanAt(split, 1, 4), false)
  assert.equal(coalesceSpanAt(split, 1, 4), split)
  assert.equal(canCoalesceSpanAt(split, 1, 5), true)
  const merged = coalesceSpanAt(split, 1, 5)
  assert.equal(merged.length, 2)
  assert.deepEqual(expandSpans(merged), expandSpans(r1.spans))

  // Left child attached to second span prevents coalescing
  const withMidLeft = applySpanInsertChecked(split, {
    tag: "insertRun",
    id: { replica: 2, counter: 1 },
    parent: { replica: 1, counter: 3 },
    side: "left",
    values: ["X"],
  })
  assert.equal(withMidLeft.ok, true)
  assert.equal(canCoalesceSpanAt(withMidLeft.spans, 1, 100), false)
  const compacted = compactSpans(withMidLeft.spans, 100)
  assert.equal(compacted.length, withMidLeft.spans.length)
  assert.equal(renderSpanText(compacted), "abXcde")
})

test("R3 fugue_rle: prefix-overlap validation, literal no-op duplicates, gap/conflict rejection, ascending & descending deletes", () => {
  let spans = makeInitialSpanTree()
  let nodes = makeInitialTree()

  // Insert "a😀c🚀e" as one run
  const run1: PackedOp = {
    tag: "insertRun",
    id: { replica: 1, counter: 1 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    values: ["a", "😀", "c", "🚀", "e"],
  }
  const r1 = applySpanOpChecked(spans, run1)
  const c1 = applyOpBatchChecked(nodes, unpackOp(run1))
  assert.equal(r1.ok, true)
  assert.equal(c1.ok, true)
  spans = r1.spans
  nodes = c1.nodes
  assert.equal(spans.length, 2)
  assertSpanRefinesCore(spans, nodes)

  // 1. Complete duplicate insertRun -> LITERAL no-op (exact same array reference, 0 splits!)
  const dup = applySpanInsertChecked(spans, run1)
  assert.equal(dup.ok, true)
  assert.equal(dup.spans, spans)

  // 2. Partial prefix overlap: "a😀c🚀eXY" where "a😀c🚀e" already exists (even after deleting "😀c"!)
  const delMidDesc: PackedOp = { tag: "deleteRun", replica: 1, start: 3, len: 2, step: -1 }
  const rDel = applySpanDeleteChecked(spans, delMidDesc)
  const cDel = applyOpBatchChecked(nodes, unpackOp(delMidDesc))
  assert.equal(rDel.ok, true)
  assert.equal(cDel.ok, true)
  spans = rDel.spans
  nodes = cDel.nodes
  assert.equal(renderSpanText(spans), "a🚀e")
  assertSpanRefinesCore(spans, nodes)

  // Re-applying already-deleted descending or ascending deleteRun -> LITERAL no-op!
  const dupDelDesc = applySpanDeleteChecked(spans, delMidDesc)
  assert.equal(dupDelDesc.ok, true)
  assert.equal(dupDelDesc.spans, spans)
  const dupDelAsc = applySpanDeleteChecked(spans, { tag: "deleteRun", replica: 1, start: 2, len: 2, step: 1 })
  assert.equal(dupDelAsc.ok, true)
  assert.equal(dupDelAsc.spans, spans)

  // Partial overlap extending across existing split+tombstoned prefix [1..5] + fresh suffix [6..7]
  const extendRun: PackedOp = {
    tag: "insertRun",
    id: { replica: 1, counter: 1 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    values: ["a", "😀", "c", "🚀", "e", "X", "Y"],
  }
  assert.equal(validateInsertRunPrefix(spans, extendRun), 5)
  const rExt = applySpanInsertChecked(spans, extendRun)
  const cExt = applyOpBatchChecked(nodes, unpackOp(extendRun))
  assert.equal(rExt.ok, true)
  assert.equal(cExt.ok, true)
  spans = rExt.spans
  nodes = cExt.nodes
  assert.equal(renderSpanText(spans), "a🚀eXY")
  assertSpanRefinesCore(spans, nodes)

  // 3. Incompatible overlap (wrong char in existing prefix) -> atomic reject, exact same ref
  const badVal: PackedOp = {
    tag: "insertRun",
    id: { replica: 1, counter: 1 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    values: ["a", "Z", "c", "🚀", "e", "X", "Y", "W"],
  }
  const rBadVal = applySpanInsertChecked(spans, badVal)
  const cBadVal = applyOpBatchChecked(nodes, unpackOp(badVal))
  assert.equal(rBadVal.ok, false)
  assert.equal(cBadVal.ok, false)
  assert.equal(rBadVal.spans, spans)

  // 4. Gap overlap: replica 2 already has counter 3; incoming [1..4] overlaps at counter 3 with missing [1..2]
  const r2Start = applySpanInsertChecked(spans, {
    tag: "insertRun",
    id: { replica: 2, counter: 3 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    values: ["q"],
  })
  const c2Start = applyOpBatchChecked(nodes, unpackOp({
    tag: "insertRun",
    id: { replica: 2, counter: 3 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    values: ["q"],
  }))
  assert.equal(r2Start.ok, true)
  assert.equal(c2Start.ok, true)
  spans = r2Start.spans
  nodes = c2Start.nodes

  const gapRun: PackedOp = {
    tag: "insertRun",
    id: { replica: 2, counter: 1 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    values: ["m", "n", "q", "r"],
  }
  assert.equal(validateInsertRunPrefix(spans, gapRun), -1)
  const rGap = applySpanInsertChecked(spans, gapRun)
  const cGap = applyOpBatchChecked(nodes, unpackOp(gapRun))
  assert.equal(rGap.ok, false)
  assert.equal(cGap.ok, false)
  assert.equal(rGap.spans, spans)

  // 5. Atomic batch rollback: valid first op + missing-target deleteRun -> entire batch rejected unchanged!
  const badBatch: PackedOp[] = [
    {
      tag: "insertRun",
      id: { replica: 3, counter: 1 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      values: ["o", "k"],
    },
    { tag: "deleteRun", replica: 99, start: 1, len: 2, step: 1 },
  ]
  const rBadBatch = applySpanBatchChecked(spans, badBatch)
  const cBadBatch = applyOpBatchChecked(nodes, unpackLog(badBatch))
  assert.equal(rBadBatch.ok, false)
  assert.equal(cBadBatch.ok, false)
  assert.equal(rBadBatch.spans, spans)
})

test("R3 fugue_rle: MAX_SAFE_INT boundaries and O(1) interior planInsertSpan", () => {
  let spans = makeInitialSpanTree()
  let nodes = makeInitialTree()

  const hiBatch: PackedOp[] = [
    {
      tag: "insertRun",
      id: { replica: RLE_MAX_SAFE_INT, counter: RLE_MAX_SAFE_INT - 3 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      values: ["w", "x", "y", "z"],
    },
    {
      tag: "insertRun",
      id: { replica: 1, counter: 1 },
      parent: { replica: RLE_MAX_SAFE_INT, counter: RLE_MAX_SAFE_INT - 1 },
      side: "left",
      values: ["!"],
    },
    // Delete at MAX_SAFE_INT descending
    { tag: "deleteRun", replica: RLE_MAX_SAFE_INT, start: RLE_MAX_SAFE_INT, len: 1, step: -1 },
  ]
  const rs = applySpanBatchChecked(spans, hiBatch)
  const cs = applyOpBatchChecked(nodes, unpackLog(hiBatch))
  assert.equal(rs.ok, true)
  assert.equal(cs.ok, true)
  spans = rs.spans
  nodes = cs.nodes
  assert.equal(renderSpanText(spans), "wx!y")
  assertSpanRefinesCore(spans, nodes)

  // Interior planInsertSpan inside "wx" (at visIdx = 1 -> between 'w' and 'x')
  const index = buildSpanChildIndex(spans)
  const order = traverseSpansWithIndex(spans, index)
  const vis = visibleSpanOrder(spans, order)
  const interiorPlan = planInsertSpan(spans, index, vis, 1)
  assert.deepEqual(interiorPlan, {
    parent: { replica: RLE_MAX_SAFE_INT, counter: RLE_MAX_SAFE_INT - 2 },
    side: "left",
  })
  assert.deepEqual(idAtVisibleSpanPos(spans, vis, 2), { replica: 1, counter: 1 })

  // Overflowing insertRun & deleteRun rejected atomically
  assert.equal(
    applySpanInsertChecked(spans, {
      tag: "insertRun",
      id: { replica: 2, counter: RLE_MAX_SAFE_INT },
      parent: { replica: 0, counter: 0 },
      side: "right",
      values: ["a", "b"],
    }).ok,
    false,
  )
  assert.equal(
    applySpanDeleteChecked(spans, {
      tag: "deleteRun",
      replica: 2,
      start: 1,
      len: 2,
      step: -1,
    }).ok,
    false,
  )
})

test("R3 fugue_rle: 500-seed multi-replica differential fuzzer vs untouched src/fugue.ts", () => {
  const ALPHABET = ["a", "b", "c", "d", "x", "😀", "🚀", " "]
  let totalBatches = 0
  let totalRejects = 0
  let totalPartialOverlaps = 0

  for (let seed = 1; seed <= 500; seed++) {
    const rng = mulberry32(seed * 7919 + 17)
    const numReplicas = 3
    const clocks = [0, 0, 0]
    const spansList: SpanNode[][] = [makeInitialSpanTree(), makeInitialSpanTree(), makeInitialSpanTree()]
    const nodesList: FugueNode[][] = [makeInitialTree(), makeInitialTree(), makeInitialTree()]
    const replicaLogs: PackedOp[][] = [[], [], []]
    const causalGlobalLog: PackedOp[] = []
    const maxCoalesce = seed % 5 === 0 ? 1 : seed % 5 === 1 ? 4 : DEFAULT_MAX_COALESCE_SPAN_LEN

    const steps = 16
    for (let step = 0; step < steps; step++) {
      const rIdx = Math.floor(rng() * numReplicas)
      const replica = rIdx + 1
      const action = rng()

      if (action < 0.48) {
        // Local multi-char insertRun (length 1..6) at a random visible offset using planInsertSpan!
        const spans = spansList[rIdx]
        const idx = buildSpanChildIndex(spans)
        const order = traverseSpansWithIndex(spans, idx)
        const vis = visibleSpanOrder(spans, order)
        const count = spanVisibleCount(spans, vis)
        const pos = Math.floor(rng() * (count + 1))
        const plan = planInsertSpan(spans, idx, vis, pos)
        const runLen = 1 + Math.floor(rng() * 6)
        const startCounter = clocks[rIdx] + 1
        clocks[rIdx] += runLen
        const values: string[] = []
        for (let k = 0; k < runLen; k++) {
          values.push(ALPHABET[Math.floor(rng() * ALPHABET.length)])
        }
        const op: PackedOp = {
          tag: "insertRun",
          id: { replica, counter: startCounter },
          parent: plan.parent,
          side: plan.side,
          values,
        }
        const rRes = applySpanOpChecked(spansList[rIdx], op, maxCoalesce)
        const cRes = applyOpBatchChecked(nodesList[rIdx], unpackOp(op))
        assert.equal(rRes.ok, true)
        assert.equal(cRes.ok, true)
        spansList[rIdx] = rRes.spans
        nodesList[rIdx] = cRes.nodes
        replicaLogs[rIdx].push(op)
        causalGlobalLog.push(op)
        totalBatches++
      } else if (action < 0.72) {
        // Local ascending or descending deleteRun (targeting existing visible or mixed range)
        const spans = spansList[rIdx]
        if (spans.length > 1) {
          const pick = 1 + Math.floor(rng() * (spans.length - 1))
          const s = spans[pick]
          const off = Math.floor(rng() * s.len)
          const delLen = 1 + Math.floor(rng() * (s.len - off))
          const desc = rng() < 0.5
          const op: PackedOp = desc
            ? { tag: "deleteRun", replica: s.id.replica, start: s.id.counter + off + delLen - 1, len: delLen, step: -1 }
            : { tag: "deleteRun", replica: s.id.replica, start: s.id.counter + off, len: delLen, step: 1 }
          const rRes = applySpanOpChecked(spansList[rIdx], op, maxCoalesce)
          const cRes = applyOpBatchChecked(nodesList[rIdx], unpackOp(op))
          assert.equal(rRes.ok, cRes.ok)
          assert.equal(rRes.ok, true)
          spansList[rIdx] = rRes.spans
          nodesList[rIdx] = cRes.nodes
          replicaLogs[rIdx].push(op)
          causalGlobalLog.push(op)
          totalBatches++
        }
      } else if (action < 0.88) {
        // Deliver a prefix/slice/duplicate or partial-overlap run from another replica!
        const src = (rIdx + 1 + Math.floor(rng() * (numReplicas - 1))) % numReplicas
        const srcLog = replicaLogs[src]
        if (srcLog.length > 0) {
          const take = 1 + Math.floor(rng() * srcLog.length)
          const rawBatch = srcLog.slice(0, take)
          // Occasionally send a partial-prefix insertRun first, then the full insertRun!
          const firstOp = rawBatch[rawBatch.length - 1]
          if (firstOp.tag === "insertRun" && firstOp.values.length >= 2 && rng() < 0.5) {
            const cut = 1 + Math.floor(rng() * (firstOp.values.length - 1))
            const prefixOp: PackedOp = {
              tag: "insertRun",
              id: firstOp.id,
              parent: firstOp.parent,
              side: firstOp.side,
              values: firstOp.values.slice(0, cut),
            }
            const preBatch = [...rawBatch.slice(0, -1), prefixOp]
            const rp = applySpanBatchChecked(spansList[rIdx], preBatch, maxCoalesce)
            const cp = applyOpBatchChecked(nodesList[rIdx], unpackLog(preBatch))
            assert.equal(rp.ok, cp.ok)
            if (rp.ok) {
              spansList[rIdx] = rp.spans
              nodesList[rIdx] = cp.nodes
              totalPartialOverlaps++
            }
          }
          const rRes = applySpanBatchChecked(spansList[rIdx], rawBatch, maxCoalesce)
          const cRes = applyOpBatchChecked(nodesList[rIdx], unpackLog(rawBatch))
          assert.equal(rRes.ok, cRes.ok)
          if (rRes.ok) {
            spansList[rIdx] = rRes.spans
            nodesList[rIdx] = cRes.nodes
          } else {
            assert.equal(rRes.spans, spansList[rIdx])
            totalRejects++
          }
          totalBatches++
        }
      } else {
        // Adversarial rejection cases: missing parent, conflicting duplicate, gap overlap, or missing delete
        const kind = Math.floor(rng() * 4)
        let badOp: PackedOp
        if (kind === 0) {
          badOp = {
            tag: "insertRun",
            id: { replica: 9, counter: 1 },
            parent: { replica: 9, counter: 999 },
            side: "right",
            values: ["!"],
          }
        } else if (kind === 1 && spansList[rIdx].length > 1) {
          const s = spansList[rIdx][1]
          badOp = {
            tag: "insertRun",
            id: s.id,
            parent: s.parent,
            side: s.side,
            values: [s.values[0] === "Z" ? "Q" : "Z", ...s.values.slice(1)],
          }
        } else if (kind === 2) {
          badOp = { tag: "deleteRun", replica: 7, start: 50, len: 3, step: -1 }
        } else {
          badOp = {
            tag: "insertRun",
            id: { replica: 8, counter: 1 },
            parent: { replica: 0, counter: 0 },
            side: "left",
            values: ["!"],
          }
        }
        const rRes = applySpanOpChecked(spansList[rIdx], badOp, maxCoalesce)
        const cRes = applyOpBatchChecked(nodesList[rIdx], unpackOp(badOp))
        assert.equal(rRes.ok, cRes.ok)
        assert.equal(rRes.ok, false)
        assert.equal(rRes.spans, spansList[rIdx])
        totalRejects++
      }

      if (rng() < 0.25) {
        spansList[rIdx] = compactSpans(spansList[rIdx], maxCoalesce)
      }

      // Check full equivalence on every step for first 80 seeds and every 4th step thereafter
      const fullCheck = seed <= 80 || step % 4 === 3
      assertSpanRefinesCore(spansList[rIdx], nodesList[rIdx], fullCheck)
    }

    // Full cross-replica convergence check: deliver ops in distinct per-replica orders until fixed point
    const allOps = packLog(unpackLog(causalGlobalLog))
    for (let r = 0; r < numReplicas; r++) {
      // Build a per-replica delivery permutation of all peer ops (distinct cyclic order + reversed on r === 2)
      const queue: PackedOp[] = []
      for (let d = 1; d < numReplicas; d++) {
        const src = (r + d) % numReplicas
        queue.push(...replicaLogs[src])
      }
      if (r === 2) queue.reverse()
      let remaining = queue
      const maxPasses = queue.length + 2
      let guard = 0
      while (remaining.length > 0 && guard <= maxPasses) {
        const nextRemaining: PackedOp[] = []
        for (const op of remaining) {
          const rRes = applySpanOpChecked(spansList[r], op, maxCoalesce)
          const cRes = applyOpBatchChecked(nodesList[r], unpackOp(op))
          assert.equal(rRes.ok, cRes.ok)
          if (rRes.ok) {
            spansList[r] = rRes.spans
            nodesList[r] = cRes.nodes
          } else {
            assert.equal(rRes.spans, spansList[r])
            nextRemaining.push(op)
          }
        }
        assert.ok(nextRemaining.length < remaining.length, "causal delivery must make progress")
        remaining = nextRemaining
        guard++
      }
      assert.equal(remaining.length, 0)
      assertSpanRefinesCore(spansList[r], nodesList[r], seed <= 100)
    }
    // All 3 replicas converge identically!
    assert.deepEqual(expandSpans(spansList[0]), expandSpans(spansList[1]))
    assert.deepEqual(expandSpans(spansList[1]), expandSpans(spansList[2]))
    assert.equal(renderSpanText(spansList[0]), renderSpanText(spansList[1]))
    assert.equal(renderSpanText(spansList[1]), renderSpanText(spansList[2]))
    // Replaying the packed combined causal log from scratch yields the identical tree
    const freshSpan = applySpanBatchChecked(makeInitialSpanTree(), allOps, maxCoalesce)
    assert.equal(freshSpan.ok, true)
    assert.deepEqual(expandSpans(freshSpan.spans), expandSpans(spansList[0]))
  }

  assert.ok(totalBatches > 5000)
  assert.ok(totalRejects > 500)
  assert.ok(totalPartialOverlaps > 100)
})

test("R3 fugue_rle: 50,000-character paste compression and 50,000-span deep chain O(1) stack safety", () => {
  // 1. 50,000-char paste stays 2 spans (ROOT + 1 span of 50,000 chars)
  const N = 50_000
  const pasteValues = new Array<string>(N)
  for (let i = 0; i < N; i++) {
    pasteValues[i] = String.fromCharCode(97 + (i % 26))
  }
  const pasteOp: PackedOp = {
    tag: "insertRun",
    id: { replica: 1, counter: 1 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    values: pasteValues,
  }
  const rPaste = applySpanInsertChecked(makeInitialSpanTree(), pasteOp)
  assert.equal(rPaste.ok, true)
  assert.equal(rPaste.spans.length, 2)
  assert.equal(isSpanTreeValid(rPaste.spans), true)

  let spans = rPaste.spans
  // 20 mid-span splits + 20 descending/ascending range deletions
  for (let m = 0; m < 20; m++) {
    const idx = buildSpanChildIndex(spans)
    const order = traverseSpansWithIndex(spans, idx)
    const vis = visibleSpanOrder(spans, order)
    const pos = Math.min(m * 1000 + 500, spanVisibleCount(spans, vis))
    const plan = planInsertSpan(spans, idx, vis, pos)
    const ins = applySpanInsertChecked(spans, {
      tag: "insertRun",
      id: { replica: 2, counter: m * 3 + 1 },
      parent: plan.parent,
      side: plan.side,
      values: ["!", "?", "#"],
    })
    assert.equal(ins.ok, true)
    spans = ins.spans

    const delStart = m * 2000 + 100
    const delOp: PackedOp =
      m % 2 === 0
        ? { tag: "deleteRun", replica: 1, start: delStart, len: 50, step: 1 }
        : { tag: "deleteRun", replica: 1, start: delStart + 49, len: 50, step: -1 }
    const del = applySpanDeleteChecked(spans, delOp)
    assert.equal(del.ok, true)
    spans = del.spans
  }

  // Still heavily compressed (< 100 spans for 50,060 logical nodes!)
  assert.ok(spans.length < 100, `Expected < 100 spans, got ${spans.length}`)
  assert.equal(isSpanTreeValid(spans), true)
  const text = renderSpanText(spans)
  assert.equal(text.length, N + 20 * 3 - 20 * 50)
  const anchor = createSpanAnchor(
    spans,
    visibleSpanOrder(spans, traverseSpansFast(spans)),
    25_000,
    "left",
  )
  assert.equal(resolveSpanAnchor(spans, traverseSpansFast(spans), anchor.id, anchor.bias), 25_000)

  // 2. Adversarial 50,000-span deep chain (zero coalescing): verifies O(1) JS call stack everywhere!
  const D = 50_000
  const deepSpans: SpanNode[] = [makeInitialSpanTree()[0]]
  for (let i = 1; i <= D; i++) {
    deepSpans.push({
      id: { replica: 1, counter: i },
      len: 1,
      parent: i === 1 ? { replica: 0, counter: 0 } : { replica: 1, counter: i - 1 },
      side: i === 1 ? "right" : i % 2 === 0 ? "left" : "right",
      values: [i % 2 === 0 ? "L" : "R"],
      deleted: false,
    })
  }
  assert.equal(isSpanTreeValid(deepSpans), true)
  const deepIdx = buildSpanChildIndex(deepSpans)
  const deepOrder = traverseSpansWithIndex(deepSpans, deepIdx)
  assert.equal(deepOrder.length, D + 1)
  const deepVis = visibleSpanOrder(deepSpans, deepOrder)
  assert.equal(spanVisibleCount(deepSpans, deepVis), D)
  const deepText = renderFromVisibleSpans(deepSpans, deepVis)
  assert.equal(deepText.length, D)
  const deepPlan = planInsertSpan(deepSpans, deepIdx, deepVis, 0)
  assert.equal(deepPlan.side, "left")
  const deepAnchor = createSpanAnchor(deepSpans, deepVis, Math.floor(D / 2), "right")
  assert.equal(resolveSpanAnchor(deepSpans, deepOrder, deepAnchor.id, deepAnchor.bias), Math.floor(D / 2))
})

test("R3.1 review regressions: defensive cloning, fractional coordinate rejection, mutable input isolation, and O(S log S) compactSpans / buildSpanChildIndex", () => {
  // 1. P1: getPackedOpLog(2), exportPackedDelta(state, 2), exportDelta(), getOpLog() never leak mutable IDs
  const doc = new FugueDoc(1)
  doc.insert(0, "abcde")
  const emptyDoc = new FugueDoc(2)
  const emptyState = emptyDoc.getSyncState()

  const packed2 = doc.getPackedOpLog(2)
  assert.equal(packed2[0].tag, "insertRun")
  if (packed2[0].tag === "insertRun") {
    packed2[0].id.counter = 999
    packed2[0].parent.counter = 999
    packed2[0].values[0] = "Z"
  }
  assert.equal(doc.toString(), "abcde")
  assert.deepEqual(doc.getPackedOpLog(2)[0], {
    tag: "insertRun",
    id: { replica: 1, counter: 1 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    values: ["a", "b"],
  })

  const deltaPacked2 = doc.exportPackedDelta(emptyState, 2)
  if (deltaPacked2[0].tag === "insertRun") {
    deltaPacked2[0].id.counter = 888
    deltaPacked2[0].parent.counter = 888
    deltaPacked2[0].values[0] = "Y"
  }
  assert.equal(doc.toString(), "abcde")

  const deltaPlain = doc.exportDelta(emptyState)
  if (deltaPlain[0].tag === "insert") {
    deltaPlain[0].id.counter = 777
    deltaPlain[0].parent.counter = 777
  }
  const opLog = doc.getOpLog()
  if (opLog[0].tag === "insert") {
    opLog[0].id.counter = 666
  }
  const peer = new FugueDoc(2)
  peer.applyDelta(doc.exportDelta(peer.getSyncState()))
  assert.equal(peer.toString(), "abcde")
  assert.equal(FugueDoc.treesEqual(doc, peer), true)

  // 2. P2: fractional coordinates rejected at public boundary without corrupting SpanNode[]
  const base = applySpanInsertChecked(makeInitialSpanTree(), {
    tag: "insertRun",
    id: { replica: 1, counter: 1 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    values: ["a", "b", "c"],
  })
  assert.equal(base.ok, true)
  const fracDel: PackedOp = { tag: "deleteRun", replica: 1, start: 1.5, len: 1, step: 1 }
  const rFracDel = applySpanOpChecked(base.spans, fracDel)
  assert.equal(rFracDel.ok, false)
  assert.equal(rFracDel.spans, base.spans)
  assert.equal(isSpanTreeValid(rFracDel.spans), true)

  const fracIns: PackedOp = {
    tag: "insertRun",
    id: { replica: 2, counter: 1.5 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    values: ["x"],
  }
  assert.equal(applySpanInsertChecked(base.spans, fracIns).ok, false)
  assert.equal(applySpanBatchChecked(base.spans, [fracIns]).ok, false)
  assert.equal(validateInsertRunPrefix(base.spans, fracIns), -1)
  assert.equal(
    isSpanTreeValid([
      base.spans[0],
      {
        id: { replica: 1, counter: 1.5 },
        len: 1,
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["a"],
        deleted: false,
      },
    ]),
    false,
  )

  // 3. P2: mutating caller-owned values/id/parent after insert cannot corrupt SpanNode[]
  const callerValues = ["h", "i"]
  const callerId = { replica: 2, counter: 1 }
  const callerParent = { replica: 1, counter: 3 }
  const callerOp: PackedOp = {
    tag: "insertRun",
    id: callerId,
    parent: callerParent,
    side: "right",
    values: callerValues,
  }
  const rMut = applySpanOpChecked(base.spans, callerOp)
  assert.equal(rMut.ok, true)
  callerValues[0] = "X"
  callerValues.push("!")
  callerId.counter = 999
  callerParent.counter = 999
  assert.equal(isSpanTreeValid(rMut.spans), true)
  assert.equal(renderSpanText(rMut.spans), "abchi")

  // 4. O(S log S + N) compactSpans on 10,000 mergeable singleton tombstones (was ~2.15s quadratic!)
  const M = 10_000
  const tombSpans: SpanNode[] = [makeInitialSpanTree()[0]]
  for (let i = 1; i <= M; i++) {
    tombSpans.push({
      id: { replica: 1, counter: i },
      len: 1,
      parent: i === 1 ? { replica: 0, counter: 0 } : { replica: 1, counter: i - 1 },
      side: "right",
      values: ["a"],
      deleted: true,
    })
  }
  assert.equal(isSpanTreeValid(tombSpans), true)
  const t0 = performance.now()
  const compacted = compactSpans(tombSpans, M)
  const compactMs = performance.now() - t0
  assert.equal(compacted.length, 2)
  assert.equal(compacted[1].len, M)
  assert.equal(isSpanTreeValid(compacted), true)
  assert.ok(compactMs < 500, `compactSpans on 10k singletons took ${compactMs.toFixed(1)}ms`)

  // 5. O(S log S) buildSpanChildIndex on 20,000 wide siblings attached to ROOT (was quadratic!)
  const W = 20_000
  const wideSpans: SpanNode[] = [makeInitialSpanTree()[0]]
  for (let i = 1; i <= W; i++) {
    wideSpans.push({
      id: { replica: i, counter: 1 },
      len: 1,
      parent: { replica: 0, counter: 0 },
      side: "right",
      values: ["x"],
      deleted: false,
    })
  }
  const t1 = performance.now()
  const wideIdx = buildSpanChildIndex(wideSpans)
  const wideMs = performance.now() - t1
  assert.equal(wideIdx.rights[0].length, W)
  assert.equal(wideIdx.rights[0][0], 1)
  assert.equal(wideIdx.rights[0][W - 1], W)
  assert.ok(wideMs < 500, `buildSpanChildIndex on 20k wide siblings took ${wideMs.toFixed(1)}ms`)
})

test("R4 FugueDoc: computeSpanSyncStateFromSpans & IdSpan algebra match reference oracles across 300 seeds", () => {
  // 1. computeSpanSyncStateFromSpans === computeSpanSyncState(expandSpans(spans))
  for (let seed = 1; seed <= 300; seed++) {
    const rng = mulberry32(seed * 9973 + 5)
    const doc = new FugueDoc(1)
    const peer = new FugueDoc(2)
    for (let step = 0; step < 12; step++) {
      const target = rng() < 0.5 ? doc : peer
      if (rng() < 0.7 || target.length === 0) {
        const pos = Math.floor(rng() * (target.length + 1))
        const len = 1 + Math.floor(rng() * 4)
        target.insert(pos, "x".repeat(len))
      } else {
        const pos = Math.floor(rng() * target.length)
        const cnt = 1 + Math.floor(rng() * Math.min(3, target.length - pos))
        target.delete(pos, cnt)
      }
      if (rng() < 0.35) {
        const d1 = doc.exportPackedDelta(peer.getSyncState())
        const d2 = peer.exportPackedDelta(doc.getSyncState())
        peer.applyPackedDelta(d1)
        doc.applyPackedDelta(d2)
      }
    }
    for (const d of [doc, peer]) {
      const spans = d.getSpanTree()
      assert.equal(isSpanTreeValid(spans), true)
      assert.deepEqual(
        computeSpanSyncStateFromSpans(spans),
        computeSpanSyncState(expandSpans(spans)),
      )
    }
  }

  // 2. IdSpan set algebra differential check vs naive Set<string> across 200 seeds
  const toSet = (spans: readonly IdSpan[]): Set<string> => {
    const out = new Set<string>()
    for (const sp of spans) {
      for (let k = 0; k < sp.len; k++) out.add(`${sp.replica}:${sp.start + k}`)
    }
    return out
  }
  const setsEqual = (a: Set<string>, b: Set<string>): boolean => {
    if (a.size !== b.size) return false
    for (const x of a) if (!b.has(x)) return false
    return true
  }
  for (let seed = 1; seed <= 200; seed++) {
    const rng = mulberry32(seed * 4099 + 11)
    const makeRandomSpans = (): IdSpan[] => {
      const raw: IdSpan[] = []
      const count = Math.floor(rng() * 12)
      for (let i = 0; i < count; i++) {
        raw.push({
          replica: 1 + Math.floor(rng() * 3),
          start: 1 + Math.floor(rng() * 25),
          len: 1 + Math.floor(rng() * 6),
        })
      }
      return mergeUnsortedIdSpans(raw)
    }
    const a = makeRandomSpans()
    const b = makeRandomSpans()
    const sa = toSet(a)
    const sb = toSet(b)

    const u = unionIdSpans(a, b)
    const expectedUnion = new Set([...sa, ...sb])
    assert.equal(setsEqual(toSet(u), expectedUnion), true)
    assert.equal(countIdSpans(u), expectedUnion.size)

    const sub = subtractIdSpans(a, b)
    const expectedSub = new Set([...sa].filter((x) => !sb.has(x)))
    assert.equal(setsEqual(toSet(sub), expectedSub), true)
    assert.equal(countIdSpans(sub), expectedSub.size)

    const inter = intersectIdSpans(a, b)
    const expectedInter = new Set([...sa].filter((x) => sb.has(x)))
    assert.equal(setsEqual(toSet(inter), expectedInter), true)
    assert.equal(countIdSpans(inter), expectedInter.size)

    for (const sp of a) {
      assert.deepEqual(intersectOneIdSpan(sp, b), intersectIdSpans([sp], b))
      assert.deepEqual(subtractOneIdSpan(sp, b), subtractIdSpans([sp], b))
    }
  }
})

test("R4 FugueDoc: differential fuzzing of span-backed FugueDoc (fast paths, compact undo/redo, treesEqual) vs untouched src/fugue.ts", () => {
  const ALPHABET = ["a", "b", "c", "😀", "z"]
  for (let seed = 1; seed <= 200; seed++) {
    const rng = mulberry32(seed * 6151 + 29)
    const a = new FugueDoc(1)
    const b = new FugueDoc(2)

    for (let step = 0; step < 30; step++) {
      const d = rng() < 0.6 ? a : b
      const act = rng()
      if (act < 0.30) {
        // Sequential append (exercises Fast Path 1!)
        const ch = ALPHABET[Math.floor(rng() * ALPHABET.length)]
        d.insert(d.length, ch)
      } else if (act < 0.45 && d.length > 0) {
        // Repeated Backspace at end (exercises Fast Path 2!)
        d.delete(d.length - 1, 1)
      } else if (act < 0.55 && d.length > 0) {
        // Forward Delete at 0 (exercises Fast Path 2b / Fast Path 3!)
        d.delete(0, 1)
      } else if (act < 0.72) {
        // Arbitrary interior insert / replace
        const pos = Math.floor(rng() * (d.length + 1))
        const del = d.length > pos && rng() < 0.4 ? 1 + Math.floor(rng() * Math.min(3, d.length - pos)) : 0
        const len = 1 + Math.floor(rng() * 4)
        let str = ""
        for (let k = 0; k < len; k++) str += ALPHABET[Math.floor(rng() * ALPHABET.length)]
        if (del > 0) d.replace(pos, del, str)
        else d.insert(pos, str)
      } else if (act < 0.82 && d.canUndo()) {
        d.undo()
      } else if (act < 0.88 && d.canRedo()) {
        d.redo()
      } else {
        // Sync deltas both ways
        const da = a.exportPackedDelta(b.getSyncState())
        const db = b.exportPackedDelta(a.getSyncState())
        b.applyPackedDelta(da)
        a.applyPackedDelta(db)
      }

      // Span tree validity must hold after EVERY SINGLE step!
      assert.equal(isSpanTreeValid(d.getSpanTree()), true, `seed ${seed} step ${step}: invalid spans`)
    }

    // Final convergence + exact refinement vs untouched src/fugue.ts
    b.applyPackedDelta(a.exportPackedDelta(b.getSyncState()))
    a.applyPackedDelta(b.exportPackedDelta(a.getSyncState()))
    assert.equal(a.toString(), b.toString(), `seed ${seed}: text diverged`)
    assert.equal(FugueDoc.treesEqual(a, b), true, `seed ${seed}: treesEqual failed`)

    const coreA = applyOpBatchChecked(makeInitialTree(), a.getOpLog())
    assert.equal(coreA.ok, true)
    assert.deepEqual(expandSpans(a.getSpanTree()), coreA.nodes, `seed ${seed}: expandSpans != core`)
    assert.equal(a.toString(), renderText(coreA.nodes), `seed ${seed}: renderText mismatch`)
  }

  // Explicitly verify FugueDoc.treesEqual across DIFFERENT span boundaries!
  const doc1 = new FugueDoc(1)
  doc1.insert(0, "abcdefghij") // 1 span of len 10
  assert.equal(doc1.spanCount, 2)

  const doc2 = new FugueDoc(2)
  // Apply ops 1..10 interleaved with a split-inducing peer insert then check another pair:
  // Apply doc1's ops in chunks with maxCoalesce = 1 via save/load or single-char apply
  const ops = doc1.getOpLog()
  const doc3 = new FugueDoc(3)
  // Apply [0,1,2,3,4], then [5,6,7,8,9] after splitting by a peer op on neither — instead apply
  // odd/even out-of-order so spans differ before compact()
  for (let i = ops.length - 1; i >= 0; i--) {
    doc3.applyRemoteOps([ops[i]])
  }
  assert.equal(FugueDoc.treesEqual(doc1, doc3), true)
  doc3.compact()
  assert.equal(FugueDoc.treesEqual(doc1, doc3), true)
})

test("R4 FugueDoc: 10,000 individual backspaces stay bounded and fast, and 250k paste/delete/undo/redo stays compressed", () => {
  // 1. Reviewer's 10,000 individual backspaces benchmark
  const bs = new FugueDoc(1)
  bs.insert(0, "a".repeat(10_000))
  assert.equal(bs.spanCount, 2)
  const t0 = performance.now()
  for (let i = 10_000; i > 0; i--) {
    bs.delete(i - 1, 1)
  }
  const bsMs = performance.now() - t0
  assert.equal(bs.toString(), "")
  assert.equal(bs.nodeCount, 10_001)
  assert.ok(bs.spanCount <= 50, `expected bounded tombstone spans <= 50, got ${bs.spanCount}`)
  assert.ok(bs.getPackedOpLogLength() <= 4, `expected compressed descending deleteRun, got ${bs.getPackedOpLogLength()}`)
  assert.equal(isSpanTreeValid(bs.getSpanTree()), true)
  assert.ok(bsMs < 500, `10,000 backspaces took ${bsMs.toFixed(1)}ms`)

  const tComp = performance.now()
  bs.compact()
  const compMs = performance.now() - tComp
  assert.equal(isSpanTreeValid(bs.getSpanTree()), true)
  assert.ok(compMs < 200, `compact() after 10k backspaces took ${compMs.toFixed(1)}ms`)

  // 2. 250,000-character paste + full delete + undo + redo stays compressed in spans, log, and undo stack
  const big = new FugueDoc(1)
  const payload = "x".repeat(250_000)
  big.insert(0, payload)
  assert.equal(big.spanCount, 2, "250k paste is 1 live SpanNode (+ ROOT)")
  assert.equal(big.getPackedOpLogLength(), 25, "250k paste is 25 PackedOp runs (10k each)")
  assert.equal(big.length, 250_000)

  big.delete(0, 250_000)
  assert.equal(big.spanCount, 2, "whole-span delete flips 1 boolean (still 2 spans)")
  assert.equal(big.length, 0)
  assert.equal(big.toString(), "")

  big.undo()
  assert.equal(big.length, 250_000)
  assert.equal(big.spanCount, 3, "tombstoned 250k + restored 250k = 3 spans total")

  big.redo()
  assert.equal(big.length, 0)
  assert.ok(big.spanCount <= 30, `expected <= 30 spans after 250k undo/redo, got ${big.spanCount}`)
  assert.equal(isSpanTreeValid(big.getSpanTree()), true)
})
