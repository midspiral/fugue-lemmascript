/**
 * Comprehensive Test Suite for `fugue-lemmascript`:
 *   1. Forward Non-Interleaving (concurrent typing at same cursor: "hello" + "world")
 *   2. Backward Non-Interleaving (concurrent prepending right-to-left — the exact case
 *      where Yjs/YATA interleaves and Fugue stays cleanly grouped!)
 *   3. Adversarial 3-Replica Chaos Convergence Fuzzing (200 random ops, shuffled/reversed/
 *      duplicated delivery, causal pending buffer, delta sync -> exact SEC tree equality)
 *   4. Tombstone-Safe Cursor Anchors (`createAnchor`, `resolveAnchor` under remote edits & deletes)
 *   5. Collaborative Local Undo / Redo under Concurrent Remote Edits
 *   6. Version-Vector Delta Sync Minimality & JSON Persistence (`save` / `FugueDoc.load`)
 *   7. 1,500-Character Performance Sanity Check
 */

import { test } from "node:test"
import assert from "node:assert/strict"
import {
  FugueDoc,
  applyOp,
  applyOpBatchChecked,
  applyOpFast,
  applyTextDiff,
  applyTextEdit,
  binaryFindInsertPos,
  binaryFindNode,
  buildChildIndex,
  canApplyOp,
  canApplyOpFast,
  chunkOps,
  codePointToUtf16Offset,
  computeSpanSyncState,
  computeVerifiedSyncState,
  createAnchor as coreCreateAnchor,
  exportDeltaVerified,
  findIdIndex,
  findInsertPos,
  findNodeIndex,
  fromWireSpanSyncState,
  fromWireSyncState,
  isOpKnownInDvvFast,
  isOpKnownInSpanDvv,
  isSingleCodePoint,
  isValidTree,
  parseCursorAnchor,
  parseFugueId,
  parseFugueOp,
  parseFugueOps,
  parseSyncState,
  parseVerifiedSyncState,
  planInsert,
  planInsertFast,
  planTextEdit,
  renderFromOrderFast,
  renderText,
  resolveAnchor as coreResolveAnchor,
  resolveAnchorFast,
  toWireSyncState,
  traverseTree,
  traverseTreeFast,
  traverseTreeWithIndex,
  utf16ToCodePointOffset,
  visibleOrder,
  visibleOrderFast,
  type FugueOp,
} from "../src/index"

function syncBidirectional(a: FugueDoc, b: FugueDoc): void {
  const dAB = a.exportDelta(b.getSyncState())
  const dBA = b.exportDelta(a.getSyncState())
  b.applyDelta(dAB)
  a.applyDelta(dBA)
}

function mulberry32(seed: number): () => number {
  let s = seed >>> 0
  return () => {
    s = (s + 0x6d2b79f5) >>> 0
    let t = Math.imul(s ^ (s >>> 15), 1 | s)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

function shuffle<T>(arr: T[], rand: () => number): T[] {
  const copy = arr.slice()
  for (let i = copy.length - 1; i > 0; i--) {
    const j = Math.floor(rand() * (i + 1))
    const tmp = copy[i]
    copy[i] = copy[j]
    copy[j] = tmp
  }
  return copy
}

test("Forward Non-Interleaving: concurrent typing at the same cursor never scrambles characters", () => {
  const alice = new FugueDoc(1)
  const bob = new FugueDoc(2)

  // Shared base text
  const baseOps = alice.insert(0, "[]")
  bob.applyRemoteOps(baseOps)
  assert.equal(alice.toString(), "[]")
  assert.equal(bob.toString(), "[]")

  // Offline concurrent typing inside `[|]`
  alice.insert(1, "hello")
  bob.insert(1, "world")

  syncBidirectional(alice, bob)

  assert.equal(alice.toString(), bob.toString())
  assert.equal(FugueDoc.treesEqual(alice, bob), true)
  assert.ok(
    alice.toString() === "[helloworld]" || alice.toString() === "[worldhello]",
    `expected non-interleaved merge, got ${JSON.stringify(alice.toString())}`,
  )
})

test("Backward Non-Interleaving: concurrent prepending right-to-left stays contiguous (beating Yjs/YATA!)", () => {
  const alice = new FugueDoc(1)
  const bob = new FugueDoc(2)

  const baseOps = alice.insert(0, "!")
  bob.applyRemoteOps(baseOps)

  // Alice prepends "3", then "2", then "1" at index 0 -> produces "123!"
  alice.insert(0, "3")
  alice.insert(0, "2")
  alice.insert(0, "1")
  assert.equal(alice.toString(), "123!")

  // Bob concurrently prepends "C", then "B", then "A" at index 0 -> produces "ABC!"
  bob.insert(0, "C")
  bob.insert(0, "B")
  bob.insert(0, "A")
  assert.equal(bob.toString(), "ABC!")

  syncBidirectional(alice, bob)

  assert.equal(alice.toString(), bob.toString())
  assert.equal(FugueDoc.treesEqual(alice, bob), true)
  assert.ok(
    alice.toString() === "123ABC!" || alice.toString() === "ABC123!",
    `expected backward non-interleaving ("123ABC!" or "ABC123!"), got ${JSON.stringify(alice.toString())}`,
  )
})

test("Adversarial 3-replica chaos fuzzing: out-of-order, reversed, & duplicated ops converge bit-for-bit", () => {
  const rand = mulberry32(0x1337c0de)
  const peers = [new FugueDoc(1), new FugueDoc(2), new FugueDoc(3)]
  const allOps: FugueOp[] = []

  // Round 1: 3 replicas perform 120 random concurrent offline edits + partial random deliveries
  for (let step = 0; step < 120; step++) {
    const p = peers[Math.floor(rand() * peers.length)]
    const roll = rand()

    if (roll < 0.65 || p.length === 0) {
      const pos = Math.floor(rand() * (p.length + 1))
      const alphabet = "abcdefXYZ"
      const ch = alphabet[Math.floor(rand() * alphabet.length)]
      allOps.push(...p.insert(pos, ch))
    } else if (roll < 0.85) {
      const pos = Math.floor(rand() * p.length)
      allOps.push(...p.delete(pos, 1))
    } else if (p.canUndo()) {
      allOps.push(...p.undo())
    }

    // Occasionally deliver a scrambled out-of-order + duplicated subset to a random peer
    if (step % 5 === 0 && allOps.length > 0) {
      const target = peers[Math.floor(rand() * peers.length)]
      const sample = shuffle(allOps, rand).slice(0, Math.min(8, allOps.length))
      target.applyRemoteOps([...sample, ...sample])
    }
  }

  // Deliver ALL ops in three completely different adversarial orders:
  //   - peer 0: reversed + duplicated
  //   - peer 1: random permutation + duplicated
  //   - peer 2: delta sync from peer 0 then peer 1
  const reversed = allOps.slice().reverse()
  peers[0].applyRemoteOps([...reversed, ...reversed])
  peers[1].applyRemoteOps([...shuffle(allOps, rand), ...shuffle(allOps, rand)])
  syncBidirectional(peers[0], peers[2])
  syncBidirectional(peers[1], peers[2])

  for (const p of peers) {
    assert.equal(p.pendingCount, 0, `peer ${p.replicaId} should have drained all pending ops`)
    assert.equal(isValidTree(p.getTree()), true, `peer ${p.replicaId} tree valid`)
    // Verify O(log N) binaryFindNode matches linear findNodeIndex for every node
    const tree = p.getTree()
    for (let i = 0; i < tree.length; i++) {
      assert.equal(binaryFindNode(tree, tree[i].id), findNodeIndex(tree, tree[i].id))
    }
  }

  assert.equal(peers[0].toString(), peers[1].toString())
  assert.equal(peers[1].toString(), peers[2].toString())
  assert.equal(FugueDoc.treesEqual(peers[0], peers[1]), true)
  assert.equal(FugueDoc.treesEqual(peers[1], peers[2]), true)
})

test("Tombstone-safe Cursor Anchors survive remote insertions & remote deletion of the anchored char", () => {
  const alice = new FugueDoc(1)
  const bob = new FugueDoc(2)

  bob.applyRemoteOps(alice.insert(0, "hello world"))

  // Alice places cursor right after "hello" (index 5)
  const cursor = alice.createAnchor(5, "right")
  assert.equal(alice.resolveAnchor(cursor), 5)

  // Bob inserts "dear " at index 0 -> Alice's cursor shifts cleanly from 5 to 10!
  alice.applyRemoteOps(bob.insert(0, "dear "))
  assert.equal(alice.toString(), "dear hello world")
  assert.equal(alice.resolveAnchor(cursor), 10)

  // Bob deletes "hello" (which includes the anchored 'o'!) -> anchor stays valid right after "dear " (index 5)!
  alice.applyRemoteOps(bob.delete(5, 5))
  assert.equal(alice.toString(), "dear  world")
  const resolved = alice.resolveAnchor(cursor)
  assert.equal(resolved, 5)
  assert.ok(resolved >= 0 && resolved <= alice.length)
})

test("Collaborative Local Undo / Redo converges cleanly with concurrent remote edits", () => {
  const alice = new FugueDoc(1)
  const bob = new FugueDoc(2)

  bob.applyRemoteOps(alice.insert(0, "base "))
  const aIns = alice.insert(5, "draft")
  const bIns = bob.insert(5, "final")
  bob.applyRemoteOps(aIns)
  alice.applyRemoteOps(bIns)
  assert.equal(alice.toString(), bob.toString())

  // Alice undoes ONLY her local "draft" -> Bob's "final" remains untouched!
  const undoOps = alice.undo()
  bob.applyRemoteOps(undoOps)
  assert.equal(alice.toString(), "base final")
  assert.equal(bob.toString(), "base final")
  assert.equal(FugueDoc.treesEqual(alice, bob), true)

  // Alice redoes "draft" -> re-inserted with fresh IDs, converges cleanly!
  const redoOps = alice.redo()
  bob.applyRemoteOps(redoOps)
  assert.equal(alice.toString(), bob.toString())
  assert.equal(FugueDoc.treesEqual(alice, bob), true)
  assert.ok(alice.toString().includes("draft") && alice.toString().includes("final"))

  // Test undo of a local delete (re-inserts deleted substring with fresh IDs)
  const delOps = alice.delete(0, 5) // deletes "base "
  bob.applyRemoteOps(delOps)
  assert.equal(alice.toString(), bob.toString())
  assert.equal(alice.toString().startsWith("base "), false)

  const undoDelOps = alice.undo()
  bob.applyRemoteOps(undoDelOps)
  assert.equal(alice.toString(), bob.toString())
  assert.equal(alice.toString().startsWith("base "), true)
  assert.equal(FugueDoc.treesEqual(alice, bob), true)
})

test("Version-vector delta sync exports only missing ops & JSON save/load round-trips identically", () => {
  const alice = new FugueDoc(1)
  const bob = new FugueDoc(2)

  alice.insert(0, "chapter 1")
  syncBidirectional(alice, bob)

  // Already in sync -> delta is empty!
  assert.equal(alice.exportDelta(bob.getSyncState()).length, 0)
  assert.equal(bob.exportDelta(alice.getSyncState()).length, 0)

  // Alice adds 3 chars offline -> delta contains ONLY those 3 ops, not the first 9!
  alice.insert(9, "!!!")
  const delta = alice.exportDelta(bob.getSyncState())
  assert.equal(delta.length, 3)
  bob.applyDelta(delta)
  assert.equal(bob.toString(), "chapter 1!!!")

  // Persist & reload from JSON snapshot
  const saved = bob.save()
  const reloaded = FugueDoc.load(saved)
  assert.equal(reloaded.toString(), "chapter 1!!!")
  assert.equal(FugueDoc.treesEqual(reloaded, alice), true)
  // Reloaded doc continues allocating strictly increasing counters without ID collision
  const moreOps = reloaded.insert(reloaded.length, " ok")
  alice.applyRemoteOps(moreOps)
  assert.equal(alice.toString(), "chapter 1!!! ok")
  assert.equal(FugueDoc.treesEqual(alice, reloaded), true)
})

test("Performance sanity: 1,000-character collaborative edit & sync finishes quickly", () => {
  const t0 = performance.now()
  const a = new FugueDoc(1)
  const b = new FugueDoc(2)
  a.insert(0, "a".repeat(500))
  b.insert(0, "b".repeat(500))
  syncBidirectional(a, b)
  const dt = performance.now() - t0
  assert.equal(a.length, 1000)
  assert.equal(a.toString(), b.toString())
  assert.ok(a.toString() === "a".repeat(500) + "b".repeat(500) || a.toString() === "b".repeat(500) + "a".repeat(500))
  assert.ok(dt < 10000, `1,000-char sync took ${dt.toFixed(1)}ms`)
})

test("applyTextDiff and subscribe emit minimal CRDT ops and reactive notifications", () => {
  const alice = new FugueDoc(1)
  const bob = new FugueDoc(2)

  const seen: string[] = []
  const unsub = alice.subscribe((d) => seen.push(d.toString()))

  const ops1 = applyTextDiff(alice, "hello world")
  assert.equal(alice.toString(), "hello world")
  assert.equal(ops1.length, 11)
  assert.deepEqual(seen, ["hello world"])

  // No-op diff emits 0 ops and does not fire listeners
  assert.equal(applyTextDiff(alice, "hello world").length, 0)
  assert.deepEqual(seen, ["hello world"])

  // Replace "world" -> "fugue": deletes 5 chars, inserts 5 chars
  const ops2 = applyTextDiff(alice, "hello fugue")
  assert.equal(alice.toString(), "hello fugue")
  assert.equal(ops2.length, 10)
  assert.equal(seen[seen.length - 1], "hello fugue")

  // Remote sync triggers bob's subscriber only when ops are newly applied (not on duplicates)
  let bobCalls = 0
  bob.subscribe(() => {
    bobCalls += 1
  })
  bob.applyRemoteOps([...ops1, ...ops2])
  assert.equal(bob.toString(), "hello fugue")
  assert.equal(bobCalls, 1)
  bob.applyRemoteOps([...ops1, ...ops2])
  assert.equal(bobCalls, 1)

  // Undo & redo notify after stacks are updated (replace undoes in ONE press!)
  const undoSnapshots: Array<{ text: string; canRedo: boolean }> = []
  const unsubUndo = alice.subscribe((d) =>
    undoSnapshots.push({ text: d.toString(), canRedo: d.canRedo() }),
  )
  alice.undo()
  assert.equal(undoSnapshots.length, 1)
  assert.equal(undoSnapshots[0].text, "hello world")
  assert.equal(undoSnapshots[0].canRedo, true)
  alice.redo()
  assert.equal(alice.toString(), "hello fugue")
  unsubUndo()

  // Unsubscribe stops further notifications
  unsub()
  const countBefore = seen.length
  alice.insert(alice.length, "!")
  assert.equal(seen.length, countBefore)
})

test("Undo/redo regression: multi-step undo/redo across deletes remaps stale IDs cleanly", () => {
  // Case 1: insert "abc", delete all, undo twice -> ""
  const d1 = new FugueDoc(1)
  const peer1 = new FugueDoc(2)
  peer1.applyRemoteOps(d1.insert(0, "abc"))
  peer1.applyRemoteOps(d1.delete(0, 3))
  assert.equal(d1.toString(), "")
  peer1.applyRemoteOps(d1.undo())
  assert.equal(d1.toString(), "abc")
  peer1.applyRemoteOps(d1.undo())
  assert.equal(d1.toString(), "")
  assert.equal(peer1.toString(), "")
  assert.equal(FugueDoc.treesEqual(d1, peer1), true)

  // Case 2: insert "abc", delete "b", undo twice, redo once -> "abc" (not "abcb"), redo again -> "ac"
  const d2 = new FugueDoc(1)
  const peer2 = new FugueDoc(2)
  peer2.applyRemoteOps(d2.insert(0, "abc"))
  peer2.applyRemoteOps(d2.delete(1, 1))
  assert.equal(d2.toString(), "ac")
  peer2.applyRemoteOps(d2.undo())
  assert.equal(d2.toString(), "abc")
  peer2.applyRemoteOps(d2.undo())
  assert.equal(d2.toString(), "")
  peer2.applyRemoteOps(d2.redo())
  assert.equal(d2.toString(), "abc")
  peer2.applyRemoteOps(d2.redo())
  assert.equal(d2.toString(), "ac")
  peer2.applyRemoteOps(d2.undo())
  assert.equal(d2.toString(), "abc")
  assert.equal(peer2.toString(), "abc")
  assert.equal(FugueDoc.treesEqual(d2, peer2), true)

  // Randomized 150-step single-peer undo/redo oracle check against ground-truth text stack
  const rand = mulberry32(0x5eed1234)
  const doc = new FugueDoc(1)
  const peer = new FugueDoc(2)
  const history: string[] = [""]
  let histPos = 0

  for (let step = 0; step < 150; step++) {
    const r = rand()
    if (r < 0.35 || (doc.length === 0 && !doc.canUndo() && !doc.canRedo())) {
      const pos = Math.floor(rand() * (doc.length + 1))
      const chunk = r < 0.15 ? "xy" : "a"
      peer.applyRemoteOps(doc.insert(pos, chunk))
      const cur = history[histPos]
      const next = cur.slice(0, pos) + chunk + cur.slice(pos)
      history.splice(histPos + 1, history.length - (histPos + 1), next)
      histPos += 1
    } else if (r < 0.65 && doc.length > 0) {
      const pos = Math.floor(rand() * doc.length)
      const cnt = Math.min(doc.length - pos, r < 0.5 ? 1 : 2)
      peer.applyRemoteOps(doc.delete(pos, cnt))
      const cur = history[histPos]
      const next = cur.slice(0, pos) + cur.slice(pos + cnt)
      history.splice(histPos + 1, history.length - (histPos + 1), next)
      histPos += 1
    } else if (r < 0.85 && doc.canUndo()) {
      peer.applyRemoteOps(doc.undo())
      histPos -= 1
    } else if (doc.canRedo()) {
      peer.applyRemoteOps(doc.redo())
      histPos += 1
    }
    assert.equal(doc.toString(), history[histPos], `mismatch at step ${step}`)
    assert.equal(peer.toString(), history[histPos], `peer mismatch at step ${step}`)
    assert.equal(FugueDoc.treesEqual(doc, peer), true)
  }
})

test("Cursor anchor bias at index 0 & full round-trip parity with Dafny core", () => {
  const doc = new FugueDoc(1)
  doc.insert(0, "abc")

  // `createAnchor(0, "left")` stays attached to 'a', so prepending shifts it to 1
  const leftAt0 = doc.createAnchor(0, "left")
  const rightAt0 = doc.createAnchor(0, "right")
  assert.equal(doc.resolveAnchor(leftAt0), 0)
  assert.equal(doc.resolveAnchor(rightAt0), 0)

  doc.insert(0, "X")
  assert.equal(doc.toString(), "Xabc")
  assert.equal(doc.resolveAnchor(leftAt0), 1)
  assert.equal(doc.resolveAnchor(rightAt0), 0)

  // Exhaustive parity between FugueDoc fast layout and Dafny-verified src/fugue.ts
  const tree = doc.getTree()
  assert.equal(doc.toString(), renderText(tree))
  for (let i = 0; i <= doc.length; i++) {
    for (const bias of ["left", "right"] as const) {
      const aFast = doc.createAnchor(i, bias)
      const aCore = coreCreateAnchor(tree, i, bias)
      assert.deepEqual(aFast, aCore)
      assert.equal(doc.resolveAnchor(aFast), i)
      assert.equal(coreResolveAnchor(tree, aCore.id, aCore.bias), i)
    }
  }
})

test("Emoji & Unicode surrogate-pair safety under concurrent applyTextDiff replacements", () => {
  const alice = new FugueDoc(1)
  const bob = new FugueDoc(2)

  bob.applyRemoteOps(alice.insert(0, "hi 😀!"))
  assert.equal(alice.length, 5) // 5 Unicode code points
  assert.equal(alice.toString(), "hi 😀!")

  // Concurrent emoji replacements ("😀" -> "😁" vs "😀" -> "😂") never leave lone surrogates
  const opsA = applyTextDiff(alice, "hi 😁!")
  const opsB = applyTextDiff(bob, "hi 😂!")
  bob.applyRemoteOps(opsA)
  alice.applyRemoteOps(opsB)

  assert.equal(alice.toString(), bob.toString())
  assert.equal(FugueDoc.treesEqual(alice, bob), true)
  assert.ok(alice.toString() === "hi 😁😂!" || alice.toString() === "hi 😂😁!")
  // Verify well-formed UTF-16 (no lone high or low surrogates)
  assert.equal(
    Array.from(alice.toString()).every((cp) => {
      const code = cp.codePointAt(0)!
      return code < 0xd800 || code > 0xdfff
    }),
    true,
  )

  // UTF-16 <-> code-point offset helpers
  const sample = "hi 😁!"
  assert.equal(utf16ToCodePointOffset(sample, 0), 0)
  assert.equal(utf16ToCodePointOffset(sample, 3), 3)
  assert.equal(utf16ToCodePointOffset(sample, 5), 4)
  assert.equal(codePointToUtf16Offset(sample, 4), 5)
  assert.equal(codePointToUtf16Offset(sample, 5), 6)
})

test("Scale & stack safety: 2,000-char paste and 6,000-node tree with tombstones run fast without stack overflow", () => {
  const doc = new FugueDoc(1)

  // Paste 2,000 chars in one shot (previously 67s!)
  const tPaste = performance.now()
  doc.insert(0, "a".repeat(2000))
  const dtPaste = performance.now() - tPaste
  assert.equal(doc.length, 2000)
  assert.ok(dtPaste < 500, `2,000-char paste took ${dtPaste.toFixed(1)}ms`)

  // Single keystroke at 2,000 chars (previously 328ms!)
  const tKey = performance.now()
  doc.insert(1000, "X")
  const dtKey = performance.now() - tKey
  assert.ok(dtKey < 100, `keystroke at 2,000 chars took ${dtKey.toFixed(1)}ms`)

  // Build 6,000+ nodes including tombstones (previously RangeError stack overflow at 4,000!)
  doc.insert(doc.length, "b".repeat(2500))
  doc.delete(0, 1500)
  doc.insert(0, "c".repeat(1600))
  assert.ok(doc.nodeCount > 6000, `expected >6,000 nodes, got ${doc.nodeCount}`)

  const tRender = performance.now()
  const rendered = doc.toString()
  const dtRender = performance.now() - tRender
  assert.equal(rendered.length, 4601)
  assert.ok(dtRender < 200, `6,000-node render took ${dtRender.toFixed(1)}ms`)

  // Save & load 6,000-node snapshot without stack overflow
  const reloaded = FugueDoc.load(doc.save())
  assert.equal(reloaded.toString(), rendered)
  assert.equal(FugueDoc.treesEqual(doc, reloaded), true)
})

test("Differential check: fast iterative core helpers match Dafny-verified spec on random trees", () => {
  const rand = mulberry32(0xcafebabe)
  const doc = new FugueDoc(1)
  for (let step = 0; step < 80; step++) {
    if (rand() < 0.75 || doc.length === 0) {
      const pos = Math.floor(rand() * (doc.length + 1))
      doc.insert(pos, String.fromCharCode(97 + (step % 26)))
    } else {
      const pos = Math.floor(rand() * doc.length)
      doc.delete(pos, 1)
    }
    const tree = doc.getTree()
    assert.equal(doc.toString(), renderText(tree))
    assert.equal(doc.length, visibleOrder(tree).length)
    for (let i = 0; i < tree.length; i++) {
      assert.equal(binaryFindNode(tree, tree[i].id), findNodeIndex(tree, tree[i].id))
      assert.equal(binaryFindInsertPos(tree, tree[i].id), findInsertPos(tree, tree[i].id))
    }
    // Check planInsert + canApplyOpFast + applyOpFast + verified iterative traversal parity
    const index = buildChildIndex(tree)
    const fastOrder = traverseTreeWithIndex(tree, index)
    assert.deepEqual(fastOrder, traverseTree(tree))
    assert.deepEqual(traverseTreeFast(tree), traverseTree(tree))
    const fastVis = visibleOrderFast(tree, fastOrder)
    assert.deepEqual(fastVis, visibleOrder(tree))
    assert.equal(renderFromOrderFast(tree, fastVis), renderText(tree))

    const testPos = Math.floor(rand() * (doc.length + 1))
    const plan = planInsert(tree, testPos)
    assert.deepEqual(planInsertFast(tree, index, fastVis, testPos), plan)
    const a = coreCreateAnchor(tree, testPos, "left")
    assert.equal(resolveAnchorFast(tree, fastOrder, a.id, a.bias), coreResolveAnchor(tree, a.id, a.bias))
    const testOp: FugueOp = {
      tag: "insert",
      id: { replica: 99, counter: step + 1 },
      parent: plan.parent,
      side: plan.side,
      value: "z",
    }
    assert.equal(canApplyOpFast(tree, testOp), canApplyOp(tree, testOp))
    assert.deepEqual(applyOpFast(tree, testOp), applyOp(tree, testOp))
  }
})

test("Legacy main-saved emoji documents (2-node surrogates) edit, delete, and replace cleanly", () => {
  // Simulate a snapshot saved on `main` where "😀abc" was stored as 5 UTF-16 code-unit nodes
  const legacyOps: FugueOp[] = [
    { tag: "insert", id: { replica: 1, counter: 1 }, parent: { replica: 0, counter: 0 }, side: "right", value: "\uD83D" },
    { tag: "insert", id: { replica: 1, counter: 2 }, parent: { replica: 1, counter: 1 }, side: "right", value: "\uDE00" },
    { tag: "insert", id: { replica: 1, counter: 3 }, parent: { replica: 1, counter: 2 }, side: "right", value: "a" },
    { tag: "insert", id: { replica: 1, counter: 4 }, parent: { replica: 1, counter: 3 }, side: "right", value: "b" },
    { tag: "insert", id: { replica: 1, counter: 5 }, parent: { replica: 1, counter: 4 }, side: "right", value: "c" },
  ]
  const mkLegacyDoc = () => {
    const d = new FugueDoc(1)
    d.applyRemoteOps(legacyOps)
    d.setMinCounter(5)
    return d
  }

  // Case 1: typing "X" before "c" produces "😀abXc" (not "😀aXbc"!)
  const d1 = mkLegacyDoc()
  assert.equal(d1.toString(), "😀abc")
  applyTextDiff(d1, "😀abXc")
  assert.equal(d1.toString(), "😀abXc")

  // Case 2: deleting the legacy emoji deletes BOTH surrogate nodes (no lone surrogate left!)
  const d2 = mkLegacyDoc()
  applyTextDiff(d2, "abc")
  assert.equal(d2.toString(), "abc")
  assert.equal(d2.length, 3)

  // Case 3: replacing legacy "😀" with "😁" deletes both legacy nodes and inserts 1 code-point node
  const d3 = mkLegacyDoc()
  applyTextDiff(d3, "😁abc")
  assert.equal(d3.toString(), "😁abc")
  assert.equal(d3.length, 4)

  // Case 4: doc.utf16ToOffset / doc.offsetToUtf16 work on BOTH legacy and new docs
  const dLegacy = mkLegacyDoc()
  assert.equal(dLegacy.utf16ToOffset(2), 2) // after 2-node emoji
  assert.equal(dLegacy.offsetToUtf16(2), 2)
  assert.equal(d3.utf16ToOffset(2), 1) // after 1-node emoji
  assert.equal(d3.offsetToUtf16(1), 2)
})

test("Very large 20,000-character delete + undo succeeds without stack overflow and syncs peer cleanly", () => {
  const alice = new FugueDoc(1)
  const bob = new FugueDoc(2)

  const big = "a".repeat(20_000)
  bob.applyRemoteOps(alice.insert(0, big))
  assert.equal(alice.length, 20_000)
  assert.equal(bob.length, 20_000)

  // Delete all 20,000 chars and sync
  bob.applyRemoteOps(alice.delete(0, 20_000))
  assert.equal(alice.toString(), "")
  assert.equal(bob.toString(), "")

  // Undo the 20,000-char delete (previously threw RangeError inside recursive findIdInListFrom!)
  const undo1 = alice.undo()
  assert.equal(undo1.length, 20_000)
  bob.applyRemoteOps(undo1)
  assert.equal(alice.length, 20_000)
  assert.equal(bob.length, 20_000)
  assert.equal(FugueDoc.treesEqual(alice, bob), true)

  // Undo the original 20,000-char insert -> both peers cleanly return to ""
  const undo2 = alice.undo()
  assert.equal(undo2.length, 20_000)
  bob.applyRemoteOps(undo2)
  assert.equal(alice.toString(), "")
  assert.equal(bob.toString(), "")
  assert.equal(FugueDoc.treesEqual(alice, bob), true)

  // Also check verified iterative `findIdIndex` directly at 20,000 elements
  const ids = Array.from({ length: 20_000 }, (_, i) => ({ replica: 1, counter: i + 1 }))
  assert.equal(findIdIndex(ids, { replica: 1, counter: 20_000 }), 19_999)
  assert.equal(findIdIndex(ids, { replica: 9, counter: 1 }), -1)
})

test("Invalid left-child-of-ROOT remote op is rejected so anchor round-trip holds unconditionally", () => {
  const doc = new FugueDoc(1)
  doc.insert(0, "abc")
  const badOp: FugueOp = {
    tag: "insert",
    id: { replica: 2, counter: 1 },
    parent: { replica: 0, counter: 0 },
    side: "left",
    value: "X",
  }
  assert.equal(canApplyOp(doc.getTree(), badOp), false)
  assert.equal(canApplyOpFast(doc.getTree(), badOp), false)
  const res = doc.applyRemoteOps([badOp])
  assert.equal(res.applied, 0)
  assert.equal(doc.toString(), "abc")
  assert.equal(doc.resolveAnchor(doc.createAnchor(0, "right")), 0)
  assert.equal(doc.resolveAnchor(doc.createAnchor(0, "left")), 0)
})

test("Dafny-verified Part 8: applyOpBatchChecked and exact DVV delta sync", () => {
  // 1. applyOpBatchChecked accepts causal batches and atomically rejects orphan/conflicting batches
  const server = new FugueDoc(1)
  const client = new FugueDoc(2)
  const ops = client.insert(0, "hello")
  const good = server.applyBatchChecked(ops)
  assert.equal(good.ok, true)
  assert.equal(good.applied.length, 5)
  assert.equal(server.toString(), "hello")

  // Batch where op #1 is valid but op #2 has a missing parent -> ENTIRE batch rejected atomically!
  const orphanBatch: FugueOp[] = [
    { tag: "insert", id: { replica: 3, counter: 1 }, parent: { replica: 0, counter: 0 }, side: "right", value: "X" },
    { tag: "insert", id: { replica: 3, counter: 2 }, parent: { replica: 99, counter: 99 }, side: "right", value: "Y" },
  ]
  const treeBefore = server.getTree()
  const badRes = applyOpBatchChecked(treeBefore, orphanBatch)
  assert.equal(badRes.ok, false)
  assert.deepEqual(badRes.nodes, treeBefore)
  assert.equal(server.applyBatchChecked(orphanBatch).ok, false)
  assert.equal(server.toString(), "hello")

  // Conflicting duplicate ID is rejected atomically
  const conflictBatch: FugueOp[] = [
    { tag: "insert", id: { replica: 2, counter: 1 }, parent: { replica: 0, counter: 0 }, side: "right", value: "Z" },
  ]
  assert.equal(server.applyBatchChecked(conflictBatch).ok, false)
  assert.equal(server.toString(), "hello")

  // 2. computeVerifiedSyncState & exportDeltaVerified match wire span getSyncState/exportDelta with out-of-order dots
  const a = new FugueDoc(1)
  const b = new FugueDoc(2)
  const aOps = a.insert(0, "abcdef")
  const aDel = a.delete(2, 1) // deletes 'c'
  // Deliver only ops 0, 3, 4 (creating an out-of-order gap/dot on replica 1!)
  b.applyRemoteOps([aOps[0], aOps[3], aOps[4]])
  const bVerified = computeVerifiedSyncState(b.getTree())
  const bSpan = computeSpanSyncState(b.getTree())
  const bWire = b.getSyncState()
  assert.deepEqual(toWireSyncState(bSpan), bWire)
  assert.deepEqual(fromWireSyncState(bWire), bSpan)
  assert.deepEqual(fromWireSpanSyncState(bWire), bSpan)

  const verifiedDelta = exportDeltaVerified(a.getOpLog(), bVerified)
  const wireDelta = a.exportDelta(bWire)
  assert.deepEqual(verifiedDelta, wireDelta)
  assert.equal(isOpKnownInDvvFast(bVerified, aOps[0]), true)
  assert.equal(isOpKnownInSpanDvv(bSpan, aOps[0]), true)
  assert.equal(isOpKnownInDvvFast(bVerified, aOps[1]), false)
  assert.equal(isOpKnownInSpanDvv(bSpan, aOps[1]), false)
  assert.equal(isOpKnownInDvvFast(bVerified, aDel[0]), false)
  assert.equal(isOpKnownInSpanDvv(bSpan, aDel[0]), false)

  b.applyRemoteOps(verifiedDelta)
  assert.equal(b.toString(), a.toString())
  assert.equal(FugueDoc.treesEqual(a, b), true)
})

test("Strict untrusted JSON validators (parseFugueOp, parseSyncState, isSingleCodePoint) and chunkOps", () => {
  assert.equal(isSingleCodePoint("a"), true)
  assert.equal(isSingleCodePoint("😀"), true)
  assert.equal(isSingleCodePoint("你"), true)
  assert.equal(isSingleCodePoint(""), false)
  assert.equal(isSingleCodePoint("ab"), false)
  assert.equal(isSingleCodePoint("\uD83D"), false) // lone high surrogate rejected
  assert.equal(isSingleCodePoint("\uDE00"), false) // lone low surrogate rejected

  assert.equal(parseFugueId({ replica: 0, counter: 0 }), null)
  assert.deepEqual(parseFugueId({ replica: 0, counter: 0 }, { allowRoot: true }), { replica: 0, counter: 0 })
  assert.equal(parseFugueId({ replica: -1, counter: 1 }), null)
  assert.equal(parseFugueId({ replica: 1.5, counter: 1 }), null)
  assert.equal(parseFugueId({ replica: Number.NaN, counter: 1 }), null)

  // parseCursorAnchor accepts root & positive IDs with left/right bias, rejects malformed IDs/biases
  assert.deepEqual(parseCursorAnchor({ id: { replica: 0, counter: 0 }, bias: "right" }), {
    id: { replica: 0, counter: 0 },
    bias: "right",
  })
  assert.deepEqual(parseCursorAnchor({ id: { replica: 2, counter: 5 }, bias: "left" }), {
    id: { replica: 2, counter: 5 },
    bias: "left",
  })
  assert.equal(parseCursorAnchor({ id: { replica: 0, counter: 5 }, bias: "right" }), null)
  assert.equal(parseCursorAnchor({ id: { replica: 2, counter: 5 }, bias: "center" }), null)
  assert.equal(parseCursorAnchor(null), null)

  // Left-of-root insert rejected
  assert.equal(
    parseFugueOp({
      tag: "insert",
      id: { replica: 1, counter: 1 },
      parent: { replica: 0, counter: 0 },
      side: "left",
      value: "a",
    }),
    null,
  )
  // Delete root rejected
  assert.equal(parseFugueOp({ tag: "delete", target: { replica: 0, counter: 0 } }), null)
  // Lone surrogate rejected unless allowLegacySurrogate is explicitly true
  const legacyRaw = {
    tag: "insert",
    id: { replica: 1, counter: 1 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    value: "\uD83D",
  }
  assert.equal(parseFugueOp(legacyRaw), null)
  assert.notEqual(parseFugueOp(legacyRaw, { allowLegacySurrogate: true }), null)

  // parseFugueOps respects maxOps
  const validOp = {
    tag: "insert",
    id: { replica: 1, counter: 1 },
    parent: { replica: 0, counter: 0 },
    side: "right",
    value: "a",
  }
  assert.equal(parseFugueOps([validOp, validOp], { maxOps: 1 }), null)
  assert.equal(parseFugueOps([validOp, validOp], { maxOps: 2 })?.length, 2)

  // parseSyncState (v3 interval DVV) rejects prototype pollution, legacy "r:c" strings, & malformed spans
  assert.equal(parseSyncState(JSON.parse('{"vv":{"__proto__":1},"dots":[],"deleted":[]}')), null)
  assert.equal(parseSyncState({ vv: { "0": 1 }, dots: [], deleted: [] }), null)
  assert.equal(parseSyncState({ vv: { "1": 3 }, dots: ["1:5"], deleted: [] }), null)
  assert.equal(parseSyncState({ vv: { "1": 3 }, dots: [[1, 3, 1]], deleted: [] }), null)
  const parsedState = parseSyncState({ vv: { "1": 3 }, dots: [[1, 5, 2]], deleted: [[1, 2, 1]] })
  assert.deepEqual(parsedState, { vv: { 1: 3 }, dots: [[1, 5, 2]], deleted: [[1, 2, 1]] })
  assert.deepEqual(fromWireSyncState(parsedState!), {
    entries: [{ replica: 1, prefix: 3 }],
    dots: [{ replica: 1, start: 5, len: 2 }],
    deleted: [{ replica: 1, start: 2, len: 1 }],
  })
  assert.deepEqual(
    parseVerifiedSyncState({
      entries: [{ replica: 1, prefix: 3 }],
      dots: [{ replica: 1, counter: 5 }],
      deleted: [{ replica: 1, counter: 2 }],
    }),
    {
      entries: [{ replica: 1, prefix: 3 }],
      dots: [{ replica: 1, counter: 5 }],
      deleted: [{ replica: 1, counter: 2 }],
    },
  )

  // chunkOps partitions without losing or duplicating ops
  const sampleOps: FugueOp[] = Array.from({ length: 2501 }, (_, i) => ({
    tag: "delete",
    target: { replica: 1, counter: i + 1 },
  }))
  const chunks = chunkOps(sampleOps, 1000)
  assert.equal(chunks.length, 3)
  assert.deepEqual(chunks.map((c) => c.length), [1000, 1000, 501])
  assert.deepEqual(chunks.flat(), sampleOps)
  assert.deepEqual(chunkOps([], 1000), [])
})

test("Undo/redo regression: consecutive Delete x2 + Ctrl+Z x2 & 600-run multi-step undo/redo fuzz", () => {
  // Exact Chorus bug repro: "hi there" -> Delete x2 -> Undo x2 MUST yield "hi there", never "ih there"
  const doc = new FugueDoc(1)
  doc.insert(0, "hi there")
  doc.delete(0, 1) // "i there"
  doc.delete(0, 1) // " there"
  assert.equal(doc.toString(), " there")
  doc.undo()
  assert.equal(doc.toString(), "i there")
  doc.undo()
  assert.equal(doc.toString(), "hi there")
  doc.redo()
  assert.equal(doc.toString(), "i there")
  doc.redo()
  assert.equal(doc.toString(), " there")

  // 600 randomized multi-step insert/delete/replace/undo/redo sessions against ground-truth stack
  const rand = mulberry32(0x2026abcd)
  for (let run = 0; run < 600; run++) {
    const d = new FugueDoc(1)
    const peer = new FugueDoc(2)
    const history: string[] = [""]
    let pos = 0

    for (let step = 0; step < 25; step++) {
      const r = rand()
      if (r < 0.25 || (d.length === 0 && !d.canUndo() && !d.canRedo())) {
        const idx = Math.floor(rand() * (d.length + 1))
        const str = r < 0.12 ? "ab" : String.fromCharCode(97 + ((run + step) % 26))
        peer.applyRemoteOps(d.insert(idx, str))
        const cur = history[pos]
        history.splice(pos + 1, history.length - (pos + 1), cur.slice(0, idx) + str + cur.slice(idx))
        pos += 1
      } else if (r < 0.5 && d.length > 0) {
        const idx = Math.floor(rand() * d.length)
        const cnt = Math.min(d.length - idx, r < 0.38 ? 1 : 2)
        peer.applyRemoteOps(d.delete(idx, cnt))
        const cur = history[pos]
        history.splice(pos + 1, history.length - (pos + 1), cur.slice(0, idx) + cur.slice(idx + cnt))
        pos += 1
      } else if (r < 0.65 && d.length > 0) {
        const idx = Math.floor(rand() * d.length)
        const cnt = Math.min(d.length - idx, 2)
        const rep = "XY"
        peer.applyRemoteOps(d.replace(idx, cnt, rep))
        const cur = history[pos]
        history.splice(pos + 1, history.length - (pos + 1), cur.slice(0, idx) + rep + cur.slice(idx + cnt))
        pos += 1
      } else if (r < 0.85 && d.canUndo()) {
        peer.applyRemoteOps(d.undo())
        pos -= 1
      } else if (d.canRedo()) {
        peer.applyRemoteOps(d.redo())
        pos += 1
      }
      assert.equal(d.toString(), history[pos], `run ${run} step ${step}`)
      assert.equal(peer.toString(), history[pos], `peer run ${run} step ${step}`)
      assert.equal(FugueDoc.treesEqual(d, peer), true)
    }
  }
})

test("Differential check: FugueDoc batch fast paths (> 32 ops) match Dafny-verified applyOpFast & applyOpBatchChecked", () => {
  const rand = mulberry32(0xba7c4f00)
  const srcA = new FugueDoc(1)
  const srcB = new FugueDoc(2)

  // Generate a 160-op mixed causal workload (inserts + deletes across two replicas)
  const opsA: FugueOp[] = []
  const opsB: FugueOp[] = []
  const base = srcA.insert(0, "seed-")
  opsA.push(...base)
  srcB.applyRemoteOps(base)

  for (let i = 0; i < 60; i++) {
    opsA.push(...srcA.insert(Math.floor(rand() * (srcA.length + 1)), String.fromCharCode(97 + (i % 26))))
    opsB.push(...srcB.insert(Math.floor(rand() * (srcB.length + 1)), String.fromCharCode(65 + (i % 26))))
    if (i % 4 === 3 && srcA.length > 0) {
      opsA.push(...srcA.delete(Math.floor(rand() * srcA.length), 1))
    }
    if (i % 5 === 4 && srcB.length > 0) {
      opsB.push(...srcB.delete(Math.floor(rand() * srcB.length), 1))
    }
  }

  // 1. Causal batch (`> 32` ops) via `applyBatchChecked` matches Dafny-verified `applyOpBatchChecked` bit-for-bit
  const docChecked = new FugueDoc(3)
  const causalBatch = [...opsA, ...opsB]
  assert.ok(causalBatch.length > 100)
  const refChecked = applyOpBatchChecked(docChecked.getTree(), causalBatch)
  const fastChecked = docChecked.applyBatchChecked(causalBatch)
  assert.equal(fastChecked.ok, refChecked.ok)
  assert.equal(fastChecked.ok, true)
  assert.deepEqual(docChecked.getTree(), refChecked.nodes)
  assert.equal(docChecked.toString(), renderText(refChecked.nodes))

  // 2. Duplicate re-application (> 32 ops) is an idempotent no-op
  const dupChecked = docChecked.applyBatchChecked(causalBatch)
  assert.equal(dupChecked.ok, true)
  assert.equal(dupChecked.applied.length, 0)
  assert.deepEqual(docChecked.getTree(), refChecked.nodes)

  // 3. Atomic rejection on large batch (> 32 ops) with one orphan op at the tail
  const docAtomic = new FugueDoc(4)
  const beforeTree = docAtomic.getTree()
  const badOrphanBatch: FugueOp[] = [
    ...opsA,
    { tag: "insert", id: { replica: 9, counter: 1 }, parent: { replica: 99, counter: 99 }, side: "right", value: "!" },
  ]
  const refOrphan = applyOpBatchChecked(beforeTree, badOrphanBatch)
  const fastOrphan = docAtomic.applyBatchChecked(badOrphanBatch)
  assert.equal(fastOrphan.ok, false)
  assert.equal(refOrphan.ok, false)
  assert.deepEqual(docAtomic.getTree(), beforeTree)

  // 4. Atomic rejection on large batch (> 32 ops) with one conflicting duplicate ID
  const conflictBatch: FugueOp[] = [
    ...opsB,
    { tag: "insert", id: { replica: 1, counter: 1 }, parent: { replica: 0, counter: 0 }, side: "right", value: "!" },
  ]
  const refConflict = applyOpBatchChecked(docChecked.getTree(), conflictBatch)
  const fastConflict = docChecked.applyBatchChecked(conflictBatch)
  assert.equal(fastConflict.ok, false)
  assert.equal(refConflict.ok, false)
  assert.deepEqual(docChecked.getTree(), refChecked.nodes)

  // 5. Out-of-order + duplicated `applyRemoteOps` (> 32 ops) matches step-by-step `applyOpFast` fixpoint
  const scrambled = shuffle([...causalBatch, ...causalBatch.slice(0, 40)], rand)
  const docFast = new FugueDoc(5)
  const docSlow = new FugueDoc(6)
  docFast.applyRemoteOps(scrambled)
  for (const op of scrambled) {
    docSlow.applyRemoteOps([op]) // size 1 -> uses Dafny-verified applyOpFast path directly
  }
  assert.equal(docFast.pendingCount, 0)
  assert.equal(docSlow.pendingCount, 0)
  assert.deepEqual(docFast.getTree(), docSlow.getTree())
  assert.deepEqual(docFast.getTree(), refChecked.nodes)
  assert.equal(docFast.toString(), docSlow.toString())
})

test("Wave 1 P1 #1: selection-aware planTextEdit/applyTextEdit preserves non-interleaving & respects valid edit hints", () => {
  // 1. P1 #1a: "apple" -> Alice types "cat " and Bob types "dog " char-by-char at offset 0.
  //    applyTextEdit uses pre-edit selection -> "cat dog apple" (NEVER "cdog at apple"!)
  {
    const base = new FugueDoc(1)
    const seedOps = base.insert(0, "apple")
    const alice = new FugueDoc(1)
    const bob = new FugueDoc(2)
    alice.applyRemoteOps(seedOps)
    bob.applyRemoteOps(seedOps)

    const aliceOps: FugueOp[] = []
    let aPos = 0
    for (const ch of "cat ") {
      const prev = alice.toString()
      const next = prev.slice(0, aPos) + ch + prev.slice(aPos)
      aliceOps.push(
        ...applyTextEdit(alice, next, {
          prevSelectionStart: aPos,
          prevSelectionEnd: aPos,
          inputType: "insertText",
          nextSelectionStart: aPos + ch.length,
          nextSelectionEnd: aPos + ch.length,
        }),
      )
      aPos += ch.length
    }
    assert.equal(alice.toString(), "cat apple")

    const bobOps: FugueOp[] = []
    let bPos = 0
    for (const ch of "dog ") {
      const prev = bob.toString()
      const next = prev.slice(0, bPos) + ch + prev.slice(bPos)
      bobOps.push(
        ...applyTextEdit(bob, next, {
          prevSelectionStart: bPos,
          prevSelectionEnd: bPos,
          inputType: "insertText",
          nextSelectionStart: bPos + ch.length,
          nextSelectionEnd: bPos + ch.length,
        }),
      )
      bPos += ch.length
    }
    assert.equal(bob.toString(), "dog apple")

    alice.applyRemoteOps(bobOps)
    bob.applyRemoteOps(aliceOps)
    assert.equal(alice.toString(), "cat dog apple")
    assert.equal(bob.toString(), "cat dog apple")
    assert.equal(FugueDoc.treesEqual(alice, bob), true)
  }

  // 2. P1 #1b: "aa" -> Alice deletes first 'a' (Backspace at 1 or Delete at 0), Bob deletes second 'a'
  //    (Backspace at 2 or Delete at 1) -> MUST merge to "" (NEVER "a"!)
  for (const [aliceHint, bobHint] of [
    [
      { prevSelectionStart: 1, prevSelectionEnd: 1, inputType: "deleteContentBackward", nextSelectionStart: 0, nextSelectionEnd: 0 },
      { prevSelectionStart: 2, prevSelectionEnd: 2, inputType: "deleteContentBackward", nextSelectionStart: 1, nextSelectionEnd: 1 },
    ],
    [
      { prevSelectionStart: 0, prevSelectionEnd: 0, inputType: "deleteContentForward", nextSelectionStart: 0, nextSelectionEnd: 0 },
      { prevSelectionStart: 1, prevSelectionEnd: 1, inputType: "deleteContentForward", nextSelectionStart: 1, nextSelectionEnd: 1 },
    ],
    [
      { prevSelectionStart: 0, prevSelectionEnd: 1, inputType: "deleteContentBackward", nextSelectionStart: 0, nextSelectionEnd: 0 },
      { prevSelectionStart: 1, prevSelectionEnd: 2, inputType: "deleteContentBackward", nextSelectionStart: 1, nextSelectionEnd: 1 },
    ],
    // Even without inputType, nextSelectionStart alone disambiguates Backspace vs Delete!
    [
      { prevSelectionStart: 1, prevSelectionEnd: 1, nextSelectionStart: 0, nextSelectionEnd: 0 },
      { prevSelectionStart: 1, prevSelectionEnd: 1, nextSelectionStart: 1, nextSelectionEnd: 1 },
    ],
  ]) {
    const seed = new FugueDoc(1)
    const seedOps = seed.insert(0, "aa")
    const a = new FugueDoc(1)
    const b = new FugueDoc(2)
    a.applyRemoteOps(seedOps)
    b.applyRemoteOps(seedOps)
    const opsA = applyTextEdit(a, "a", aliceHint)
    const opsB = applyTextEdit(b, "a", bobHint)
    a.applyRemoteOps(opsB)
    b.applyRemoteOps(opsA)
    assert.equal(a.toString(), "")
    assert.equal(b.toString(), "")
    assert.equal(FugueDoc.treesEqual(a, b), true)
  }

  // 3. Property 1 (Soundness): for arbitrary strings, emoji, and arbitrary/stale hints,
  //    applying planTextEdit's splice reproduces nextText exactly (never splitting surrogate pairs).
  {
    const rand = mulberry32(0x7e57ed17)
    const pool = ["a", "b", "c", "😀", "🚀", " "]
    for (let i = 0; i < 400; i++) {
      let prev = ""
      let next = ""
      const pLen = Math.floor(rand() * 10)
      const nLen = Math.floor(rand() * 10)
      for (let j = 0; j < pLen; j++) prev += pool[Math.floor(rand() * pool.length)]
      for (let j = 0; j < nLen; j++) next += pool[Math.floor(rand() * pool.length)]
      const hint = {
        prevSelectionStart: Math.floor(rand() * (prev.length + 2)),
        prevSelectionEnd: Math.floor(rand() * (prev.length + 2)),
        nextSelectionStart: Math.floor(rand() * (next.length + 2)),
        nextSelectionEnd: Math.floor(rand() * (next.length + 2)),
      }
      const plan = planTextEdit(prev, next, hint)
      if (prev === next) {
        assert.equal(plan, null)
      } else {
        assert.ok(plan)
        assert.equal(
          prev.slice(0, plan.utf16Start) + plan.insertText + prev.slice(plan.utf16End),
          next,
        )
      }
    }
  }

  // 4. Property 2 (Location-faithfulness): on repetitive strings ("aaaa", "abab", "😀😀"),
  //    whenever a valid selection / Backspace / Delete / insert / replace hint is supplied,
  //    planTextEdit MUST return THAT exact splice location (not shifted to an identical neighbor!).
  {
    const rand = mulberry32(0x10ca710f)
    const repPool = ["a", "a", "a", "b", "😀"]
    for (let i = 0; i < 500; i++) {
      const units: string[] = []
      const n = 1 + Math.floor(rand() * 8)
      for (let j = 0; j < n; j++) units.push(repPool[Math.floor(rand() * repPool.length)])
      const prev = units.join("")
      // Compute valid UTF-16 code-point boundaries
      const bounds: number[] = [0]
      for (const u of units) bounds.push(bounds[bounds.length - 1] + u.length)

      const kind = i % 4
      if (kind === 0) {
        // Pure insert at exact caret `pos` (including inserting an identical character!)
        const idx = Math.floor(rand() * bounds.length)
        const pos = bounds[idx]
        const ins = repPool[Math.floor(rand() * repPool.length)]
        const next = prev.slice(0, pos) + ins + prev.slice(pos)
        const plan = planTextEdit(prev, next, {
          prevSelectionStart: pos,
          prevSelectionEnd: pos,
          inputType: "insertText",
          nextSelectionStart: pos + ins.length,
          nextSelectionEnd: pos + ins.length,
        })
        assert.deepEqual(plan, {
          utf16Start: pos,
          utf16End: pos,
          insertText: ins,
          source: "selection",
        })
      } else if (kind === 1) {
        // Backspace deleting unit at `idx` (caret starts at `bounds[idx + 1]`)
        const idx = Math.floor(rand() * units.length)
        const start = bounds[idx]
        const end = bounds[idx + 1]
        const next = prev.slice(0, start) + prev.slice(end)
        const plan = planTextEdit(prev, next, {
          prevSelectionStart: end,
          prevSelectionEnd: end,
          inputType: "deleteContentBackward",
          nextSelectionStart: start,
          nextSelectionEnd: start,
        })
        assert.deepEqual(plan, {
          utf16Start: start,
          utf16End: end,
          insertText: "",
          source: "selection",
        })
      } else if (kind === 2) {
        // Forward Delete deleting unit at `idx` (caret starts at `bounds[idx]`)
        const idx = Math.floor(rand() * units.length)
        const start = bounds[idx]
        const end = bounds[idx + 1]
        const next = prev.slice(0, start) + prev.slice(end)
        const plan = planTextEdit(prev, next, {
          prevSelectionStart: start,
          prevSelectionEnd: start,
          inputType: "deleteContentForward",
          nextSelectionStart: start,
          nextSelectionEnd: start,
        })
        assert.deepEqual(plan, {
          utf16Start: start,
          utf16End: end,
          insertText: "",
          source: "selection",
        })
      } else {
        // Non-collapsed selection `[start, end]` replaced with text (including identical text + extra)
        const a = Math.floor(rand() * units.length)
        const b = a + 1 + Math.floor(rand() * (units.length - a))
        const start = bounds[a]
        const end = bounds[b]
        const ins = rand() < 0.3 ? "" : repPool[Math.floor(rand() * repPool.length)]
        const next = prev.slice(0, start) + ins + prev.slice(end)
        if (next === prev) continue
        const plan = planTextEdit(prev, next, {
          prevSelectionStart: start,
          prevSelectionEnd: end,
          inputType: ins.length === 0 ? "deleteContentBackward" : "insertText",
          nextSelectionStart: start + ins.length,
          nextSelectionEnd: start + ins.length,
        })
        assert.deepEqual(plan, {
          utf16Start: start,
          utf16End: end,
          insertText: ins,
          source: "selection",
        })
      }
    }
  }

  // 5. Wave 1.1: Native browser historyUndo / historyRedo bypasses selection inference!
  //    "abc" -> Alice types "x" ("abcx") -> selects all [0, 4] & invokes native Undo ("abc")
  //    while Bob deletes "b" -> MUST merge to "ac" (NEVER resurrecting "b" as "abc"!)
  {
    const seed = new FugueDoc(1)
    const seedOps = seed.insert(0, "abc")
    const alice = new FugueDoc(1)
    const bob = new FugueDoc(2)
    alice.applyRemoteOps(seedOps)
    bob.applyRemoteOps(seedOps)

    const xOps = alice.insert(3, "x")
    bob.applyRemoteOps(xOps)
    assert.equal(alice.toString(), "abcx")
    assert.equal(bob.toString(), "abcx")

    // Alice selects ALL [0, 4] and invokes browser native Undo (`inputType: "historyUndo"`)
    const plan = planTextEdit("abcx", "abc", {
      prevSelectionStart: 0,
      prevSelectionEnd: 4,
      inputType: "historyUndo",
      nextSelectionStart: 3,
      nextSelectionEnd: 3,
    })
    assert.deepEqual(plan, {
      utf16Start: 3,
      utf16End: 4,
      insertText: "",
      source: "diff",
    })
    const aliceUndoOps = applyTextEdit(alice, "abc", {
      prevSelectionStart: 0,
      prevSelectionEnd: 4,
      inputType: "historyUndo",
      nextSelectionStart: 3,
      nextSelectionEnd: 3,
    })
    assert.equal(aliceUndoOps.length, 1)
    assert.equal(aliceUndoOps[0].tag, "delete")

    // Concurrently Bob deletes 'b'
    const bobDelB = bob.delete(1, 1)
    alice.applyRemoteOps(bobDelB)
    bob.applyRemoteOps(aliceUndoOps)

    assert.equal(alice.toString(), "ac")
    assert.equal(bob.toString(), "ac")
    assert.equal(FugueDoc.treesEqual(alice, bob), true)

    // Same for historyRedo
    const redoPlan = planTextEdit("abc", "abcx", {
      prevSelectionStart: 0,
      prevSelectionEnd: 3,
      inputType: "historyRedo",
      nextSelectionStart: 4,
      nextSelectionEnd: 4,
    })
    assert.deepEqual(redoPlan, {
      utf16Start: 3,
      utf16End: 3,
      insertText: "x",
      source: "diff",
    })
  }
})

test("Wave 2: 150,000-character paste + undo + redo completes without RangeError stack overflow", () => {
  const doc = new FugueDoc(1)
  const payload = "a".repeat(150_000)
  const insOps = doc.insert(0, payload)
  assert.equal(insOps.length, 150_000)
  assert.equal(doc.length, 150_000)

  const undoOps = doc.undo()
  assert.equal(undoOps.length, 150_000)
  assert.equal(doc.toString(), "")
  assert.equal(doc.canRedo(), true)

  const redoOps = doc.redo()
  assert.equal(redoOps.length, 150_000)
  assert.equal(doc.length, 150_000)
  assert.equal(doc.toString(), payload)
})

test("Wave 2 follow-up: FugueDoc.resolveAnchors matches scalar resolveAnchor across biases, tombstones, and missing IDs", () => {
  const d = new FugueDoc(3)
  const peer = new FugueDoc(8)
  peer.applyRemoteOps(d.insert(0, "a🚲x".repeat(60)))
  d.applyRemoteOps(peer.insert(42, "中".repeat(100)))
  for (const change of [
    () => d.delete(30, 111),
    () => d.replace(44, 55, "🌴".repeat(70)),
    () => d.undo(),
    () => d.redo(),
    () => d.delete(0, d.length),
  ]) {
    change()
    const ids = [...d.getTree().map((n) => n.id), { replica: 999, counter: 1 }]
    const anchors = ids.flatMap((id) =>
      (["left", "right"] as const).map((bias) => ({ id, bias })),
    )
    for (const count of [1, 32, 33, anchors.length]) {
      const sample = anchors.slice(0, count)
      assert.deepEqual(
        d.resolveAnchors(sample),
        sample.map((a) => d.resolveAnchor(a)),
      )
    }
  }
})

test("Undo and Redo preserve a peer's prefix", () => {
  const a = new FugueDoc(1)
  const b = new FugueDoc(2)
  b.applyRemoteOps(a.insert(0, "b"))
  a.applyRemoteOps(b.insert(0, "a"))
  assert.equal(a.toString(), "ab")
  b.applyRemoteOps(a.undo())
  assert.equal(b.toString(), "a")
  b.applyRemoteOps(a.redo())
  assert.equal(a.toString(), "ab")
  assert.ok(FugueDoc.treesEqual(a, b))
})

test("Redo keeps a later insertion in place after a peer deletes its left neighbor", () => {
  const a = new FugueDoc(1)
  const b = new FugueDoc(2)
  const check = (text: string) => {
    assert.equal(a.toString(), text)
    assert.equal(b.toString(), text)
    assert.ok(FugueDoc.treesEqual(a, b))
  }
  b.applyRemoteOps(a.insert(0, "ab"))
  b.applyRemoteOps(a.insert(1, "X"))
  check("aXb")
  a.applyRemoteOps(b.delete(0, 1))
  check("Xb")
  b.applyRemoteOps(a.undo())
  check("b")
  b.applyRemoteOps(a.undo())
  check("")
  b.applyRemoteOps(a.redo())
  check("b")
  b.applyRemoteOps(a.redo())
  check("Xb")
})

test("Wave 3: collaborative redo preserves peer deletions without resurrecting remotely deleted chars", () => {
  // 1. Exact reviewer repro: A inserts "ab", B deletes "b", A receives deletion -> Undo -> Redo MUST yield "a" (not "ab")!
  {
    const a = new FugueDoc(1)
    const b = new FugueDoc(2)
    b.applyRemoteOps(a.insert(0, "ab"))
    assert.equal(a.toString(), "ab")
    assert.equal(b.toString(), "ab")

    const delB = b.delete(1, 1)
    assert.equal(b.toString(), "a")
    a.applyRemoteOps(delB)
    assert.equal(a.toString(), "a")

    const undoOps = a.undo()
    assert.equal(undoOps.length, 1, "Undo should only delete still-visible 'a'")
    assert.equal(a.toString(), "")
    b.applyRemoteOps(undoOps)
    assert.equal(b.toString(), "")

    const redoOps = a.redo()
    assert.equal(redoOps.length, 1, "Redo must only restore 'a', preserving B's deletion of 'b'")
    assert.equal(a.toString(), "a")
    b.applyRemoteOps(redoOps)
    assert.equal(b.toString(), "a")
    assert.equal(FugueDoc.treesEqual(a, b), true)
  }

  // 2. First character deleted by peer + middle insertion: "Xab" -> B inserts "M" & deletes "a" -> "XMb" -> A Undo -> Redo -> "XMb"
  {
    const a = new FugueDoc(1)
    const b = new FugueDoc(2)
    b.applyRemoteOps(a.insert(0, "X"))
    b.applyRemoteOps(a.insert(1, "ab"))
    a.applyRemoteOps(b.insert(2, "M"))
    a.applyRemoteOps(b.delete(1, 1))
    assert.equal(a.toString(), "XMb")
    assert.equal(b.toString(), "XMb")

    b.applyRemoteOps(a.undo())
    assert.equal(a.toString(), "XM")
    assert.equal(b.toString(), "XM")

    b.applyRemoteOps(a.redo())
    assert.equal(a.toString(), "XMb")
    assert.equal(b.toString(), "XMb")
    assert.equal(FugueDoc.treesEqual(a, b), true)
  }

  // 3. Entire edit already deleted by peer: Undo is a clean no-op and does not leave a broken empty Redo entry
  {
    const a = new FugueDoc(1)
    const b = new FugueDoc(2)
    b.applyRemoteOps(a.insert(0, "xy"))
    a.applyRemoteOps(b.delete(0, 2))
    assert.equal(a.toString(), "")
    assert.deepEqual(a.undo(), [])
    assert.equal(a.toString(), "")
    assert.equal(a.canRedo(), false)
    assert.deepEqual(a.redo(), [])
  }

  // 4. Symmetric Delete -> Undo -> peer deletes half -> Redo -> Undo preserves peer deletion
  {
    const a = new FugueDoc(1)
    const b = new FugueDoc(2)
    b.applyRemoteOps(a.insert(0, "ab"))
    b.applyRemoteOps(a.delete(0, 2))
    b.applyRemoteOps(a.undo()) // restores "ab"
    assert.equal(a.toString(), "ab")
    a.applyRemoteOps(b.delete(1, 1)) // B deletes 'b' -> "a"
    assert.equal(a.toString(), "a")

    b.applyRemoteOps(a.redo()) // re-deletes only visible 'a' -> ""
    assert.equal(a.toString(), "")
    assert.equal(b.toString(), "")

    b.applyRemoteOps(a.undo()) // restores only 'a' -> "a"
    assert.equal(a.toString(), "a")
    assert.equal(b.toString(), "a")
    assert.equal(FugueDoc.treesEqual(a, b), true)
  }

  // 5. Compound replace() collaborative redo: "ab" -> A replaces with "cd" -> B deletes "d" -> A Undo -> Redo MUST yield "c"!
  {
    const a = new FugueDoc(1)
    const b = new FugueDoc(2)
    b.applyRemoteOps(a.insert(0, "ab"))
    b.applyRemoteOps(a.replace(0, 2, "cd"))
    assert.equal(a.toString(), "cd")
    a.applyRemoteOps(b.delete(1, 1))
    assert.equal(a.toString(), "c")

    b.applyRemoteOps(a.undo())
    assert.equal(a.toString(), "ab")
    assert.equal(b.toString(), "ab")

    b.applyRemoteOps(a.redo())
    assert.equal(a.toString(), "c")
    assert.equal(b.toString(), "c")
    assert.equal(FugueDoc.treesEqual(a, b), true)
  }
})

test("Wave 3: legacy 2-node emoji undo normalizes to valid code-point insert and remaps 2-to-1 IDs across stacks and anchors", () => {
  // Build a legacy 2-node surrogate pair for "😀" ("\uD83D", "\uDE00") sandwiched between "h" and "!"
  const legacyOps: FugueOp[] = [
    { tag: "insert", id: { replica: 1, counter: 1 }, parent: { replica: 0, counter: 0 }, side: "right", value: "h" },
    { tag: "insert", id: { replica: 1, counter: 2 }, parent: { replica: 1, counter: 1 }, side: "right", value: "\uD83D" },
    { tag: "insert", id: { replica: 1, counter: 3 }, parent: { replica: 1, counter: 2 }, side: "right", value: "\uDE00" },
  ]

  const doc = new FugueDoc(2)
  doc.applyRemoteOps(legacyOps)
  assert.equal(doc.toString(), "h😀")
  assert.equal(doc.length, 3) // 1 + 2 legacy surrogate nodes

  // Edit 1: type "!" right after legacy 2-node emoji (anchor points to low-surrogate node (1, 3)!)
  const bangOps = doc.insert(3, "!")
  assert.equal(doc.toString(), "h😀!")

  // Edit 2: delete the 2-node emoji (nodes 1 and 2)
  const delEmojiOps = doc.delete(1, 2)
  assert.equal(doc.toString(), "h!")
  assert.equal(delEmojiOps.length, 2)

  // Undo Edit 2: MUST emit ONE valid code-point insert ("😀") that passes strict live parsing (allowLegacySurrogate: false)!
  const undoEmojiOps = doc.undo()
  assert.equal(doc.toString(), "h😀!")
  assert.equal(undoEmojiOps.length, 1)
  assert.equal(undoEmojiOps[0].tag, "insert")
  if (undoEmojiOps[0].tag === "insert") {
    assert.equal(undoEmojiOps[0].value, "😀")
  }
  assert.notEqual(
    parseFugueOps(undoEmojiOps, { allowLegacySurrogate: false }),
    null,
    "Restored emoji insert MUST pass strict live wire parsing without lone surrogates!",
  )

  // Undo Edit 1 ("!") then Redo Edit 1 ("!") -> remapped anchor (1, 3) -> newEmojiId MUST keep "!" AFTER "😀"!
  doc.undo()
  assert.equal(doc.toString(), "h😀")
  const redoBangOps = doc.redo()
  assert.equal(doc.toString(), "h😀!")
  assert.notEqual(parseFugueOps(redoBangOps, { allowLegacySurrogate: false }), null)

  // Redo Edit 2 (re-delete normalized 1-node emoji) -> "h!", then Undo Edit 2 -> "h😀!" again!
  const redoDelEmoji = doc.redo()
  assert.equal(redoDelEmoji.length, 1)
  assert.equal(doc.toString(), "h!")
  const undoEmoji2 = doc.undo()
  assert.equal(undoEmoji2.length, 1)
  assert.equal(doc.toString(), "h😀!")
  assert.notEqual(parseFugueOps(undoEmoji2, { allowLegacySurrogate: false }), null)

  // Peer receiving all ops via strict live wire rules converges bit-for-bit!
  const peer = new FugueDoc(3)
  peer.applyRemoteOps(legacyOps)
  peer.applyRemoteOps(bangOps)
  peer.applyRemoteOps(delEmojiOps)
  peer.applyRemoteOps(undoEmojiOps)
  assert.equal(peer.toString(), "h😀!")
})
