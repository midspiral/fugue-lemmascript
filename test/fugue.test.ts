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
  applyTextDiff,
  binaryFindNode,
  findNodeIndex,
  isValidTree,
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

  // Undo & redo notify after stacks are updated
  const undoSnapshots: Array<{ text: string; canRedo: boolean }> = []
  const unsubUndo = alice.subscribe((d) =>
    undoSnapshots.push({ text: d.toString(), canRedo: d.canRedo() }),
  )
  alice.undo()
  assert.equal(undoSnapshots.length, 1)
  assert.equal(undoSnapshots[0].text, "hello ")
  assert.equal(undoSnapshots[0].canRedo, true)
  unsubUndo()

  // Unsubscribe stops further notifications
  unsub()
  const countBefore = seen.length
  alice.insert(alice.length, "!")
  assert.equal(seen.length, countBefore)
})
