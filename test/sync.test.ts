/**
 * Comprehensive Scenario & Fuzz Suite for `SyncClient` + `SyncRoom` (`src/sync.ts`).
 *
 * Directly tests every real-world bug discovered across Chorus & Cocount:
 *   1. Pre-welcome edits + op-level remapping + caret & undo/redo preservation across reconnect
 *   2. Reload-before-ack deduplication ("hi!" never becomes "hi!!")
 *   3. Live cloned tab with Web Lock `dropUnsyncedOps()` ("hi there" never doubles)
 *   4. Silent network drop with in-flight ops (never loses edits)
 *   5. Offline delete while remote peer prepends (op-level remap never deletes peer's text)
 *   6. Transactional `handleOpsAsync` save failure -> `shouldCloseSocket: true` -> reconnect & resend
 *   7. Batch-row rehydration via `SyncRoom.fromOpBatches` (monotonic `nextReplicaId` across restarts)
 *   8. `maxNodes` cap -> copyable `rejectedText` rollback, while deletes remain allowed at cap
 *   9. RBAC `canWrite`, spoofed replica ownership, and non-causal orphan batch rejection
 *  10. 4,500-character chunked paste (`chunks` of 1,000 ops) without hitting `maxOpsPerMessage`
 *  11. 400-run randomized multi-step undo/redo fuzzing WITH random reconnects mid-session
 */

import { test } from "node:test"
import assert from "node:assert/strict"
import {
  FugueDoc,
  SyncClient,
  SyncRoom,
  parseClientMessage,
  parseServerMessage,
  type FugueOp,
} from "../src/index"

function connectClient(room: SyncRoom, sessionId: string, client: SyncClient) {
  room.connect(sessionId)
  const hello = client.createHelloMessage()
  assert.notEqual(parseClientMessage(hello), null)
  const hRes = room.handleHello(sessionId, hello.syncState)
  if (!hRes.ok) throw new Error(hRes.reason)
  assert.notEqual(parseServerMessage(hRes.welcome), null)
  return client.onWelcome(hRes.welcome)
}

function deliverChunks(
  room: SyncRoom,
  senderId: string,
  sender: SyncClient,
  chunks: FugueOp[][],
  others: Array<{ id: string; client: SyncClient }> = [],
) {
  for (const chunk of chunks) {
    const res = room.handleOps(senderId, chunk)
    if (res.ok) {
      sender.onAck(res.ack.keys)
      if (res.broadcast) {
        for (const o of others) {
          if (o.client.isConnected()) {
            o.client.onRemoteOps(res.broadcast.ops)
          }
        }
      }
    } else {
      room.disconnect(senderId)
      return sender.onRejected(res.rejected)
    }
  }
  return null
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

test("Pre-welcome edits remap at op level, preserve caret anchor, and keep undo across reconnect", () => {
  const room = new SyncRoom()
  const alice = new SyncClient()
  const bob = new SyncClient()

  // Alice connects first and writes "hello"
  connectClient(room, "a", alice)
  const aEdit = alice.insert(0, "hello")
  deliverChunks(room, "a", alice, aEdit.chunks)
  assert.equal(room.getText(), "hello")

  // Bob types "BOB" BEFORE connecting / receiving welcome, and pins his caret after "BO"
  bob.insert(0, "BOB")
  const caretBefore = bob.createAnchor(2, "right")
  assert.equal(bob.resolveAnchor(caretBefore), 2)

  // Bob connects -> ops remapped to fresh replicaId, caret remapped cleanly, undo survives!
  const welcomeRes = connectClient(room, "b", bob)
  const remappedCaret = welcomeRes.remapAnchor(caretBefore)
  deliverChunks(room, "b", bob, welcomeRes.chunks, [{ id: "a", client: alice }])

  assert.equal(alice.getText(), room.getText())
  assert.equal(bob.getText(), room.getText())
  assert.equal(FugueDoc.treesEqual(alice.getDoc(), bob.getDoc()), true)
  assert.ok(room.getText() === "helloBOB" || room.getText() === "BOBhello")

  // Caret stays right between "BO" and "B"
  const posAfter = bob.resolveAnchor(remappedCaret)
  assert.equal(bob.getText().slice(posAfter - 2, posAfter + 1), "BOB")

  // Bob undoes "BOB" AFTER reconnect -> works cleanly and syncs to Alice!
  assert.equal(bob.canUndo(), true)
  const undoRes = bob.undo()
  deliverChunks(room, "b", bob, undoRes.chunks, [{ id: "a", client: alice }])
  assert.equal(alice.getText(), "hello")
  assert.equal(bob.getText(), "hello")
  assert.equal(room.getText(), "hello")
})

test("Reload-before-ack never loses or doubles edits ('hi!' stays 'hi!')", () => {
  const room = new SyncRoom()
  const tab1 = new SyncClient()
  connectClient(room, "t1", tab1)

  const edit1 = tab1.insert(0, "hi")
  deliverChunks(room, "t1", tab1, edit1.chunks)
  assert.equal(room.getText(), "hi")

  // Tab1 types "!", sends to server, server persists it, BUT tab1 reloads BEFORE ack arrives!
  const edit2 = tab1.insert(2, "!")
  const srvRes = room.handleOps("t1", edit2.opsToSend)
  assert.equal(srvRes.ok, true)
  assert.equal(room.getText(), "hi!")

  // Tab1 saves without having received ack, closes, and Tab2 loads from storage
  const saved = tab1.save()
  room.disconnect("t1")
  const tab2 = SyncClient.load(saved)
  assert.equal(tab2.hasUnsyncedOps(), true)

  // Tab2 connects -> onWelcome promotes already-committed "!" instead of resending under new ID!
  const wRes = connectClient(room, "t2", tab2)
  assert.equal(wRes.opsToSend.length, 0)
  assert.equal(tab2.getText(), "hi!")
  assert.equal(room.getText(), "hi!")
  assert.equal(FugueDoc.treesEqual(tab2.getDoc(), room.getDoc()), true)
})

test("Live cloned tab with Web Lock dropUnsyncedOps never doubles offline draft", () => {
  const room = new SyncRoom()
  const original = new SyncClient()
  connectClient(room, "orig", original)
  deliverChunks(room, "orig", original, original.insert(0, "hi").chunks)

  // Original goes offline and types " there"
  original.onDisconnect()
  room.disconnect("orig")
  original.insert(2, " there")
  assert.equal(original.getText(), "hi there")

  // User duplicates tab while original is still alive -> Web Lock sees original owns ownerTabId
  const saved = original.save()
  const clone = SyncClient.load(saved)
  assert.equal(clone.getOwnerTabId(), original.getOwnerTabId())
  clone.dropUnsyncedOps()

  // Both tabs reconnect with fresh replica IDs
  const wOrig = connectClient(room, "orig2", original)
  const wClone = connectClient(room, "clone", clone)
  assert.notEqual(original.getAssignedReplicaId(), clone.getAssignedReplicaId())
  deliverChunks(room, "orig2", original, wOrig.chunks, [{ id: "clone", client: clone }])
  deliverChunks(room, "clone", clone, wClone.chunks, [{ id: "orig2", client: original }])

  assert.equal(room.getText(), "hi there")
  assert.equal(original.getText(), "hi there")
  assert.equal(clone.getText(), "hi there")
  assert.equal(FugueDoc.treesEqual(original.getDoc(), clone.getDoc()), true)
})

test("Silent drop with in-flight ops never loses edits & offline delete never deletes peer's prepended text", () => {
  const room = new SyncRoom()
  const alice = new SyncClient()
  const bob = new SyncClient()
  connectClient(room, "a", alice)
  connectClient(room, "b", bob)

  deliverChunks(room, "a", alice, alice.insert(0, "hello").chunks, [{ id: "b", client: bob }])
  assert.equal(bob.getText(), "hello")

  // Case 1: Silent network drop while Alice thinks she is connected
  const inFlight = alice.insert(5, " world")
  assert.equal(inFlight.opsToSend.length, 6)
  // Packet dropped in transit! Alice disconnects silently without server ever seeing it
  alice.onDisconnect()
  room.disconnect("a")
  const wAlice = connectClient(room, "a2", alice)
  deliverChunks(room, "a2", alice, wAlice.chunks, [{ id: "b", client: bob }])
  assert.equal(room.getText(), "hello world")
  assert.equal(bob.getText(), "hello world")

  // Case 2: Bob disconnects, deletes "hello" offline, while Alice prepends "ALICE "
  bob.onDisconnect()
  room.disconnect("b")
  bob.delete(0, 5) // deletes "hello" -> " world"
  deliverChunks(room, "a2", alice, alice.insert(0, "ALICE ").chunks)
  assert.equal(room.getText(), "ALICE hello world")

  const wBob = connectClient(room, "b2", bob)
  deliverChunks(room, "b2", bob, wBob.chunks, [{ id: "a2", client: alice }])
  assert.equal(room.getText(), "ALICE  world")
  assert.equal(alice.getText(), "ALICE  world")
  assert.equal(bob.getText(), "ALICE  world")
})

test("Transactional handleOpsAsync save failure preserves room integrity and recovers cleanly on reconnect", async () => {
  const persistedBatches: FugueOp[][] = []
  let failNextWrite = true

  const room = new SyncRoom()
  const alice = new SyncClient()
  const bob = new SyncClient()
  connectClient(room, "a", alice)
  connectClient(room, "b", bob)

  // Alice types "first" while storage write FAILS
  const e1 = alice.insert(0, "first")
  const failedRes = await room.handleOpsAsync("a", e1.opsToSend, async (batch) => {
    if (failNextWrite) {
      failNextWrite = false
      throw new Error("SQLITE_BUSY / quota exceeded")
    }
    persistedBatches.push(batch)
  })
  assert.equal(failedRes.ok, false)
  if (!failedRes.ok) {
    assert.equal(failedRes.shouldCloseSocket, true)
    assert.ok(failedRes.saveError instanceof Error)
  }
  // Room in-memory doc was NOT mutated on failed write!
  assert.equal(room.getText(), "")
  assert.equal(persistedBatches.length, 0)

  // Transport closes socket with 1011 -> Alice disconnects, types " second" while reconnecting, then reconnects
  alice.onDisconnect()
  room.disconnect("a")
  alice.insert(5, " second")

  const wRes = connectClient(room, "a2", alice)
  const okRes = await room.handleOpsAsync("a2", wRes.opsToSend, async (batch) => {
    persistedBatches.push(batch)
  })
  assert.equal(okRes.ok, true)
  if (okRes.ok) {
    alice.onAck(okRes.ack.keys)
    if (okRes.broadcast) bob.onRemoteOps(okRes.broadcast.ops)
  }

  // Only ONE batch row persisted (not 12 per-character rows!) and all text arrived on Bob!
  assert.equal(persistedBatches.length, 1)
  assert.equal(room.getText(), "first second")
  assert.equal(bob.getText(), "first second")

  // Rehydrate brand-new SyncRoom from persisted batch rows after restart -> nextReplicaId strictly monotonic!
  const restarted = SyncRoom.fromOpBatches(persistedBatches)
  assert.equal(restarted.getText(), "first second")
  assert.ok(restarted.getNextReplicaId() > (alice.getAssignedReplicaId() ?? 0))
})

test("maxNodes cap returns copyable rejectedText while still allowing deletes, plus RBAC & chunked 4,500-char paste", () => {
  // 1. maxNodes cap = 10 (root + 9 chars)
  const smallRoom = new SyncRoom({ maxNodes: 10 })
  const client = new SyncClient()
  connectClient(smallRoom, "c1", client)
  deliverChunks(smallRoom, "c1", client, client.insert(0, "123456789").chunks)
  assert.equal(smallRoom.getNodeCount(), 10)

  // Inserting 3 more chars exceeds cap -> rejected with copyable rejectedText!
  const over = client.insert(9, "XYZ")
  const rollback = deliverChunks(smallRoom, "c1", client, over.chunks)
  assert.notEqual(rollback, null)
  assert.equal(rollback?.rejectedText, "XYZ")
  assert.equal(rollback?.restoredText, "123456789")
  assert.equal(client.getText(), "123456789")
  assert.equal(client.getAssignedReplicaId(), null)

  // Reconnect with fresh replicaId -> deleting chars STILL SUCCEEDS even at maxNodes!
  connectClient(smallRoom, "c2", client)
  const del = client.delete(0, 4)
  assert.equal(deliverChunks(smallRoom, "c2", client, del.chunks), null)
  assert.equal(smallRoom.getText(), "56789")

  // 2. RBAC denial + spoofed replica ID + non-causal orphan batch
  const rbacRoom = new SyncRoom<{ role: "viewer" | "editor" }>({
    canWrite: (_sid, meta) => meta?.role === "editor",
  })
  rbacRoom.connect("v1", { role: "viewer" })
  const vRes = rbacRoom.handleOps("v1", [
    {
      tag: "insert",
      id: { replica: rbacRoom.getSessionReplicaId("v1")!, counter: 1 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      value: "a",
    },
  ])
  assert.equal(vRes.ok, false)

  rbacRoom.connect("e1", { role: "editor" })
  const spoofRes = rbacRoom.handleOps("e1", [
    {
      tag: "insert",
      id: { replica: 999, counter: 1 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      value: "a",
    },
  ])
  assert.equal(spoofRes.ok, false)

  const orphanRes = rbacRoom.handleOps("e1", [
    {
      tag: "insert",
      id: { replica: rbacRoom.getSessionReplicaId("e1")!, counter: 1 },
      parent: { replica: 77, counter: 1 },
      side: "right",
      value: "a",
    },
  ])
  assert.equal(orphanRes.ok, false)

  // 3. Large 4,500-char paste chunked into 1,000-op messages passes maxOpsPerMessage=2000 cleanly!
  const bigRoom = new SyncRoom({ maxOpsPerMessage: 2000, maxNodes: 12_000 })
  const bigClient = new SyncClient()
  const bigPeer = new SyncClient()
  connectClient(bigRoom, "a", bigClient)
  connectClient(bigRoom, "b", bigPeer)

  const paste = "x".repeat(4500)
  const pasteRes = bigClient.insert(0, paste)
  assert.equal(pasteRes.chunks.length, 5)
  assert.equal(
    deliverChunks(bigRoom, "a", bigClient, pasteRes.chunks, [{ id: "b", client: bigPeer }]),
    null,
  )
  assert.equal(bigRoom.getText(), paste)
  assert.equal(bigPeer.getText(), paste)
  assert.equal(FugueDoc.treesEqual(bigClient.getDoc(), bigPeer.getDoc()), true)
})

test("400-run multi-step SyncClient undo/redo fuzzing across random disconnects & reconnects", () => {
  const rand = mulberry32(0x900df00d)
  for (let run = 0; run < 400; run++) {
    const room = new SyncRoom()
    const client = new SyncClient()
    const peer = new SyncClient()
    let sessionSeq = 0
    let curSession = `c${++sessionSeq}`
    connectClient(room, curSession, client)
    connectClient(room, "peer", peer)

    const history: string[] = [""]
    let hPos = 0

    for (let step = 0; step < 20; step++) {
      const r = rand()
      if (r < 0.15) {
        // Random disconnect / reconnect mid-undo history!
        if (client.isConnected()) {
          client.onDisconnect()
          room.disconnect(curSession)
        } else {
          curSession = `c${++sessionSeq}`
          const w = connectClient(room, curSession, client)
          deliverChunks(room, curSession, client, w.chunks, [{ id: "peer", client: peer }])
        }
        continue
      }

      let chunks: FugueOp[][] = []
      const text = client.getText()
      if (r < 0.4 || (text.length === 0 && !client.canUndo() && !client.canRedo())) {
        const idx = Math.floor(rand() * (text.length + 1))
        const str = r < 0.25 ? "ab" : String.fromCharCode(97 + ((run + step) % 26))
        chunks = client.insert(idx, str).chunks
        history.splice(hPos + 1, history.length - (hPos + 1), text.slice(0, idx) + str + text.slice(idx))
        hPos += 1
      } else if (r < 0.62 && text.length > 0) {
        const idx = Math.floor(rand() * text.length)
        const cnt = Math.min(text.length - idx, r < 0.52 ? 1 : 2)
        chunks = client.delete(idx, cnt).chunks
        history.splice(hPos + 1, history.length - (hPos + 1), text.slice(0, idx) + text.slice(idx + cnt))
        hPos += 1
      } else if (r < 0.72 && text.length > 0) {
        const idx = Math.floor(rand() * text.length)
        const cnt = Math.min(text.length - idx, 2)
        chunks = client.replace(idx, cnt, "XY").chunks
        history.splice(hPos + 1, history.length - (hPos + 1), text.slice(0, idx) + "XY" + text.slice(idx + cnt))
        hPos += 1
      } else if (r < 0.88 && client.canUndo()) {
        chunks = client.undo().chunks
        hPos -= 1
      } else if (client.canRedo()) {
        chunks = client.redo().chunks
        hPos += 1
      }

      if (client.isConnected() && chunks.length > 0) {
        deliverChunks(room, curSession, client, chunks, [{ id: "peer", client: peer }])
      }
      assert.equal(client.getText(), history[hPos], `run ${run} step ${step}`)
    }

    // Final reconnect & drain -> client, room, and peer converge bit-for-bit!
    if (!client.isConnected()) {
      curSession = `c${++sessionSeq}`
      const w = connectClient(room, curSession, client)
      deliverChunks(room, curSession, client, w.chunks, [{ id: "peer", client: peer }])
    }
    assert.equal(client.getText(), history[hPos])
    assert.equal(room.getText(), history[hPos])
    assert.equal(peer.getText(), history[hPos])
    assert.equal(FugueDoc.treesEqual(client.getDoc(), peer.getDoc()), true)
  }
})
