/**
 * Comprehensive Scenario & Fuzz Suite for minimal DVV-delegating `SyncClient` + `SyncRoom` (`src/sync.ts`).
 *
 * Covers every real-world bug discovered across Chorus, Cocount & PR reviews:
 *   1. Pre-welcome edits with immutable 52-bit IDs (caret & undo survive reconnect with zero remapping)
 *   2. Reload-before-ack AND reload with a half-open old socket ("hi!" never becomes "hi!!")
 *   3. Live cloned tab / second editor sharing unacked ops WITHOUT Web Locks ("hi there" never doubles)
 *   4. Silent network drop with in-flight ops & offline delete vs remote peer prepend
 *   5. Transactional `handleOpsAsync` save failure -> `shouldCloseSocket: true` -> reconnect & resend
 *   6. Sync `handleHello` AND async `handleHelloAsync` racing with in-flight `persistBatch` -> zero doubling
 *   7. Room restart via `SyncRoom.fromOpBatches` with zero persisted ops & zero server counter -> zero loss
 *   8. `maxNodes` cap (copyable `rejectedText`, deletes allowed at cap, monotonic counter preserved)
 *   9. RBAC `canWrite` (viewer CANNOT kick out editor!), `getOwnerId` cross-user spoofing guard, orphan rejection
 *  10. 4,500-character chunked paste (`chunks` of 1,000 ops) & 20,000-char welcome/load performance
 *  11. 400-run randomized multi-step undo/redo fuzzing WITH random disconnects & reconnects mid-session
 */

import { test } from "node:test"
import assert from "node:assert/strict"
import {
  FugueDoc,
  SYNC_CLIENT_SNAPSHOT_VERSION,
  SyncClient,
  SyncRoom,
  applyTextDiff,
  applyTextEdit,
  coalesceNextWireBatch,
  encodePackedLog,
  generateReplicaId,
  isValidTree,
  packLog,
  parseClientMessage,
  parseServerMessage,
  wirePackedLogLogicalLen,
  type FugueOp,
  type PackedOp,
  type SyncRejectedMessage,
  type WirePackedOp,
} from "../src/index"

function connectClient(room: SyncRoom, sessionId: string, client: SyncClient) {
  room.connect(sessionId)
  const hello = client.createHelloMessage()
  assert.notEqual(parseClientMessage(hello), null)
  const hRes = room.handleHello(sessionId, hello)
  if (!hRes.ok) throw new Error(hRes.reason)
  assert.notEqual(parseServerMessage(hRes.welcome), null)
  return client.onWelcome(hRes.welcome)
}

function deliverChunks(
  room: SyncRoom,
  senderId: string,
  sender: SyncClient,
  chunks: WirePackedOp[][],
  others: Array<{ id: string; client: SyncClient }> = [],
) {
  for (const chunk of chunks) {
    const res = room.handleOps(senderId, chunk)
    if (res.ok) {
      sender.onAck(res.ack)
      if (res.broadcast) {
        for (const o of others) {
          if (o.client.isConnected()) {
            o.client.onRemoteOps(res.broadcast.ops)
          }
        }
      }
    } else if (res.rejected) {
      const rollback = sender.onRejected(res.rejected)
      // Simulate transport immediately sending post-rejection `hello` -> `welcome` resync
      const h = room.handleHello(senderId, rollback.resyncHello)
      if (h.ok) sender.onWelcome(h.welcome)
      return rollback
    } else {
      throw new Error(`Unexpected handleOps close: ${res.reason}`)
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

test("Pre-welcome edits keep immutable 52-bit IDs, preserve caret anchor, and keep undo across reconnect", () => {
  const room = new SyncRoom({ roomId: "pre-welcome" })
  const alice = new SyncClient({ roomId: "pre-welcome" })
  const bob = new SyncClient({ roomId: "pre-welcome" })
  assert.notEqual(alice.getReplicaId(), bob.getReplicaId())

  // Alice connects first and writes "hello"
  connectClient(room, "a", alice)
  const aEdit = alice.insert(0, "hello")
  deliverChunks(room, "a", alice, aEdit.chunks)
  assert.equal(room.getText(), "hello")

  // Bob types "BOB" BEFORE connecting, and pins his caret after "BO"
  bob.insert(0, "BOB")
  const caretBefore = bob.createAnchor(2, "right")
  assert.equal(bob.resolveAnchor(caretBefore), 2)

  // Bob connects -> no ID remapping needed, caret anchor stays valid, undo survives!
  const welcomeRes = connectClient(room, "b", bob)
  deliverChunks(room, "b", bob, welcomeRes.chunks, [{ id: "a", client: alice }])

  assert.equal(alice.getText(), room.getText())
  assert.equal(bob.getText(), room.getText())
  assert.equal(FugueDoc.treesEqual(alice.getDoc(), bob.getDoc()), true)
  assert.ok(room.getText() === "helloBOB" || room.getText() === "BOBhello")

  // Same CursorAnchor resolves right between "BO" and "B" without any remapping!
  const posAfter = bob.resolveAnchor(caretBefore)
  assert.equal(bob.getText().slice(posAfter - 2, posAfter + 1), "BOB")

  // Bob undoes "BOB" AFTER reconnect -> works cleanly and syncs to Alice!
  assert.equal(bob.canUndo(), true)
  const undoRes = bob.undo()
  deliverChunks(room, "b", bob, undoRes.chunks, [{ id: "a", client: alice }])
  assert.equal(alice.getText(), "hello")
  assert.equal(bob.getText(), "hello")
  assert.equal(room.getText(), "hello")
})

test("Reload-before-ack AND reload with a half-open old socket never lose or double edits", () => {
  // Case A: Server already committed "!" before reload, client reloaded before ack
  {
    const room = new SyncRoom({ roomId: "reload-a" })
    const tab1 = new SyncClient({ roomId: "reload-a" })
    connectClient(room, "t1", tab1)

    const edit1 = tab1.insert(0, "hi")
    deliverChunks(room, "t1", tab1, edit1.chunks)
    assert.equal(room.getText(), "hi")

    const edit2 = tab1.insert(2, "!")
    const srvRes = room.handleOps("t1", edit2.opsToSend)
    assert.equal(srvRes.ok, true)
    assert.equal(room.getText(), "hi!")

    const saved = tab1.save()
    room.disconnect("t1")
    const tab2 = SyncClient.load(saved)
    assert.notEqual(tab2.getReplicaId(), tab1.getReplicaId())

    const wRes = connectClient(room, "t2", tab2)
    assert.equal(wRes.opsToSend.length, 0)
    assert.equal(tab2.getText(), "hi!")
    assert.equal(room.getText(), "hi!")
    assert.equal(FugueDoc.treesEqual(tab2.getDoc(), room.getDoc()), true)
  }

  // Case B (Review Bug #3): Tab reloads while old socket is STILL half-open on server!
  // Old socket's late packet arrives AFTER reloaded tab connects & sends its draft -> NO doubling!
  {
    const room = new SyncRoom({ roomId: "reload-b" })
    const tab1 = new SyncClient({ roomId: "reload-b" })
    connectClient(room, "t1", tab1)
    const latePacket = tab1.insert(0, "hi").opsToSend // still in flight on half-open t1!

    // Tab1 reloads BEFORE packet reaches server (server still holds t1 open!)
    const saved = tab1.save()
    const tab2 = SyncClient.load(saved)
    const w2 = connectClient(room, "t2", tab2)

    // Both old half-open socket t1 AND reloaded tab2 deliver the ops in either order!
    const rLate = room.handleOps("t1", latePacket)
    const rFresh = room.handleOps("t2", w2.opsToSend)
    assert.equal(rLate.ok, true)
    assert.equal(rFresh.ok, true)
    if (rFresh.ok) {
      // Idempotent no-op! Server did not duplicate or rebroadcast!
      assert.equal(rFresh.persistedOps.length, 0)
      assert.equal(rFresh.broadcast, null)
      tab2.onAck(rFresh.ack)
    }

    // Tab2 types more after reload under its fresh replicaId -> merges cleanly!
    const more = tab2.insert(2, "!")
    deliverChunks(room, "t2", tab2, more.chunks)
    assert.equal(room.getText(), "hi!")
    assert.equal(tab2.getText(), "hi!")
    assert.equal(FugueDoc.treesEqual(room.getDoc(), tab2.getDoc()), true)
  }
})

test("Live cloned tab / two editors sharing draft WITHOUT Web Locks never double offline draft", () => {
  const room = new SyncRoom({ roomId: "clone-note" })
  const original = new SyncClient({ roomId: "clone-note" })
  connectClient(room, "orig", original)
  deliverChunks(room, "orig", original, original.insert(0, "hi").chunks)

  // Original goes offline and types " there"
  original.onDisconnect()
  room.disconnect("orig")
  original.insert(2, " there")
  assert.equal(original.getText(), "hi there")

  // Second tab / second editor loads the SAME saved snapshot WITHOUT dropping unsynced ops!
  const saved = original.save()
  const clone = SyncClient.load(saved)
  assert.notEqual(clone.getReplicaId(), original.getReplicaId())
  assert.equal(clone.getText(), "hi there")

  // Both type additional edits offline under their distinct 52-bit replica IDs!
  original.insert(original.getText().length, "A")
  clone.insert(clone.getText().length, "B")

  // Both reconnect and send their DVV deltas -> "hi there" is deduplicated by Dafny ApplyOpIdempotent!
  const wOrig = connectClient(room, "orig2", original)
  const wClone = connectClient(room, "clone", clone)
  deliverChunks(room, "orig2", original, wOrig.chunks, [{ id: "clone", client: clone }])
  deliverChunks(room, "clone", clone, wClone.chunks, [{ id: "orig2", client: original }])

  assert.equal(original.getText(), room.getText())
  assert.equal(clone.getText(), room.getText())
  assert.ok(
    room.getText() === "hi thereAB" || room.getText() === "hi thereBA",
    `expected non-doubled merge, got ${JSON.stringify(room.getText())}`,
  )
  assert.equal(FugueDoc.treesEqual(original.getDoc(), clone.getDoc()), true)
})

test("Silent drop with in-flight ops never loses edits & offline delete never deletes peer's prepended text", () => {
  const room = new SyncRoom({ roomId: "silent-drop" })
  const alice = new SyncClient({ roomId: "silent-drop" })
  const bob = new SyncClient({ roomId: "silent-drop" })
  connectClient(room, "a", alice)
  connectClient(room, "b", bob)

  deliverChunks(room, "a", alice, alice.insert(0, "hello").chunks, [{ id: "b", client: bob }])
  assert.equal(bob.getText(), "hello")

  // Case 1: Silent network drop while Alice thinks she is connected
  const inFlight = alice.insert(5, " world")
  assert.equal(wirePackedLogLogicalLen(inFlight.opsToSend), 6)
  alice.onDisconnect()
  room.disconnect("a")
  const wAlice = connectClient(room, "a2", alice)
  deliverChunks(room, "a2", alice, wAlice.chunks, [{ id: "b", client: bob }])
  assert.equal(room.getText(), "hello world")
  assert.equal(bob.getText(), "hello world")

  // Case 2: Bob disconnects, deletes "hello" offline, while Alice prepends "ALICE "
  bob.onDisconnect()
  room.disconnect("b")
  bob.delete(0, 5)
  deliverChunks(room, "a2", alice, alice.insert(0, "ALICE ").chunks)
  assert.equal(room.getText(), "ALICE hello world")

  const wBob = connectClient(room, "b2", bob)
  deliverChunks(room, "b2", bob, wBob.chunks, [{ id: "a2", client: alice }])
  assert.equal(room.getText(), "ALICE  world")
  assert.equal(alice.getText(), "ALICE  world")
  assert.equal(bob.getText(), "ALICE  world")
})

test("Transactional handleOpsAsync save failure preserves room integrity and recovers cleanly on reconnect", async () => {
  const persistedBatches: PackedOp[][] = []
  let failNextWrite = true

  const room = new SyncRoom({ roomId: "async-save" })
  const alice = new SyncClient({ roomId: "async-save" })
  const bob = new SyncClient({ roomId: "async-save" })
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
  assert.equal(room.getText(), "")
  assert.equal(persistedBatches.length, 0)

  // Transport closes socket 1011 -> Alice types " second" while reconnecting, then reconnects
  alice.onDisconnect()
  room.disconnect("a")
  alice.insert(5, " second")

  const wRes = connectClient(room, "a2", alice)
  const okRes = await room.handleOpsAsync("a2", wRes.opsToSend, async (batch) => {
    persistedBatches.push(batch)
  })
  assert.equal(okRes.ok, true)
  if (okRes.ok) {
    alice.onAck(okRes.ack)
    if (okRes.broadcast) bob.onRemoteOps(okRes.broadcast.ops)
  }

  assert.equal(persistedBatches.length, 1)
  assert.equal(room.getText(), "first second")
  assert.equal(bob.getText(), "first second")

  // Rehydrate brand-new SyncRoom from persisted packed batch rows (zero server replica counter needed!)
  const restarted = SyncRoom.fromPackedBatches(persistedBatches, { roomId: "async-save" })
  assert.equal(restarted.getText(), "first second")
})

test("maxNodes cap, RBAC viewer non-interference, getOwnerId cross-user spoofing guard, and 4,500-char chunked paste", () => {
  // 1. maxNodes cap = 10 (root + 9 chars)
  const smallRoom = new SyncRoom({ roomId: "cap-room", maxNodes: 10 })
  const client = new SyncClient({ roomId: "cap-room" })
  connectClient(smallRoom, "c1", client)
  deliverChunks(smallRoom, "c1", client, client.insert(0, "123456789").chunks)
  assert.equal(smallRoom.getNodeCount(), 10)

  // Inserting 3 more chars exceeds cap -> rejected with copyable rejectedText; counter preserved!
  const over = client.insert(9, "XYZ")
  const rollback = deliverChunks(smallRoom, "c1", client, over.chunks)
  assert.notEqual(rollback, null)
  assert.equal(rollback?.rejectedText, "XYZ")
  assert.equal(rollback?.restoredText, "123456789")
  assert.equal(client.getText(), "123456789")

  // Deleting chars STILL SUCCEEDS at maxNodes without even needing to reconnect!
  const del = client.delete(0, 4)
  assert.equal(deliverChunks(smallRoom, "c1", client, del.chunks), null)
  assert.equal(smallRoom.getText(), "56789")

  // Subsequent edit after rejection uses strictly higher counter (never reuses rolled-back counters!)
  const room2 = new SyncRoom({ roomId: "cap-room", maxNodes: 50 })
  connectClient(room2, "c2", client)
  const afterReject = client.insert(5, "!")
  assert.equal(afterReject.ops[0].tag, "insert")
  if (afterReject.ops[0].tag === "insert") {
    assert.ok(afterReject.ops[0].id.counter > 12, `expected monotonic counter > 12, got ${afterReject.ops[0].id.counter}`)
  }

  // 2. RBAC & Reviewer Bug #1: Read-only viewer CANNOT kick out or fence an editor!
  const rbacRoom = new SyncRoom<{ userId: string; role: "viewer" | "editor" }>({
    roomId: "rbac-room",
    canWrite: (_sid, meta) => meta?.role === "editor",
    getOwnerId: (_sid, meta) => meta?.userId,
  })
  const editor = new SyncClient({ roomId: "rbac-room" })
  const viewer = new SyncClient({ roomId: "rbac-room" })
  rbacRoom.connect("e1", { userId: "alice", role: "editor" })
  const he = rbacRoom.handleHello("e1", editor.createHelloMessage())
  assert.equal(he.ok, true)
  if (he.ok) editor.onWelcome(he.welcome)
  const e1 = editor.insert(0, "hi")
  assert.equal(rbacRoom.handleOps("e1", e1.opsToSend).ok, true)

  // Viewer connects and sends hello (even with extra unknown fields) -> editor is 100% unaffected!
  rbacRoom.connect("v1", { userId: "mallory", role: "viewer" })
  const hv = rbacRoom.handleHello("v1", {
    type: "hello",
    syncState: viewer.createHelloMessage().syncState,
    previousReplicaId: editor.getReplicaId(),
  })
  assert.equal(hv.ok, true)
  // Viewer cannot write
  const vWrite = rbacRoom.handleOps("v1", [
    ["i", viewer.getReplicaId(), 1, 0, 0, "r", "X"],
  ])
  assert.equal(vWrite.ok, false)
  // Editor's next edit succeeds immediately (NOT fenced or rolled back!)
  const e2 = editor.insert(2, "!")
  assert.equal(rbacRoom.handleOps("e1", e2.opsToSend).ok, true)
  assert.equal(rbacRoom.getText(), "hi!")

  // 3. Cross-user replica spoofing guard (`getOwnerId`):
  //    Another authenticated editor ("eve") CANNOT mint future counters under Alice's replicaId,
  //    while Alice's own second tab ("e2", userId="alice") CAN finish syncing Alice's replicaId!
  rbacRoom.connect("eve", { userId: "eve", role: "editor" })
  const spoofRes = rbacRoom.handleOps("eve", [
    ["i", editor.getReplicaId(), 99, 0, 0, "r", "Z"],
  ])
  assert.equal(spoofRes.ok, false)
  if (!spoofRes.ok) assert.equal(spoofRes.rejected?.reason, "replica ownership mismatch")

  rbacRoom.connect("e2", { userId: "alice", role: "editor" })
  const sameUserRes = rbacRoom.handleOps("e2", [
    ["i", editor.getReplicaId(), 99, 0, 0, "r", "?"],
  ])
  assert.equal(sameUserRes.ok, true)

  // Non-causal orphan batch rejected atomically
  const orphanRes = rbacRoom.handleOps("e1", [
    ["i", editor.getReplicaId(), 100, 77, 1, "r", "a"],
  ])
  assert.equal(orphanRes.ok, false)

  // 4. Large 4,500-char paste chunked into 1,000-op messages passes maxOpsPerMessage=2000 cleanly!
  const bigRoom = new SyncRoom({ roomId: "big-room", maxOpsPerMessage: 2000, maxNodes: 12_000 })
  const bigClient = new SyncClient({ roomId: "big-room" })
  const bigPeer = new SyncClient({ roomId: "big-room" })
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
    const room = new SyncRoom({ roomId: `undo-fuzz-${run}` })
    const client = new SyncClient({ roomId: `undo-fuzz-${run}` })
    const peer = new SyncClient({ roomId: `undo-fuzz-${run}` })
    let sessionSeq = 0
    let curSession = `c${++sessionSeq}`
    connectClient(room, curSession, client)
    connectClient(room, "peer", peer)

    const history: string[] = [""]
    let hPos = 0

    for (let step = 0; step < 20; step++) {
      const r = rand()
      if (r < 0.15) {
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

      let chunks: WirePackedOp[][] = []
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

test("PR review regressions: sync & async handleHello during persistBatch, half-open late packet, room restart, and 20k perf", async () => {
  // 1a. Reconnect during in-flight persistBatch using SYNC handleHello -> STILL zero doubling!
  {
    const room = new SyncRoom({ roomId: "persist-race" })
    const a = new SyncClient({ roomId: "persist-race" })
    connectClient(room, "a1", a)

    const sent = a.insert(0, "hi").chunks[0]
    let finishPersist!: () => void
    const p = room.handleOpsAsync(
      "a1",
      sent,
      () =>
        new Promise<void>((r) => {
          finishPersist = r
        }),
    )
    await new Promise((r) => setTimeout(r, 0))

    a.onDisconnect()
    room.disconnect("a1")
    room.connect("a2")
    // Synchronous handleHello called while persistBatch is STILL awaiting DB!
    const h2 = room.handleHello("a2", a.createHelloMessage())
    if (!h2.ok) throw new Error(h2.reason)
    const w2 = a.onWelcome(h2.welcome)

    finishPersist()
    const r1 = await p
    assert.equal(r1.ok, true)

    // Client resends the exact same immutable ops -> idempotent no-op -> "hi", NEVER "hihi"!
    const r2 = await room.handleOpsAsync("a2", w2.chunks[0], () => {
      throw new Error("should not persist idempotent duplicate!")
    })
    assert.equal(r2.ok, true)
    if (r2.ok) a.onAck(r2.ack)
    assert.equal(room.getText(), "hi")
    assert.equal(a.getText(), "hi")
  }

  // 1b. Half-open old socket late packet arrives AFTER new hello -> idempotent -> NO doubling!
  {
    const room = new SyncRoom({ roomId: "half-open" })
    const a = new SyncClient({ roomId: "half-open" })
    connectClient(room, "a1", a)
    const sent = a.insert(0, "hi").chunks[0]
    a.onDisconnect() // server still holds a1 half-open!

    const w = connectClient(room, "a2", a)
    const late = room.handleOps("a1", sent)
    const fresh = room.handleOps("a2", w.chunks[0])
    assert.equal(late.ok, true)
    assert.equal(fresh.ok, true)
    if (fresh.ok) assert.equal(fresh.persistedOps.length, 0)
    assert.equal(room.getText(), "hi")
  }

  // 2. Room restart with zero persisted ops -> NO server replica counter needed, zero lost text!
  {
    const db: PackedOp[][] = []
    let room = new SyncRoom({ roomId: "restart-empty" })
    const a = new SyncClient({ roomId: "restart-empty" })
    const b = new SyncClient({ roomId: "restart-empty" })
    connectClient(room, "a", a)

    const sent = a.insert(0, "alice").chunks[0]
    const failed = await room.handleOpsAsync("a", sent, () => {
      throw new Error("db down")
    })
    assert.equal(failed.ok, false)
    a.onDisconnect()

    // Restart from empty db
    room = SyncRoom.fromPackedBatches(db, { roomId: "restart-empty" })
    connectClient(room, "b", b)
    const sb = b.insert(0, "bob!!").chunks[0]
    const rr = room.handleOps("b", sb)
    assert.equal(rr.ok, true)
    if (rr.ok) b.onAck(rr.ack)

    const w = connectClient(room, "a2", a)
    deliverChunks(room, "a2", a, w.chunks, [{ id: "b", client: b }])
    assert.equal(room.getText(), a.getText())
    assert.equal(room.getText(), b.getText())
    assert.ok(room.getText() === "bob!!alice" || room.getText() === "alicebob!!")
    assert.equal(a.hasUnsyncedOps(), false)
    assert.equal(a.getDoc().pendingCount, 0)
  }

  // 3. Large 20,000-char server batch, welcome, load, and empty re-welcome performance
  {
    const room = new SyncRoom({ roomId: "perf-20k", maxNodes: 100_000, maxOpsPerMessage: 100_000 })
    const a = new SyncClient({ roomId: "perf-20k" })
    connectClient(room, "a", a)
    const ops = a.insert(0, "x".repeat(20_000)).opsToSend
    const tSrv = performance.now()
    const res = room.handleOps("a", ops)
    const dtSrv = performance.now() - tSrv
    assert.equal(res.ok, true)

    const b = new SyncClient({ roomId: "perf-20k" })
    const tW = performance.now()
    connectClient(room, "b", b)
    const dtWelcome = performance.now() - tW

    const raw = b.save()
    const tL = performance.now()
    const c = SyncClient.load(raw)
    const dtLoad = performance.now() - tL

    const tRW = performance.now()
    const wEmpty = connectClient(room, "c", c)
    const dtReWelcome = performance.now() - tRW

    assert.equal(wEmpty.opsToSend.length, 0)
    assert.equal(c.getText().length, 20_000)
    assert.equal(FugueDoc.treesEqual(b.getDoc(), c.getDoc()), true)
    assert.ok(dtSrv < 500, `20k server batch took ${dtSrv.toFixed(1)}ms`)
    assert.ok(dtWelcome < 500, `20k welcome took ${dtWelcome.toFixed(1)}ms`)
    assert.ok(dtLoad < 500, `20k load took ${dtLoad.toFixed(1)}ms`)
    assert.ok(dtReWelcome < 100, `20k empty re-welcome took ${dtReWelcome.toFixed(1)}ms`)
  }
})

test("Review Round 3 regressions: roomId/roomEpoch mismatch, post-rejection resync divergence, unknown session close, and v5-only load", async () => {
  // 1a. roomId mismatch refuses to upload Note 1's text into Note 2!
  {
    const room1 = new SyncRoom({ roomId: "note-1" })
    const room2 = new SyncRoom({ roomId: "note-2" })
    const client = new SyncClient({ roomId: "note-1" })
    connectClient(room1, "s1", client)
    deliverChunks(room1, "s1", client, client.insert(0, "SECRET NOTE 1").chunks)
    assert.equal(room1.getText(), "SECRET NOTE 1")
    assert.equal(client.getRoomId(), "note-1")

    // Reconnect same client (or loaded snapshot) to Note 2 -> MUST refuse to sync!
    client.onDisconnect()
    const reloaded = SyncClient.load(client.save())
    assert.equal(reloaded.getRoomId(), "note-1")

    room2.connect("s2")
    const h2 = room2.handleHello("s2", reloaded.createHelloMessage())
    assert.equal(h2.ok, true)
    if (h2.ok) {
      const w2 = reloaded.onWelcome(h2.welcome)
      assert.equal(w2.mismatch?.reason, "room_id_mismatch")
      assert.equal(w2.mismatch?.expectedRoomId, "note-1")
      assert.equal(w2.mismatch?.actualRoomId, "note-2")
      assert.equal(w2.opsToSend.length, 0)
      assert.equal(w2.chunks.length, 0)
      assert.equal(reloaded.isConnected(), false)
      assert.equal(room2.getText(), "")
    }
  }

  // 1b. roomEpoch mismatch prevents old offline client from undoing a server purge/restore!
  {
    const roomV1 = new SyncRoom({ roomId: "note-1", roomEpoch: "epoch-1" })
    const client = new SyncClient({ roomId: "note-1", roomEpoch: "epoch-1" })
    connectClient(roomV1, "s1", client)
    deliverChunks(roomV1, "s1", client, client.insert(0, "purged data").chunks)
    client.onDisconnect()

    // Server purges note and bumps roomEpoch -> old client MUST NOT re-upload purged text!
    const roomV2 = new SyncRoom({ roomId: "note-1", roomEpoch: "epoch-2" })
    roomV2.connect("s2")
    const h2 = roomV2.handleHello("s2", client.createHelloMessage())
    assert.equal(h2.ok, true)
    if (h2.ok) {
      const w2 = client.onWelcome(h2.welcome)
      assert.equal(w2.mismatch?.reason, "room_epoch_mismatch")
      assert.equal(w2.opsToSend.length, 0)
      assert.equal(client.isConnected(), false)
      assert.equal(roomV2.getText(), "")
    }
  }

  // 2. Post-rejection fence & silent-divergence recovery: at maxNodes cap with "abc",
  //    client sends insert "X" AND delete "a" before rejection arrives.
  //    SyncRoom fences session "c1" after rejecting "X" so trailing delete "a" is NOT
  //    committed; meanwhile if a peer deletes "a" (advancing server to "bc" after the
  //    stale rejection snapshot "abc"), client's `resyncHello` converges cleanly to "bc"!
  {
    const room = new SyncRoom({ roomId: "cap-note", maxNodes: 4 }) // ROOT + 3 chars
    const client = new SyncClient({ roomId: "cap-note" })
    const peer = new SyncClient({ roomId: "cap-note" })
    connectClient(room, "c1", client)
    connectClient(room, "p2", peer)
    deliverChunks(room, "c1", client, client.insert(0, "abc").chunks, [{ id: "p2", client: peer }])
    assert.equal(room.getText(), "abc")
    assert.equal(room.getNodeCount(), 4)

    // Both messages are sent BEFORE rejection arrives:
    const insertOverCap = client.insert(3, "X").opsToSend
    const deleteAllowed = client.delete(0, 1).opsToSend

    const res1 = room.handleOps("c1", insertOverCap)
    const res2 = room.handleOps("c1", deleteAllowed)
    assert.equal(res1.ok, false)
    assert.equal(res2.ok, false, "trailing delete on rejected session must be fenced until fresh hello")
    assert.equal(room.getText(), "abc")

    // Peer concurrently deletes "a" -> server advances to "bc" while res1.rejected still holds "abc"
    const peerDel = peer.delete(0, 1)
    const peerRes = room.handleOps("p2", peerDel.opsToSend)
    assert.equal(peerRes.ok, true)
    assert.equal(room.getText(), "bc")

    // Client receives stale `rejected("abc")` FIRST:
    if (res1.ok || !res1.rejected) throw new Error("expected rejected")
    const rollback = client.onRejected(res1.rejected)
    assert.equal(client.getText(), "abc")
    assert.equal(client.isConnected(), false)
    assert.equal(client.isAwaitingResync(), true)
    assert.equal(rollback.ignored, false)
    assert.equal(rollback.rejectedOps.length, 2)

    // Redundant rejection from fenced res2 is ignored while awaiting resync
    if (res2.ok || !res2.rejected) throw new Error("expected fenced rejected")
    assert.equal(client.onRejected(res2.rejected).ignored, true)

    // While already awaiting resync, stale ack is ignored (no duplicate hello spam)
    assert.equal(client.onAck({ inserts: [], deletes: [[999999, 1, 1]] }).needsResync, false)
    assert.equal(client.isAwaitingResync(), true)

    // Sending `resyncHello` clears the server fence and converges client to server's "bc" bit-for-bit!
    const hResync = room.handleHello("c1", rollback.resyncHello)
    assert.equal(hResync.ok, true)
    if (hResync.ok) {
      const wResync = client.onWelcome(hResync.welcome)
      assert.equal(wResync.mismatch, null)
      assert.equal(wResync.opsToSend.length, 0)
    }
    assert.equal(client.isConnected(), true)
    assert.equal(client.isAwaitingResync(), false)
    assert.equal(client.getText(), "bc")
    assert.equal(FugueDoc.treesEqual(client.getDoc(), room.getDoc()), true)

    // Separate check: if `onAck` arrives for an op missing from local doc while NOT awaiting resync,
    // `onAck` detects the gap and transitions the client into `awaitingResync = true`!
    const missingAck = client.onAck({ inserts: [[999999, 1, 1]], deletes: [] })
    assert.equal(missingAck.needsResync, true)
    assert.equal(client.isConnected(), false)
    assert.equal(client.isAwaitingResync(), true)
  }

  // 3. "Unknown session" closes socket instead of rolling back client edits!
  {
    const room = new SyncRoom({ roomId: "wake-note" })
    const c = new SyncClient({ roomId: "wake-note" })
    const ops = encodePackedLog(packLog(c.insert(0, "keep me").ops))
    const syncRes = room.handleOps("unregistered", ops)
    assert.equal(syncRes.ok, false)
    if (!syncRes.ok) {
      assert.equal(syncRes.shouldCloseSocket, true)
      assert.equal(syncRes.rejected, undefined)
      assert.equal(syncRes.reason, "unknown session")
    }
    const asyncRes = await room.handleOpsAsync("unregistered", ops, () => {})
    assert.equal(asyncRes.ok, false)
    if (!asyncRes.ok) {
      assert.equal(asyncRes.shouldCloseSocket, true)
      assert.equal(asyncRes.rejected, undefined)
      assert.equal(asyncRes.reason, "unknown session")
    }
  }

  // 4. Legacy v3/v4/v5 SyncClient snapshots are rejected (v0.3 clean break to version 6)
  {
    assert.throws(() =>
      SyncClient.load(JSON.stringify({ version: 5, roomId: "r", committedOps: [], unsyncedOps: [] })),
    )
    assert.throws(() =>
      SyncClient.load(JSON.stringify({ version: 4, committedOps: [], unsyncedOps: [] })),
    )
    assert.throws(() =>
      SyncClient.load(JSON.stringify({ version: 3, committedOps: [], unsyncedOps: [] })),
    )
    assert.throws(() => SyncClient.load(JSON.stringify({ docJson: "{}" })))
  }
})

test("Review Round 4 regressions: required roomId, multi-chunk rejection recovery, cumulative viewer recovery, and resetForRoom epoch recovery", () => {
  // 1. Required non-empty roomId on SyncRoom, SyncRoom.fromOpBatches, and parseServerMessage
  {
    assert.throws(() => new SyncRoom({ roomId: "" }))
    assert.throws(() => new SyncRoom({} as unknown as { roomId: string }))
    assert.throws(() => SyncRoom.fromOpBatches([], { roomId: "" }))
    const emptySyncState = new FugueDoc(1).getSyncState()
    assert.equal(
      parseServerMessage({ type: "welcome", delta: [], serverSyncState: emptySyncState }),
      null,
    )
    assert.equal(
      parseServerMessage({ type: "welcome", roomId: "", delta: [], serverSyncState: emptySyncState }),
      null,
    )
    assert.notEqual(
      parseServerMessage({ type: "welcome", roomId: "note-1", delta: [], serverSyncState: emptySyncState }),
      null,
    )
  }

  // 2. Multi-chunk 2,500-char offline draft rejected across 3 chunks:
  //    chunks #2 and #3 arrive while `awaitingResync === true` -> MUST be ignored so
  //    all 2,500 chars stay in `getRejectedRecoveryText()` AND post-rejection local edits survive!
  {
    const room = new SyncRoom({ roomId: "full-note", maxNodes: 5 }) // root + 4 chars
    const client = new SyncClient({ roomId: "full-note" })
    connectClient(room, "c1", client)
    deliverChunks(room, "c1", client, client.insert(0, "abcd").chunks)
    assert.equal(room.getText(), "abcd")

    client.onDisconnect()
    room.disconnect("c1")
    const draft = "M".repeat(1000) + "N".repeat(1000) + "P".repeat(500)
    client.insert(4, draft)
    assert.equal(client.getText(), "abcd" + draft)

    // Reconnect and send all 3 chunks before any rejection arrives
    const w = connectClient(room, "c2", client)
    assert.equal(w.chunks.length, 3)

    const rejects = w.chunks.map((chunk) => {
      const r = room.handleOps("c2", chunk)
      assert.equal(r.ok, false)
      if (r.ok || !r.rejected) throw new Error("expected rejected")
      return r.rejected
    })

    // Chunk #1 rejection rolls back and captures all 2,500 chars
    const r1 = client.onRejected(rejects[0])
    assert.equal(r1.ignored, false)
    assert.equal(r1.rejectedText, draft)
    assert.equal(r1.cumulativeRejectedText, draft)
    assert.equal(client.getRejectedRecoveryText(), draft)
    assert.equal(client.isAwaitingResync(), true)
    assert.equal(client.getText(), "abcd")

    // User deletes 1 char locally while awaiting resync welcome
    client.delete(0, 1)
    assert.equal(client.getText(), "bcd")

    // Chunk #2 and #3 redundant rejections MUST be ignored (NEVER wipe recovery text or local edit!)
    const r2 = client.onRejected(rejects[1])
    const r3 = client.onRejected(rejects[2])
    assert.equal(r2.ignored, true)
    assert.equal(r3.ignored, true)
    assert.equal(r2.cumulativeRejectedText, draft)
    assert.equal(r3.cumulativeRejectedText, draft)
    assert.equal(client.getRejectedRecoveryText(), draft)
    assert.equal(client.getText(), "bcd")

    // Resync welcome arrives -> local delete syncs cleanly and recovery text stays until cleared
    const h = room.handleHello("c2", r1.resyncHello)
    assert.equal(h.ok, true)
    if (h.ok) {
      const wr = client.onWelcome(h.welcome)
      assert.equal(wr.mismatch, null)
      deliverChunks(room, "c2", client, wr.chunks)
    }
    assert.equal(client.isConnected(), true)
    assert.equal(client.isAwaitingResync(), false)
    assert.equal(room.getText(), "bcd")
    assert.equal(client.getRejectedRecoveryText(), draft)
    client.clearRejectedRecoveryText()
    assert.equal(client.getRejectedRecoveryText(), "")
  }

  // 3. Fast viewer typing across consecutive reject + resync cycles accumulates recovery text!
  {
    const room = new SyncRoom<{ role: "viewer" | "editor" }>({
      roomId: "viewer-note",
      canWrite: (_sid, meta) => meta?.role === "editor",
    })
    const viewer = new SyncClient({ roomId: "viewer-note" })
    room.connect("v1", { role: "viewer" })
    const h0 = room.handleHello("v1", viewer.createHelloMessage())
    assert.equal(h0.ok, true)
    if (h0.ok) viewer.onWelcome(h0.welcome)

    for (const part of ["first", " second", " third"]) {
      const sent = viewer.insert(0, part).opsToSend
      const srv = room.handleOps("v1", sent)
      assert.equal(srv.ok, false)
      if (!srv.ok && srv.rejected) {
        const rb = viewer.onRejected(srv.rejected)
        assert.equal(rb.ignored, false)
        assert.equal(rb.rejectedText, part)
        const hr = room.handleHello("v1", rb.resyncHello)
        if (hr.ok) viewer.onWelcome(hr.welcome)
      }
    }
    assert.equal(viewer.getRejectedRecoveryText(), "first second third")
    assert.equal(room.getText(), "")
    viewer.clearRejectedRecoveryText()
    assert.equal(viewer.getRejectedRecoveryText(), "")
  }

  // 4. Clean `room_epoch_mismatch` recovery via `resetForRoom(roomId, roomEpoch)` (no lockout!)
  {
    const roomV1 = new SyncRoom({ roomId: "purge-note", roomEpoch: "e1" })
    const client = new SyncClient({ roomId: "purge-note", roomEpoch: "e1" })
    connectClient(roomV1, "s1", client)
    deliverChunks(roomV1, "s1", client, client.insert(0, "old").chunks)

    // Client goes offline and types an unacked draft
    client.onDisconnect()
    roomV1.disconnect("s1")
    client.insert(3, " draft")
    const counterBeforeReset = client.getDoc().getCounter()

    // Server purges room, bumps epoch to "e2", and another user writes "fresh"
    const roomV2 = new SyncRoom({ roomId: "purge-note", roomEpoch: "e2" })
    const peer = new SyncClient({ roomId: "purge-note", roomEpoch: "e2" })
    connectClient(roomV2, "p1", peer)
    deliverChunks(roomV2, "p1", peer, peer.insert(0, "fresh").chunks)

    // Client reconnects -> detects epoch mismatch, refuses to upload "old draft"
    roomV2.connect("s2")
    const hBad = roomV2.handleHello("s2", client.createHelloMessage())
    assert.equal(hBad.ok, true)
    if (hBad.ok) {
      const wBad = client.onWelcome(hBad.welcome)
      assert.equal(wBad.mismatch?.reason, "room_epoch_mismatch")
      assert.equal(wBad.opsToSend.length, 0)
      assert.equal(roomV2.getText(), "fresh")
    }

    // Caller calls `resetForRoom` -> preserves unacked draft as recovery text + monotonic counter!
    const reset = client.resetForRoom("purge-note", "e2")
    assert.equal(reset.discardedText, " draft")
    assert.equal(client.getRejectedRecoveryText(), " draft")
    assert.equal(client.getRoomMismatch(), null)
    assert.equal(client.getRoomEpoch(), "e2")
    assert.ok(client.getDoc().getCounter() >= counterBeforeReset)

    // Handshake with new epoch succeeds and future edits use strictly higher counters!
    const hGood = roomV2.handleHello("s2", reset.resyncHello)
    assert.equal(hGood.ok, true)
    if (hGood.ok) {
      const wGood = client.onWelcome(hGood.welcome)
      assert.equal(wGood.mismatch, null)
      assert.equal(wGood.opsToSend.length, 0)
    }
    assert.equal(client.isConnected(), true)
    assert.equal(client.getText(), "fresh")

    const edit = client.insert(5, "!")
    assert.equal(edit.ops[0].tag, "insert")
    if (edit.ops[0].tag === "insert") {
      assert.ok(edit.ops[0].id.counter > counterBeforeReset)
    }
    deliverChunks(roomV2, "s2", client, edit.chunks, [{ id: "p1", client: peer }])
    assert.equal(roomV2.getText(), "fresh!")
    assert.equal(peer.getText(), "fresh!")
    assert.equal(FugueDoc.treesEqual(client.getDoc(), peer.getDoc()), true)
  }
})

test("Adversarial randomized stateful fuzzer: 200 runs x 40 steps across chunked rejections, RBAC, epoch bumps, room switches, clones, reloads, restarts, and DB failures", async () => {
  const rand = mulberry32(0xc0ffee42)

  for (let run = 0; run < 200; run++) {
    let epochNum = 1
    let persistedBatches: PackedOp[][] = []
    let writeAllowed = [true, true, true]
    const makeRoomA = (batches: PackedOp[][]) =>
      SyncRoom.fromPackedBatches<{ idx: number }>(batches, {
        roomId: "room-A",
        roomEpoch: `ep-${epochNum}`,
        maxNodes: 26,
        maxOpsPerMessage: 4,
        canWrite: (_sid, meta) => (meta ? writeAllowed[meta.idx] : true),
      })

    let roomA = makeRoomA([])
    const roomB = new SyncRoom<{ idx: number }>({ roomId: "room-B", roomEpoch: "b-1" })

    const clients: SyncClient[] = [
      new SyncClient({ roomId: "room-A" }),
      new SyncClient({ roomId: "room-A" }),
      new SyncClient({ roomId: "room-A" }),
    ]
    const sids: Array<string | null> = [null, null, null]
    const wireChunks: WirePackedOp[][][] = [[], [], []]
    const wireRejects: SyncRejectedMessage[][] = [[], [], []]
    const expectedRecovery: string[] = ["", "", ""]
    const mintedById = new Map<string, string>()
    let sidSeq = 0

    const recordMinted = (ops: FugueOp[]) => {
      for (const op of ops) {
        if (op.tag === "insert") {
          const k = `${op.id.replica}:${op.id.counter}`
          const prev = mintedById.get(k)
          assert.ok(
            prev === undefined || prev === op.value,
            `run ${run}: PairwiseCompatible violation on ${k}: ${prev} vs ${op.value}`,
          )
          mintedById.set(k, op.value)
        }
      }
    }

    const connectToRoomA = (i: number) => {
      const c = clients[i]
      const sid = `s${++sidSeq}`
      roomA.connect(sid, { idx: i })
      sids[i] = sid
      const h = roomA.handleHello(sid, c.createHelloMessage())
      assert.equal(h.ok, true)
      if (!h.ok) return
      const w = c.onWelcome(h.welcome, 3)
      if (w.mismatch) {
        assert.equal(w.mismatch.reason, "room_epoch_mismatch")
        assert.equal(w.opsToSend.length, 0)
        const reset = c.resetForRoom("room-A", `ep-${epochNum}`)
        expectedRecovery[i] += reset.discardedText
        const h2 = roomA.handleHello(sid, reset.resyncHello)
        assert.equal(h2.ok, true)
        if (h2.ok) {
          const w2 = c.onWelcome(h2.welcome, 3)
          assert.equal(w2.mismatch, null)
          wireChunks[i] = w2.chunks.slice()
          wireRejects[i] = []
        }
      } else {
        wireChunks[i] = w.chunks.slice()
        wireRejects[i] = []
      }
    }

    for (let step = 0; step < 40; step++) {
      const i = Math.floor(rand() * 3)
      const c = clients[i]
      const r = rand()

      if (r < 0.22) {
        // Chunked local insert (1..6 chars with chunkSize=3 -> forces multi-chunk sends!)
        const len = 1 + Math.floor(rand() * 6)
        const ch = String.fromCharCode(97 + ((run + step + i) % 26))
        const pos = Math.floor(rand() * (c.getText().length + 1))
        const res = c.insert(pos, ch.repeat(len), 3)
        recordMinted(res.ops)
        if (res.chunks.length > 0) wireChunks[i].push(...res.chunks)
      } else if (r < 0.32 && c.getText().length > 0) {
        // Local delete
        const pos = Math.floor(rand() * c.getText().length)
        const cnt = 1 + Math.floor(rand() * Math.min(3, c.getText().length - pos))
        const res = c.delete(pos, cnt, 3)
        if (res.chunks.length > 0) wireChunks[i].push(...res.chunks)
      } else if (r < 0.37 && c.canUndo()) {
        const res = c.undo(3)
        recordMinted(res.ops)
        if (res.chunks.length > 0) wireChunks[i].push(...res.chunks)
      } else if (r < 0.49) {
        // Connect or reconnect to room A
        if (c.isConnected()) {
          c.onDisconnect()
          if (sids[i]) roomA.disconnect(sids[i]!)
          sids[i] = null
          wireChunks[i] = []
          wireRejects[i] = []
        } else {
          connectToRoomA(i)
        }
      } else if (r < 0.68 && wireChunks[i].length > 0 && sids[i]) {
        // Deliver next chunk to room A (with occasional simulated DB save failure!)
        const chunk = wireChunks[i].shift()!
        const failDb = rand() < 0.15
        const srv = await roomA.handleOpsAsync(sids[i]!, chunk, async (newlyApplied) => {
          if (failDb) throw new Error("simulated DB outage")
          persistedBatches.push(newlyApplied)
        })
        if (srv.ok) {
          if (c.isConnected()) {
            const ackRes = c.onAck(srv.ack)
            if (ackRes.needsResync) wireChunks[i] = []
          }
          if (srv.broadcast) {
            for (let j = 0; j < 3; j++) {
              if (j !== i && clients[j].isConnected()) {
                clients[j].onRemoteOps(srv.broadcast.ops)
              }
            }
          }
        } else if (srv.rejected) {
          wireRejects[i].push(srv.rejected)
        } else if (srv.shouldCloseSocket) {
          roomA.disconnect(sids[i]!)
          sids[i] = null
          c.onDisconnect()
          wireChunks[i] = []
          wireRejects[i] = []
        }
      } else if (r < 0.78 && wireRejects[i].length > 0) {
        // Deliver queued async rejection (could be chunk #1 OR redundant chunk #2/#3!)
        const rej = wireRejects[i].shift()!
        const wasAwaiting = c.isAwaitingResync()
        const rb = c.onRejected(rej)
        assert.equal(rb.ignored, wasAwaiting)
        if (!rb.ignored) {
          expectedRecovery[i] += rb.rejectedText
          wireChunks[i] = []
        }
        assert.equal(c.getRejectedRecoveryText(), expectedRecovery[i])
      } else if (r < 0.84) {
        // Toggle viewer RBAC on client i
        writeAllowed[i] = !writeAllowed[i]
      } else if (r < 0.89) {
        // Adversarial cross-room switch attempt: try handshaking room-A client against room-B!
        if (c.getRoomId() === "room-A") {
          const bSid = `b${++sidSeq}`
          roomB.connect(bSid, { idx: i })
          const hb = roomB.handleHello(bSid, c.createHelloMessage())
          assert.equal(hb.ok, true)
          if (hb.ok) {
            const wb = c.onWelcome(hb.welcome)
            assert.equal(wb.mismatch?.reason, "room_id_mismatch")
            assert.equal(wb.opsToSend.length, 0)
            assert.equal(roomB.getText(), "")
          }
          roomB.disconnect(bSid)
          sids[i] = null
          wireChunks[i] = []
          wireRejects[i] = []
        }
      } else if (r < 0.94) {
        // Clone or reload client i into slot (i+1)%3
        const dst = (i + 1) % 3
        const saved = c.save()
        if (sids[dst]) roomA.disconnect(sids[dst]!)
        clients[dst] = SyncClient.load(saved)
        sids[dst] = null
        wireChunks[dst] = []
        wireRejects[dst] = []
        expectedRecovery[dst] = expectedRecovery[i]
      } else if (r < 0.97) {
        // Server restart from persisted op batches
        roomA = makeRoomA(persistedBatches)
        for (let j = 0; j < 3; j++) {
          sids[j] = null
          clients[j].onDisconnect()
          wireChunks[j] = []
          wireRejects[j] = []
        }
      } else {
        // Server purge + epoch bump!
        epochNum += 1
        persistedBatches = []
        roomA = makeRoomA([])
        for (let j = 0; j < 3; j++) {
          sids[j] = null
          clients[j].onDisconnect()
          wireChunks[j] = []
          wireRejects[j] = []
        }
      }

      // Per-step structural & recovery invariants
      assert.equal(isValidTree(roomA.getDoc().getTree()), true)
      assert.equal(roomB.getText(), "")
      for (let j = 0; j < 3; j++) {
        assert.equal(isValidTree(clients[j].getDoc().getTree()), true)
        assert.equal(clients[j].getRejectedRecoveryText(), expectedRecovery[j])
      }
    }

    // Final convergence drain: deliver any pending rejections, grant all clients write access, reconnect & drain
    writeAllowed = [true, true, true]
    for (let j = 0; j < 3; j++) {
      while (wireRejects[j].length > 0) {
        const rej = wireRejects[j].shift()!
        const rb = clients[j].onRejected(rej)
        if (!rb.ignored) {
          expectedRecovery[j] += rb.rejectedText
          wireChunks[j] = []
        }
      }
    }
    for (let pass = 0; pass < 3; pass++) {
      for (let j = 0; j < 3; j++) {
        if (!clients[j].isConnected() || clients[j].hasUnsyncedOps()) {
          if (clients[j].isConnected() && wireChunks[j].length === 0) {
            clients[j].onDisconnect()
            if (sids[j]) roomA.disconnect(sids[j]!)
            connectToRoomA(j)
          } else if (!clients[j].isConnected()) {
            connectToRoomA(j)
          }
        }
        while (wireChunks[j].length > 0 && sids[j]) {
          const chunk = wireChunks[j].shift()!
          const srv = roomA.handleOps(sids[j]!, chunk)
          if (srv.ok) {
            clients[j].onAck(srv.ack)
            if (srv.broadcast) {
              for (let k = 0; k < 3; k++) {
                if (k !== j && clients[k].isConnected()) {
                  clients[k].onRemoteOps(srv.broadcast.ops)
                }
              }
            }
          } else if (srv.rejected) {
            const rb = clients[j].onRejected(srv.rejected)
            if (!rb.ignored) {
              expectedRecovery[j] += rb.rejectedText
              wireChunks[j] = []
              connectToRoomA(j)
            }
          }
        }
      }
    }

    // Re-welcome everyone once more to guarantee all broadcasts delivered, then check bit-for-bit SEC!
    for (let j = 0; j < 3; j++) {
      clients[j].onDisconnect()
      if (sids[j]) roomA.disconnect(sids[j]!)
      connectToRoomA(j)
      assert.equal(
        wireChunks[j].length,
        0,
        `run ${run} client ${j} still had unsent ops after convergence drain`,
      )
      assert.equal(clients[j].getText(), roomA.getText(), `run ${run} client ${j} text mismatch`)
      assert.equal(
        FugueDoc.treesEqual(clients[j].getDoc(), roomA.getDoc()),
        true,
        `run ${run} client ${j} tree diverged`,
      )
      assert.equal(clients[j].getRejectedRecoveryText(), expectedRecovery[j])
    }
    assert.equal(roomB.getText(), "")
  }
})

test("Review Round 5 regressions: onRemoteOps requires connected, SyncClient requires roomId, document-order visible recovery text, and save/load persists recovery text", () => {
  // 1. onRemoteOps returns { applied: 0 } unless connected (tested against an EMPTY second note
  //    whose ops attach directly to ROOT, so an unguarded client would merge & leak them!)
  {
    const room1 = new SyncRoom({ roomId: "note-1" })
    const room2 = new SyncRoom({ roomId: "note-2" }) // intentionally EMPTY so ops attach to ROOT!

    const alice = new SyncClient({ roomId: "note-1" })
    connectClient(room1, "a1", alice)
    deliverChunks(room1, "a1", alice, alice.insert(0, "note1").chunks)
    assert.equal(room1.getText(), "note1")

    const peerInEmptyRoom2 = new SyncClient({ roomId: "note-2" })
    connectClient(room2, "p2", peerInEmptyRoom2)
    const rootAttachedOps = peerInEmptyRoom2.insert(0, "SECRET2").opsToSend
    assert.equal(rootAttachedOps[0][0], "i")
    if (rootAttachedOps[0][0] === "i") {
      assert.equal(rootAttachedOps[0][3], 0)
      assert.equal(rootAttachedOps[0][4], 0)
    }
    assert.equal(room2.handleOps("p2", rootAttachedOps).ok, true)

    // 1a. Broadcast arriving BEFORE welcome is ignored (never merged or buffered)
    const freshNote1Client = new SyncClient({ roomId: "note-1" })
    assert.equal(freshNote1Client.isConnected(), false)
    assert.deepEqual(freshNote1Client.onRemoteOps(rootAttachedOps), {
      applied: 0,
      peerOpsToSend: [],
      peerChunks: [],
    })
    assert.equal(freshNote1Client.getText(), "")
    assert.equal(freshNote1Client.getDoc().pendingCount, 0)

    // 1b. Broadcast arriving AFTER room_id_mismatch is ignored and never uploaded back to note-1
    alice.onDisconnect()
    room1.disconnect("a1")
    room2.connect("wrong")
    const hWrong = room2.handleHello("wrong", alice.createHelloMessage())
    assert.equal(hWrong.ok, true)
    if (hWrong.ok) {
      const wWrong = alice.onWelcome(hWrong.welcome)
      assert.equal(wWrong.mismatch?.reason, "room_id_mismatch")
      assert.equal(alice.isConnected(), false)
    }
    assert.deepEqual(alice.onRemoteOps(rootAttachedOps), {
      applied: 0,
      peerOpsToSend: [],
      peerChunks: [],
    })
    assert.equal(alice.getText(), "note1")

    // Reconnecting to note-1 uploads ZERO ops from note-2!
    const wBack = connectClient(room1, "a2", alice)
    assert.equal(wBack.mismatch, null)
    assert.equal(wBack.opsToSend.length, 0)
    assert.equal(room1.getText(), "note1")
  }

  // 2. SyncClient requires non-empty roomId in constructor and load(); offline draft cannot
  //    be uploaded to whichever note it reaches first!
  {
    assert.throws(() => new SyncClient({ roomId: "" }))
    assert.throws(() => new SyncClient({} as unknown as { roomId: string }))
    assert.throws(() =>
      SyncClient.load(JSON.stringify({ version: 6, causalLog: [], unacked: { i: [], d: [] } })),
    )
    assert.throws(() =>
      SyncClient.load(
        JSON.stringify({ version: 6, roomId: "", causalLog: [], unacked: { i: [], d: [] } }),
      ),
    )
    assert.throws(() =>
      SyncClient.load(
        JSON.stringify({ version: 6, roomId: "note-1", causalLog: [], unacked: { i: [], d: [] } }),
        { roomId: "" },
      ),
    )

    // Snapshot without roomId succeeds ONLY when options.roomId provides a non-empty roomId
    const loadedFromOpt = SyncClient.load(
      JSON.stringify({ version: 6, causalLog: [], unacked: { i: [], d: [] } }),
      { roomId: "note-1" },
    )
    assert.equal(loadedFromOpt.getRoomId(), "note-1")

    // Offline draft on a never-connected client for note-1 refuses welcome from note-2
    const offline = new SyncClient({ roomId: "note-1" })
    offline.insert(0, "offline secret")
    const wrongRoom = new SyncRoom({ roomId: "note-2" })
    wrongRoom.connect("s")
    const h = wrongRoom.handleHello("s", offline.createHelloMessage())
    assert.equal(h.ok, true)
    if (h.ok) {
      const w = offline.onWelcome(h.welcome)
      assert.equal(w.mismatch?.reason, "room_id_mismatch")
      assert.equal(w.mismatch?.expectedRoomId, "note-1")
      assert.equal(w.mismatch?.actualRoomId, "note-2")
      assert.equal(w.opsToSend.length, 0)
      assert.equal(wrongRoom.getText(), "")
    }
  }

  // 3. Recovery text uses visible unacked characters in document order (excluding deleted chars)
  //    for BOTH onRejected and resetForRoom!
  {
    // 3a. onRejected
    const room = new SyncRoom({ roomId: "order-note", maxNodes: 6 }) // root + "hello"
    const client = new SyncClient({ roomId: "order-note" })
    connectClient(room, "c1", client)
    deliverChunks(room, "c1", client, client.insert(0, "hello").chunks)

    client.onDisconnect()
    room.disconnect("c1")
    client.insert(5, "abc") // "helloabc"
    client.delete(6, 1) // delete 'b' -> "helloac"
    client.insert(0, "X") // "Xhelloac"
    client.insert(0, "!") // "!Xhelloac"
    client.delete(0, 1) // delete '!' -> "Xhelloac"
    assert.equal(client.getText(), "Xhelloac")

    const w = connectClient(room, "c2", client)
    const srv = room.handleOps("c2", w.chunks[0])
    assert.equal(srv.ok, false)
    if (!srv.ok && srv.rejected) {
      const rb = client.onRejected(srv.rejected)
      assert.equal(rb.ignored, false)
      assert.equal(rb.rejectedText, "Xac")
      assert.equal(client.getRejectedRecoveryText(), "Xac")
    }

    // 3b. resetForRoom (epoch mismatch)
    const roomV1 = new SyncRoom({ roomId: "epoch-order", roomEpoch: "e1" })
    const ec = new SyncClient({ roomId: "epoch-order", roomEpoch: "e1" })
    connectClient(roomV1, "e1", ec)
    deliverChunks(roomV1, "e1", ec, ec.insert(0, "old").chunks)

    ec.onDisconnect()
    roomV1.disconnect("e1")
    ec.insert(3, "123") // "old123"
    ec.delete(4, 1) // delete '2' -> "old13"
    ec.insert(0, "Z") // "Zold13"
    assert.equal(ec.getText(), "Zold13")

    const reset = ec.resetForRoom("epoch-order", "e2")
    assert.equal(reset.discardedText, "Z13")
    assert.equal(ec.getRejectedRecoveryText(), "Z13")
  }

  // 4. save() / load() persists rejectedRecoveryText across reloads (and rejects non-string values)
  {
    const room = new SyncRoom<{ role: "viewer" | "editor" }>({
      roomId: "persist-recovery",
      canWrite: (_sid, meta) => meta?.role === "editor",
    })
    const viewer = new SyncClient({ roomId: "persist-recovery" })
    room.connect("v1", { role: "viewer" })
    const h0 = room.handleHello("v1", viewer.createHelloMessage())
    assert.equal(h0.ok, true)
    if (h0.ok) viewer.onWelcome(h0.welcome)

    const sent1 = viewer.insert(0, "unsaved draft").opsToSend
    const r1 = room.handleOps("v1", sent1)
    assert.equal(r1.ok, false)
    if (!r1.ok && r1.rejected) viewer.onRejected(r1.rejected)
    assert.equal(viewer.getRejectedRecoveryText(), "unsaved draft")

    // Reload across save() -> load() preserves rejectedRecoveryText!
    const reloaded = SyncClient.load(viewer.save())
    assert.equal(reloaded.getRoomId(), "persist-recovery")
    assert.equal(reloaded.getRejectedRecoveryText(), "unsaved draft")

    // Subsequent rejection appends to the restored recovery text
    room.connect("v2", { role: "viewer" })
    const h2 = room.handleHello("v2", reloaded.createHelloMessage())
    if (h2.ok) reloaded.onWelcome(h2.welcome)
    const sent2 = reloaded.insert(0, " + more").opsToSend
    const r2 = room.handleOps("v2", sent2)
    assert.equal(r2.ok, false)
    if (!r2.ok && r2.rejected) reloaded.onRejected(r2.rejected)
    assert.equal(reloaded.getRejectedRecoveryText(), "unsaved draft + more")

    // Clearing recovery text persists as empty on next save/load
    reloaded.clearRejectedRecoveryText()
    assert.equal(SyncClient.load(reloaded.save()).getRejectedRecoveryText(), "")

    // Corrupt non-string rejectedRecoveryText is rejected
    assert.throws(() =>
      SyncClient.load(
        JSON.stringify({
          version: 6,
          roomId: "persist-recovery",
          rejectedRecoveryText: 123,
          causalLog: [],
          unacked: { i: [], d: [] },
        }),
      ),
    )
  }

  // 5. SyncClient.load() rejects conflicting options.roomId / options.roomEpoch;
  //    options may only fill in a missing snapshot value (use resetForRoom for epoch transitions)
  {
    const bound = new SyncClient({ roomId: "note-1", roomEpoch: "ep-1" })
    const savedBound = bound.save()

    // Matching options succeed
    const same = SyncClient.load(savedBound, { roomId: "note-1", roomEpoch: "ep-1" })
    assert.equal(same.getRoomId(), "note-1")
    assert.equal(same.getRoomEpoch(), "ep-1")

    // Differing roomId throws
    assert.throws(
      () => SyncClient.load(savedBound, { roomId: "note-2" }),
      /roomId mismatch/,
    )
    assert.throws(
      () => SyncClient.load(savedBound, { roomId: "" }),
      /roomId mismatch/,
    )

    // Differing or null roomEpoch throws when snapshot already has a non-null epoch
    assert.throws(
      () => SyncClient.load(savedBound, { roomEpoch: "ep-2" }),
      /roomEpoch mismatch/,
    )
    assert.throws(
      () => SyncClient.load(savedBound, { roomEpoch: null }),
      /roomEpoch mismatch/,
    )
    assert.throws(
      () => SyncClient.load(savedBound, { roomEpoch: "" }),
      /roomEpoch mismatch/,
    )

    // Missing snapshot roomId / roomEpoch may be filled in via options
    const noEpochSnap = new SyncClient({ roomId: "note-1" }).save()
    const filledEpoch = SyncClient.load(noEpochSnap, { roomEpoch: "ep-1" })
    assert.equal(filledEpoch.getRoomId(), "note-1")
    assert.equal(filledEpoch.getRoomEpoch(), "ep-1")

    const noRoomOrEpochSnap = JSON.stringify({
      version: 6,
      causalLog: [],
      unacked: { i: [], d: [] },
    })
    const filledBoth = SyncClient.load(noRoomOrEpochSnap, {
      roomId: "note-1",
      roomEpoch: "ep-1",
    })
    assert.equal(filledBoth.getRoomId(), "note-1")
    assert.equal(filledBoth.getRoomEpoch(), "ep-1")
  }
})

test("Integration hardening: generateReplicaId requires CSPRNG, applyLocalPeerOps handles offline peer sync safely, and SyncRoom.connect is hibernation-idempotent", async () => {
  // 1. generateReplicaId throws instead of silently falling back to Math.random() when crypto is absent
  {
    const desc = Object.getOwnPropertyDescriptor(globalThis, "crypto")
    Object.defineProperty(globalThis, "crypto", {
      value: undefined,
      configurable: true,
      writable: true,
    })
    try {
      assert.throws(() => generateReplicaId(), /crypto\.getRandomValues/)
      assert.throws(() => new SyncClient({ roomId: "no-crypto" }), /crypto\.getRandomValues/)
      // Explicit replicaId still works in runtimes without Web Crypto
      const explicit = new SyncClient({ roomId: "no-crypto", replicaId: 42 })
      assert.equal(explicit.getReplicaId(), 42)
    } finally {
      if (desc) Object.defineProperty(globalThis, "crypto", desc)
    }
  }

  // 2. applyLocalPeerOps: enforces roomId, works offline, fires subscribe(), keeps unackedOps intact,
  //    and uploads merged peer ops cleanly via DVV exportDelta on next welcome!
  {
    const tabA = new SyncClient({ roomId: "note-1" })
    const tabB = new SyncClient({ roomId: "note-1" })
    let notifications = 0
    tabA.subscribe(() => {
      notifications += 1
    })

    const opsA = tabA.insert(0, "A").ops
    const opsB = tabB.insert(0, "B").ops
    assert.equal(tabA.isConnected(), false)
    assert.equal(tabA.hasUnsyncedOps(), true)

    // Wrong roomId throws and leaves doc untouched
    assert.throws(() => tabA.applyLocalPeerOps("note-2", opsB), /roomId mismatch/)
    assert.equal(tabA.getText(), "A")

    // Same roomId integrates offline peer ops, fires subscribe(), and does NOT clear unackedOps!
    const beforeNotifs = notifications
    const res = tabA.applyLocalPeerOps("note-1", opsB)
    assert.equal(res.applied, 1)
    assert.equal(notifications, beforeNotifs + 1)
    assert.ok(tabA.getText() === "AB" || tabA.getText() === "BA")
    // Receiving our own op back from another tab via BroadcastChannel must NOT mark it server-acked!
    tabA.applyLocalPeerOps("note-1", opsA)
    assert.equal(tabA.hasUnsyncedOps(), true)

    // When tabA connects to the server, DVV exportDelta uploads BOTH tabA's and tabB's ops!
    const room = new SyncRoom({ roomId: "note-1" })
    const w = connectClient(room, "s1", tabA)
    assert.equal(w.mismatch, null)
    assert.equal(wirePackedLogLogicalLen(w.opsToSend), 2)
    deliverChunks(room, "s1", tabA, w.chunks)
    assert.equal(room.getText(), tabA.getText())
    assert.equal(tabA.hasUnsyncedOps(), false)
  }

  // 3. Cloudflare Durable Object hibernation wakeup: SyncRoom.fromPackedBatches + idempotent connect(sid)
  //    accepts incoming ops immediately on a woken socket without requiring a fresh hello!
  {
    const batches: PackedOp[][] = []
    const client = new SyncClient({ roomId: "hibernated-note" })
    let room = new SyncRoom({ roomId: "hibernated-note" })
    room.connect("ws-1", { role: "editor" })
    const h = room.handleHello("ws-1", client.createHelloMessage())
    assert.equal(h.ok, true)
    if (h.ok) client.onWelcome(h.welcome)

    const e1 = client.insert(0, "before ")
    const r1 = await room.handleOpsAsync("ws-1", e1.opsToSend, async (b) => {
      batches.push(b)
    })
    assert.equal(r1.ok, true)
    if (r1.ok) client.onAck(r1.ack)

    // Simulate DO hibernation eviction & wakeup: rehydrate SyncRoom, re-register ws-1 idempotently
    room = SyncRoom.fromPackedBatches(batches, { roomId: "hibernated-note" })
    room.connect("ws-1", { role: "editor" })
    room.connect("ws-1", { role: "editor" }) // idempotent!

    // Client sends next edit directly over the already-open WebSocket (no new hello!)
    const e2 = client.insert(7, "after")
    const r2 = await room.handleOpsAsync("ws-1", e2.opsToSend, async (b) => {
      batches.push(b)
    })
    assert.equal(r2.ok, true)
    if (r2.ok) client.onAck(r2.ack)
    assert.equal(room.getText(), "before after")
    assert.equal(client.getText(), "before after")
  }

  // 4. handleOpsAsync passes brand-new `(replicaId, ownerId)` bindings in `meta.newReplicaOwners`
  //    to `persistBatch` so callers persist ops + ownership atomically in one transaction!
  {
    const savedOps: PackedOp[][] = []
    const savedOwners: Array<[number, string]> = []
    let failFirst = true

    const room = new SyncRoom<{ email: string }>({
      roomId: "owner-tx",
      getOwnerId: (_sid, meta) => meta?.email,
    })
    const alice = new SyncClient({ roomId: "owner-tx" })
    room.connect("a1", { email: "alice@example.com" })
    const h = room.handleHello("a1", alice.createHelloMessage())
    if (h.ok) alice.onWelcome(h.welcome)

    // Failed persist must NOT record replicaOwner in memory
    const e1 = alice.insert(0, "hi")
    const rFail = await room.handleOpsAsync("a1", e1.opsToSend, async (_ops, meta) => {
      assert.deepEqual(meta.newReplicaOwners, [[alice.getReplicaId(), "alice@example.com"]])
      if (failFirst) {
        failFirst = false
        throw new Error("tx aborted")
      }
    })
    assert.equal(rFail.ok, false)
    assert.deepEqual(room.getReplicaOwners(), [])

    // Retry succeeds -> receives newReplicaOwners once and commits atomically
    const rOk1 = await room.handleOpsAsync("a1", e1.opsToSend, async (ops, meta) => {
      savedOps.push(ops)
      savedOwners.push(...meta.newReplicaOwners)
    })
    assert.equal(rOk1.ok, true)
    assert.deepEqual(savedOwners, [[alice.getReplicaId(), "alice@example.com"]])

    // Second edit from same replica sends empty newReplicaOwners (already persisted!)
    const e2 = alice.insert(2, "!")
    const seenSecondMeta: Array<[number, string]> = []
    const rOk2 = await room.handleOpsAsync("a1", e2.opsToSend, async (ops, meta) => {
      savedOps.push(ops)
      seenSecondMeta.push(...meta.newReplicaOwners)
    })
    assert.equal(rOk2.ok, true)
    assert.deepEqual(seenSecondMeta, [])

    // Rehydrated room with persisted savedOwners blocks spoofing by eve immediately!
    const restarted = SyncRoom.fromPackedBatches<{ email: string }>(savedOps, {
      roomId: "owner-tx",
      getOwnerId: (_sid, meta) => meta?.email,
      replicaOwners: savedOwners,
    })
    restarted.connect("eve", { email: "eve@example.com" })
    const spoof = restarted.handleOps("eve", [
      ["i", alice.getReplicaId(), 99, 0, 0, "r", "X"],
    ])
    assert.equal(spoof.ok, false)
    if (!spoof.ok) assert.equal(spoof.rejected?.reason, "replica ownership mismatch")

    // Oversized ops batch returns a clear batch size limit reason (enforced on LOGICAL ops even when packed!)
    const cappedRoom = new SyncRoom({ roomId: "cap-ops", maxOpsPerMessage: 2 })
    cappedRoom.connect("s1")
    const overBatch = cappedRoom.handleOps("s1", [["d", 1, 1, 3, 1]])
    assert.equal(overBatch.ok, false)
    if (!overBatch.ok) {
      assert.equal(overBatch.rejected?.reason, "batch size limit (2 ops) exceeded")
    }
  }
})

test("External review P1 regressions: online applyLocalPeerOps forwarding, insert-first replace at maxNodes, and >50k deleted IDs handshake", async () => {
  // 1. P1 #2: Tab A offline types 'A' -> BC to online Tab B -> Tab A closes -> Tab B appends 'B'.
  //    Tab B forwards Tab A's causal op before 'B' so server & fresh reader get "AB" (never empty!).
  {
    const room = new SyncRoom({ roomId: "bc-p1" })
    const tabA = new SyncClient({ roomId: "bc-p1" })
    const tabB = new SyncClient({ roomId: "bc-p1" })
    connectClient(room, "b", tabB)

    // Tab A is offline and types 'A'
    const aEdit = tabA.insert(0, "A")
    assert.equal(tabA.isConnected(), false)

    // Online Tab B receives 'A' over BroadcastChannel -> tracked in unackedOps & returned in chunks!
    const peerRes = tabB.applyLocalPeerOps("bc-p1", aEdit.ops)
    assert.equal(peerRes.applied, 1)
    assert.equal(peerRes.opsToSend.length, 1)
    assert.equal(tabB.hasUnsyncedOps(), true)
    // Snapshot MUST keep 'A' in unacked (NOT committed!) until acked
    const parsedSnap = JSON.parse(tabB.save()) as {
      version: number
      causalLog: unknown[]
      unacked: { i: unknown[]; d: unknown[] }
    }
    assert.equal(parsedSnap.version, 6)
    assert.equal(parsedSnap.causalLog.length, 1)
    assert.equal(parsedSnap.unacked.i.length, 1)
    assert.equal(parsedSnap.unacked.d.length, 0)
    assert.equal(tabB.getCommittedOpLog().length, 0)
    assert.equal(tabB.getUnsyncedOps().length, 1)

    // Tab B forwards Tab A's op, then Tab A closes, then Tab B appends 'B'
    deliverChunks(room, "b", tabB, peerRes.chunks)
    const bEdit = tabB.insert(1, "B")
    deliverChunks(room, "b", tabB, bEdit.chunks)

    assert.equal(room.getText(), "AB")
    assert.equal(tabB.getText(), "AB")
    assert.equal(tabB.hasUnsyncedOps(), false)

    // Fresh reader joins and sees "AB"
    const reader = new SyncClient({ roomId: "bc-p1" })
    connectClient(room, "r", reader)
    assert.equal(reader.getText(), "AB")

    // Also verify: if Tab B was rejected BEFORE Tab A's op reached server, recovery preserves BOTH 'A' and 'B'!
    const roRoom = new SyncRoom({ roomId: "bc-ro", canWrite: () => false })
    const offA = new SyncClient({ roomId: "bc-ro" })
    const onB = new SyncClient({ roomId: "bc-ro" })
    connectClient(roRoom, "b", onB)
    const p = onB.applyLocalPeerOps("bc-ro", offA.insert(0, "A").ops)
    onB.insert(1, "B")
    const rejRes = roRoom.handleOps("b", p.opsToSend)
    assert.equal(rejRes.ok, false)
    if (!rejRes.ok && rejRes.rejected) {
      const rb = onB.onRejected(rejRes.rejected)
      assert.equal(rb.rejectedText, "AB")
    }
  }

  // 2. P1 #3: At maxNodes cap (12,000), selecting 1,000 chars and typing 'B' fits inside
  //    server's maxOpsPerMessage (4,000) -> sent as ONE atomic message (both live AND on reconnect!),
  //    AND oversized replacements (> maxOpsPerMessage) emit inserts FIRST for ack-paced safety!
  {
    const room = new SyncRoom({ roomId: "cap-replace", maxNodes: 12_000, maxOpsPerMessage: 4_000 })
    const client = new SyncClient({ roomId: "cap-replace" })
    const w = connectClient(room, "c1", client)
    assert.equal(w.mismatch, null)
    assert.equal(client.getServerMaxNodes(), 12_000)
    assert.equal(client.getServerMaxOpsPerMessage(), 4_000)

    const seed = client.insert(0, "a".repeat(11_999), 3_000)
    deliverChunks(room, "c1", client, seed.chunks)
    assert.equal(room.getNodeCount(), 12_000)

    // 2a. Live 1,001-op replacement stays in ONE atomic chunk (1,001 <= 4,000) -> rejects cleanly!
    const rep = client.replace(0, 1_000, "B")
    assert.equal(rep.chunks.length, 1, "1,001-op replacement must stay in ONE atomic message under maxOpsPerMessage=4000!")
    assert.equal(rep.chunks[0][0][0], "i", "replace emits insert BEFORE deletes!")

    const r1 = room.handleOps("c1", rep.chunks[0])
    assert.equal(r1.ok, false)
    assert.equal(room.getText().length, 11_999, "NO deletes may commit when replacement exceeds cap!")
    if (!r1.ok && r1.rejected) {
      const rb = client.onRejected(r1.rejected)
      assert.equal(rb.rejectedText, "B")
      assert.equal(client.getText().length, 11_999)
      const h2 = room.handleHello("c1", rb.resyncHello)
      if (h2.ok) client.onWelcome(h2.welcome)
    }

    // 2b. Offline 1,001-op replacement reconnecting via onWelcome ALSO stays in ONE atomic message!
    client.onDisconnect()
    client.replace(0, 1_000, "C")
    const hRe = room.handleHello("c1", client.createHelloMessage())
    assert.equal(hRe.ok, true)
    if (hRe.ok) {
      const wRe = client.onWelcome(hRe.welcome)
      assert.equal(wRe.chunks.length, 1, "Offline replacement replay must preserve single-message atomicity!")
      const rRe = room.handleOps("c1", wRe.chunks[0])
      assert.equal(rRe.ok, false)
      assert.equal(room.getText().length, 11_999)
      if (!rRe.ok && rRe.rejected) {
        const rb = client.onRejected(rRe.rejected)
        assert.equal(rb.rejectedText, "C")
        const h3 = room.handleHello("c1", rb.resyncHello)
        if (h3.ok) client.onWelcome(h3.welcome)
      }
    }

    // 2c. Oversized replacement (> maxOpsPerMessage = 4,000): 4,500 deletes + 1 insert ->
    //     splits into chunks with insert FIRST so Chunk 1 rejects atomically before any delete commits!
    const bigRep = client.replace(0, 4_500, "D")
    assert.ok(bigRep.chunks.length > 1)
    assert.equal(bigRep.chunks[0][0][0], "i")
    const rBig = room.handleOps("c1", bigRep.chunks[0])
    assert.equal(rBig.ok, false)
    assert.equal(room.getText().length, 11_999)
  }

  // 3. P1 #4: 50,001 inserted & deleted chars in a 250,000-node SyncRoom ->
  //    BOTH returning client hello AND fresh client welcome parse and succeed!
  {
    const persisted: PackedOp[][] = []
    const room = new SyncRoom({ roomId: "big-tombstones", maxNodes: 250_000, maxOpsPerMessage: 4_000 })
    const writer = new SyncClient({ roomId: "big-tombstones" })
    connectClient(room, "w", writer)

    const ins = writer.insert(0, "z".repeat(50_001), 2_000)
    for (const chunk of ins.chunks) {
      const r = await room.handleOpsAsync("w", chunk, (b) => {
        persisted.push(b)
      })
      assert.equal(r.ok, true)
      if (r.ok) writer.onAck(r.ack)
    }
    const del = writer.delete(0, 50_001, 2_000)
    for (const chunk of del.chunks) {
      const r = await room.handleOpsAsync("w", chunk, (b) => {
        persisted.push(b)
      })
      assert.equal(r.ok, true)
      if (r.ok) writer.onAck(r.ack)
    }
    assert.equal(room.getText(), "")
    // R2 interval DVV collapses all 50,001 contiguous tombstones into ONE single span!
    assert.deepEqual(room.getDoc().getSyncState().deleted, [[writer.getReplicaId(), 1, 50_001]])

    // Returning client reconnects with 50,001 deleted IDs in hello.syncState
    const parsedHello = parseClientMessage(writer.createHelloMessage(), {
      maxOps: 4_000,
      maxSyncStateEntries: 250_000,
    })
    assert.notEqual(parsedHello, null, "parseClientMessage must accept >50k deleted IDs when configured!")
    const hReturn = room.handleHello("w", writer.createHelloMessage())
    assert.equal(hReturn.ok, true, "SyncRoom.handleHello must scale maxSyncStateEntries with maxNodes!")
    if (hReturn.ok) {
      const parsedW = parseServerMessage(hReturn.welcome, { maxOps: 300_000 })
      assert.notEqual(parsedW, null, "parseServerMessage must scale maxSyncStateEntries with maxOps!")
      assert.equal(writer.onWelcome(parsedW as Extract<typeof parsedW, { type: "welcome" }>).mismatch, null)
    }

    // Fresh client joins an empty room with 50,001 tombstones
    const fresh = new SyncClient({ roomId: "big-tombstones" })
    room.connect("f")
    const hFresh = room.handleHello("f", fresh.createHelloMessage())
    assert.equal(hFresh.ok, true)
    if (hFresh.ok) {
      const parsedW = parseServerMessage(hFresh.welcome, { maxOps: 300_000 })
      assert.notEqual(parsedW, null)
      assert.equal(fresh.onWelcome(parsedW as Extract<typeof parsedW, { type: "welcome" }>).mismatch, null)
      assert.equal(fresh.getText(), "")
    }
  }

  // 4. Wave 1.1: Late-parent peer replacement is deferred atomically as a unit until parent arrives
  //    (never leaking delete-X without insert-A!), then relayed completely before dependent 'B' -> "PAB"!
  {
    const room = new SyncRoom({ roomId: "late-parent" })
    const writerC = new SyncClient({ roomId: "late-parent" })
    const tabA = new SyncClient({ roomId: "late-parent" })
    const tabB = new SyncClient({ roomId: "late-parent" })
    connectClient(room, "c", writerC)
    connectClient(room, "a", tabA)
    connectClient(room, "b", tabB)

    // Seed "X" to everyone
    const seedX = writerC.insert(0, "X")
    deliverChunks(room, "c", writerC, seedX.chunks, [
      { id: "a", client: tabA },
      { id: "b", client: tabB },
    ])
    assert.equal(tabA.getText(), "X")
    assert.equal(tabB.getText(), "X")

    // Third writer inserts "P" before "X" -> server has "PX"; delivered to Tab A FIRST (delayed to Tab B!)
    const insP = writerC.insert(0, "P")
    const srvP = room.handleOps("c", insP.opsToSend)
    assert.equal(srvP.ok, true)
    if (!srvP.ok || !srvP.broadcast) throw new Error("expected broadcast for P")
    writerC.onAck(srvP.ack)
    tabA.onRemoteOps(srvP.broadcast.ops)
    assert.equal(tabA.getText(), "PX")
    assert.equal(tabB.getText(), "X")

    // Tab A replaces "X" with "A" while Tab A's upstream WS is held, sends replacement over BC to Tab B, and closes!
    const repA = tabA.replace(1, 1, "A")
    assert.equal(tabA.getText(), "PA")
    const bcEarly = tabB.applyLocalPeerOps("late-parent", repA.ops)
    assert.equal(bcEarly.deferred, true, "Peer replacement missing parent P MUST be deferred as a whole unit!")
    assert.equal(bcEarly.applied, 0)
    assert.equal(bcEarly.opsToSend.length, 0, "delete-X MUST NOT be forwarded before insert-A is ready!")
    assert.equal(tabB.getText(), "X")

    // Now P arrives at Tab B via WebSocket -> drains deferred [insert A, delete X] atomically & returns peerChunks!
    const remoteRes = tabB.onRemoteOps(srvP.broadcast.ops)
    assert.equal(tabB.getText(), "PA")
    assert.equal(wirePackedLogLogicalLen(remoteRes.peerOpsToSend), 2)
    assert.equal(remoteRes.peerChunks.length, 1, "Drained peer replacement stays in ONE atomic chunk!")
    assert.equal(tabB.hasUnsyncedOps(), true, "Drained peer ops stay unconfirmed until server confirms them!")

    // Tab B relays peerChunks BEFORE appending 'B'
    deliverChunks(room, "b", tabB, remoteRes.peerChunks)
    const addB = tabB.insert(2, "B")
    deliverChunks(room, "b", tabB, addB.chunks)

    assert.equal(room.getText(), "PAB")
    assert.equal(tabB.getText(), "PAB")
    const fresh = new SyncClient({ roomId: "late-parent" })
    connectClient(room, "f", fresh)
    assert.equal(fresh.getText(), "PAB")

    // Also verify: if P arrives via `onWelcome` (reconnect), deferred peer replacement drains into welcome's `opsToSend`!
    const tabB2 = new SyncClient({ roomId: "late-parent" })
    tabB2.applyLocalPeerOps("late-parent", seedX.ops)
    const deferred2 = tabB2.applyLocalPeerOps("late-parent", repA.ops)
    assert.equal(deferred2.deferred, true)
    const room2 = new SyncRoom({ roomId: "late-parent" })
    room2.connect("s")
    room2.handleOps("s", encodePackedLog(packLog(seedX.ops)))
    room2.handleOps("s", encodePackedLog(packLog(insP.ops)))
    const w2 = connectClient(room2, "b2", tabB2)
    assert.equal(tabB2.getText(), "PA")
    assert.equal(wirePackedLogLogicalLen(w2.opsToSend), 2)
    deliverChunks(room2, "b2", tabB2, w2.chunks)
    assert.equal(room2.getText(), "PA")
  }

  // 5. Wave 1.1 follow-up: SyncClient chunks pure inserts to advertised maxOpsPerMessage < 1,000!
  {
    const tinyRoom = new SyncRoom({ roomId: "tiny-cap", maxOpsPerMessage: 2 })
    const c = new SyncClient({ roomId: "tiny-cap" })
    connectClient(tinyRoom, "c", c)
    assert.equal(c.getServerMaxOpsPerMessage(), 2)
    const ins3 = c.insert(0, "abc")
    assert.deepEqual(
      ins3.chunks.map((ch) => wirePackedLogLogicalLen(ch)),
      [2, 1],
    )
    deliverChunks(tinyRoom, "c", c, ins3.chunks)
    assert.equal(tinyRoom.getText(), "abc")
  }

  // 6. Wave 1.2: > 256 dependent deferred peer batches never silently evict the oldest batch
  {
    const room = new SyncRoom({ roomId: "defer-260" })
    const tabA = new SyncClient({ roomId: "defer-260" })
    const tabB = new SyncClient({ roomId: "defer-260" })
    const writerC = new SyncClient({ roomId: "defer-260" })
    connectClient(room, "a", tabA)
    connectClient(room, "b", tabB)
    connectClient(room, "c", writerC)

    // Writer C inserts parent "P" -> delivered to Tab A first (delayed to Tab B)
    const insP = writerC.insert(0, "P")
    const srvP = room.handleOps("c", insP.opsToSend)
    assert.equal(srvP.ok, true)
    if (!srvP.ok || !srvP.broadcast) throw new Error("expected broadcast for P")
    writerC.onAck(srvP.ack)
    tabA.onRemoteOps(srvP.broadcast.ops)

    // Tab A types 260 dependent single-char keystrokes after P and sends each over BC to Tab B
    let notifications = 0
    tabB.subscribe(() => {
      notifications += 1
    })
    let expected = "P"
    for (let i = 0; i < 260; i++) {
      const ch = String.fromCharCode(97 + (i % 26))
      const step = tabA.insert(tabA.getText().length, ch)
      expected += ch
      const bcRes = tabB.applyLocalPeerOps("defer-260", step.ops)
      assert.equal(bcRes.deferred, true)
      assert.equal(bcRes.applied, 0)
    }
    assert.equal(tabB.getPendingPeerBatchCount(), 260)
    assert.equal(notifications, 260, "Deferring peer batches MUST fire subscribe() so storage persists them")
    assert.equal(tabB.hasUnsyncedOps(), true)

    // Now P arrives at Tab B via WebSocket -> all 260 drain atomically in ONE chunk!
    const drained = tabB.onRemoteOps(srvP.broadcast.ops)
    assert.equal(tabB.getPendingPeerBatchCount(), 0)
    assert.equal(tabB.getText(), expected)
    assert.equal(wirePackedLogLogicalLen(drained.peerOpsToSend), 260)
    assert.equal(drained.peerChunks.length, 1, "260 drained keystrokes coalesce into 1 wire chunk")
    deliverChunks(room, "b", tabB, drained.peerChunks)
    assert.equal(room.getText(), expected)
  }

  // 7. Wave 1.2: Deferred peer replacement survives save()/load() reload before parent arrives
  {
    const room = new SyncRoom({ roomId: "defer-reload" })
    const tabA = new SyncClient({ roomId: "defer-reload" })
    const tabB = new SyncClient({ roomId: "defer-reload" })
    const writerC = new SyncClient({ roomId: "defer-reload" })
    connectClient(room, "a", tabA)
    connectClient(room, "b", tabB)
    connectClient(room, "c", writerC)

    const seedX = tabA.insert(0, "X")
    deliverChunks(room, "a", tabA, seedX.chunks, [
      { id: "c", client: writerC },
      { id: "b", client: tabB },
    ])

    const insP = writerC.insert(0, "P")
    const srvP = room.handleOps("c", insP.opsToSend)
    assert.equal(srvP.ok, true)
    if (!srvP.ok || !srvP.broadcast) throw new Error("expected broadcast for P")
    writerC.onAck(srvP.ack)
    tabA.onRemoteOps(srvP.broadcast.ops)

    // Tab A replaces X -> A and broadcasts to Tab B before P reaches Tab B, then closes
    const repA = tabA.replace(1, 1, "A")
    let savedOnNotify: string | null = null
    tabB.subscribe((c) => {
      savedOnNotify = c.save()
    })
    const bcEarly = tabB.applyLocalPeerOps("defer-reload", repA.ops)
    assert.equal(bcEarly.deferred, true)
    assert.ok(savedOnNotify, "Deferring a peer batch must notify subscribers so save() captures it")

    // Tab B disconnects and reloads from saved storage BEFORE P arrives
    tabB.onDisconnect()
    const reloaded = SyncClient.load(savedOnNotify!, { roomId: "defer-reload" })
    assert.equal(reloaded.getPendingPeerBatchCount(), 1)
    assert.equal(reloaded.hasUnsyncedOps(), true)
    assert.equal(reloaded.getText(), "X")

    // Reconnecting delivers P in welcome.delta -> drains persisted replacement -> uploads PA!
    const w = connectClient(room, "b-reloaded", reloaded)
    assert.equal(reloaded.getPendingPeerBatchCount(), 0)
    assert.equal(reloaded.getText(), "PA")
    assert.equal(wirePackedLogLogicalLen(w.opsToSend), 2)
    deliverChunks(room, "b-reloaded", reloaded, w.chunks)
    assert.equal(room.getText(), "PA")
  }

  // 8. Wave 1.3 (P2): Combining two deferred edits exceeding maxOpsPerMessage MUST preserve atomic replacement boundaries!
  {
    // Cap = 3,500 nodes, maxOpsPerMessage = 4,000.
    // Batch 1 is a 3,501-op replacement (3,500 inserts + 1 delete <= 4,000) that exceeds maxNodes!
    // Batch 2 is a 1,000-op insert (total 4,501 > 4,000).
    // Before the fix, merging into 4,501 ops split Batch 1 into 1,000-op chunks and committed 3,000 chars before rejection!
    const room = new SyncRoom({ roomId: "defer-boundary", maxNodes: 3_500, maxOpsPerMessage: 4_000 })
    const tabA = new SyncClient({ roomId: "defer-boundary" })
    const tabB = new SyncClient({ roomId: "defer-boundary" })
    const writerC = new SyncClient({ roomId: "defer-boundary" })
    connectClient(room, "a", tabA)
    connectClient(room, "b", tabB)
    connectClient(room, "c", writerC)

    const seedX = tabA.insert(0, "X")
    deliverChunks(room, "a", tabA, seedX.chunks, [
      { id: "c", client: writerC },
      { id: "b", client: tabB },
    ])

    // Writer C inserts "P" before "X" -> delivered to Tab A first (delayed to Tab B)
    const insP = writerC.insert(0, "P")
    const srvP = room.handleOps("c", insP.opsToSend)
    assert.equal(srvP.ok, true)
    if (!srvP.ok || !srvP.broadcast) throw new Error("expected broadcast for P")
    writerC.onAck(srvP.ack)
    tabA.onRemoteOps(srvP.broadcast.ops)
    assert.equal(tabA.getText(), "PX")

    // Tab A makes Batch 1: 3,501-op replacement (replace "X" with 3,500 'a's -> fits inside 4,000 maxOpsPerMessage!)
    const batch1 = tabA.replace(1, 1, "a".repeat(3_500))
    assert.equal(batch1.ops.length, 3_501)
    // Tab A makes Batch 2: 1,000-op insert (combined 4,501 > 4,000!)
    const batch2 = tabA.insert(tabA.getText().length, "b".repeat(1_000))
    assert.equal(batch2.ops.length, 1_000)

    // Both arrive at Tab B before P -> both deferred!
    assert.equal(tabB.applyLocalPeerOps("defer-boundary", batch1.ops).deferred, true)
    assert.equal(tabB.applyLocalPeerOps("defer-boundary", batch2.ops).deferred, true)
    const savedBeforeP = tabB.save()

    // Case A: P arrives via onRemoteOps -> Batch 1 MUST remain a single 3,501-op chunk (NOT split into 1,000s!)
    const remoteRes = tabB.onRemoteOps(srvP.broadcast.ops)
    assert.deepEqual(
      remoteRes.peerChunks.map((c) => wirePackedLogLogicalLen(c)),
      [3_501, 1_000],
      "Atomic replacement batch MUST NOT be split when a second deferred edit pushes combined ops over maxOpsPerMessage!",
    )
    // Sending Chunk 1 against the room rejects the ENTIRE replacement atomically -> 0 chars committed, room stays "PX"!
    const srvChunk1 = room.handleOps("b", remoteRes.peerChunks[0])
    assert.equal(srvChunk1.ok, false)
    assert.equal(room.getText(), "PX", "ZERO characters may commit from the rejected atomic replacement!")

    // Case B: Reloading before P arrives and reconnecting via onWelcome ALSO preserves the [3_501, 1_000] boundary!
    const reloaded = SyncClient.load(savedBeforeP, { roomId: "defer-boundary" })
    const w = connectClient(room, "b-reloaded", reloaded)
    assert.deepEqual(
      w.chunks.map((c) => wirePackedLogLogicalLen(c)),
      [3_501, 1_000],
      "onWelcome must also preserve deferred atomic replacement boundaries!",
    )
    const srvWChunk1 = room.handleOps("b-reloaded", w.chunks[0])
    assert.equal(srvWChunk1.ok, false)
    assert.equal(room.getText(), "PX")
  }

  // 9. Wave 1.3 follow-up (P2): Reconnect after deferred replacement + offline undo at capacity
  // keeps a fitting mixed delta in one message (never publishing the undone edit) while
  // keeping an oversized pair (> maxOpsPerMessage) split on edit boundaries!
  for (const size of [1, 3_999]) {
    const roomId = `defer-reconnect-undo-${size}`
    const maxNodes = 4
    const writer = new FugueDoc(3)
    const room = SyncRoom.fromOpBatches([writer.insert(0, "X")], {
      roomId,
      maxNodes,
      maxOpsPerMessage: 4_000,
    })
    const join = (id: string, client = new SyncClient({ replicaId: Number(id), roomId })) => {
      room.connect(id)
      const hello = room.handleHello(id, client.createHelloMessage())
      assert.equal(hello.ok, true)
      if (!hello.ok) throw new Error("expected welcome")
      return [client, client.onWelcome(hello.welcome)] as const
    }
    const [a] = join("1")
    const [b] = join("2")
    room.connect("3")
    const srvP = room.handleOps("3", encodePackedLog(packLog(writer.insert(0, "P"))))
    assert.equal(srvP.ok, true)
    if (!srvP.ok || !srvP.broadcast) throw new Error("expected broadcast for P")
    assert.equal(maxNodes - room.getNodeCount(), 1)

    a.onRemoteOps(srvP.broadcast.ops)
    a.onDisconnect()
    b.onDisconnect()
    const edit = a.replace(1, 1, "Y".repeat(size))
    const revert = a.undo()
    assert.equal(a.getText(), "PX")
    assert.equal(b.applyLocalPeerOps(roomId, edit.ops).deferred, true)
    assert.equal(b.applyLocalPeerOps(roomId, revert.ops).deferred, true)

    const [reloaded, { chunks }] = join("4", SyncClient.load(b.save(), { roomId }))
    assert.equal(reloaded.getText(), "PX")
    assert.deepEqual(
      chunks.map((c) => wirePackedLogLogicalLen(c)),
      size === 1 ? [4] : [4_000, 4_000],
    )
    for (const chunk of chunks) {
      const res = room.handleOps("4", chunk)
      if (!res.ok) {
        if (res.rejected) reloaded.onRejected(res.rejected)
        break
      }
      reloaded.onAck(res.ack)
    }
    assert.equal(room.getText(), "PX", "undone offline edit must not become visible on reconnect")
  }

  // 10. Clean-break v0.3 strict Unicode scalar enforcement: lone surrogates are rejected across
  //     SyncRoom.fromOpBatches, SyncRoom.fromPackedBatches, and live handleOps, while valid
  //     astral emoji code points ("A😀B") delete/undo/redo cleanly over compressed v3 wire ops!
  {
    const legacySurrogateOps: FugueOp[] = [
      { tag: "insert", id: { replica: 10, counter: 1 }, parent: { replica: 0, counter: 0 }, side: "right", value: "A" },
      { tag: "insert", id: { replica: 10, counter: 2 }, parent: { replica: 10, counter: 1 }, side: "right", value: "\uD83D" },
      { tag: "insert", id: { replica: 10, counter: 3 }, parent: { replica: 10, counter: 2 }, side: "right", value: "\uDE00" },
      { tag: "insert", id: { replica: 10, counter: 4 }, parent: { replica: 10, counter: 3 }, side: "right", value: "B" },
    ]
    assert.throws(() =>
      SyncRoom.fromOpBatches([legacySurrogateOps], { roomId: "reject-surrogate" }),
    )
    const room = new SyncRoom({ roomId: "strict-emoji-v3" })
    const alice = new SyncClient({ roomId: "strict-emoji-v3" })
    const bob = new SyncClient({ roomId: "strict-emoji-v3" })
    connectClient(room, "a", alice)
    connectClient(room, "b", bob)
    // Wire lone surrogate rejected atomically on an untrusted session
    room.connect("bad")
    const badWire = room.handleOps("bad", [["i", 999, 1, 0, 0, "r", "A\uD83DB"]])
    assert.equal(badWire.ok, false)

    // Valid single-code-point emoji round-trips cleanly across insert -> delete -> undo -> redo
    deliverChunks(room, "a", alice, alice.insert(0, "A😀B").chunks, [{ id: "b", client: bob }])
    assert.equal(alice.getText(), "A😀B")
    assert.equal(bob.getText(), "A😀B")

    const del = alice.delete(1, 1)
    deliverChunks(room, "a", alice, del.chunks, [{ id: "b", client: bob }])
    assert.equal(room.getText(), "AB")
    assert.equal(bob.getText(), "AB")

    const undo = alice.undo()
    assert.equal(undo.ops.length, 1)
    assert.equal(alice.getText(), "A😀B")
    deliverChunks(room, "a", alice, undo.chunks, [{ id: "b", client: bob }])
    assert.equal(room.getText(), "A😀B")
    assert.equal(bob.getText(), "A😀B")
    assert.equal(FugueDoc.treesEqual(alice.getDoc(), bob.getDoc()), true)

    const redo = alice.redo()
    deliverChunks(room, "a", alice, redo.chunks, [{ id: "b", client: bob }])
    assert.equal(room.getText(), "AB")
    const undo2 = alice.undo()
    deliverChunks(room, "a", alice, undo2.chunks, [{ id: "b", client: bob }])
    assert.equal(room.getText(), "A😀B")
    assert.equal(bob.getText(), "A😀B")
  }

  // 11. Batch A #7: SyncRoom fences a session after rejection until a fresh `hello`
  //     (even if a client pipelines trailing delete chunks without waiting for acks,
  //     and even if the host calls idempotent `room.connect()` on every message!)
  {
    const room = new SyncRoom({
      roomId: "post-reject-fence",
      maxNodes: 12_000,
      maxOpsPerMessage: 4_000,
    })
    const alice = new SyncClient({ roomId: "post-reject-fence" })
    connectClient(room, "a", alice)

    // Seed 7,000 'A' characters (7,001 nodes including ROOT)
    const seed = alice.insert(0, "A".repeat(7_000))
    deliverChunks(room, "a", alice, seed.chunks)
    assert.equal(room.getText().length, 7_000)

    // Replace all 7,000 'A's with 6,000 'B's -> 6,000 inserts followed by 7,000 deletes (13 chunks)
    const rep = alice.replace(0, 7_000, "B".repeat(6_000))
    assert.equal(rep.chunks.length, 13)

    // Pipeline EVERY chunk without waiting for acks (and call idempotent connect() each time!)
    const responses: Array<ReturnType<typeof room.handleOps>> = []
    for (const chunk of rep.chunks) {
      room.connect("a")
      responses.push(room.handleOps("a", chunk))
    }

    const firstRejectIdx = responses.findIndex((r) => !r.ok)
    assert.ok(firstRejectIdx >= 0, "over-capacity insert chunk must reject")
    for (let i = firstRejectIdx; i < responses.length; i++) {
      assert.equal(
        responses[i].ok,
        false,
        `trailing pipelined chunk #${i} after rejection must be fenced until fresh hello`,
      )
    }
    // Original 7,000 'A' characters MUST all survive (none of the 7,000 trailing deletes committed!)
    const afterText = room.getText()
    const aCount = afterText.split("").filter((c) => c === "A").length
    assert.equal(aCount, 7_000, "all 7,000 original characters must survive pipelined over-capacity replace")

    // Same guarantee for async `handleOpsAsync` + transport-level `rejectSession`
    const roomAsync = new SyncRoom({
      roomId: "post-reject-fence-async",
      maxNodes: 12_000,
      maxOpsPerMessage: 4_000,
    })
    const bob = new SyncClient({ roomId: "post-reject-fence-async" })
    connectClient(roomAsync, "b", bob)
    const seedB = bob.insert(0, "Z".repeat(7_000))
    deliverChunks(roomAsync, "b", bob, seedB.chunks)
    const repB = bob.replace(0, 7_000, "Q".repeat(6_000))
    const asyncResults = await Promise.all(
      repB.chunks.map((chunk) => {
        roomAsync.connect("b")
        return roomAsync.handleOpsAsync("b", chunk, async () => {})
      }),
    )
    const firstAsyncReject = asyncResults.findIndex((r) => !r.ok)
    assert.ok(firstAsyncReject >= 0)
    for (let i = firstAsyncReject; i < asyncResults.length; i++) {
      assert.equal(asyncResults[i].ok, false)
    }
    const zCount = roomAsync.getText().split("").filter((c) => c === "Z").length
    assert.equal(zCount, 7_000)

    // Client processes rejection, resyncs with fresh `hello` -> fence clears & deletes now succeed!
    const firstRej = asyncResults[firstAsyncReject]
    assert.ok(!firstRej.ok && firstRej.rejected)
    const rb = bob.onRejected(firstRej.rejected)
    const h = await roomAsync.handleHelloAsync("b", rb.resyncHello)
    assert.equal(h.ok, true)
    if (h.ok) bob.onWelcome(h.welcome)
    const delOne = bob.delete(0, 1)
    const afterResync = await roomAsync.handleOpsAsync("b", delOne.chunks[0], async () => {})
    assert.equal(afterResync.ok, true, "fresh hello must clear the post-rejection session fence")

    // Transport-level `rejectSession` also fences trailing ops until fresh hello
    const rejMsg = roomAsync.rejectSession("b", "Message exceeds maximum payload size.")
    assert.equal(rejMsg.type, "rejected")
    const delTwo = bob.delete(0, 1)
    const fencedAfterTransportReject = roomAsync.handleOps("b", delTwo.chunks[0])
    assert.equal(fencedAfterTransportReject.ok, false)
  }

  // 12. Batch B: `coalesceNextWireBatch` merges consecutive plain batches while keeping
  //     mixed replacements intact, and `peekUndoInsertCount`/`peekRedoInsertCount` report exact node counts.
  {
    const cRoom = new SyncRoom({ roomId: "coalesce-test" })
    const c = new SyncClient({ roomId: "coalesce-test" })
    connectClient(cRoom, "c", c)
    const queue: WirePackedOp[][] = []
    for (let i = 0; i < 80; i++) {
      queue.push(...c.insert(i, "a").chunks)
    }
    assert.equal(queue.length, 80)
    const firstBatch = coalesceNextWireBatch(queue, 50)
    assert.equal(firstBatch ? wirePackedLogLogicalLen(firstBatch) : -1, 50)
    assert.equal(firstBatch?.length, 1, "50 sequential single-char inserts re-pack into ONE insertRun tuple!")
    assert.equal(queue.length, 30)
    const secondBatch = coalesceNextWireBatch(queue, 50)
    assert.equal(secondBatch ? wirePackedLogLogicalLen(secondBatch) : -1, 30)
    assert.equal(secondBatch?.length, 1, "30 sequential single-char inserts re-pack into ONE insertRun tuple!")
    assert.equal(coalesceNextWireBatch(queue, 50), null)

    // Mixed replacement MUST stay intact and NOT merge with adjacent plain inserts or deletes
    const mixedRoom = new SyncRoom({ roomId: "coalesce-mixed", maxOpsPerMessage: 4_000 })
    const mc = new SyncClient({ roomId: "coalesce-mixed" })
    connectClient(mixedRoom, "m", mc)
    deliverChunks(mixedRoom, "m", mc, mc.insert(0, "hello").chunks)

    const q2: WirePackedOp[][] = []
    q2.push(...mc.insert(5, "!").chunks) // plain insert (1 op)
    q2.push(...mc.insert(6, "?").chunks) // plain insert (1 op)
    q2.push(...mc.replace(0, 5, "WORLD").chunks) // mixed replacement (10 ops)
    q2.push(...mc.delete(0, 1).chunks) // plain delete (1 op)
    q2.push(...mc.delete(0, 1).chunks) // plain delete (1 op)

    const b1 = coalesceNextWireBatch(q2, 1_000)
    assert.equal(b1 ? wirePackedLogLogicalLen(b1) : -1, 2, "two plain inserts coalesce into one wire batch")
    const b2 = coalesceNextWireBatch(q2, 1_000)
    assert.equal(b2 ? wirePackedLogLogicalLen(b2) : -1, 10, "mixed replacement stays whole and isolated")
    const b3 = coalesceNextWireBatch(q2, 1_000)
    assert.equal(b3 ? wirePackedLogLogicalLen(b3) : -1, 2, "two plain deletes coalesce into one wire batch")
    assert.equal(coalesceNextWireBatch(q2, 1_000), null)

    // peekUndoInsertCount / peekRedoInsertCount accurately predict node insertions (incl. delete undo & replace!)
    const pc = new SyncClient({ roomId: "peek-test" })
    pc.insert(0, "abcd")
    assert.equal(pc.peekUndoInsertCount(), 0, "undoing an insert only deletes")
    pc.delete(0, 3)
    assert.equal(pc.peekUndoInsertCount(), 3, "undoing a 3-char delete inserts 3 nodes")
    pc.undo()
    assert.equal(pc.peekRedoInsertCount(), 0, "redoing a delete only deletes")
    pc.redo()
    pc.replace(0, 1, "XY")
    assert.equal(pc.peekUndoInsertCount(), 1, "undoing replace(1 -> 2) re-inserts 1 node")
    pc.undo()
    assert.equal(pc.peekRedoInsertCount(), 2, "redoing replace(1 -> 2) re-inserts 2 nodes")
  }
})

test("R1 acceptance: History A vs. History B replacement atomicity (in-memory & save/load), partial-group preservation, and non-causal committed-subset reload", () => {
  // 1. Exact reviewer History A vs. History B repro (both in-memory AND across save()/load()!):
  //    Start with "x", maxNodes = 5 (root + x = 2, room for 3 more), maxOpsPerMessage = 3.
  //    History A: insert "pq", then replace "x" -> "AB"  => server MUST end with "pqx" (recovery "AB")
  //    History B: insert "pqA", then replace "x" -> "B"  => server MUST end with "pqAx" (recovery "B")
  const runHistory = (variant: "A" | "B", viaSaveLoad: boolean) => {
    const room = new SyncRoom({ roomId: `hist-${variant}-${viaSaveLoad}`, maxNodes: 5, maxOpsPerMessage: 3 })
    const seed = new SyncClient({ roomId: room.getRoomId(), replicaId: 10 })
    connectClient(room, "seed", seed)
    deliverChunks(room, "seed", seed, seed.insert(0, "x").chunks)
    assert.equal(room.getText(), "x")

    let client = new SyncClient({ roomId: room.getRoomId(), replicaId: 20 })
    connectClient(room, "c1", client)
    assert.equal(client.getText(), "x")
    client.onDisconnect()
    room.disconnect("c1")

    if (variant === "A") {
      client.insert(0, "pq")
      client.replace(2, 1, "AB")
    } else {
      client.insert(0, "pqA")
      client.replace(3, 1, "B")
    }
    assert.equal(client.getText(), "pqAB")
    assert.equal(client.getAtomicGroupCount(), 1)

    const saved = client.save()
    if (viaSaveLoad) {
      client = SyncClient.load(saved, { replicaId: 21 })
      assert.equal(client.getText(), "pqAB")
      assert.equal(client.getAtomicGroupCount(), 1)
    }

    const w = connectClient(room, "c2", client)
    assert.deepEqual(
      w.chunks.map((c) => wirePackedLogLogicalLen(c)),
      variant === "A" ? [2, 3] : [3, 2],
      `History ${variant} (viaSaveLoad=${viaSaveLoad}) must preserve atomic replacement boundary!`,
    )

    for (const chunk of w.chunks) {
      const res = room.handleOps("c2", chunk)
      if (!res.ok) {
        assert.ok(res.rejected)
        client.onRejected(res.rejected!)
        break
      }
      client.onAck(res.ack)
    }

    return {
      roomText: room.getText(),
      recoveryText: client.getRejectedRecoveryText(),
      saved: JSON.parse(saved) as {
        version: number
        causalLog: unknown[]
        unacked: { i: unknown[]; d: unknown[] }
        atomicGroups?: Array<{ i: unknown[]; d: unknown[] }>
      },
    }
  }

  const aMem = runHistory("A", false)
  const aDisk = runHistory("A", true)
  const bMem = runHistory("B", false)
  const bDisk = runHistory("B", true)

  assert.equal(aMem.roomText, "pqx")
  assert.equal(aMem.recoveryText, "AB")
  assert.equal(aDisk.roomText, "pqx")
  assert.equal(aDisk.recoveryText, "AB")

  assert.equal(bMem.roomText, "pqAx")
  assert.equal(bMem.recoveryText, "B")
  assert.equal(bDisk.roomText, "pqAx")
  assert.equal(bDisk.recoveryText, "B")

  // Both histories produce IDENTICAL causalLog and unacked, differing ONLY in atomicGroups!
  assert.equal(aDisk.saved.version, SYNC_CLIENT_SNAPSHOT_VERSION)
  assert.deepEqual(aDisk.saved.causalLog, bDisk.saved.causalLog)
  assert.deepEqual(aDisk.saved.unacked, bDisk.saved.unacked)
  assert.notDeepEqual(aDisk.saved.atomicGroups, bDisk.saved.atomicGroups)

  // 2. Atomic group boundaries MUST be preserved through ack filtering, remote confirmation,
  //    save/load, and reconnect even when ONLY inserts OR ONLY deletes remain in the group!
  {
    // 2a. Insert-only remaining group (peer deletes 'x' on server before client reconnects)
    const room = new SyncRoom({ roomId: "group-insert-only", maxNodes: 5, maxOpsPerMessage: 3 })
    const peer = new SyncClient({ roomId: "group-insert-only", replicaId: 10 })
    connectClient(room, "peer", peer)
    deliverChunks(room, "peer", peer, peer.insert(0, "x").chunks)

    let client = new SyncClient({ roomId: "group-insert-only", replicaId: 20 })
    connectClient(room, "c1", client)
    client.onDisconnect()
    room.disconnect("c1")

    client.insert(0, "pq") // plain: 2 inserts
    client.replace(2, 1, "AB") // atomic group: {I(A), I(B), D(x)}

    // Meanwhile peer deletes 'x' on server -> server already knows D(x)!
    deliverChunks(room, "peer", peer, peer.delete(0, 1).chunks)
    assert.equal(room.getText(), "")
    assert.equal(room.getNodeCount(), 2) // root + tombstoned x

    // Client reloads and reconnects -> serverSyncState filters out D(x), leaving insert-only {I(A), I(B)}!
    client = SyncClient.load(client.save(), { replicaId: 21 })
    const w = connectClient(room, "c2", client)
    assert.equal(client.getAtomicGroupCount(), 1, "insert-only remaining atomic group MUST survive welcome filtering!")
    assert.deepEqual(
      w.chunks.map((c) => wirePackedLogLogicalLen(c)),
      [2, 2],
      "insert-only remaining group {I(A), I(B)} MUST NOT be split into [3, 1]!",
    )

    // Deliver against maxNodes = 5: [I(p), I(q)] commits (4 nodes), [I(A), I(B)] rejects atomically (6 > 5)!
    for (const chunk of w.chunks) {
      const res = room.handleOps("c2", chunk)
      if (!res.ok) {
        assert.ok(res.rejected)
        client.onRejected(res.rejected!)
        break
      }
      client.onAck(res.ack)
    }
    assert.equal(room.getText(), "pq", "insert-only remaining group rejected atomically -> no half-committed 'pqA'!")
    assert.equal(client.getRejectedRecoveryText(), "AB")

    // 2b. Partial onAck removes D(x), leaving insert-only {I(A), I(B)} -> survives save/load & reconnect!
    const cAck = new SyncClient({ roomId: "group-ack-ins", replicaId: 30 })
    const roomAck = new SyncRoom({ roomId: "group-ack-ins", maxOpsPerMessage: 3 })
    const seedAck = new SyncClient({ roomId: "group-ack-ins", replicaId: 31 })
    connectClient(roomAck, "s", seedAck)
    deliverChunks(roomAck, "s", seedAck, seedAck.insert(0, "x").chunks)
    connectClient(roomAck, "c", cAck)
    cAck.onDisconnect()
    cAck.insert(0, "pq")
    const repOps = cAck.replace(2, 1, "AB").ops
    const delOp = repOps.find((op) => op.tag === "delete")!
    cAck.onAck({ inserts: [], deletes: [[delOp.target.replica, delOp.target.counter, 1]] })
    assert.equal(cAck.getAtomicGroupCount(), 1, "onAck leaving insert-only group MUST preserve group!")
    const snapInsOnly = JSON.parse(cAck.save()) as { atomicGroups?: Array<{ i: unknown[]; d: unknown[] }> }
    assert.equal(snapInsOnly.atomicGroups?.length, 1)
    assert.equal(snapInsOnly.atomicGroups![0].i.length, 1)
    assert.equal(snapInsOnly.atomicGroups![0].d.length, 0)
    const reloadedInsOnly = SyncClient.load(cAck.save(), { replicaId: 32 })
    assert.equal(reloadedInsOnly.getAtomicGroupCount(), 1)
    // Peer deletes 'x' on server so reconnect delta contains only [I(p), I(q), I(A), I(B)]
    deliverChunks(roomAck, "s", seedAck, seedAck.delete(0, 1).chunks)
    const wInsOnly = connectClient(roomAck, "c2", reloadedInsOnly)
    assert.deepEqual(wInsOnly.chunks.map((c) => wirePackedLogLogicalLen(c)), [2, 2])
  }

  {
    // 2c. Delete-only remaining group: I(A) is confirmed via onAck / server, leaving {D(x), D(y)}!
    const room = new SyncRoom({ roomId: "group-del-only", maxOpsPerMessage: 3 })
    const seed = new SyncClient({ roomId: "group-del-only", replicaId: 40 })
    connectClient(room, "s", seed)
    deliverChunks(room, "s", seed, seed.insert(0, "pqxy").chunks)

    const client = new SyncClient({ roomId: "group-del-only", replicaId: 41 })
    connectClient(room, "c1", client)
    client.onDisconnect()
    room.disconnect("c1")

    client.delete(0, 2) // plain: [D(p), D(q)]
    const rep = client.replace(0, 2, "A") // atomic group: {I(A), D(x), D(y)}
    const insA = rep.ops.find((op) => op.tag === "insert")!

    // Suppose I(A) already reached server (e.g. via peer relay) and is acked locally!
    const seedAckRes = room.handleOps("s", encodePackedLog(packLog([insA])))
    assert.equal(seedAckRes.ok, true)
    client.onAck({ inserts: [[insA.id.replica, insA.id.counter, 1]], deletes: [] })
    assert.equal(client.getAtomicGroupCount(), 1, "onAck leaving delete-only group MUST preserve group!")

    // Snapshot preserves delete-only atomic group { i: [], d: [...] } across save()/load()
    const savedDelOnly = client.save()
    const parsedDelOnly = JSON.parse(savedDelOnly) as { atomicGroups?: Array<{ i: unknown[]; d: unknown[] }> }
    assert.equal(parsedDelOnly.atomicGroups?.length, 1)
    assert.equal(parsedDelOnly.atomicGroups![0].i.length, 0)
    assert.equal(parsedDelOnly.atomicGroups![0].d.length, 1)

    const reloaded = SyncClient.load(savedDelOnly, { replicaId: 42 })
    assert.equal(reloaded.getAtomicGroupCount(), 1)
    const w = connectClient(room, "c2", reloaded)
    assert.equal(reloaded.getAtomicGroupCount(), 1, "delete-only remaining group MUST survive onWelcome!")
    assert.deepEqual(
      w.chunks.map((c) => wirePackedLogLogicalLen(c)),
      [2, 2],
      "delete-only remaining group {D(x), D(y)} MUST NOT be split into [3, 1]!",
    )

    // Once all ops of the group are acked, group is finally pruned to 0
    deliverChunks(room, "c2", reloaded, w.chunks)
    assert.equal(reloaded.getAtomicGroupCount(), 0)
    assert.equal(room.getText(), "A")
  }

  {
    // 2d. Deferred peer replacement drained on welcome when server already committed D(x):
    //     remaining insert-only {I(A), I(B)} MUST still be tracked as an atomic group!
    const room = new SyncRoom({ roomId: "defer-partial-group", maxNodes: 6, maxOpsPerMessage: 3 })
    const peerP = new SyncClient({ roomId: "defer-partial-group", replicaId: 50 })
    const tabA = new SyncClient({ roomId: "defer-partial-group", replicaId: 51 })
    const tabB = new SyncClient({ roomId: "defer-partial-group", replicaId: 52 })
    connectClient(room, "p", peerP)
    connectClient(room, "a", tabA)
    connectClient(room, "b", tabB)

    // Seed "x" to all
    deliverChunks(room, "p", peerP, peerP.insert(0, "x").chunks, [
      { id: "a", client: tabA },
      { id: "b", client: tabB },
    ])
    // peerP inserts "P" before "x" (delivered to tabA, withheld from tabB)
    const insP = peerP.insert(0, "P")
    const srvP = room.handleOps("p", insP.opsToSend)
    assert.equal(srvP.ok, true)
    if (!srvP.ok || !srvP.broadcast) throw new Error("expected P")
    peerP.onAck(srvP.ack)
    tabA.onRemoteOps(srvP.broadcast.ops)

    // tabB goes offline and makes a plain insert "pq"
    tabB.onDisconnect()
    room.disconnect("b")
    tabB.insert(0, "pq")

    // tabA replaces "x" -> "AB" (depends on P!) and sends over BC to tabB (deferred!)
    const repAB = tabA.replace(1, 1, "AB")
    assert.equal(tabB.applyLocalPeerOps("defer-partial-group", repAB.ops).deferred, true)

    // Meanwhile peerP deletes "x" on server -> server already knows D(x)!
    deliverChunks(room, "p", peerP, peerP.delete(1, 1).chunks)

    // tabB reloads and reconnects -> welcome delivers P & D(x), drains repAB leaving insert-only {I(A), I(B)}!
    const reloadedB = SyncClient.load(tabB.save(), { replicaId: 53 })
    const w = connectClient(room, "b2", reloadedB)
    assert.equal(reloadedB.getAtomicGroupCount(), 1)
    assert.deepEqual(
      w.chunks.map((c) => wirePackedLogLogicalLen(c)),
      [2, 2],
      "Drained partial peer replacement MUST keep remaining insert-only {I(A), I(B)} isolated!",
    )
  }

  // 3. Non-causal committed subset reload:
  //    Full causal log is [X, Y], committed is [Y] (whose parent is X!), unacked is [X].
  //    Single causalLog + unacked spans MUST reload cleanly in one pass with exact committed/unsynced split!
  {
    const opX: FugueOp = {
      tag: "insert",
      id: { replica: 100, counter: 1 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      value: "X",
    }
    const opY: FugueOp = {
      tag: "insert",
      id: { replica: 200, counter: 1 },
      parent: { replica: 100, counter: 1 },
      side: "right",
      value: "Y",
    }

    // Construct live state where Alice has unacked [X] and receives Bob's committed [Y]
    const room = new SyncRoom({ roomId: "non-causal-committed" })
    const alice = new SyncClient({ roomId: "non-causal-committed", replicaId: 100 })
    connectClient(room, "a", alice)
    const xEdit = alice.insert(0, "X") // unacked locally (not yet sent/acked)
    assert.deepEqual(xEdit.ops, [opX])
    // Simulate Bob's dependent op Y arriving via broadcast before Alice's ack for X arrives
    alice.onRemoteOps(encodePackedLog(packLog([opY])))
    assert.equal(alice.getText(), "XY")
    assert.deepEqual(alice.getCommittedOpLog(), [opY])
    assert.deepEqual(alice.getUnsyncedOps(), [opX])

    // Save & load across v3 single causalLog snapshot
    const saved = alice.save()
    const reloaded = SyncClient.load(saved, { replicaId: 101 })
    assert.equal(reloaded.getText(), "XY")
    assert.deepEqual(reloaded.getCommittedOpLog(), [opY])
    assert.deepEqual(reloaded.getUnsyncedOps(), [opX])
    assert.equal(reloaded.getDoc().pendingCount, 0, "Single causalLog reload needs zero orphan buffering!")

    // Reconnecting uploads X and Y cleanly
    const w = connectClient(room, "a2", reloaded)
    deliverChunks(room, "a2", reloaded, w.chunks)
    assert.equal(room.getText(), "XY")
  }

  // 4. Strict v3 snapshot validation in SyncClient.load and FugueDoc.load
  {
    // Reject lone surrogate in causalLog
    assert.throws(() =>
      SyncClient.load(
        JSON.stringify({
          version: SYNC_CLIENT_SNAPSHOT_VERSION,
          roomId: "strict",
          causalLog: [["i", 1, 1, 0, 0, "r", "\uD83D"]],
          unacked: { i: [], d: [] },
        }),
      ),
    )
    // Reject unacked ID not present in causalLog
    assert.throws(() =>
      SyncClient.load(
        JSON.stringify({
          version: SYNC_CLIENT_SNAPSHOT_VERSION,
          roomId: "strict",
          causalLog: [["i", 1, 1, 0, 0, "r", "a"]],
          unacked: { i: [[1, 2, 1]], d: [] },
        }),
      ),
    )
    // Reject atomicGroups not a subset of unacked
    assert.throws(() =>
      SyncClient.load(
        JSON.stringify({
          version: SYNC_CLIENT_SNAPSHOT_VERSION,
          roomId: "strict",
          causalLog: [["i", 1, 1, 0, 0, "r", "ab"]],
          unacked: { i: [[1, 1, 1]], d: [] },
          atomicGroups: [{ i: [[1, 1, 2]], d: [] }],
        }),
      ),
    )
    // Reject non-causal causalLog (missing parent)
    assert.throws(() =>
      SyncClient.load(
        JSON.stringify({
          version: SYNC_CLIENT_SNAPSHOT_VERSION,
          roomId: "strict",
          causalLog: [["i", 1, 2, 1, 1, "r", "b"]],
          unacked: { i: [], d: [] },
        }),
      ),
    )
    // Reject logical maxOps bypass via packed deleteRun
    assert.throws(() =>
      SyncClient.load(
        JSON.stringify({
          version: SYNC_CLIENT_SNAPSHOT_VERSION,
          roomId: "strict",
          causalLog: [["d", 1, 1, 500, 1]],
          unacked: { i: [], d: [] },
        }),
        { maxOps: 100 },
      ),
    )
    // Reject legacy version 1 FugueDoc snapshot and lone surrogate in version 2 FugueDoc snapshot
    assert.throws(() =>
      FugueDoc.load(JSON.stringify({ version: 1, replicaId: 1, counter: 0, ops: [] })),
    )
    assert.throws(() =>
      FugueDoc.load(
        JSON.stringify({
          version: 2,
          replicaId: 1,
          counter: 1,
          ops: [["i", 1, 1, 0, 0, "r", "\uD83D"]],
        }),
      ),
    )
  }

  // 5. SyncRoom.fromPackedBatches & room.getPackedOpLog() round-trip and validation
  {
    const room = new SyncRoom({ roomId: "packed-room" })
    const c = new SyncClient({ roomId: "packed-room", replicaId: 77 })
    connectClient(room, "c", c)
    deliverChunks(room, "c", c, c.insert(0, "hello 😀 world").chunks)
    deliverChunks(room, "c", c, c.delete(6, 2).chunks)
    const packed = room.getPackedOpLog()
    assert.equal(packed.length, 2, "1 insertRun + 1 deleteRun")

    const restored = SyncRoom.fromPackedBatches([packed], { roomId: "packed-room" })
    assert.equal(restored.getText(), room.getText())
    assert.deepEqual(restored.getOpLog(), room.getOpLog())

    // Rejects invalid packed batch
    assert.throws(() =>
      SyncRoom.fromPackedBatches(
        [[{ tag: "deleteRun", replica: 1, start: 1, len: 5, step: -1 }]],
        { roomId: "packed-room" },
      ),
    )
    // PackLog round-trip helper smoke check
    assert.deepEqual(packLog(restored.getOpLog()), packed)
  }
})

test("R1.1 review regressions: 40k/20k alternating-delete stack safety, strict SyncRoom.fromPackedBatches, and local lone-surrogate rejection", () => {
  // 1. P1: 40,000 inserted chars + 20,000 alternating unacked deletions (20,000 non-coalescable
  //    delete IdSpans AND 20,000 PackedOp runs) MUST save/load cleanly on BOTH SyncClient.load()
  //    AND SyncRoom.fromPackedBatches() without RangeError stack overflow!
  {
    const n = 40_000
    const ops: FugueOp[] = new Array(n + n / 2)
    for (let i = 0; i < n; i++) {
      ops[i] = {
        tag: "insert",
        id: { replica: 1, counter: i + 1 },
        parent: i === 0 ? { replica: 0, counter: 0 } : { replica: 1, counter: i },
        side: "right",
        value: i % 2 === 0 ? "a" : "b",
      }
    }
    const delSpans: Array<{ replica: number; start: number; len: number }> = []
    for (let i = 0; i < n / 2; i++) {
      const counter = i * 2 + 1 // delete every even index (all 'a's -> leaves 20,000 'b's)
      ops[n + i] = { tag: "delete", target: { replica: 1, counter } }
      delSpans.push({ replica: 1, start: counter, len: 1 })
    }

    const client = new SyncClient({
      roomId: "stack-40k-alt",
      replicaId: 1,
      causalOps: ops,
      unacked: { inserts: [], deletes: delSpans },
    })
    assert.equal(client.getText().length, 20_000)
    assert.equal(client.getUnsyncedOps().length, 20_000)

    const saved = client.save()
    const reloaded = SyncClient.load(saved, { replicaId: 2 })
    assert.equal(reloaded.getText(), "b".repeat(20_000))
    assert.equal(reloaded.getUnsyncedOps().length, 20_000)
    assert.equal(reloaded.getCommittedOpLog().length, 40_000)

    // Same 20,000-run packed log restores cleanly in SyncRoom.fromPackedBatches
    const packed = packLog(ops)
    assert.equal(packed.length, 4 + 20_000)
    const room = SyncRoom.fromPackedBatches([packed], {
      roomId: "stack-40k-alt",
      maxNodes: 50_000,
    })
    assert.equal(room.getText(), "b".repeat(20_000))
    assert.equal(room.getNodeCount(), 40_001)
  }

  // 2. P2: SyncRoom.fromPackedBatches strictly rejects over-capacity docs, invalid Unicode values,
  //    root-left inserts, missing parents, and conflicting duplicate insertions!
  {
    // 2a. Over-capacity: single run >= maxNodes AND combined multi-batch > maxNodes
    assert.throws(
      () =>
        SyncRoom.fromPackedBatches(
          [
            [
              {
                tag: "insertRun",
                id: { replica: 1, counter: 1 },
                parent: { replica: 0, counter: 0 },
                side: "right",
                values: ["a", "b", "c", "d"],
              },
            ],
          ],
          { roomId: "cap", maxNodes: 4 }, // root + 4 inserts = 5 > 4
        ),
      /size limit/,
    )
    assert.throws(
      () =>
        SyncRoom.fromPackedBatches(
          [
            [
              {
                tag: "insertRun",
                id: { replica: 1, counter: 1 },
                parent: { replica: 0, counter: 0 },
                side: "right",
                values: ["a", "b"],
              },
            ],
            [
              {
                tag: "insertRun",
                id: { replica: 1, counter: 3 },
                parent: { replica: 1, counter: 2 },
                side: "right",
                values: ["c", "d"],
              },
            ],
          ],
          { roomId: "cap-multi", maxNodes: 4 }, // 1 + 2 + 2 = 5 > 4
        ),
      /size limit/,
    )
    assert.throws(
      () =>
        SyncRoom.fromPackedBatches(
          [[{ tag: "deleteRun", replica: 1, start: 1, len: 100, step: 1 }]],
          { roomId: "cap-del", maxNodes: 10 },
        ),
      /size limit/,
    )

    // 2b. Invalid Unicode values (lone surrogate, multi-codepoint, empty) & root-left
    for (const badVal of ["\uD83D", "\uDE00", "ab", ""]) {
      assert.throws(() =>
        SyncRoom.fromPackedBatches(
          [
            [
              {
                tag: "insertRun",
                id: { replica: 1, counter: 1 },
                parent: { replica: 0, counter: 0 },
                side: "right",
                values: [badVal],
              },
            ],
          ],
          { roomId: "bad-unicode" },
        ),
      )
    }
    assert.throws(() =>
      SyncRoom.fromPackedBatches(
        [
          [
            {
              tag: "insertRun",
              id: { replica: 1, counter: 1 },
              parent: { replica: 0, counter: 0 },
              side: "left",
              values: ["a"],
            },
          ],
        ],
        { roomId: "root-left" },
      ),
    )

    // 2c. Missing parent (orphan insert & orphan delete)
    assert.throws(() =>
      SyncRoom.fromPackedBatches(
        [
          [
            {
              tag: "insertRun",
              id: { replica: 1, counter: 2 },
              parent: { replica: 1, counter: 1 },
              side: "right",
              values: ["b"],
            },
          ],
        ],
        { roomId: "orphan-ins" },
      ),
    )
    assert.throws(() =>
      SyncRoom.fromPackedBatches(
        [[{ tag: "deleteRun", replica: 1, start: 1, len: 1, step: 1 }]],
        { roomId: "orphan-del" },
      ),
    )

    // 2d. Conflicting duplicate insertion (same ID with different value / parent / side)
    assert.throws(() =>
      SyncRoom.fromPackedBatches(
        [
          [
            {
              tag: "insertRun",
              id: { replica: 1, counter: 1 },
              parent: { replica: 0, counter: 0 },
              side: "right",
              values: ["a"],
            },
          ],
          [
            {
              tag: "insertRun",
              id: { replica: 1, counter: 1 },
              parent: { replica: 0, counter: 0 },
              side: "right",
              values: ["Z"],
            },
          ],
        ],
        { roomId: "conflict-dup" },
      ),
    )

    // 2e. Benign exact duplicate batch within maxNodes is accepted idempotently
    const okDup = SyncRoom.fromPackedBatches(
      [
        [
          {
            tag: "insertRun",
            id: { replica: 1, counter: 1 },
            parent: { replica: 0, counter: 0 },
            side: "right",
            values: ["a", "b"],
          },
        ],
        [
          {
            tag: "insertRun",
            id: { replica: 1, counter: 1 },
            parent: { replica: 0, counter: 0 },
            side: "right",
            values: ["a", "b"],
          },
        ],
      ],
      { roomId: "ok-dup", maxNodes: 3 },
    )
    assert.equal(okDup.getText(), "ab")
  }

  // 3. P2: Invalid local Unicode (lone UTF-16 surrogates) is rejected BEFORE mutating state,
  //    so subsequent save()/load() can never be permanently broken!
  {
    const doc = new FugueDoc(1)
    doc.insert(0, "hello 😀")
    const beforeLogLen = doc.getOpLog().length
    const beforeCounter = doc.getCounter()

    assert.throws(() => doc.insert(0, "\uD83D"))
    assert.throws(() => doc.insert(5, "a\uDE00b"))
    assert.throws(() => doc.replace(0, 2, "\uD83D"))
    assert.throws(() => applyTextDiff(doc, "hello \uD83D"))
    assert.throws(() =>
      applyTextEdit(doc, "hello 😀\uDE00", {
        prevSelectionStart: 8,
        prevSelectionEnd: 8,
        inputType: "insertText",
      }),
    )

    // Zero mutation occurred; doc.save() / FugueDoc.load() continue working cleanly
    assert.equal(doc.toString(), "hello 😀")
    assert.equal(doc.getOpLog().length, beforeLogLen)
    assert.equal(doc.getCounter(), beforeCounter)
    assert.equal(FugueDoc.load(doc.save()).toString(), "hello 😀")

    // Same on SyncClient
    const client = new SyncClient({ roomId: "unicode-guard", replicaId: 10 })
    client.insert(0, "safe")
    assert.throws(() => client.insert(4, "\uD83D"))
    assert.throws(() => client.replace(0, 1, "\uDE00"))
    assert.throws(() => client.applyLocalText("safe\uD83D"))
    assert.throws(() =>
      client.applyTextEdit("safe\uDE00", {
        prevSelectionStart: 4,
        prevSelectionEnd: 4,
        inputType: "insertText",
      }),
    )
    assert.equal(client.getText(), "safe")
    const reloaded = SyncClient.load(client.save())
    assert.equal(reloaded.getText(), "safe")
  }
})

test("R2 acceptance: v3 compressed wire payloads at 250k scale, logical cap enforcement, partial-overlap reconnect, and stale-rollback ack-span detection", () => {
  // 1. 250,000-char paste + delete: every v3 wire message stays tiny & parses cleanly!
  {
    const replica = 1_234_567_890_123_456
    const n = 250_000
    const ops: FugueOp[] = new Array(n * 2)
    for (let i = 0; i < n; i++) {
      ops[i] = {
        tag: "insert",
        id: { replica, counter: i + 1 },
        parent: i === 0 ? { replica: 0, counter: 0 } : { replica, counter: i },
        side: "right",
        value: "a",
      }
    }
    for (let i = 0; i < n; i++) {
      ops[n + i] = { tag: "delete", target: { replica, counter: i + 1 } }
    }
    const packed = packLog(ops)
    const room = SyncRoom.fromPackedBatches([packed], {
      roomId: "r2-250k",
      maxNodes: 260_001, // ROOT + 250k tombstones + 10k live chars
      maxOpsPerMessage: 10_000,
    })

    // Fresh client handshake over real JSON round-trip
    const fresh = new SyncClient({ roomId: "r2-250k", replicaId: 2_000_000_000_000_001 })
    room.connect("fresh")
    const helloFresh = fresh.createHelloMessage()
    const hFresh = room.handleHello("fresh", JSON.parse(JSON.stringify(helloFresh)))
    assert.equal(hFresh.ok, true)
    if (!hFresh.ok) throw new Error("expected welcome")
    const welcomeJson = JSON.stringify(hFresh.welcome)
    assert.ok(
      Buffer.byteLength(welcomeJson, "utf8") < 270 * 1024,
      `250k fresh welcome should be < 270 KiB (was ${Buffer.byteLength(welcomeJson, "utf8")} B)`,
    )
    const parsedW = parseServerMessage(JSON.parse(welcomeJson), { maxOps: 600_000 })
    assert.notEqual(parsedW, null)
    assert.equal(fresh.onWelcome(parsedW as Extract<typeof parsedW, { type: "welcome" }>).mismatch, null)
    assert.equal(fresh.getText(), "")
    assert.equal(FugueDoc.treesEqual(fresh.getDoc(), room.getDoc()), true)

    // Returning client hello at 250k tombstones is < 200 bytes (down from 6.09 MiB in v0.2!)
    const helloRet = fresh.createHelloMessage()
    const helloRetJson = JSON.stringify(helloRet)
    assert.ok(
      Buffer.byteLength(helloRetJson, "utf8") < 200,
      `250k returning hello should be < 200 B (was ${Buffer.byteLength(helloRetJson, "utf8")} B)`,
    )
    assert.notEqual(parseClientMessage(JSON.parse(helloRetJson), { maxSyncStateEntries: 260_000 }), null)

    // 10,000-char live insert produces ONE tiny ack span (< 100 bytes!)
    const paste10k = fresh.insert(0, "b".repeat(10_000), 10_000)
    assert.equal(paste10k.chunks.length, 1)
    assert.equal(paste10k.chunks[0].length, 1)
    const ackRes = room.handleOps("fresh", JSON.parse(JSON.stringify(paste10k.chunks[0])))
    assert.equal(ackRes.ok, true)
    if (!ackRes.ok) throw new Error("expected ok")
    const ackJson = JSON.stringify(ackRes.ack)
    assert.ok(
      Buffer.byteLength(ackJson, "utf8") < 100,
      `10k paste ack should be < 100 B (was ${Buffer.byteLength(ackJson, "utf8")} B)`,
    )
    assert.notEqual(parseServerMessage(JSON.parse(ackJson)), null)
    fresh.onAck(ackRes.ack)
    assert.equal(fresh.hasUnsyncedOps(), false)

    // Rejected message at 260k cap compresses fullOps < 280 KiB (down from > 52 MiB!)
    const overCap = fresh.insert(0, "c".repeat(100), 10_000)
    const rejRes = room.handleOps("fresh", JSON.parse(JSON.stringify(overCap.chunks[0])))
    assert.equal(rejRes.ok, false)
    if (rejRes.ok || !rejRes.rejected) throw new Error("expected rejected")
    const rejJson = JSON.stringify(rejRes.rejected)
    assert.ok(
      Buffer.byteLength(rejJson, "utf8") < 280 * 1024,
      `250k rejected message should be < 280 KiB (was ${Buffer.byteLength(rejJson, "utf8")} B)`,
    )
    assert.notEqual(parseServerMessage(JSON.parse(rejJson), { maxOps: 600_000 }), null)
  }

  // 2. Logical capacity enforcement on compressed single-tuple wire ops
  {
    const room = new SyncRoom({ roomId: "r2-logical-cap", maxNodes: 5, maxOpsPerMessage: 5 })
    room.connect("c1")
    room.connect("c2")
    room.connect("c3")
    room.connect("c4")
    // 1 packed deleteRun of logical len 6 > maxOpsPerMessage=5 -> rejected!
    const overDel = room.handleOps("c1", [["d", 1, 1, 6, 1]])
    assert.equal(overDel.ok, false)
    if (!overDel.ok) assert.equal(overDel.rejected?.reason, "batch size limit (5 ops) exceeded")

    // 1 packed insertRun of logical len 6 > maxOpsPerMessage=5 -> rejected!
    const overIns = room.handleOps("c2", [["i", 1, 1, 0, 0, "r", "abcdef"]])
    assert.equal(overIns.ok, false)
    if (!overIns.ok) assert.equal(overIns.rejected?.reason, "batch size limit (5 ops) exceeded")

    // 1 packed insertRun of logical len 5 <= maxOpsPerMessage=5, but 1 (ROOT) + 5 = 6 > maxNodes=5 -> rejected!
    const overNodes = room.handleOps("c3", [["i", 1, 1, 0, 0, "r", "abcde"]])
    assert.equal(overNodes.ok, false)
    if (!overNodes.ok) assert.ok(overNodes.rejected?.reason.includes("document size limit"))
    assert.equal(room.getText(), "")

    // 1 packed insertRun of logical len 4 -> 1 + 4 = 5 <= maxNodes=5 -> accepted!
    const ok4 = room.handleOps("c4", [["i", 2, 1, 0, 0, "r", "abcd"]])
    assert.equal(ok4.ok, true)
    assert.equal(room.getText(), "abcd")
  }

  // 3. Partial-overlap reconnect: client pastes "ABCDE" offline while server already received "AB"
  //    (e.g., relayed from a sibling tab) -> reconnect delta exports ONLY "CDE" as ONE 3-char insertRun!
  {
    const room = new SyncRoom({ roomId: "r2-partial-overlap" })
    const alice = new SyncClient({ roomId: "r2-partial-overlap", replicaId: 77 })
    const edit = alice.insert(0, "ABCDE") // 5 ops: (77,1)..(77,5)

    // Server already received prefix "AB" (ops[0..1]) via another path
    room.connect("relay")
    const relayRes = room.handleOps("relay", encodePackedLog(packLog(edit.ops.slice(0, 2))))
    assert.equal(relayRes.ok, true)
    assert.equal(room.getText(), "AB")

    // Alice connects -> serverSyncState has { vv: { 77: 2 } } -> exportSpanDelta subtracts "AB"
    // and sends ONLY the missing suffix "CDE" as ONE single 3-char insertRun tuple!
    const w = connectClient(room, "a", alice)
    assert.equal(w.opsToSend.length, 1, "missing suffix 'CDE' should pack into 1 insertRun tuple")
    assert.equal(w.opsToSend[0][0], "i")
    assert.equal(w.opsToSend[0][2], 3, "suffix starts at counter 3")
    assert.equal(w.opsToSend[0][4], 2, "suffix attaches to parent counter 2")
    assert.equal(w.opsToSend[0][6], "CDE")

    deliverChunks(room, "a", alice, w.chunks)
    assert.equal(room.getText(), "ABCDE")
    assert.equal(alice.getText(), "ABCDE")
    assert.equal(FugueDoc.treesEqual(alice.getDoc(), room.getDoc()), true)
  }

  // 4. Stale-rollback O(log N) onAck span detection: catches a missing middle ID in BOTH
  //    insert spans and delete spans!
  {
    const room = new SyncRoom({ roomId: "r2-ack-span-gap" })
    const c = new SyncClient({ roomId: "r2-ack-span-gap", replicaId: 10 })
    connectClient(room, "c", c)
    // Seed 5 nodes on replica 50: counters 1, 2, 4, 5 (counter 3 is MISSING!)
    const peer = new FugueDoc(50)
    const pOps = peer.insert(0, "abcde")
    c.onRemoteOps(encodePackedLog(packLog([pOps[0], pOps[1]]))) // counters 1, 2
    // Inject 4, 5 attached to 2 directly via another replica? Easier: attach 1,2,4,5 directly to ROOT
    const c2 = new SyncClient({ roomId: "r2-ack-span-gap", replicaId: 11 })
    connectClient(room, "c2", c2)
    const rootChildren: FugueOp[] = [1, 2, 4, 5].map((counter) => ({
      tag: "insert",
      id: { replica: 60, counter },
      parent: { replica: 0, counter: 0 },
      side: "right",
      value: "x",
    }))
    c2.onRemoteOps(encodePackedLog(packLog(rootChildren)))

    // Ack claims insert span [60, 1, 5] (counters 1..5), but counter 3 is missing -> needsResync!
    const insGap = c2.onAck({ inserts: [[60, 1, 5]], deletes: [] })
    assert.equal(insGap.needsResync, true)
    assert.equal(c2.isAwaitingResync(), true)

    // Delete span gap: all 5 nodes exist, counters 1, 2, 4, 5 deleted, counter 3 STILL LIVE -> needsResync!
    const c3 = new SyncClient({ roomId: "r2-ack-span-gap", replicaId: 12 })
    connectClient(room, "c3", c3)
    const all5: FugueOp[] = [1, 2, 3, 4, 5].map((counter) => ({
      tag: "insert",
      id: { replica: 70, counter },
      parent: { replica: 0, counter: 0 },
      side: "right",
      value: "y",
    }))
    const del4: FugueOp[] = [1, 2, 4, 5].map((counter) => ({
      tag: "delete",
      target: { replica: 70, counter },
    }))
    c3.onRemoteOps(encodePackedLog(packLog([...all5, ...del4])))

    const delGap = c3.onAck({ inserts: [], deletes: [[70, 1, 5]] })
    assert.equal(delGap.needsResync, true)
    assert.equal(c3.isAwaitingResync(), true)

    // Exact match returns needsResync = false
    const c4 = new SyncClient({ roomId: "r2-ack-span-gap", replicaId: 13 })
    connectClient(room, "c4", c4)
    c4.onRemoteOps(encodePackedLog(packLog([...all5, ...del4, { tag: "delete", target: { replica: 70, counter: 3 } }])))
    assert.equal(c4.onAck({ inserts: [[70, 1, 5]], deletes: [[70, 1, 5]] }).needsResync, false)
    assert.equal(c4.isAwaitingResync(), false)
  }

  // 5. FugueDoc.getPackedOpLog() lazy cache stays exact across insert, delete, undo, redo, applyRemoteOps
  {
    const doc = new FugueDoc(99)
    assert.deepEqual(doc.getPackedOpLog(), [])
    doc.insert(0, "hello")
    assert.deepEqual(doc.getPackedOpLog(), packLog(doc.getOpLog()))
    doc.delete(2, 2)
    assert.deepEqual(doc.getPackedOpLog(), packLog(doc.getOpLog()))
    doc.undo()
    assert.deepEqual(doc.getPackedOpLog(), packLog(doc.getOpLog()))
    doc.redo()
    assert.deepEqual(doc.getPackedOpLog(), packLog(doc.getOpLog()))
    const peer = new FugueDoc(100)
    doc.applyPackedDelta(peer.exportPackedDelta(doc.getSyncState()))
    doc.applyRemoteOps(peer.insert(0, "world"))
    assert.deepEqual(doc.getPackedOpLog(), packLog(doc.getOpLog()))
  }
})

test("R2.1 review regressions: defensive cloning on getPackedOpLog/exportPackedDelta, strict fractional-ID rejection in SyncRoom, and real coalesced reconnect rejection at capacity", () => {
  // 1. P1: Mutating getPackedOpLog() or exportPackedDelta() MUST NOT corrupt cached state
  //    or cause permanent replica divergence ("abc" vs "aXc" with empty deltas both ways)!
  {
    const a = new FugueDoc(1)
    a.insert(0, "abc")

    // Mutate returned getPackedOpLog() array and inner insertRun values/id
    const packed = a.getPackedOpLog()
    assert.equal(packed.length, 1)
    assert.equal(packed[0].tag, "insertRun")
    if (packed[0].tag === "insertRun") {
      packed[0].values[1] = "X"
      packed[0].id.counter = 999
    }
    packed.push({ tag: "deleteRun", replica: 1, start: 1, len: 1, step: 1 })

    // Mutate returned exportPackedDelta() (100%-unknown fast path!)
    const emptyState = new FugueDoc(2).getSyncState()
    const delta1 = a.exportPackedDelta(emptyState)
    assert.equal(delta1.length, 1)
    if (delta1[0].tag === "insertRun") {
      assert.deepEqual(delta1[0].values, ["a", "b", "c"])
      delta1[0].values[1] = "Y"
    }
    delta1.pop()

    // Replica B syncing from A MUST still receive intact "abc" and converge bit-for-bit!
    const b = new FugueDoc(2)
    const deltaForB = a.exportPackedDelta(b.getSyncState())
    b.applyPackedDelta(deltaForB)
    assert.equal(a.toString(), "abc")
    assert.equal(b.toString(), "abc")
    assert.equal(FugueDoc.treesEqual(a, b), true)
    assert.deepEqual(a.exportDelta(b.getSyncState()), [])
    assert.deepEqual(b.exportDelta(a.getSyncState()), [])

    // Mutating SyncRoom.getPackedOpLog() MUST NOT corrupt subsequent fresh welcomes!
    const room = new SyncRoom({ roomId: "immutable-room-cache" })
    const writer = new SyncClient({ roomId: "immutable-room-cache", replicaId: 10 })
    connectClient(room, "w", writer)
    deliverChunks(room, "w", writer, writer.insert(0, "abc").chunks)

    const roomPacked = room.getPackedOpLog()
    if (roomPacked[0].tag === "insertRun") {
      roomPacked[0].values[1] = "Z"
    }
    roomPacked.length = 0

    const reader = new SyncClient({ roomId: "immutable-room-cache", replicaId: 11 })
    connectClient(room, "r", reader)
    assert.equal(reader.getText(), "abc")
    assert.equal(FugueDoc.treesEqual(reader.getDoc(), room.getDoc()), true)
  }

  // 2. P2: SyncRoom.fromPackedBatches, SyncRoom.fromOpBatches, and FugueDoc.applyPackedBatchChecked
  //    strictly reject fractional / NaN / Infinity IDs so welcome messages always pass parseServerMessage!
  {
    const badPackedCases: PackedOp[] = [
      {
        tag: "insertRun",
        id: { replica: 1.5, counter: 1 },
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["a"],
      },
      {
        tag: "insertRun",
        id: { replica: 1, counter: 1.5 },
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["a"],
      },
      {
        tag: "insertRun",
        id: { replica: 1, counter: 1 },
        parent: { replica: 1.5, counter: 1 },
        side: "right",
        values: ["a"],
      },
      {
        tag: "insertRun",
        id: { replica: Number.NaN, counter: 1 },
        parent: { replica: 0, counter: 0 },
        side: "right",
        values: ["a"],
      },
      {
        tag: "deleteRun",
        replica: 1.5,
        start: 1,
        len: 1,
        step: 1,
      },
      {
        tag: "deleteRun",
        replica: 1,
        start: 1.5,
        len: 1,
        step: 1,
      },
      {
        tag: "deleteRun",
        replica: 1,
        start: 1,
        len: 1.5,
        step: 1,
      },
      {
        tag: "deleteRun",
        replica: 1,
        start: 1,
        len: 1,
        step: 1.5,
      },
    ]

    for (const bad of badPackedCases) {
      assert.throws(() => SyncRoom.fromPackedBatches([[bad]], { roomId: "bad-frac" }))
      const doc = new FugueDoc(1)
      assert.equal(doc.applyPackedBatchChecked([bad]).ok, false)
    }

    const badOpCases: FugueOp[] = [
      {
        tag: "insert",
        id: { replica: 1.5, counter: 1 },
        parent: { replica: 0, counter: 0 },
        side: "right",
        value: "a",
      },
      {
        tag: "insert",
        id: { replica: 1, counter: 1.5 },
        parent: { replica: 0, counter: 0 },
        side: "right",
        value: "a",
      },
      { tag: "delete", target: { replica: 1.5, counter: 1 } },
      { tag: "delete", target: { replica: 1, counter: 1.5 } },
    ]
    for (const bad of badOpCases) {
      assert.throws(() => SyncRoom.fromOpBatches([[bad]], { roomId: "bad-op-frac" }))
    }
  }

  // 3. P2 runtime check: real coalesced multi-intent reconnect run ("A" + "BY" -> "ABY")
  //    at maxNodes = 3 rejects atomically as a single frame (room stays "", recovery is "ABY")!
  {
    const room = new SyncRoom({ roomId: "coalesced-cap", maxNodes: 3 }) // ROOT + 2 chars
    const client = new SyncClient({ roomId: "coalesced-cap", replicaId: 2 })
    client.insert(0, "A")
    client.insert(1, "BY")
    assert.equal(client.getText(), "ABY")

    const w = connectClient(room, "c1", client)
    assert.equal(w.chunks.length, 1, "two consecutive offline edits coalesce into 1 wire chunk")
    assert.equal(w.chunks[0].length, 1, "coalesced into 1 insertRun tuple")
    assert.equal(w.chunks[0][0][6], "ABY")

    const srv = room.handleOps("c1", w.chunks[0])
    assert.equal(srv.ok, false)
    assert.equal(room.getText(), "", "entire coalesced 3-char run must reject atomically at maxNodes=3")
    if (!srv.ok && srv.rejected) {
      const rb = client.onRejected(srv.rejected)
      assert.equal(rb.rejectedText, "ABY")
      assert.equal(client.getRejectedRecoveryText(), "ABY")
    }
  }
})

test("Fragmented undo preserves delete order and does not resurrect peer deletions", () => {
  const n = 512
  const a = new FugueDoc(1)
  a.insert(0, "ab".repeat(n))
  a.applyRemoteOps(
    Array.from({ length: n }, (_, i) => ({
      tag: "delete" as const,
      target: { replica: 1, counter: 2 * i + 1 },
    })),
  )
  const before = FugueDoc.load(a.save(), 2)
  const deletes = a.undo()
  assert.equal(deletes.length, n)
  assert.equal(a.toString(), "")
  before.applyRemoteOps(deletes)
  assert.ok(FugueDoc.treesEqual(a, before))
  a.redo()
  assert.equal(a.toString(), "b".repeat(n))
})

test("Reconnecting with many offline replacements preserves each atomic group", () => {
  const opts = { roomId: "offline", maxOpsPerMessage: 100 }
  const client = new SyncClient({ ...opts, replicaId: 2 })
  const room = new SyncRoom(opts)
  client.insert(0, "a")
  for (let i = 0; i < 256; i++) client.replace(0, 1, i % 2 ? "a" : "b")
  const { chunks } = connectClient(room, "c", client)
  assert.equal(chunks.length, 257)
  assert.equal(wirePackedLogLogicalLen(chunks[0]), 1)
  for (const chunk of chunks.slice(1)) assert.equal(wirePackedLogLogicalLen(chunk), 2)
  deliverChunks(room, "c", client, chunks)
  assert.equal(client.getUnackedLogicalCount(), 0)
  assert.ok(FugueDoc.treesEqual(client.getDoc(), room.getDoc()))
})

test("R4 SyncClient & SyncRoom: span-native 250k lifecycle, save/load, transactional handleOpsAsync failure, and span-native recovery", async () => {
  const N = 250_000
  const room = new SyncRoom({
    roomId: "r4-250k",
    maxNodes: 300_000,
    maxOpsPerMessage: 300_000,
  })
  const c1 = new SyncClient({ roomId: "r4-250k", replicaId: 1001 })
  connectClient(room, "s1", c1)

  // 1. Insert 250k chars, send via handleOpsAsync (test rollback on persist failure first!)
  const ins = c1.insert(0, "a".repeat(N), N)
  assert.equal(c1.getDoc().spanCount, 2)
  assert.equal(c1.getUnackedLogicalCount(), N)
  assert.equal(c1.getUnsyncedPackedOps().length, 25)

  const failRes = await room.handleOpsAsync("s1", ins.chunks[0], async () => {
    throw new Error("simulated SQLite write error")
  })
  assert.equal(failRes.ok, false)
  assert.equal(room.getNodeCount(), 1, "failed persistBatch must leave SyncRoom span tree untouched")

  // 2. Retry persist -> succeeds, commits staged spans in O(1), acks in O(log S)
  let persistedCount = 0
  const okRes = await room.handleOpsAsync("s1", ins.chunks[0], async (ops) => {
    persistedCount += ops.length
  })
  assert.equal(okRes.ok, true)
  assert.equal(persistedCount, 25)
  assert.equal(room.getNodeCount(), N + 1)
  assert.ok(room.getDoc().spanCount <= 30, `expected <= 30 spans on room, got ${room.getDoc().spanCount}`)
  if (okRes.ok) {
    const ackRes = c1.onAck(okRes.ack)
    assert.equal(ackRes.needsResync, false)
  }
  assert.equal(c1.getUnackedLogicalCount(), 0)

  // 3. Delete all 250k chars -> single whole-span delete, persist, ack, save/load round-trip
  const del = c1.delete(0, N, N)
  const delRes = await room.handleOpsAsync("s1", del.chunks[0], async () => {})
  assert.equal(delRes.ok, true)
  if (delRes.ok) {
    assert.equal(c1.onAck(delRes.ack).needsResync, false)
  }
  assert.equal(room.getText(), "")
  assert.ok(room.getDoc().spanCount <= 30)

  // 4. Snapshot save/load stays compact and fast at 250k paste + delete
  const saved = c1.save()
  assert.ok(Buffer.byteLength(saved, "utf8") < 300 * 1024, "250k paste+delete snapshot < 300 KiB")
  const reloaded = SyncClient.load(saved, { replicaId: 1002 })
  assert.equal(reloaded.getText(), "")
  assert.equal(reloaded.getNodeCount(), N + 1)
  assert.equal(FugueDoc.treesEqual(reloaded.getDoc(), room.getDoc()), true)

  // 5. Offline unacked draft rejected on capacity -> span-native visible recovery text
  const smallRoom = new SyncRoom({ roomId: "r4-cap", maxNodes: 5 })
  const c2 = new SyncClient({ roomId: "r4-cap", replicaId: 2001 })
  connectClient(smallRoom, "s2", c2)
  deliverChunks(smallRoom, "s2", c2, c2.insert(0, "ab").chunks)
  c2.onDisconnect()
  c2.insert(1, "XYZ") // local text "aXYZb"
  c2.delete(2, 1) // delete 'Y' -> local text "aXZb", visible unacked text should be "XZ"!
  const w = connectClient(smallRoom, "s2", c2)
  const rej = smallRoom.handleOps("s2", w.chunks[0])
  assert.equal(rej.ok, false)
  if (!rej.ok && rej.rejected) {
    const rb = c2.onRejected(rej.rejected)
    assert.equal(rb.rejectedText, "XZ", "span-native recovery must exclude locally deleted unacked chars")
    assert.equal(rb.restoredText, "ab")
  }
})

test("A staged batch cannot overwrite a local edit or expose the live tree", () => {
  const a = new FugueDoc(1)
  const b = new FugueDoc(2)
  b.insert(0, "B")
  const stage = a.stagePackedBatchChecked(b.getPackedOpLog())
  a.insert(0, "A")
  assert.equal(a.commitStagedPackedBatch(stage), false)
  assert.equal(a.toString(), "A")
  assert.equal(a.nodeCount, a.getTree().length)
  assert.ok(FugueDoc.treesEqual(a, FugueDoc.load(a.save())))

  const next = a.stagePackedBatchChecked(b.getPackedOpLog())
  assert.ok(!("baseSpans" in next) && !("nextSpans" in next))
  next.appliedPacked.pop()
  assert.equal(a.commitStagedPackedBatch(next), true)
  assert.equal(a.toString(), "AB")
  assert.ok(FugueDoc.treesEqual(a, FugueDoc.load(a.save())))
})

test("Async room writes preserve intervening edits and isolate the persistence callback", async () => {
  for (const action of ["consume", "edit", "mutate"]) {
    const opts = { roomId: "stage" }
    const room = new SyncRoom(opts)
    room.connect("w")
    const ops: WirePackedOp[] = [["i", 2, 1, 0, 0, "r", "abc"]]
    const result = await room.handleOpsAsync("w", ops, async (batch) => {
      const first = batch[0]
      assert.equal(first.tag, "insertRun")
      if (action === "consume") batch.shift()
      if (action === "mutate") first.values[1] = "X"
      if (action === "edit") room.getDoc().insert(0, "A")
    })
    assert.ok(result.ok)
    assert.deepEqual(result.broadcast?.ops, ops)
    const reader = new SyncClient(opts)
    connectClient(room, "r", reader)
    assert.equal(room.getText(), action === "edit" ? "Aabc" : "abc")
    assert.ok(FugueDoc.treesEqual(room.getDoc(), reader.getDoc()))
    assert.equal(room.getNodeCount(), room.getDoc().getTree().length)
  }
})

test("An empty delivery retries children after checked parent integration", () => {
  const peer = new FugueDoc(1)
  peer.insert(0, "AB")
  const [a, b] = peer.getPackedOpLog(1)
  for (const packed of [true, false]) {
    const doc = new FugueDoc(2)
    assert.equal(doc.applyPackedDelta([b]).pending, 1)
    assert.ok(doc.applyPackedBatchChecked([a]).ok)
    const flush = packed ? doc.applyPackedDelta([]) : doc.applyRemoteOps([])
    assert.deepEqual(flush, { applied: 1, pending: 0 })
    assert.equal(doc.toString(), "AB")
  }
})

test("Fractional local edits fail before changing the span tree, history or undo stack", () => {
  for (const edit of [
    (doc: FugueDoc) => doc.insert(1.5, "X"),
    (doc: FugueDoc) => doc.delete(0.5, 1),
    (doc: FugueDoc) => doc.delete(0, 1.5),
    (doc: FugueDoc) => doc.replace(1, 1.5, "X"),
  ]) {
    const doc = new FugueDoc(1)
    doc.insert(0, "abc", false)
    const snapshot = doc.save()
    assert.throws(() => edit(doc))
    assert.equal(doc.save(), snapshot)
    assert.equal(doc.toString(), "abc")
    assert.equal(doc.canUndo(), false)
  }
})

test("Client restores each unacked ID once and isolates inspection results", () => {
  const { ops } = new SyncClient({ roomId: "r", replicaId: 1 }).insert(0, "abc")
  const a = new SyncClient({ roomId: "r", replicaId: 2, unsyncedOps: [...ops, ...ops] })
  const saved = JSON.parse(a.save())
  saved.causalLog.push(...saved.causalLog)
  const b = SyncClient.load(JSON.stringify(saved))
  for (const c of [a, b]) {
    assert.equal(c.getUnackedLogicalCount(), 3)
    assert.deepEqual(c.getUnsyncedOps(), ops)
    const [first] = c.getUnsyncedOps()
    assert.equal(first.tag, "insert")
    first.id.counter = 11
    assert.deepEqual(c.resetForRoom("s").discardedOps, ops)
  }
})
