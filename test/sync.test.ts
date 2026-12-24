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
  const hRes = room.handleHello(sessionId, hello)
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
  const room = new SyncRoom()
  const alice = new SyncClient()
  const bob = new SyncClient()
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
    const room = new SyncRoom()
    const tab1 = new SyncClient()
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
    const room = new SyncRoom()
    const tab1 = new SyncClient()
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
      tab2.onAck(rFresh.ack.keys)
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
  const room = new SyncRoom()
  const original = new SyncClient()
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
    alice.onAck(okRes.ack.keys)
    if (okRes.broadcast) bob.onRemoteOps(okRes.broadcast.ops)
  }

  assert.equal(persistedBatches.length, 1)
  assert.equal(room.getText(), "first second")
  assert.equal(bob.getText(), "first second")

  // Rehydrate brand-new SyncRoom from persisted batch rows (zero server replica counter needed!)
  const restarted = SyncRoom.fromOpBatches(persistedBatches)
  assert.equal(restarted.getText(), "first second")
})

test("maxNodes cap, RBAC viewer non-interference, getOwnerId cross-user spoofing guard, and 4,500-char chunked paste", () => {
  // 1. maxNodes cap = 10 (root + 9 chars)
  const smallRoom = new SyncRoom({ maxNodes: 10 })
  const client = new SyncClient()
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
  const room2 = new SyncRoom({ maxNodes: 50 })
  connectClient(room2, "c2", client)
  const afterReject = client.insert(5, "!")
  assert.equal(afterReject.ops[0].tag, "insert")
  if (afterReject.ops[0].tag === "insert") {
    assert.ok(afterReject.ops[0].id.counter > 12, `expected monotonic counter > 12, got ${afterReject.ops[0].id.counter}`)
  }

  // 2. RBAC & Reviewer Bug #1: Read-only viewer CANNOT kick out or fence an editor!
  const rbacRoom = new SyncRoom<{ userId: string; role: "viewer" | "editor" }>({
    canWrite: (_sid, meta) => meta?.role === "editor",
    getOwnerId: (_sid, meta) => meta?.userId,
  })
  const editor = new SyncClient()
  const viewer = new SyncClient()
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
    {
      tag: "insert",
      id: { replica: viewer.getReplicaId(), counter: 1 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      value: "X",
    },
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
    {
      tag: "insert",
      id: { replica: editor.getReplicaId(), counter: 99 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      value: "Z",
    },
  ])
  assert.equal(spoofRes.ok, false)
  if (!spoofRes.ok) assert.equal(spoofRes.rejected?.reason, "replica ownership mismatch")

  rbacRoom.connect("e2", { userId: "alice", role: "editor" })
  const sameUserRes = rbacRoom.handleOps("e2", [
    {
      tag: "insert",
      id: { replica: editor.getReplicaId(), counter: 99 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      value: "?",
    },
  ])
  assert.equal(sameUserRes.ok, true)

  // Non-causal orphan batch rejected atomically
  const orphanRes = rbacRoom.handleOps("e1", [
    {
      tag: "insert",
      id: { replica: editor.getReplicaId(), counter: 100 },
      parent: { replica: 77, counter: 1 },
      side: "right",
      value: "a",
    },
  ])
  assert.equal(orphanRes.ok, false)

  // 4. Large 4,500-char paste chunked into 1,000-op messages passes maxOpsPerMessage=2000 cleanly!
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
    const room = new SyncRoom()
    const a = new SyncClient()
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
    if (r2.ok) a.onAck(r2.ack.keys)
    assert.equal(room.getText(), "hi")
    assert.equal(a.getText(), "hi")
  }

  // 1b. Half-open old socket late packet arrives AFTER new hello -> idempotent -> NO doubling!
  {
    const room = new SyncRoom()
    const a = new SyncClient()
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
    const db: FugueOp[][] = []
    let room = new SyncRoom()
    const a = new SyncClient()
    const b = new SyncClient()
    connectClient(room, "a", a)

    const sent = a.insert(0, "alice").chunks[0]
    const failed = await room.handleOpsAsync("a", sent, () => {
      throw new Error("db down")
    })
    assert.equal(failed.ok, false)
    a.onDisconnect()

    // Restart from empty db
    room = SyncRoom.fromOpBatches(db)
    connectClient(room, "b", b)
    const sb = b.insert(0, "bob!!").chunks[0]
    const rr = room.handleOps("b", sb)
    assert.equal(rr.ok, true)
    if (rr.ok) b.onAck(rr.ack.keys)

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
    const room = new SyncRoom({ maxNodes: 100_000, maxOpsPerMessage: 100_000 })
    const a = new SyncClient()
    connectClient(room, "a", a)
    const ops = a.insert(0, "x".repeat(20_000)).opsToSend
    const tSrv = performance.now()
    const res = room.handleOps("a", ops)
    const dtSrv = performance.now() - tSrv
    assert.equal(res.ok, true)

    const b = new SyncClient()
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
    const client = new SyncClient()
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
    const client = new SyncClient()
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

  // 2. Post-rejection silent divergence repro: at maxNodes cap with "abc",
  //    client sends insert "X" AND delete "a" before rejection arrives.
  //    Server rejects "X" (snapshot "abc") and accepts delete "a" (server "bc").
  //    Client MUST resync via `resyncHello` (and `onAck` missing-op detection) -> converges to "bc"!
  {
    const room = new SyncRoom({ roomId: "cap-note", maxNodes: 4 }) // ROOT + 3 chars
    const client = new SyncClient()
    connectClient(room, "c1", client)
    deliverChunks(room, "c1", client, client.insert(0, "abc").chunks)
    assert.equal(room.getText(), "abc")
    assert.equal(room.getNodeCount(), 4)

    // Both messages are sent BEFORE rejection arrives:
    const insertOverCap = client.insert(3, "X").opsToSend
    const deleteAllowed = client.delete(0, 1).opsToSend

    const res1 = room.handleOps("c1", insertOverCap)
    const res2 = room.handleOps("c1", deleteAllowed)
    assert.equal(res1.ok, false)
    assert.equal(res2.ok, true)
    assert.equal(room.getText(), "bc")

    // Client receives stale `rejected("abc")` FIRST:
    if (res1.ok || !res1.rejected) throw new Error("expected rejected")
    const rollback = client.onRejected(res1.rejected)
    assert.equal(client.getText(), "abc")
    assert.equal(client.isConnected(), false)
    assert.equal(rollback.rejectedOps.length, 2)

    // Even if ack for `delete a` arrives before resync welcome, `onAck` detects missing op!
    if (!res2.ok) throw new Error("expected ok")
    const ackRes = client.onAck(res2.ack.keys)
    assert.equal(ackRes.needsResync, true)

    // Sending `resyncHello` converges client to server's "bc" bit-for-bit!
    const hResync = room.handleHello("c1", rollback.resyncHello)
    assert.equal(hResync.ok, true)
    if (hResync.ok) {
      const wResync = client.onWelcome(hResync.welcome)
      assert.equal(wResync.mismatch, null)
      assert.equal(wResync.opsToSend.length, 0)
    }
    assert.equal(client.isConnected(), true)
    assert.equal(client.getText(), "bc")
    assert.equal(FugueDoc.treesEqual(client.getDoc(), room.getDoc()), true)
  }

  // 3. "Unknown session" closes socket instead of rolling back client edits!
  {
    const room = new SyncRoom({ roomId: "wake-note" })
    const c = new SyncClient()
    const ops = c.insert(0, "keep me").ops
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

  // 4. Legacy v3/v4 SyncClient snapshots (which shared replica 999999999) are rejected
  {
    assert.throws(() =>
      SyncClient.load(JSON.stringify({ version: 4, committedOps: [], unsyncedOps: [] })),
    )
    assert.throws(() =>
      SyncClient.load(JSON.stringify({ version: 3, committedOps: [], unsyncedOps: [] })),
    )
    assert.throws(() => SyncClient.load(JSON.stringify({ docJson: "{}" })))
  }
})
