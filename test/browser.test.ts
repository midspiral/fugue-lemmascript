/**
 * Node-runnable unit tests for `fugue-lemmascript/browser` (`src/browser.ts`):
 *   - `StorageSyncPersistence` latched quota warning (does NOT re-pop after dismissal)
 *   - `StorageSyncPersistence` CRDT op-union across multiple closed offline tabs (restores ALL drafts!)
 *   - `StorageSyncPersistence` fast incremental draft saves at 20,000 chars (never re-parses committed blob)
 *   - `WebSocketSyncDriver` chunked flush, `1011` save-failure recovery + exponential backoff, `goOffline`/`goOnline`
 */

import { test } from "node:test"
import assert from "node:assert/strict"
import { FugueDoc, SyncClient, SyncRoom, parseClientMessage } from "../src/index"
import {
  StorageSyncPersistence,
  WebSocketSyncDriver,
  type StorageLike,
  type WebSocketLike,
} from "../src/browser"

test("StorageSyncPersistence latches dismissed storage-full warning until a save succeeds", () => {
  let shouldThrow = false
  const map = new Map<string, string>()
  const storage: StorageLike = {
    getItem: (k) => map.get(k) ?? null,
    setItem: (k, v) => {
      if (shouldThrow) throw new Error("QuotaExceededError")
      map.set(k, v)
    },
    removeItem: (k) => {
      map.delete(k)
    },
  }

  const persistence = new StorageSyncPersistence(storage, "doc:1")
  const events: boolean[] = []
  persistence.subscribeWarning((v) => events.push(v))

  const client = new SyncClient()
  client.insert(0, "hello")
  assert.equal(persistence.save(client), true)
  assert.equal(persistence.isWarningVisible(), false)

  // Storage fills up -> warning shows
  shouldThrow = true
  client.insert(5, "!")
  assert.equal(persistence.save(client), false)
  assert.equal(persistence.isStorageFull(), true)
  assert.equal(persistence.isWarningVisible(), true)

  // User dismisses warning -> subsequent failed saves do NOT re-pop warning!
  persistence.dismissWarning()
  assert.equal(persistence.isWarningVisible(), false)
  client.insert(6, "?")
  assert.equal(persistence.save(client), false)
  assert.equal(persistence.isWarningVisible(), false)

  // Storage frees up & succeeds -> latch resets, so a future failure warns again once
  shouldThrow = false
  assert.equal(persistence.save(client), true)
  assert.equal(persistence.isStorageFull(), false)
  shouldThrow = true
  assert.equal(persistence.save(client), false)
  assert.equal(persistence.isWarningVisible(), true)
  assert.deepEqual(events, [true, false, true])
})

test("StorageSyncPersistence unions drafts from multiple closed offline tabs & skips 20k committed blob on local saves", () => {
  const m = new Map<string, string>()
  let baseReads = 0
  let baseWrites = 0
  const ls: StorageLike = {
    getItem: (k) => {
      if (k === "note:perf") baseReads += 1
      return m.get(k) ?? null
    },
    setItem: (k, v) => {
      if (k === "note:perf") baseWrites += 1
      m.set(k, v)
    },
    removeItem: (k) => {
      m.delete(k)
    },
  }

  // 1. Two independent offline tabs close -> reopening restores BOTH drafts (never hides older draft!)
  const pa = new StorageSyncPersistence(ls, "note:multi")
  const a = new SyncClient()
  a.insert(0, "alpha")
  pa.save(a)

  const pb = new StorageSyncPersistence(ls, "note:multi")
  const b = new SyncClient()
  b.insert(0, "beta")
  pb.save(b)

  const pc = new StorageSyncPersistence(ls, "note:multi")
  const loaded = pc.load()!
  assert.ok(
    loaded.getText() === "alphabeta" || loaded.getText() === "betaalpha",
    `expected union of both closed offline drafts, got ${JSON.stringify(loaded.getText())}`,
  )

  // Syncing the merged client to a room commits both and prunes BOTH old draft keys!
  const room = new SyncRoom()
  room.connect("c")
  const h = room.handleHello("c", loaded.createHelloMessage())
  assert.equal(h.ok, true)
  if (h.ok) {
    const w = loaded.onWelcome(h.welcome)
    const r = room.handleOps("c", w.opsToSend)
    assert.equal(r.ok, true)
    if (r.ok) loaded.onAck(r.ack.keys)
  }
  pc.save(loaded)
  assert.deepEqual(pc.listDraftIds(), [])
  assert.equal(room.getText(), loaded.getText())

  // 2. 20,000-char local keystroke save NEVER reads or rewrites the 20k committed blob (< 2ms!)
  const roomBig = new SyncRoom({ maxNodes: 100_000, maxOpsPerMessage: 100_000 })
  const big = new SyncClient()
  roomBig.connect("big")
  const hb = roomBig.handleHello("big", big.createHelloMessage())
  if (!hb.ok) throw new Error(hb.reason)
  big.onWelcome(hb.welcome)
  const ins20k = big.insert(0, "x".repeat(20_000))
  const rb = roomBig.handleOps("big", ins20k.opsToSend)
  if (!rb.ok) throw new Error("failed")
  big.onAck(rb.ack.keys)

  const pBig = new StorageSyncPersistence(ls, "note:perf")
  pBig.save(big) // initial committed write
  baseReads = 0
  baseWrites = 0

  big.insert(20_000, "!")
  const t0 = performance.now()
  pBig.save(big)
  const dt = performance.now() - t0
  assert.equal(baseReads, 0, "local keystroke save must not re-read 20k committed blob")
  assert.equal(baseWrites, 0, "local keystroke save must not rewrite 20k committed blob")
  assert.ok(dt < 10, `local keystroke save at 20k chars took ${dt.toFixed(2)}ms`)
})

test("WebSocketSyncDriver chunks large pastes, reconnects after 1011 save failure, and supports goOffline/goOnline", async () => {
  const room = new SyncRoom({ maxOpsPerMessage: 2000, maxNodes: 20_000 })
  let sessionCounter = 0
  let failNextWrite = false
  let activeSockets: MockSocket[] = []

  class MockSocket implements WebSocketLike {
    readyState = 0
    readonly sessionId = `s${++sessionCounter}`
    private listeners = new Map<string, Array<(ev: unknown) => void>>()

    constructor() {
      activeSockets.push(this)
      room.connect(this.sessionId)
      queueMicrotask(() => {
        if (this.readyState !== 0) return
        this.readyState = 1
        this.emit("open", {})
      })
    }

    addEventListener(type: string, listener: (ev: unknown) => void): void {
      const arr = this.listeners.get(type) ?? []
      arr.push(listener)
      this.listeners.set(type, arr)
    }

    private emit(type: string, ev: unknown): void {
      for (const fn of this.listeners.get(type) ?? []) fn(ev)
    }

    send(data: string): void {
      if (this.readyState !== 1) return
      const msg = parseClientMessage(JSON.parse(data))
      if (!msg) return
      if (msg.type === "hello") {
        void room.handleHelloAsync(this.sessionId, msg).then((res) => {
          if (res.ok && this.readyState === 1) {
            this.emit("message", { data: JSON.stringify(res.welcome) })
          }
        })
        return
      }
      if (msg.type === "ops") {
        void room
          .handleOpsAsync(this.sessionId, msg.ops, async () => {
            if (failNextWrite) {
              failNextWrite = false
              throw new Error("disk full")
            }
          })
          .then((res) => {
            if (res.ok) {
              this.emit("message", { data: JSON.stringify(res.ack) })
              if (res.broadcast) {
                for (const s of activeSockets) {
                  if (s !== this && s.readyState === 1) {
                    s.emit("message", { data: JSON.stringify(res.broadcast) })
                  }
                }
              }
            } else if (res.shouldCloseSocket) {
              this.close(1011, "save failed")
            } else if (res.rejected) {
              this.emit("message", { data: JSON.stringify(res.rejected) })
            }
          })
      }
    }

    close(code?: number, _reason?: string): void {
      if (this.readyState === 3) return
      this.readyState = 3
      room.disconnect(this.sessionId)
      activeSockets = activeSockets.filter((s) => s !== this)
      this.emit("close", { code: code ?? 1000 })
    }
  }

  const client = new SyncClient()
  const driver = new WebSocketSyncDriver(client, {
    url: "ws://mock",
    chunkSize: 1000,
    reconnectBaseMs: 10,
    reconnectMaxMs: 30,
    createSocket: () => new MockSocket(),
  })

  driver.connect()
  await new Promise((r) => setTimeout(r, 25))
  assert.equal(driver.getStatus(), "connected")

  // 1. 4,500-char paste sent in 5 chunks of <= 1,000 ops
  const paste = "z".repeat(4500)
  const pasteRes = client.insert(0, paste)
  driver.sendChunks(pasteRes.chunks)
  await new Promise((r) => setTimeout(r, 30))
  assert.equal(room.getText(), paste)
  assert.equal(client.hasUnsyncedOps(), false)

  // 2. Server save failure -> closes socket 1011 -> driver reconnects and resends automatically!
  failNextWrite = true
  const e1 = client.insert(4500, "ABC")
  driver.sendChunks(e1.chunks)
  await new Promise((r) => setTimeout(r, 60))
  assert.equal(driver.getStatus(), "connected")
  assert.equal(room.getText(), `${paste}ABC`)
  assert.equal(client.hasUnsyncedOps(), false)

  // 3. Manual goOffline -> edits queued -> goOnline syncs cleanly
  driver.goOffline()
  assert.equal(driver.getStatus(), "offline")
  client.insert(4503, "DEF")
  assert.equal(room.getText(), `${paste}ABC`)
  driver.goOnline()
  await new Promise((r) => setTimeout(r, 40))
  assert.equal(driver.getStatus(), "connected")
  assert.equal(room.getText(), `${paste}ABCDEF`)

  driver.destroy()
})

test("WebSocketSyncDriver backs off exponentially on repeated 1011 storage outages instead of hammering", async () => {
  const room = new SyncRoom()
  let sessionSeq = 0
  const connectTimes: number[] = []

  class FailingStorageSocket implements WebSocketLike {
    readyState = 0
    readonly sid = `o${++sessionSeq}`
    private listeners = new Map<string, Array<(ev: unknown) => void>>()

    constructor() {
      connectTimes.push(performance.now())
      room.connect(this.sid)
      queueMicrotask(() => {
        if (this.readyState !== 0) return
        this.readyState = 1
        this.emit("open", {})
      })
    }

    addEventListener(type: string, fn: (ev: unknown) => void): void {
      const arr = this.listeners.get(type) ?? []
      arr.push(fn)
      this.listeners.set(type, arr)
    }

    private emit(type: string, ev: unknown): void {
      for (const fn of this.listeners.get(type) ?? []) fn(ev)
    }

    send(data: string): void {
      const msg = parseClientMessage(JSON.parse(data))
      if (!msg) return
      if (msg.type === "hello") {
        const res = room.handleHello(this.sid, msg)
        if (res.ok) {
          queueMicrotask(() => this.emit("message", { data: JSON.stringify(res.welcome) }))
        }
      } else if (msg.type === "ops") {
        queueMicrotask(() => this.close(1011, "save failed"))
      }
    }

    close(code?: number, _reason?: string): void {
      if (this.readyState === 3) return
      this.readyState = 3
      room.disconnect(this.sid)
      this.emit("close", { code: code ?? 1000 })
    }
  }

  const client = new SyncClient()
  client.insert(0, "pending")
  const driver = new WebSocketSyncDriver(client, {
    url: "ws://outage",
    reconnectBaseMs: 30,
    reconnectMaxMs: 240,
    createSocket: () => new FailingStorageSocket(),
  })

  driver.connect()
  await new Promise((r) => setTimeout(r, 260))
  driver.destroy()

  assert.ok(
    connectTimes.length >= 3 && connectTimes.length <= 5,
    `Expected exponential backoff (3..5 connects in 260ms), got ${connectTimes.length}`,
  )
  const gap1 = connectTimes[1] - connectTimes[0]
  const gapLast = connectTimes[connectTimes.length - 1] - connectTimes[connectTimes.length - 2]
  assert.ok(gapLast > gap1 * 1.4, `Expected backoff gap to grow (${gap1.toFixed(1)}ms -> ${gapLast.toFixed(1)}ms)`)
})

test("Review Round 3 browser fixes: rejected draft cleanup across reloads, userId scoping, draft-first quota save on 40k note, v3/v4 drop, and post-rejection driver resync", async () => {
  // 1. Rejected older draft is deleted on rejection and NEVER resurrects across 3 reloads!
  {
    const map = new Map<string, string>()
    const storage: StorageLike = {
      getItem: (k) => map.get(k) ?? null,
      setItem: (k, v) => {
        map.set(k, v)
      },
      removeItem: (k) => {
        map.delete(k)
      },
    }

    const room = new SyncRoom({ roomId: "reject-note", maxNodes: 5 }) // ROOT + 4 chars
    room.connect("seed")
    const seed = new SyncClient()
    room.handleOps("seed", seed.insert(0, "ab").ops)
    room.disconnect("seed")

    // Tab A writes an oversized offline draft ("12345" -> 7 nodes > maxNodes 5) and closes
    const pA = new StorageSyncPersistence(storage, "note:rej", { roomId: "reject-note" })
    const tabA = new SyncClient([], [], { roomId: "reject-note" })
    tabA.insert(0, "12345")
    pA.save(tabA)
    assert.equal(pA.listDraftIds().length, 1)

    // Tab B loads Tab A's draft, syncs, server rejects it -> MUST delete Tab A's draft too!
    const pB = new StorageSyncPersistence(storage, "note:rej", { roomId: "reject-note" })
    const tabB = pB.load()!
    assert.equal(tabB.getText(), "12345")
    room.connect("b")
    const hb = room.handleHello("b", tabB.createHelloMessage())
    assert.equal(hb.ok, true)
    if (hb.ok) {
      const wb = tabB.onWelcome(hb.welcome)
      const rb = room.handleOps("b", wb.opsToSend)
      assert.equal(rb.ok, false)
      if (!rb.ok && rb.rejected) {
        const rr = tabB.onRejected(rb.rejected)
        pB.save(tabB, { forceCommitted: true, rejectedOps: rr.rejectedOps })
      }
    }
    assert.deepEqual(pB.listDraftIds(), [])

    // Reload 3 times -> old rejected draft NEVER comes back, and new valid edits succeed!
    for (let i = 0; i < 3; i++) {
      const pR = new StorageSyncPersistence(storage, "note:rej", { roomId: "reject-note" })
      const loaded = pR.load()!
      assert.equal(loaded.getText(), i === 0 ? "ab" : "ab!")
      assert.equal(loaded.hasUnsyncedOps(), false)
      if (i === 0) {
        room.connect("r0")
        const h = room.handleHello("r0", loaded.createHelloMessage())
        if (h.ok) loaded.onWelcome(h.welcome)
        const ed = loaded.insert(2, "!")
        const r = room.handleOps("r0", ed.opsToSend)
        assert.equal(r.ok, true)
        if (r.ok) loaded.onAck(r.ack.keys)
        pR.save(loaded)
        room.disconnect("r0")
      }
    }
    assert.equal(room.getText(), "ab!")
  }

  // 2. userId scoping keeps Alice's and Bob's offline drafts completely isolated on shared storage
  {
    const map = new Map<string, string>()
    const storage: StorageLike = {
      getItem: (k) => map.get(k) ?? null,
      setItem: (k, v) => {
        map.set(k, v)
      },
      removeItem: (k) => {
        map.delete(k)
      },
    }
    const pAlice = new StorageSyncPersistence(storage, "note:shared", { userId: "alice" })
    const alice = new SyncClient()
    alice.insert(0, "alice-secret")
    pAlice.save(alice)

    const pBob = new StorageSyncPersistence(storage, "note:shared", { userId: "bob" })
    assert.equal(pBob.load(), null, "Bob must never inherit Alice's offline draft")
    const bob = new SyncClient()
    bob.insert(0, "bob-draft")
    pBob.save(bob)

    assert.equal(new StorageSyncPersistence(storage, "note:shared", { userId: "alice" }).load()?.getText(), "alice-secret")
    assert.equal(new StorageSyncPersistence(storage, "note:shared", { userId: "bob" }).load()?.getText(), "bob-draft")
  }

  // 3. Large 40k-char note exceeds 5M-char storage quota -> small offline draft STILL saves & recovers!
  {
    const QUOTA_CHARS = 5_000_000
    const map = new Map<string, string>()
    const totalChars = () => {
      let sum = 0
      for (const [k, v] of map) sum += k.length + v.length
      return sum
    }
    const quotaStorage: StorageLike = {
      getItem: (k) => map.get(k) ?? null,
      setItem: (k, v) => {
        const prev = map.has(k) ? k.length + map.get(k)!.length : 0
        if (totalChars() - prev + k.length + v.length > QUOTA_CHARS) {
          throw new Error("QuotaExceededError")
        }
        map.set(k, v)
      },
      removeItem: (k) => {
        map.delete(k)
      },
    }

    const room = new SyncRoom({ roomId: "big-40k", maxNodes: 100_000, maxOpsPerMessage: 100_000 })
    const big = new SyncClient()
    room.connect("s1")
    const h1 = room.handleHello("s1", big.createHelloMessage())
    if (!h1.ok) throw new Error(h1.reason)
    big.onWelcome(h1.welcome)
    const baseOps = big.insert(0, "x".repeat(40_000)).opsToSend
    const r1 = room.handleOps("s1", baseOps)
    assert.equal(r1.ok, true)
    if (r1.ok) big.onAck(r1.ack.keys)
    room.disconnect("s1")
    big.onDisconnect()

    // Now user types an offline draft on the 40k note; baseline exceeds 5M quota, draft is tiny!
    big.insert(40_000, "OFFLINE_DRAFT")
    const p1 = new StorageSyncPersistence(quotaStorage, "note:40k", { roomId: "big-40k" })
    const savedAll = p1.save(big)
    assert.equal(savedAll, false, "40k baseline should exceed 5M quota")
    assert.equal(p1.isStorageFull(), true)
    assert.equal(p1.listDraftIds().length, 1, "small offline draft MUST still be persisted!")

    // Reload -> loads small draft (buffered causally in pending until welcome delivers 40k base!)
    const p2 = new StorageSyncPersistence(quotaStorage, "note:40k", { roomId: "big-40k" })
    const reloaded = p2.load()!
    assert.notEqual(reloaded, null)
    room.connect("s2")
    const h2 = room.handleHello("s2", reloaded.createHelloMessage())
    assert.equal(h2.ok, true)
    if (h2.ok) {
      const w2 = reloaded.onWelcome(h2.welcome)
      assert.equal(w2.mismatch, null)
      const r2 = room.handleOps("s2", w2.opsToSend)
      assert.equal(r2.ok, true)
      if (r2.ok) reloaded.onAck(r2.ack.keys)
    }
    assert.equal(room.getText().endsWith("OFFLINE_DRAFT"), true)
    assert.equal(room.getText().length, 40_013)
    assert.equal(reloaded.getText(), room.getText())
  }

  // 4. Legacy v3/v4 storage entries are ignored cleanly (no 999999999 collision!)
  {
    const map = new Map<string, string>()
    const storage: StorageLike = {
      getItem: (k) => map.get(k) ?? null,
      setItem: (k, v) => {
        map.set(k, v)
      },
      removeItem: (k) => {
        map.delete(k)
      },
    }
    map.set(
      "note:legacy",
      JSON.stringify({
        version: 4,
        committedOps: [],
        draftIds: ["t1"],
      }),
    )
    map.set(
      "note:legacy:draft:t1",
      JSON.stringify({
        version: 4,
        unsyncedOps: [
          {
            tag: "insert",
            id: { replica: 999_999_999, counter: 1 },
            parent: { replica: 0, counter: 0 },
            side: "right",
            value: "Z",
          },
        ],
      }),
    )
    assert.equal(new StorageSyncPersistence(storage, "note:legacy").load(), null)
  }

  // 5. WebSocketSyncDriver automatically sends `resyncHello` after rejection & recovers from cap race!
  {
    const room = new SyncRoom({ roomId: "driver-cap", maxNodes: 4 }) // ROOT + "abc"
    let sidSeq = 0
    const outboundQueue: string[] = []

    class CapRaceSocket implements WebSocketLike {
      readyState = 0
      readonly sid = `d${++sidSeq}`
      private listeners = new Map<string, Array<(ev: unknown) => void>>()
      constructor() {
        room.connect(this.sid)
        queueMicrotask(() => {
          this.readyState = 1
          this.emit("open", {})
        })
      }
      addEventListener(type: string, fn: (ev: unknown) => void): void {
        const arr = this.listeners.get(type) ?? []
        arr.push(fn)
        this.listeners.set(type, arr)
      }
      private emit(type: string, ev: unknown): void {
        for (const fn of this.listeners.get(type) ?? []) fn(ev)
      }
      send(data: string): void {
        const msg = parseClientMessage(JSON.parse(data))
        if (!msg) return
        outboundQueue.push(msg.type)
        if (msg.type === "hello") {
          const h = room.handleHello(this.sid, msg)
          if (h.ok) queueMicrotask(() => this.emit("message", { data: JSON.stringify(h.welcome) }))
        } else if (msg.type === "ops") {
          const r = room.handleOps(this.sid, msg.ops)
          if (r.ok) {
            queueMicrotask(() => this.emit("message", { data: JSON.stringify(r.ack) }))
          } else if (r.rejected) {
            queueMicrotask(() => this.emit("message", { data: JSON.stringify(r.rejected) }))
          }
        }
      }
      close(): void {
        this.readyState = 3
        room.disconnect(this.sid)
      }
    }

    const client = new SyncClient()
    const driver = new WebSocketSyncDriver(client, {
      url: "ws://cap-race",
      createSocket: () => new CapRaceSocket(),
    })
    driver.connect()
    await new Promise((r) => setTimeout(r, 20))
    driver.sendChunks(client.insert(0, "abc").chunks)
    await new Promise((r) => setTimeout(r, 20))
    assert.equal(room.getText(), "abc")

    // Fire BOTH insert "X" (rejected) and delete "a" (accepted!) in the same turn before responses arrive!
    const insOver = client.insert(3, "X")
    const delOk = client.delete(0, 1)
    driver.sendChunks(insOver.chunks)
    driver.sendChunks(delOk.chunks)
    await new Promise((r) => setTimeout(r, 40))

    assert.equal(room.getText(), "bc")
    assert.equal(client.getText(), "bc")
    assert.equal(client.isConnected(), true)
    assert.equal(FugueDoc.treesEqual(client.getDoc(), room.getDoc()), true)
    assert.ok(outboundQueue.filter((t) => t === "hello").length >= 2, "expected post-rejection resync hello")
    driver.destroy()
  }
})
