/**
 * Node-runnable unit tests for `fugue-lemmascript/browser` (`src/browser.ts`):
 *   - `StorageSyncPersistence` latched quota warning (does NOT re-pop after dismissal)
 *   - `StorageSyncPersistence` CRDT op-union across multiple closed offline tabs (restores ALL drafts!)
 *   - `StorageSyncPersistence` fast incremental draft saves at 20,000 chars (never re-parses committed blob)
 *   - `WebSocketSyncDriver` chunked flush, `1011` save-failure recovery + exponential backoff, `goOffline`/`goOnline`
 */

import { test } from "node:test"
import assert from "node:assert/strict"
import { SyncClient, SyncRoom, parseClientMessage } from "../src/index"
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
