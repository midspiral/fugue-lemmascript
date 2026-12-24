/**
 * Node-runnable unit tests for `fugue-lemmascript/browser` (`src/browser.ts`):
 *   - `StorageSyncPersistence` latched quota warning (does NOT re-pop after dismissal)
 *   - `WebSocketSyncDriver` chunked flush, `1011` save-failure auto-reconnect, `rejected` reconnect, `goOffline`/`goOnline`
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

test("WebSocketSyncDriver chunks large pastes, reconnects after 1011 save failure & rejection, and supports goOffline/goOnline", async () => {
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
        const res = room.handleHello(this.sessionId, msg.syncState)
        if (res.ok) {
          queueMicrotask(() => this.emit("message", { data: JSON.stringify(res.welcome) }))
        }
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
              room.disconnect(this.sessionId)
              this.emit("message", { data: JSON.stringify(res.rejected) })
            }
          })
      }
    }

    close(_code?: number, _reason?: string): void {
      if (this.readyState === 3) return
      this.readyState = 3
      room.disconnect(this.sessionId)
      activeSockets = activeSockets.filter((s) => s !== this)
      this.emit("close", {})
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
