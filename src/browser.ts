/**
 * `fugue-lemmascript/browser` — Zero-framework-dependency browser integration.
 *
 * Provides the complete, battle-tested browser runtime around `SyncClient`:
 *   - `claimTabLock`: Web Locks (`navigator.locks`) live cloned-tab deduplication
 *   - `StorageSyncPersistence`: safe `localStorage`/`sessionStorage` persistence
 *     with a latched storage-full warning (never re-pops after dismissal)
 *   - `WebSocketSyncDriver`: auto-reconnecting chunked WebSocket sync (1,000 ops/msg,
 *     reconnects cleanly on server `1011` save failure & `online` events)
 *   - `bindTextarea`: vanilla DOM `<textarea>` binding with synchronous caret-anchor
 *     restoration, IME composition buffering (`compositionstart`/`compositionend`),
 *     and `Cmd/Ctrl+Z` / `Cmd/Ctrl+Shift+Z` / `Cmd/Ctrl+Y` undo/redo.
 */

import type { CursorAnchor, FugueOp } from "./fugue.js"
import {
  DEFAULT_OPS_CHUNK_SIZE,
  SyncClient,
  parseServerMessage,
  type RejectedRollbackResult,
  type SyncWelcomeMessage,
} from "./sync.js"
import { chunkOps, parseFugueOps } from "./validate.js"

export type ConnectionStatus = "connecting" | "connected" | "reconnecting" | "offline"

export interface TabLockResult {
  /** `true` if another live browser tab currently holds this `ownerTabId` lock (i.e. this tab is a live clone). */
  isDuplicateLiveTab: boolean
  /** Release the Web Lock (call on unmount / teardown). */
  release: () => void
}

interface InWindowLockEntry {
  refCount: number
  releaseTimer: ReturnType<typeof setTimeout> | null
  acquired: boolean
  pending: Promise<boolean> | null
  releaseUnderlying: () => void
}

const inWindowLocks = new Map<string, InWindowLockEntry>()

function makeInWindowHandle(lockName: string, entry: InWindowLockEntry): TabLockResult {
  let released = false
  return {
    isDuplicateLiveTab: false,
    release: () => {
      if (released) return
      released = true
      entry.refCount = Math.max(0, entry.refCount - 1)
      if (entry.refCount === 0) {
        // Brief grace timer allows React <StrictMode> synchronous unmount+remount in the
        // same window to reuse this lock without dropping it; real tab close releases
        // the Web Lock immediately at the browser level.
        entry.releaseTimer = setTimeout(() => {
          entry.releaseTimer = null
          if (entry.refCount === 0) {
            inWindowLocks.delete(lockName)
            entry.releaseUnderlying()
          }
        }, 50)
      }
    },
  }
}

/**
 * Claim an exclusive browser Web Lock for `ownerTabId` to distinguish a live
 * duplicated tab from a same-tab reload (where the previous tab has already closed
 * and released its Web Lock).
 *
 * Refcounted within the current JS window so React `<StrictMode>` double-mounts
 * and component remounts in the SAME tab never falsely treat themselves as a live clone!
 */
export async function claimTabLock(
  lockPrefix: string,
  ownerTabId: string,
): Promise<TabLockResult> {
  const nav = typeof navigator !== "undefined" ? navigator : undefined
  const locks = nav && "locks" in nav ? nav.locks : undefined
  if (!locks || typeof locks.request !== "function") {
    return { isDuplicateLiveTab: false, release: () => {} }
  }

  const lockName = `${lockPrefix}:${ownerTabId}`
  const existing = inWindowLocks.get(lockName)
  if (existing) {
    if (existing.releaseTimer !== null) {
      clearTimeout(existing.releaseTimer)
      existing.releaseTimer = null
    }
    existing.refCount += 1
    if (existing.pending) {
      const ok = await existing.pending
      if (!ok) {
        existing.refCount = Math.max(0, existing.refCount - 1)
        if (existing.refCount === 0) inWindowLocks.delete(lockName)
        return { isDuplicateLiveTab: true, release: () => {} }
      }
    }
    return makeInWindowHandle(lockName, existing)
  }

  const entry: InWindowLockEntry = {
    refCount: 1,
    releaseTimer: null,
    acquired: false,
    pending: null,
    releaseUnderlying: () => {},
  }
  inWindowLocks.set(lockName, entry)

  entry.pending = new Promise<boolean>((resolve) => {
    let settled = false
    void locks
      .request(lockName, { ifAvailable: true }, (lock) => {
        if (!lock) {
          if (!settled) {
            settled = true
            resolve(false)
          }
          return
        }
        return new Promise<void>((releaseLock) => {
          entry.acquired = true
          entry.releaseUnderlying = releaseLock
          if (!settled) {
            settled = true
            resolve(true)
          }
          // If all in-window callers already released while acquiring, let the grace timer fire
          if (entry.refCount === 0 && entry.releaseTimer === null) {
            entry.releaseTimer = setTimeout(() => {
              entry.releaseTimer = null
              if (entry.refCount === 0) {
                inWindowLocks.delete(lockName)
                releaseLock()
              }
            }, 50)
          }
        })
      })
      .catch(() => {
        if (!settled) {
          settled = true
          resolve(true)
        }
      })
  })

  const ok = await entry.pending
  entry.pending = null
  if (!ok) {
    entry.refCount = Math.max(0, entry.refCount - 1)
    if (entry.refCount === 0) inWindowLocks.delete(lockName)
    return { isDuplicateLiveTab: true, release: () => {} }
  }
  return makeInWindowHandle(lockName, entry)
}

export interface StorageLike {
  getItem(key: string): string | null
  setItem(key: string, value: string): void
  removeItem?(key: string): void
}

interface StoredCommittedIndex {
  version: 4
  committedOps: FugueOp[]
  draftIds: string[]
}

interface StoredTabDraft {
  version: 4
  ownerTabId: string
  unsyncedOps: FugueOp[]
}

export interface LoadPersistenceOptions {
  /** Prefer loading this specific tab's draft (e.g. from `sessionStorage` on same-tab reload). */
  preferredTabId?: string
  /** Draft IDs known to be held by other live tabs (skipped without erasing!). */
  skipDraftIds?: ReadonlySet<string>
}

/**
 * Safe `localStorage` / `sessionStorage` persistence wrapper for `SyncClient`.
 *
 * Stores server-committed ops in the shared `key` (`version: 4`) and each tab's
 * unacknowledged offline draft in an isolated per-tab key (`${key}:draft:${ownerTabId}`).
 * Opening a second tab on the same note NEVER overwrites or erases another tab's
 * offline draft! Also provides a latched quota-warning flag (never re-pops after dismissal).
 */
export class StorageSyncPersistence {
  private readonly storage: StorageLike | null
  private readonly key: string
  private storageFull = false
  private warningDismissed = false
  private listeners = new Set<(warningVisible: boolean) => void>()

  constructor(storage: StorageLike | null, key: string) {
    this.storage = storage
    this.key = key
  }

  private draftKey(tabId: string): string {
    return `${this.key}:draft:${tabId}`
  }

  subscribeWarning(listener: (warningVisible: boolean) => void): () => void {
    this.listeners.add(listener)
    return () => {
      this.listeners.delete(listener)
    }
  }

  private notify(): void {
    const visible = this.isWarningVisible()
    for (const listener of this.listeners) {
      listener(visible)
    }
  }

  isStorageFull(): boolean {
    return this.storageFull
  }

  isWarningVisible(): boolean {
    return this.storageFull && !this.warningDismissed
  }

  /** Dismiss the storage-full banner until a save succeeds and later fails again. */
  dismissWarning(): void {
    if (this.warningDismissed) return
    this.warningDismissed = true
    this.notify()
  }

  private readV4Index(): StoredCommittedIndex | null {
    if (!this.storage) return null
    try {
      const raw = this.storage.getItem(this.key)
      if (!raw) return null
      const parsed = JSON.parse(raw) as Partial<StoredCommittedIndex>
      if (
        parsed.version === 4 &&
        Array.isArray(parsed.committedOps) &&
        Array.isArray(parsed.draftIds)
      ) {
        const committedOps = parseFugueOps(parsed.committedOps, {
          maxOps: 200_000,
          allowLegacySurrogate: true,
        })
        if (!committedOps) return null
        const draftIds = parsed.draftIds.filter((id): id is string => typeof id === "string" && id.length > 0)
        return { version: 4, committedOps, draftIds }
      }
      return null
    } catch {
      return null
    }
  }

  private readDraft(tabId: string): FugueOp[] | null {
    if (!this.storage) return null
    try {
      const raw = this.storage.getItem(this.draftKey(tabId))
      if (!raw) return null
      const parsed = JSON.parse(raw) as Partial<StoredTabDraft>
      if (parsed.version === 4 && Array.isArray(parsed.unsyncedOps)) {
        return parseFugueOps(parsed.unsyncedOps, {
          maxOps: 200_000,
          allowLegacySurrogate: true,
        })
      }
      return null
    } catch {
      return null
    }
  }

  /** Returns all tab IDs currently tracked as having stored drafts for this document key. */
  listDraftIds(): string[] {
    const idx = this.readV4Index()
    return idx ? idx.draftIds.slice() : []
  }

  load(options: LoadPersistenceOptions = {}): SyncClient | null {
    if (!this.storage) return null
    try {
      const raw = this.storage.getItem(this.key)
      if (!raw) return null
      const v4 = this.readV4Index()
      if (!v4) {
        // Legacy v1/v2/v3 single-key fallback
        return SyncClient.load(raw)
      }

      const skip = options.skipDraftIds
      // 1. Prefer explicitly requested tab draft (e.g. same-tab reload)
      if (options.preferredTabId && (!skip || !skip.has(options.preferredTabId))) {
        const ops = this.readDraft(options.preferredTabId)
        if (ops && ops.length > 0) {
          return new SyncClient(v4.committedOps, ops, options.preferredTabId)
        }
      }
      // 2. Otherwise pick the most recent non-skipped non-empty draft
      for (let i = v4.draftIds.length - 1; i >= 0; i--) {
        const id = v4.draftIds[i]
        if (skip && skip.has(id)) continue
        const ops = this.readDraft(id)
        if (ops && ops.length > 0) {
          return new SyncClient(v4.committedOps, ops, id)
        }
      }
      return new SyncClient(v4.committedOps, [])
    } catch {
      return null
    }
  }

  save(client: SyncClient): boolean {
    if (!this.storage) return false
    const prevVisible = this.isWarningVisible()
    try {
      const tabId = client.getOwnerTabId()
      const existing = this.readV4Index()
      const existingDraftIds = existing ? existing.draftIds : []
      const existingCommitted = existing ? existing.committedOps : []
      const clientCommitted = client.getCommittedDoc().getOpLog()
      const nextCommitted =
        clientCommitted.length >= existingCommitted.length ? clientCommitted : existingCommitted

      const unsyncedOps = client.getUnsyncedOps()
      // Preserve every OTHER tab's draftId so opening/closing another tab NEVER erases an offline draft!
      const nextDraftIds = existingDraftIds.filter((id) => id !== tabId)

      if (unsyncedOps.length > 0) {
        const draftPayload: StoredTabDraft = {
          version: 4,
          ownerTabId: tabId,
          unsyncedOps,
        }
        this.storage.setItem(this.draftKey(tabId), JSON.stringify(draftPayload))
        nextDraftIds.push(tabId)
      } else {
        if (typeof this.storage.removeItem === "function") {
          this.storage.removeItem(this.draftKey(tabId))
        } else {
          const emptyDraft: StoredTabDraft = {
            version: 4,
            ownerTabId: tabId,
            unsyncedOps: [],
          }
          this.storage.setItem(this.draftKey(tabId), JSON.stringify(emptyDraft))
        }
      }

      const indexPayload: StoredCommittedIndex = {
        version: 4,
        committedOps: nextCommitted,
        draftIds: nextDraftIds,
      }
      this.storage.setItem(this.key, JSON.stringify(indexPayload))

      this.storageFull = false
      this.warningDismissed = false
      if (this.isWarningVisible() !== prevVisible) this.notify()
      return true
    } catch {
      this.storageFull = true
      if (this.isWarningVisible() !== prevVisible) this.notify()
      return false
    }
  }
}

export interface WebSocketLike {
  readonly readyState: number
  send(data: string): void
  close(code?: number, reason?: string): void
  addEventListener(type: string, listener: (event: unknown) => void): void
  removeEventListener?(type: string, listener: (event: unknown) => void): void
}

export interface WebSocketSyncDriverOptions {
  /** WebSocket endpoint URL (or factory returning the current URL on each reconnect). */
  url: string | (() => string)
  /** Max ops per outbound WebSocket message (default: 1,000). */
  chunkSize?: number
  /** Initial reconnect delay in ms (default: 300). */
  reconnectBaseMs?: number
  /** Max reconnect backoff in ms (default: 5_000). */
  reconnectMaxMs?: number
  /** Custom WebSocket factory (defaults to global `new WebSocket(url)`). */
  createSocket?: (url: string) => WebSocketLike
  /**
   * Optional custom handler for incoming `welcome` messages (used by UI bindings
   * to buffer during IME composition or wrap `client.onWelcome` in `flushSync`
   * with caret-anchor remapping). Return the `chunks` to send back to the server.
   */
  onWelcomeMessage?: (msg: SyncWelcomeMessage) => { chunks: FugueOp[][] } | null
  /**
   * Optional custom handler for incoming remote `ops` messages (used by UI bindings
   * to buffer during IME composition or wrap `client.onRemoteOps` in `flushSync`).
   */
  onRemoteOpsMessage?: (ops: FugueOp[]) => void
  /** Called after `client.onAck(keys)`. */
  onAck?: (keys: string[]) => void
  /** Called when the server rejects a batch and rolls back unsynced ops. */
  onRejected?: (result: RejectedRollbackResult) => void
  /** Called whenever connection status transitions. */
  onStatusChange?: (status: ConnectionStatus) => void
  /** Optional persistence instance automatically saved on protocol events. */
  persistence?: StorageSyncPersistence | null
}

const WS_OPEN = 1

/**
 * Auto-reconnecting, chunked WebSocket transport driver for `SyncClient`.
 *
 * Handles:
 *   - `hello` handshake with committed-only DVV (`createHelloMessage`)
 *   - 1,000-op chunking on both `welcome` flush and live edits
 *   - Automatic reconnect with fresh `replicaId` on `rejected` and server `1011` save errors
 *   - Browser `online` / `offline` events + exponential backoff
 */
export class WebSocketSyncDriver {
  readonly client: SyncClient
  private readonly opts: WebSocketSyncDriverOptions
  private readonly chunkSize: number
  private readonly baseMs: number
  private readonly maxMs: number
  private socket: WebSocketLike | null = null
  private status: ConnectionStatus = "offline"
  private statusListeners = new Set<(status: ConnectionStatus) => void>()
  private reconnectTimer: ReturnType<typeof setTimeout> | null = null
  private reconnectAttempt = 0
  private lastCloseCode: number | null = null
  private manualOffline = false
  private destroyed = false

  private readonly handleOnline = () => {
    if (!this.destroyed && !this.manualOffline && !this.socket) {
      this.reconnectAttempt = 0
      this.connect()
    }
  }

  private readonly handleOffline = () => {
    if (!this.destroyed && !this.socket) {
      this.setStatus("offline")
    }
  }

  constructor(client: SyncClient, opts: WebSocketSyncDriverOptions) {
    this.client = client
    this.opts = opts
    this.chunkSize = opts.chunkSize ?? DEFAULT_OPS_CHUNK_SIZE
    this.baseMs = opts.reconnectBaseMs ?? 300
    this.maxMs = opts.reconnectMaxMs ?? 5_000

    if (typeof window !== "undefined" && typeof window.addEventListener === "function") {
      window.addEventListener("online", this.handleOnline)
      window.addEventListener("offline", this.handleOffline)
    }
  }

  getStatus(): ConnectionStatus {
    return this.status
  }

  subscribeStatus(listener: (status: ConnectionStatus) => void): () => void {
    this.statusListeners.add(listener)
    return () => {
      this.statusListeners.delete(listener)
    }
  }

  private setStatus(next: ConnectionStatus): void {
    if (this.status === next) return
    this.status = next
    this.opts.onStatusChange?.(next)
    for (const listener of this.statusListeners) {
      listener(next)
    }
  }

  private clearReconnectTimer(): void {
    if (this.reconnectTimer !== null) {
      clearTimeout(this.reconnectTimer)
      this.reconnectTimer = null
    }
  }

  private scheduleReconnect(): void {
    if (this.destroyed || this.manualOffline) return
    this.clearReconnectTimer()
    const isBrowserOffline =
      typeof navigator !== "undefined" && "onLine" in navigator && navigator.onLine === false
    this.setStatus(isBrowserOffline ? "offline" : "reconnecting")
    const delay = Math.min(this.maxMs, this.baseMs * Math.pow(2, this.reconnectAttempt))
    this.reconnectAttempt += 1
    this.reconnectTimer = setTimeout(() => {
      this.reconnectTimer = null
      this.connect()
    }, delay)
  }

  /** Open (or re-open) the WebSocket connection to `SyncRoom`. */
  connect(): void {
    if (this.destroyed || this.manualOffline) return
    this.clearReconnectTimer()
    if (this.socket) {
      const prev = this.socket
      this.socket = null
      try {
        prev.close(1000, "reconnect")
      } catch {
        // ignore close errors
      }
    }

    const url = typeof this.opts.url === "function" ? this.opts.url() : this.opts.url
    this.setStatus("connecting")

    let ws: WebSocketLike
    try {
      ws = this.opts.createSocket ? this.opts.createSocket(url) : new WebSocket(url)
    } catch {
      this.scheduleReconnect()
      return
    }
    this.socket = ws

    ws.addEventListener("open", () => {
      if (this.socket !== ws || this.destroyed) return
      // Do NOT reset reconnectAttempt on `open` alone — wait for `welcome` / `ack`
      // so a storage outage (where open succeeds then server closes 1011) backs off cleanly!
      try {
        ws.send(JSON.stringify(this.client.createHelloMessage()))
      } catch {
        // close handler will reconnect
      }
    })

    ws.addEventListener("message", (event) => {
      if (this.socket !== ws || this.destroyed) return
      const rawData =
        typeof event === "object" && event !== null && "data" in event
          ? (event as { data: unknown }).data
          : null
      if (typeof rawData !== "string") return

      let parsedJson: unknown
      try {
        parsedJson = JSON.parse(rawData)
      } catch {
        return
      }
      const msg = parseServerMessage(parsedJson)
      if (!msg) return

      if (msg.type === "welcome") {
        // Only reset backoff on welcome if previous disconnect wasn't a 1011 server save outage
        if (this.lastCloseCode !== 1011) {
          this.reconnectAttempt = 0
        }
        this.setStatus("connected")
        if (this.opts.onWelcomeMessage) {
          const res = this.opts.onWelcomeMessage(msg)
          if (res) {
            this.sendChunks(res.chunks)
          }
        } else {
          const res = this.client.onWelcome(msg, this.chunkSize)
          this.sendChunks(res.chunks)
        }
        this.opts.persistence?.save(this.client)
        return
      }

      if (msg.type === "ops") {
        if (this.opts.onRemoteOpsMessage) {
          this.opts.onRemoteOpsMessage(msg.ops)
        } else {
          this.client.onRemoteOps(msg.ops)
        }
        this.opts.persistence?.save(this.client)
        return
      }

      if (msg.type === "ack") {
        this.reconnectAttempt = 0
        this.lastCloseCode = null
        this.client.onAck(msg.keys)
        this.opts.onAck?.(msg.keys)
        this.opts.persistence?.save(this.client)
        return
      }

      if (msg.type === "rejected") {
        const result = this.client.onRejected(msg)
        this.opts.persistence?.save(this.client)
        this.opts.onRejected?.(result)
        // Reconnect cleanly for a fresh monotonic replicaId (never reuse counters after rejection)
        if (this.socket === ws) {
          this.socket = null
          try {
            ws.close(1000, "rejected")
          } catch {
            // ignore
          }
          this.scheduleReconnect()
        }
      }
    })

    ws.addEventListener("close", (event) => {
      if (this.socket !== ws) return
      this.socket = null
      const code =
        typeof event === "object" && event !== null && "code" in event
          ? Number((event as { code?: unknown }).code)
          : null
      this.lastCloseCode = Number.isFinite(code) ? code : null
      this.client.onDisconnect()
      if (!this.destroyed && !this.manualOffline) {
        this.scheduleReconnect()
      } else {
        this.setStatus("offline")
      }
    })

    ws.addEventListener("error", () => {
      // Browser always follows error with close; keep no-op so reconnect happens once.
    })
  }

  /** Send pre-chunked ops if the WebSocket is open. */
  sendChunks(chunks: readonly FugueOp[][]): void {
    const ws = this.socket
    if (!ws || ws.readyState !== WS_OPEN || chunks.length === 0) return
    for (const chunk of chunks) {
      if (chunk.length === 0) continue
      try {
        ws.send(JSON.stringify({ type: "ops", ops: chunk }))
      } catch {
        break
      }
    }
  }

  /** Chunk and send outbound ops if the WebSocket is open. */
  sendOps(ops: readonly FugueOp[]): void {
    if (ops.length === 0) return
    this.sendChunks(chunkOps(ops, this.chunkSize))
  }

  /** Voluntarily enter offline mode (closes socket and suppresses auto-reconnect). */
  goOffline(): void {
    this.manualOffline = true
    this.clearReconnectTimer()
    const ws = this.socket
    this.socket = null
    if (ws) {
      try {
        ws.close(1000, "offline")
      } catch {
        // ignore
      }
    }
    this.client.onDisconnect()
    this.setStatus("offline")
  }

  /** Exit manual offline mode and reconnect immediately. */
  goOnline(): void {
    if (this.destroyed) return
    this.manualOffline = false
    this.reconnectAttempt = 0
    this.connect()
  }

  /** Permanently tear down listeners, timers, and socket. */
  destroy(): void {
    this.destroyed = true
    this.clearReconnectTimer()
    if (typeof window !== "undefined" && typeof window.removeEventListener === "function") {
      window.removeEventListener("online", this.handleOnline)
      window.removeEventListener("offline", this.handleOffline)
    }
    const ws = this.socket
    this.socket = null
    if (ws) {
      try {
        ws.close(1000, "destroy")
      } catch {
        // ignore
      }
    }
    this.client.onDisconnect()
  }
}

export interface BindTextareaOptions {
  /** Called whenever local typing or undo/redo produces outbound op chunks. */
  onLocalChunks?: (chunks: FugueOp[][]) => void
  /** Chunk size for outbound ops (default: 1,000). */
  chunkSize?: number
  /** Optional persistence automatically saved after edits. */
  persistence?: StorageSyncPersistence | null
}

export interface TextareaBinding {
  /** Apply incoming remote ops synchronously (or buffer cleanly while IME composing). */
  applyRemoteOps(ops: FugueOp[]): void
  /** Apply incoming `welcome` message synchronously (or buffer cleanly while IME composing). */
  applyWelcome(msg: SyncWelcomeMessage): { chunks: FugueOp[][] } | null
  /** Synchronize DOM value immediately (e.g. after rollback or `dropUnsyncedOps`). */
  syncDom(): void
  /** Detach all DOM event listeners. */
  destroy(): void
}

/**
 * Framework-free `<textarea>` binding for `SyncClient`.
 *
 * Handles synchronous DOM updates on remote edits, UTF-16 tombstone-safe caret
 * restoration, IME composition buffering (`compositionstart`/`compositionend`),
 * and `Cmd/Ctrl+Z` / `Cmd/Ctrl+Shift+Z` / `Cmd/Ctrl+Y` collaborative undo/redo.
 */
export function bindTextarea(
  textarea: HTMLTextAreaElement,
  client: SyncClient,
  opts: BindTextareaOptions = {},
): TextareaBinding {
  const chunkSize = opts.chunkSize ?? DEFAULT_OPS_CHUNK_SIZE
  let isComposing = false
  let pendingWelcome: SyncWelcomeMessage | null = null
  let pendingRemoteOps: FugueOp[] = []

  textarea.value = client.getText()

  function captureAnchors(): { start: CursorAnchor; end: CursorAnchor } | null {
    if (typeof document === "undefined" || document.activeElement !== textarea) {
      return null
    }
    const startOff = client.utf16ToOffset(textarea.selectionStart ?? 0)
    const endOff = client.utf16ToOffset(textarea.selectionEnd ?? startOff)
    return {
      start: client.createAnchor(startOff, "right"),
      end: client.createAnchor(endOff, "right"),
    }
  }

  function restoreAnchors(
    anchors: { start: CursorAnchor; end: CursorAnchor } | null,
    remap?: (a: CursorAnchor) => CursorAnchor,
  ): void {
    if (!anchors || typeof document === "undefined" || document.activeElement !== textarea) {
      return
    }
    const s = remap ? remap(anchors.start) : anchors.start
    const e = remap ? remap(anchors.end) : anchors.end
    const startUtf16 = client.offsetToUtf16(client.resolveAnchor(s))
    const endUtf16 = client.offsetToUtf16(client.resolveAnchor(e))
    textarea.setSelectionRange(startUtf16, Math.max(startUtf16, endUtf16))
  }

  function applyWelcomeNow(msg: SyncWelcomeMessage): { chunks: FugueOp[][] } {
    const anchors = captureAnchors()
    const res = client.onWelcome(msg, chunkSize)
    const nextText = client.getText()
    if (textarea.value !== nextText) {
      textarea.value = nextText
      restoreAnchors(anchors, res.remapAnchor)
    }
    return { chunks: res.chunks }
  }

  function applyRemoteOpsNow(ops: FugueOp[]): void {
    if (ops.length === 0) return
    const anchors = captureAnchors()
    const prevText = client.getText()
    client.onRemoteOps(ops)
    const nextText = client.getText()
    if (nextText !== prevText || textarea.value !== nextText) {
      textarea.value = nextText
      restoreAnchors(anchors)
    }
  }

  function flushPendingAfterComposition(): void {
    const welcome = pendingWelcome
    const remoteOps = pendingRemoteOps
    pendingWelcome = null
    pendingRemoteOps = []

    if (welcome) {
      const res = applyWelcomeNow(welcome)
      if (res.chunks.length > 0) opts.onLocalChunks?.(res.chunks)
    }
    if (remoteOps.length > 0) {
      applyRemoteOpsNow(remoteOps)
    }
    opts.persistence?.save(client)
  }

  const onInput = () => {
    if (isComposing) return
    const res = client.applyLocalText(textarea.value, chunkSize)
    if (res.chunks.length > 0) {
      opts.onLocalChunks?.(res.chunks)
      opts.persistence?.save(client)
    }
  }

  const onCompositionStart = () => {
    isComposing = true
  }

  const onCompositionEnd = () => {
    isComposing = false
    const res = client.applyLocalText(textarea.value, chunkSize)
    if (res.chunks.length > 0) {
      opts.onLocalChunks?.(res.chunks)
      opts.persistence?.save(client)
    }
    flushPendingAfterComposition()
  }

  const onKeyDown = (e: KeyboardEvent) => {
    if (isComposing) return
    const mod = e.metaKey || e.ctrlKey
    if (!mod || e.altKey) return
    const key = e.key.toLowerCase()
    const isUndo = key === "z" && !e.shiftKey
    const isRedo = (key === "z" && e.shiftKey) || key === "y"
    if (!isUndo && !isRedo) return

    e.preventDefault()
    const res = isUndo ? client.undo(chunkSize) : client.redo(chunkSize)
    textarea.value = client.getText()
    if (res.caretAnchor) {
      const pos = client.offsetToUtf16(client.resolveAnchor(res.caretAnchor))
      textarea.setSelectionRange(pos, pos)
    }
    if (res.chunks.length > 0) {
      opts.onLocalChunks?.(res.chunks)
      opts.persistence?.save(client)
    }
  }

  textarea.addEventListener("input", onInput)
  textarea.addEventListener("compositionstart", onCompositionStart)
  textarea.addEventListener("compositionend", onCompositionEnd)
  textarea.addEventListener("keydown", onKeyDown)

  return {
    applyRemoteOps(ops: FugueOp[]): void {
      if (isComposing) {
        pendingRemoteOps.push(...ops)
        return
      }
      applyRemoteOpsNow(ops)
    },
    applyWelcome(msg: SyncWelcomeMessage): { chunks: FugueOp[][] } | null {
      if (isComposing) {
        pendingWelcome = msg
        return null
      }
      return applyWelcomeNow(msg)
    },
    syncDom(): void {
      if (isComposing) return
      const nextText = client.getText()
      if (textarea.value !== nextText) {
        textarea.value = nextText
      }
    },
    destroy(): void {
      textarea.removeEventListener("input", onInput)
      textarea.removeEventListener("compositionstart", onCompositionStart)
      textarea.removeEventListener("compositionend", onCompositionEnd)
      textarea.removeEventListener("keydown", onKeyDown)
    },
  }
}
