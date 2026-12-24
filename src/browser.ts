/**
 * `fugue-lemmascript/browser` — Zero-framework-dependency browser integration.
 *
 * Minimal runtime shell around `SyncClient` (which delegates sync & idempotence to
 * the Dafny-verified Fugue CRDT core, requiring ZERO Web Locks):
 *   - `StorageSyncPersistence`: CRDT op-union `localStorage`/`sessionStorage` persistence
 *     (committed baseline written only when server-confirmed state grows; tiny per-instance
 *     unacked draft keys unioned on load so multiple closed offline tabs and multiple live
 *     editors on the same page never overwrite or double each other's drafts), with a
 *     latched storage-full warning.
 *   - `WebSocketSyncDriver`: auto-reconnecting chunked WebSocket sync (1,000 ops/msg,
 *     1011-safe exponential backoff & `online` recovery).
 *   - `bindTextarea`: vanilla DOM `<textarea>` binding with synchronous caret-anchor
 *     restoration, IME composition buffering (`compositionstart`/`compositionend`),
 *     and `Cmd/Ctrl+Z` / `Cmd/Ctrl+Shift+Z` / `Cmd/Ctrl+Y` undo/redo.
 */

import type { CursorAnchor, FugueOp } from "./fugue.js"
import type { SyncState } from "./doc.js"
import {
  DEFAULT_OPS_CHUNK_SIZE,
  SyncClient,
  buildSyncStateKnownChecker,
  parseServerMessage,
  type RejectedRollbackResult,
  type SyncWelcomeMessage,
} from "./sync.js"
import { chunkOps, parseFugueOps } from "./validate.js"

export type ConnectionStatus = "connecting" | "connected" | "reconnecting" | "offline"

export interface StorageLike {
  getItem(key: string): string | null
  setItem(key: string, value: string): void
  removeItem?(key: string): void
}

interface StoredMeta {
  version: 5
  committedCount: number
  draftIds: string[]
}

interface StoredOpsPayload {
  version: 5
  ops: FugueOp[]
}

/**
 * CRDT op-union persistence wrapper for `SyncClient`.
 *
 * Layout:
 *   - `${key}`: committed baseline `{ version: 5, ops }` — written ONLY when
 *     `committedRevision` advances and committed ops grew (skipping the 20k-op
 *     blob completely on local keystrokes!).
 *   - `${key}:meta`: tiny `{ version: 5, committedCount, draftIds }` (~50 bytes).
 *   - `${key}:draft:${instanceId}`: tiny per-instance unacked ops `{ version: 5, ops }`.
 *
 * On `load()`, unions `${key}` + ALL stored `${key}:draft:*` op logs into a fresh
 * `SyncClient` (with a brand-new 52-bit `replicaId`). Because op IDs are immutable,
 * unioning drafts from multiple closed offline tabs or live concurrent editors
 * restores EVERY offline edit with zero doubling and zero Web Locks.
 */
export class StorageSyncPersistence {
  private readonly storage: StorageLike | null
  private readonly key: string
  private storageFull = false
  private warningDismissed = false
  private lastSavedCommittedRev = -1
  private lastSavedCommittedCount = -1
  private initializedBase = false
  private listeners = new Set<(warningVisible: boolean) => void>()

  constructor(storage: StorageLike | null, key: string) {
    this.storage = storage
    this.key = key
  }

  private metaKey(): string {
    return `${this.key}:meta`
  }

  private draftKey(instanceId: string): string {
    return `${this.key}:draft:${instanceId}`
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

  private readMeta(): StoredMeta | null {
    if (!this.storage) return null
    try {
      const raw = this.storage.getItem(this.metaKey())
      if (!raw) return null
      const parsed = JSON.parse(raw) as Partial<StoredMeta>
      if (
        parsed.version === 5 &&
        typeof parsed.committedCount === "number" &&
        Number.isInteger(parsed.committedCount) &&
        parsed.committedCount >= 0 &&
        Array.isArray(parsed.draftIds)
      ) {
        const draftIds = parsed.draftIds.filter(
          (id): id is string => typeof id === "string" && id.length > 0,
        )
        return { version: 5, committedCount: parsed.committedCount, draftIds }
      }
      return null
    } catch {
      return null
    }
  }

  private readDraftOps(id: string): FugueOp[] | null {
    if (!this.storage) return null
    try {
      const raw = this.storage.getItem(this.draftKey(id))
      if (!raw) return null
      const parsed = JSON.parse(raw) as { version?: number; ops?: unknown; unsyncedOps?: unknown }
      const rawOps =
        parsed.version === 5 && Array.isArray(parsed.ops)
          ? parsed.ops
          : parsed.version === 4 && Array.isArray(parsed.unsyncedOps)
            ? parsed.unsyncedOps
            : null
      if (!rawOps) return null
      return parseFugueOps(rawOps, { maxOps: 200_000, allowLegacySurrogate: true })
    } catch {
      return null
    }
  }

  private removeKey(k: string): void {
    if (!this.storage) return
    if (typeof this.storage.removeItem === "function") {
      this.storage.removeItem(k)
    } else {
      const empty: StoredOpsPayload = { version: 5, ops: [] }
      this.storage.setItem(k, JSON.stringify(empty))
    }
  }

  /** Returns all instance IDs currently tracked as having stored drafts for this document key. */
  listDraftIds(): string[] {
    const meta = this.readMeta()
    return meta ? meta.draftIds.slice() : []
  }

  /**
   * Load the committed baseline unioned with ALL stored per-instance offline drafts
   * into a fresh `SyncClient` (with a brand-new 52-bit `replicaId`).
   */
  load(): SyncClient | null {
    if (!this.storage) return null
    try {
      const raw = this.storage.getItem(this.key)
      const meta = this.readMeta()

      let committedOps: FugueOp[] = []
      let draftIds: string[] = meta ? meta.draftIds : []

      if (raw) {
        const parsed = JSON.parse(raw) as {
          version?: number
          ops?: unknown
          committedOps?: unknown
          draftIds?: unknown
        }
        if (parsed.version === 5 && Array.isArray(parsed.ops)) {
          const ops = parseFugueOps(parsed.ops, { maxOps: 200_000, allowLegacySurrogate: true })
          if (!ops) return null
          committedOps = ops
        } else if (
          parsed.version === 4 &&
          Array.isArray(parsed.committedOps) &&
          Array.isArray(parsed.draftIds)
        ) {
          const ops = parseFugueOps(parsed.committedOps, {
            maxOps: 200_000,
            allowLegacySurrogate: true,
          })
          if (!ops) return null
          committedOps = ops
          if (draftIds.length === 0) {
            draftIds = parsed.draftIds.filter(
              (id): id is string => typeof id === "string" && id.length > 0,
            )
          }
        } else {
          // Legacy v1/v2/v3 single-key fallback
          return SyncClient.load(raw)
        }
      } else if (draftIds.length === 0) {
        return null
      }

      const mergedDraftOps: FugueOp[] = []
      for (const id of draftIds) {
        const ops = this.readDraftOps(id)
        if (ops && ops.length > 0) {
          for (let i = 0; i < ops.length; i++) mergedDraftOps.push(ops[i])
        }
      }

      const client = new SyncClient(committedOps, mergedDraftOps)
      this.initializedBase = raw !== null
      this.lastSavedCommittedRev = client.getCommittedRevision()
      this.lastSavedCommittedCount = committedOps.length
      return client
    } catch {
      return null
    }
  }

  /**
   * Persist `client`:
   *   - On local keystrokes (`committedRevision` unchanged), writes ONLY the tiny
   *     per-instance draft key (never touching or re-parsing the large committed blob!).
   *   - When server-confirmed state advances, updates the committed baseline (only if
   *     non-shrinking, or on rejection reset) and prunes any other instance drafts
   *     already covered by `serverSyncState`.
   */
  save(client: SyncClient, opts: { serverSyncState?: SyncState | null; forceCommitted?: boolean } = {}): boolean {
    if (!this.storage) return false
    const prevVisible = this.isWarningVisible()
    try {
      const instanceId = client.getInstanceId()
      const meta = this.readMeta()
      let committedCount = meta ? meta.committedCount : Math.max(0, this.lastSavedCommittedCount)
      let draftIds = meta ? meta.draftIds.slice() : []

      const curRev = client.getCommittedRevision()
      const committedChanged =
        !this.initializedBase ||
        opts.forceCommitted ||
        curRev !== this.lastSavedCommittedRev

      let metaDirty = !meta

      if (committedChanged) {
        const committedOps = client.getCommittedOpLog()
        if (!this.initializedBase || opts.forceCommitted || committedOps.length >= committedCount) {
          const basePayload: StoredOpsPayload = { version: 5, ops: committedOps }
          this.storage.setItem(this.key, JSON.stringify(basePayload))
          if (committedOps.length !== committedCount) {
            committedCount = committedOps.length
            metaDirty = true
          }
          this.initializedBase = true
        }
        this.lastSavedCommittedRev = curRev
        this.lastSavedCommittedCount = committedCount
      }

      // Prune other tabs' drafts whose ops are now confirmed in server state
      const serverState =
        opts.serverSyncState ??
        (committedChanged && !client.hasUnsyncedOps() && client.getCommittedRevision() > 0
          ? client.getDoc().getSyncState()
          : client.getLastServerSyncState())
      if (serverState && committedChanged && draftIds.length > 0) {
        const isKnown = buildSyncStateKnownChecker(serverState)
        const kept: string[] = []
        for (const id of draftIds) {
          if (id === instanceId) {
            kept.push(id)
            continue
          }
          const otherOps = this.readDraftOps(id)
          if (!otherOps || otherOps.length === 0 || otherOps.every(isKnown)) {
            this.removeKey(this.draftKey(id))
            metaDirty = true
          } else {
            kept.push(id)
          }
        }
        draftIds = kept
      }

      const unsyncedOps = client.getUnsyncedOps()
      const hasEntry = draftIds.includes(instanceId)
      if (unsyncedOps.length > 0) {
        const draftPayload: StoredOpsPayload = { version: 5, ops: unsyncedOps }
        this.storage.setItem(this.draftKey(instanceId), JSON.stringify(draftPayload))
        if (!hasEntry) {
          draftIds.push(instanceId)
          metaDirty = true
        }
      } else if (hasEntry) {
        this.removeKey(this.draftKey(instanceId))
        draftIds = draftIds.filter((id) => id !== instanceId)
        metaDirty = true
      }

      if (metaDirty) {
        const nextMeta: StoredMeta = {
          version: 5,
          committedCount,
          draftIds,
        }
        this.storage.setItem(this.metaKey(), JSON.stringify(nextMeta))
      }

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
   * to buffer during IME composition or wrap `client.onWelcome` in `flushSync`).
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
 *   - DVV `hello` handshake (`createHelloMessage`)
 *   - 1,000-op chunking on both `welcome` delta flush and live edits
 *   - 1011-safe exponential backoff (resets on `ack`, or `welcome` if last close wasn't `1011`)
 *   - Browser `online` / `offline` recovery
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
        if (this.lastCloseCode !== 1011) {
          this.reconnectAttempt = 0
        }
        this.setStatus("connected")
        if (this.opts.onWelcomeMessage) {
          const res = this.opts.onWelcomeMessage(msg)
          if (res) this.sendChunks(res.chunks)
        } else {
          const res = this.client.onWelcome(msg, this.chunkSize)
          this.sendChunks(res.chunks)
        }
        this.opts.persistence?.save(this.client, { serverSyncState: msg.serverSyncState })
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
        this.opts.persistence?.save(this.client, { forceCommitted: true })
        this.opts.onRejected?.(result)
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
  /** Synchronize DOM value immediately (e.g. after rollback). */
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
  ): void {
    if (!anchors || typeof document === "undefined" || document.activeElement !== textarea) {
      return
    }
    const startUtf16 = client.offsetToUtf16(client.resolveAnchor(anchors.start))
    const endUtf16 = client.offsetToUtf16(client.resolveAnchor(anchors.end))
    textarea.setSelectionRange(startUtf16, Math.max(startUtf16, endUtf16))
  }

  function applyWelcomeNow(msg: SyncWelcomeMessage): { chunks: FugueOp[][] } {
    const anchors = captureAnchors()
    const res = client.onWelcome(msg, chunkSize)
    const nextText = client.getText()
    if (textarea.value !== nextText) {
      textarea.value = nextText
      restoreAnchors(anchors)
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
    }
    if (res.ops.length > 0) {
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
    }
    if (res.ops.length > 0) {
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
    }
    if (res.ops.length > 0) {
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
