/**
 * `fugue-lemmascript/react` — Optional React hook for collaborative `<textarea>` editing.
 *
 * Peer dependencies (`react` >= 18, `react-dom` >= 18) are optional and NEVER pulled
 * in by the core `fugue-lemmascript` or `fugue-lemmascript/browser` entrypoints.
 *
 * Thin UI binding around `SyncClient` + `WebSocketSyncDriver` + `StorageSyncPersistence`
 * (zero Web Locks needed: immutable 52-bit op IDs make `<StrictMode>` remounts,
 * cloned tabs, and multiple live editors for the same note on one page safe by construction):
 *   1. `flushSync` on remote edits + `welcome` so React commits the updated `<textarea>`
 *      DOM value BEFORE the next local keystroke can fire.
 *   2. Synchronous `useLayoutEffect` caret restoration using tombstone-safe UTF-16 `CursorAnchor`s.
 *   3. IME composition buffering (`onCompositionStart` / `onCompositionEnd`).
 *   4. Latched storage-full warning, copyable rejected draft recovery, and `Cmd/Ctrl+Z` undo/redo.
 */

import {
  useCallback,
  useEffect,
  useLayoutEffect,
  useRef,
  useState,
  type ChangeEvent,
  type CompositionEvent,
  type KeyboardEvent,
  type RefObject,
} from "react"
import { flushSync } from "react-dom"
import type { CursorAnchor, FugueOp } from "./fugue.js"
import {
  DEFAULT_OPS_CHUNK_SIZE,
  SyncClient,
  type RejectedRollbackResult,
  type RoomMismatchInfo,
  type SyncWelcomeMessage,
} from "./sync.js"
import {
  StorageSyncPersistence,
  WebSocketSyncDriver,
  type ConnectionStatus,
  type StorageLike,
  type WebSocketLike,
} from "./browser.js"

export interface UseFugueTextareaOptions {
  /** WebSocket endpoint URL (or factory). Pass `null` to run offline/local-only without opening a socket. */
  url: string | (() => string) | null
  /** Optional storage key for CRDT op-union offline draft persistence. Include note ID (and pass `userId` for multi-user apps). */
  storageKey?: string
  /** Optional authenticated user ID — namespaces `storageKey` so another user on the same browser never inherits this user's drafts. */
  userId?: string
  /** Optional logical room/note ID enforced against `welcome.roomId` to prevent cross-note uploads. */
  roomId?: string
  /** Storage backend for `storageKey` (`"local"`, `"session"`, or custom `StorageLike`; default `"local"`). */
  storage?: "local" | "session" | StorageLike | null
  /** Max ops per outbound WebSocket message (default 1,000). */
  chunkSize?: number
  /** Custom WebSocket factory (useful for testing). */
  createSocket?: (url: string) => WebSocketLike
  /** Disable local editing & keyboard undo/redo (e.g. read-only viewer role). */
  readOnly?: boolean
  /** Callback invoked when the server rejects an edit batch and rolls back unsynced ops. */
  onRejected?: (result: RejectedRollbackResult) => void
  /** Callback invoked when the server's `roomId` or `roomEpoch` mismatches this client's bound room. */
  onRoomMismatch?: (info: RoomMismatchInfo) => void
}

export interface FugueTextareaProps {
  ref: RefObject<HTMLTextAreaElement | null>
  value: string
  readOnly?: boolean
  onChange: (e: ChangeEvent<HTMLTextAreaElement>) => void
  onKeyDown: (e: KeyboardEvent<HTMLTextAreaElement>) => void
  onCompositionStart: (e: CompositionEvent<HTMLTextAreaElement>) => void
  onCompositionEnd: (e: CompositionEvent<HTMLTextAreaElement>) => void
}

export interface UseFugueTextareaResult {
  textareaProps: FugueTextareaProps
  text: string
  status: ConnectionStatus
  canUndo: boolean
  canRedo: boolean
  undo: () => void
  redo: () => void
  hasUnsyncedOps: boolean
  nodeCount: number
  rejectedDraft: RejectedRollbackResult | null
  dismissRejectedDraft: () => void
  roomMismatch: RoomMismatchInfo | null
  storageWarningVisible: boolean
  dismissStorageWarning: () => void
  goOffline: () => void
  goOnline: () => void
  client: SyncClient
}

function resolveStorage(opt: UseFugueTextareaOptions["storage"]): StorageLike | null {
  if (opt === null) return null
  if (typeof opt === "object" && opt !== null) return opt
  if (typeof window === "undefined") return null
  try {
    return opt === "session" ? window.sessionStorage : window.localStorage
  } catch {
    return null
  }
}

function extractUrlScope(url: string | (() => string) | null): string | null {
  if (typeof url !== "string" || url.length === 0) return null
  try {
    const parsed = new URL(url, "http://localhost")
    return `${parsed.origin}${parsed.pathname}`
  } catch {
    return url
  }
}

export function useFugueTextarea(options: UseFugueTextareaOptions): UseFugueTextareaResult {
  const {
    url,
    storageKey,
    userId,
    roomId,
    storage: storageOpt = "local",
    chunkSize = DEFAULT_OPS_CHUNK_SIZE,
    createSocket,
    readOnly = false,
    onRejected,
    onRoomMismatch,
  } = options

  const onRejectedRef = useRef(onRejected)
  onRejectedRef.current = onRejected
  const onRoomMismatchRef = useRef(onRoomMismatch)
  onRoomMismatchRef.current = onRoomMismatch

  const urlRef = useRef(url)
  urlRef.current = url
  const createSocketRef = useRef(createSocket)
  createSocketRef.current = createSocket
  // Stable effect key so passing an inline `url={() => ...}` never triggers reconnect loops
  const urlKey = typeof url === "string" ? url : url ? "__fn__" : null
  const urlScope = extractUrlScope(url)

  const persistenceRef = useRef<StorageSyncPersistence | null>(null)
  const clientRef = useRef<SyncClient | null>(null)
  const initKeyRef = useRef<string | undefined>(undefined)
  // Scope client identity to `(storageKey, userId, roomId, urlScope)` so switching
  // note URLs (with or without a fixed `storageKey`) NEVER reuses note 1's `SyncClient`!
  const initKey = JSON.stringify([
    storageKey ?? null,
    userId ?? null,
    roomId ?? null,
    urlScope ?? null,
  ])

  const isComposingRef = useRef(false)
  const pendingWelcomeRef = useRef<SyncWelcomeMessage | null>(null)
  const pendingRemoteOpsRef = useRef<FugueOp[]>([])
  const pendingCaretRef = useRef<{ start: CursorAnchor; end: CursorAnchor } | null>(null)

  if (!clientRef.current || initKeyRef.current !== initKey) {
    if (clientRef.current && initKeyRef.current !== undefined) {
      persistenceRef.current?.save(clientRef.current)
    }
    initKeyRef.current = initKey
    const storageObj = storageKey ? resolveStorage(storageOpt) : null
    const persistence = storageKey
      ? new StorageSyncPersistence(storageObj, storageKey, {
          userId,
          roomId,
          urlScope: urlScope ?? undefined,
        })
      : null
    persistenceRef.current = persistence
    clientRef.current = persistence?.load() ?? new SyncClient([], [], { roomId: roomId ?? null })
    isComposingRef.current = false
    pendingWelcomeRef.current = null
    pendingRemoteOpsRef.current = []
    pendingCaretRef.current = null
  }

  const client = clientRef.current
  const driverRef = useRef<WebSocketSyncDriver | null>(null)
  const textareaRef = useRef<HTMLTextAreaElement | null>(null)

  const [displayValue, setDisplayValue] = useState<string>(() => client.getText())
  const [status, setStatus] = useState<ConnectionStatus>(url ? "connecting" : "offline")
  const [metaTick, setMetaTick] = useState(0)
  const [rejectedDraft, setRejectedDraft] = useState<RejectedRollbackResult | null>(null)
  const [roomMismatch, setRoomMismatch] = useState<RoomMismatchInfo | null>(null)
  const [storageWarningVisible, setStorageWarningVisible] = useState<boolean>(
    () => persistenceRef.current?.isWarningVisible() ?? false,
  )

  const captureCaret = useCallback((): { start: CursorAnchor; end: CursorAnchor } | null => {
    const el = textareaRef.current
    if (!el || typeof document === "undefined" || document.activeElement !== el) {
      return null
    }
    const curClient = clientRef.current!
    const startOff = curClient.utf16ToOffset(el.selectionStart ?? 0)
    const endOff = curClient.utf16ToOffset(el.selectionEnd ?? startOff)
    return {
      start: curClient.createAnchor(startOff, "right"),
      end: curClient.createAnchor(endOff, "right"),
    }
  }, [])

  useLayoutEffect(() => {
    const pending = pendingCaretRef.current
    const el = textareaRef.current
    if (!pending || !el) return
    pendingCaretRef.current = null
    if (typeof document !== "undefined" && document.activeElement !== el) return
    const curClient = clientRef.current!
    const startUtf16 = curClient.offsetToUtf16(curClient.resolveAnchor(pending.start))
    const endUtf16 = curClient.offsetToUtf16(curClient.resolveAnchor(pending.end))
    el.setSelectionRange(startUtf16, Math.max(startUtf16, endUtf16))
  }, [displayValue, metaTick])

  const applyWelcomeNow = useCallback(
    (
      msg: SyncWelcomeMessage,
    ): { chunks: FugueOp[][]; mismatch: RoomMismatchInfo | null } => {
      const curClient = clientRef.current!
      const prevText = curClient.getText()
      const anchors = captureCaret()
      const res = curClient.onWelcome(msg, chunkSize)
      if (res.mismatch) {
        setRoomMismatch(res.mismatch)
        setMetaTick((t) => t + 1)
        return { chunks: [], mismatch: res.mismatch }
      }
      setRoomMismatch(null)
      const nextText = curClient.getText()
      if (nextText !== prevText) {
        if (anchors) pendingCaretRef.current = anchors
        flushSync(() => {
          setDisplayValue(nextText)
          setMetaTick((t) => t + 1)
        })
      } else {
        setMetaTick((t) => t + 1)
      }
      return { chunks: res.chunks, mismatch: null }
    },
    [captureCaret, chunkSize],
  )

  const applyRemoteOpsNow = useCallback(
    (ops: FugueOp[]): void => {
      if (ops.length === 0) return
      const curClient = clientRef.current!
      const prevText = curClient.getText()
      const anchors = captureCaret()
      curClient.onRemoteOps(ops)
      const nextText = curClient.getText()
      if (nextText !== prevText) {
        if (anchors) pendingCaretRef.current = anchors
        flushSync(() => {
          setDisplayValue(nextText)
          setMetaTick((t) => t + 1)
        })
      } else {
        setMetaTick((t) => t + 1)
      }
    },
    [captureCaret],
  )

  useEffect(() => {
    const curClient = clientRef.current!
    const persistence = persistenceRef.current
    setDisplayValue(curClient.getText())
    setRejectedDraft(null)
    setRoomMismatch(curClient.getRoomMismatch())
    setStorageWarningVisible(persistence?.isWarningVisible() ?? false)

    const unsubWarning = persistence
      ? persistence.subscribeWarning((visible) => setStorageWarningVisible(visible))
      : () => {}

    const handleBeforeUnload = () => {
      persistence?.save(curClient)
    }
    if (typeof window !== "undefined" && typeof window.addEventListener === "function") {
      window.addEventListener("beforeunload", handleBeforeUnload)
      window.addEventListener("pagehide", handleBeforeUnload)
    }

    let driver: WebSocketSyncDriver | null = null
    if (!urlKey) {
      setStatus("offline")
    } else {
      driver = new WebSocketSyncDriver(curClient, {
        url: () => {
          const cur = urlRef.current
          return typeof cur === "function" ? cur() : (cur ?? "")
        },
        chunkSize,
        createSocket: createSocketRef.current
          ? (u) => createSocketRef.current!(u)
          : undefined,
        persistence,
        onStatusChange: (next) => setStatus(next),
        onWelcomeMessage: (msg) => {
          if (isComposingRef.current) {
            pendingWelcomeRef.current = msg
            return null
          }
          return applyWelcomeNow(msg)
        },
        onRemoteOpsMessage: (ops) => {
          if (isComposingRef.current) {
            pendingRemoteOpsRef.current.push(...ops)
            return
          }
          applyRemoteOpsNow(ops)
        },
        onAck: () => {
          setMetaTick((t) => t + 1)
        },
        onRejected: (result) => {
          setRejectedDraft(result)
          flushSync(() => {
            setDisplayValue(curClient.getText())
            setMetaTick((t) => t + 1)
          })
          onRejectedRef.current?.(result)
        },
        onRoomMismatch: (info) => {
          setRoomMismatch(info)
          onRoomMismatchRef.current?.(info)
        },
      })
      driverRef.current = driver
      driver.connect()
    }

    return () => {
      unsubWarning()
      if (typeof window !== "undefined" && typeof window.removeEventListener === "function") {
        window.removeEventListener("beforeunload", handleBeforeUnload)
        window.removeEventListener("pagehide", handleBeforeUnload)
      }
      persistence?.save(curClient)
      driver?.destroy()
      if (driverRef.current === driver) driverRef.current = null
    }
  }, [urlKey, initKey, chunkSize, applyWelcomeNow, applyRemoteOpsNow])

  const onChange = useCallback(
    (e: ChangeEvent<HTMLTextAreaElement>) => {
      if (readOnly) return
      const nextVal = e.target.value
      if (isComposingRef.current) {
        setDisplayValue(nextVal)
        return
      }
      const curClient = clientRef.current!
      const res = curClient.applyLocalText(nextVal, chunkSize)
      setDisplayValue(curClient.getText())
      setMetaTick((t) => t + 1)
      if (res.chunks.length > 0) {
        driverRef.current?.sendChunks(res.chunks)
      }
      if (res.ops.length > 0) {
        persistenceRef.current?.save(curClient)
      }
    },
    [readOnly, chunkSize],
  )

  const onCompositionStart = useCallback(() => {
    isComposingRef.current = true
  }, [])

  const onCompositionEnd = useCallback(
    (e: CompositionEvent<HTMLTextAreaElement>) => {
      isComposingRef.current = false
      if (readOnly) return
      const curClient = clientRef.current!
      const el = e.currentTarget
      const localRes = curClient.applyLocalText(el.value, chunkSize)
      if (localRes.chunks.length > 0) {
        driverRef.current?.sendChunks(localRes.chunks)
      }

      const startOff = curClient.utf16ToOffset(el.selectionStart ?? el.value.length)
      const endOff = curClient.utf16ToOffset(el.selectionEnd ?? startOff)
      const startAnchor = curClient.createAnchor(startOff, "right")
      const endAnchor = curClient.createAnchor(endOff, "right")

      const bufferedWelcome = pendingWelcomeRef.current
      const bufferedOps = pendingRemoteOpsRef.current
      pendingWelcomeRef.current = null
      pendingRemoteOpsRef.current = []

      if (bufferedWelcome) {
        const wRes = curClient.onWelcome(bufferedWelcome, chunkSize)
        if (wRes.mismatch) {
          setRoomMismatch(wRes.mismatch)
          driverRef.current?.goOffline()
          onRoomMismatchRef.current?.(wRes.mismatch)
        } else {
          driverRef.current?.sendChunks(wRes.chunks)
        }
      }
      if (bufferedOps.length > 0) {
        curClient.onRemoteOps(bufferedOps)
      }

      persistenceRef.current?.save(curClient)
      pendingCaretRef.current = { start: startAnchor, end: endAnchor }
      flushSync(() => {
        setDisplayValue(curClient.getText())
        setMetaTick((t) => t + 1)
      })
    },
    [readOnly, chunkSize],
  )

  const performUndoRedo = useCallback(
    (kind: "undo" | "redo") => {
      if (readOnly || isComposingRef.current) return
      const curClient = clientRef.current!
      const res = kind === "undo" ? curClient.undo(chunkSize) : curClient.redo(chunkSize)
      if (res.caretAnchor) {
        pendingCaretRef.current = { start: res.caretAnchor, end: res.caretAnchor }
      }
      flushSync(() => {
        setDisplayValue(curClient.getText())
        setMetaTick((t) => t + 1)
      })
      if (res.chunks.length > 0) {
        driverRef.current?.sendChunks(res.chunks)
      }
      if (res.ops.length > 0) {
        persistenceRef.current?.save(curClient)
      }
    },
    [readOnly, chunkSize],
  )

  const undo = useCallback(() => performUndoRedo("undo"), [performUndoRedo])
  const redo = useCallback(() => performUndoRedo("redo"), [performUndoRedo])

  const onKeyDown = useCallback(
    (e: KeyboardEvent<HTMLTextAreaElement>) => {
      if (readOnly || isComposingRef.current) return
      const mod = e.metaKey || e.ctrlKey
      if (!mod || e.altKey) return
      const key = e.key.toLowerCase()
      if (key === "z" && !e.shiftKey) {
        e.preventDefault()
        undo()
      } else if ((key === "z" && e.shiftKey) || key === "y") {
        e.preventDefault()
        redo()
      }
    },
    [readOnly, undo, redo],
  )

  const dismissRejectedDraft = useCallback(() => setRejectedDraft(null), [])
  const dismissStorageWarning = useCallback(() => {
    persistenceRef.current?.dismissWarning()
  }, [])
  const goOffline = useCallback(() => driverRef.current?.goOffline(), [])
  const goOnline = useCallback(() => driverRef.current?.goOnline(), [])

  void metaTick

  return {
    textareaProps: {
      ref: textareaRef,
      value: displayValue,
      readOnly: readOnly || undefined,
      onChange,
      onKeyDown,
      onCompositionStart,
      onCompositionEnd,
    },
    text: displayValue,
    status,
    canUndo: client.canUndo(),
    canRedo: client.canRedo(),
    undo,
    redo,
    hasUnsyncedOps: client.hasUnsyncedOps(),
    nodeCount: client.getNodeCount(),
    rejectedDraft,
    dismissRejectedDraft,
    roomMismatch,
    storageWarningVisible,
    dismissStorageWarning,
    goOffline,
    goOnline,
    client,
  }
}
