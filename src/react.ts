/**
 * `fugue-lemmascript/react` — Optional React hook for collaborative `<textarea>` editing.
 *
 * Peer dependencies (`react` >= 18, `react-dom` >= 18) are optional and NEVER pulled
 * in by the core `fugue-lemmascript` or `fugue-lemmascript/browser` entrypoints.
 *
 * Solves every React-specific collaborative editing pitfall out of the box:
 *   1. `flushSync` on remote edits + `welcome` so React commits the updated `<textarea>`
 *      DOM value BEFORE the next local keystroke can fire (preventing concurrent typing loss).
 *   2. Synchronous `useLayoutEffect` caret restoration using tombstone-safe UTF-16 `CursorAnchor`s.
 *   3. IME composition buffering (`onCompositionStart` / `onCompositionEnd`): keeps controlled
 *      composition text intact and holds remote flushes until `compositionend` (preventing `ni你好`).
 *   4. Web Locks live cloned-tab deduplication (`claimTabLock` -> `dropUnsyncedOps`) BEFORE opening
 *      the WebSocket so cloned tabs never double offline drafts.
 *   5. Latched storage-full warning, copyable rejected draft recovery, and `Cmd/Ctrl+Z` undo/redo.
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
  type SyncWelcomeMessage,
} from "./sync.js"
import {
  StorageSyncPersistence,
  WebSocketSyncDriver,
  claimTabLock,
  type ConnectionStatus,
  type StorageLike,
  type WebSocketLike,
} from "./browser.js"

export interface UseFugueTextareaOptions {
  /** WebSocket endpoint URL (or factory). Pass `null` to run offline/local-only without opening a socket. */
  url: string | (() => string) | null
  /** Optional storage key for offline draft persistence + Web Locks cloned-tab dedup. */
  storageKey?: string
  /** Storage backend for `storageKey` (`"local"`, `"session"`, or custom `StorageLike`; default `"local"`). */
  storage?: "local" | "session" | StorageLike | null
  /** Web Lock prefix for live cloned-tab deduplication (default `"fugue-tab"`). */
  lockPrefix?: string
  /** Max ops per outbound WebSocket message (default 1,000). */
  chunkSize?: number
  /** Custom WebSocket factory (useful for testing). */
  createSocket?: (url: string) => WebSocketLike
  /** Disable local editing & keyboard undo/redo (e.g. read-only viewer role). */
  readOnly?: boolean
  /** Callback invoked when the server rejects an edit batch and rolls back unsynced ops. */
  onRejected?: (result: RejectedRollbackResult) => void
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

export function useFugueTextarea(options: UseFugueTextareaOptions): UseFugueTextareaResult {
  const {
    url,
    storageKey,
    storage: storageOpt = "local",
    lockPrefix = "fugue-tab",
    chunkSize = DEFAULT_OPS_CHUNK_SIZE,
    createSocket,
    readOnly = false,
    onRejected,
  } = options

  const onRejectedRef = useRef(onRejected)
  onRejectedRef.current = onRejected

  const urlRef = useRef(url)
  urlRef.current = url
  const createSocketRef = useRef(createSocket)
  createSocketRef.current = createSocket
  // Stable effect key so passing an inline `url={() => ...}` never triggers reconnect loops!
  const urlKey = typeof url === "string" ? url : url ? "__fn__" : null

  const persistenceRef = useRef<StorageSyncPersistence | null>(null)
  const clientRef = useRef<SyncClient | null>(null)
  const initKeyRef = useRef<string | undefined>(undefined)

  if (!clientRef.current || initKeyRef.current !== storageKey) {
    initKeyRef.current = storageKey
    const storageObj = storageKey ? resolveStorage(storageOpt) : null
    const persistence = storageKey ? new StorageSyncPersistence(storageObj, storageKey) : null
    persistenceRef.current = persistence
    let preferredTabId: string | undefined
    if (storageKey && typeof window !== "undefined") {
      try {
        preferredTabId = window.sessionStorage.getItem(`${storageKey}:tabId`) ?? undefined
      } catch {
        preferredTabId = undefined
      }
    }
    const loaded = persistence?.load({ preferredTabId }) ?? new SyncClient()
    if (storageKey && typeof window !== "undefined") {
      try {
        window.sessionStorage.setItem(`${storageKey}:tabId`, loaded.getOwnerTabId())
      } catch {
        // ignore sessionStorage errors
      }
    }
    clientRef.current = loaded
  }

  const client = clientRef.current
  const driverRef = useRef<WebSocketSyncDriver | null>(null)
  const textareaRef = useRef<HTMLTextAreaElement | null>(null)

  const isComposingRef = useRef(false)
  const pendingWelcomeRef = useRef<SyncWelcomeMessage | null>(null)
  const pendingRemoteOpsRef = useRef<FugueOp[]>([])
  const pendingCaretRef = useRef<{ start: CursorAnchor; end: CursorAnchor } | null>(null)

  const [displayValue, setDisplayValue] = useState<string>(() => client.getText())
  const [status, setStatus] = useState<ConnectionStatus>(url ? "connecting" : "offline")
  const [metaTick, setMetaTick] = useState(0)
  const [rejectedDraft, setRejectedDraft] = useState<RejectedRollbackResult | null>(null)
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

  // Restore caret synchronously right after React updates the controlled <textarea> value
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
    (msg: SyncWelcomeMessage): { chunks: FugueOp[][] } => {
      const curClient = clientRef.current!
      const prevText = curClient.getText()
      const anchors = captureCaret()
      const res = curClient.onWelcome(msg, chunkSize)
      const nextText = curClient.getText()
      if (anchors) {
        pendingCaretRef.current = {
          start: res.remapAnchor(anchors.start),
          end: res.remapAnchor(anchors.end),
        }
      }
      if (nextText !== prevText) {
        // Synchronous DOM flush prevents fast local keystrokes from diffing stale textarea text!
        flushSync(() => {
          setDisplayValue(nextText)
          setMetaTick((t) => t + 1)
        })
      } else {
        pendingCaretRef.current = null
        setMetaTick((t) => t + 1)
      }
      return { chunks: res.chunks }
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
        // Synchronous DOM flush eliminates the two-person concurrent-typing race!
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

  // Connect WebSocket driver AFTER claiming Web Lock (so live cloned tabs drop unsynced dupes first!)
  useEffect(() => {
    const curClient = clientRef.current!
    const persistence = persistenceRef.current
    setDisplayValue(curClient.getText())
    setStorageWarningVisible(persistence?.isWarningVisible() ?? false)

    let cancelled = false
    let releaseLock = () => {}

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

    async function start() {
      if (storageKey) {
        const lockRes = await claimTabLock(`${lockPrefix}:${storageKey}`, curClient.getOwnerTabId())
        if (cancelled) {
          lockRes.release()
          return
        }
        if (lockRes.isDuplicateLiveTab) {
          // Another live browser tab holds this ownerTabId's Web Lock!
          // Drop duplicate unsynced ops locally and switch to a brand-new per-tab ownerTabId
          // WITHOUT touching or erasing the original tab's per-tab draft key!
          curClient.dropUnsyncedOps()
          const freshTabId = new SyncClient().getOwnerTabId()
          curClient.setOwnerTabId(freshTabId)
          if (typeof window !== "undefined") {
            try {
              window.sessionStorage.setItem(`${storageKey}:tabId`, freshTabId)
            } catch {
              // ignore
            }
          }
          persistence?.save(curClient)
          setDisplayValue(curClient.getText())
          setMetaTick((t) => t + 1)
          const freshLock = await claimTabLock(`${lockPrefix}:${storageKey}`, freshTabId)
          if (cancelled) {
            freshLock.release()
            return
          }
          releaseLock = freshLock.release
        } else {
          releaseLock = lockRes.release
        }
      }

      if (cancelled || !urlKey) {
        if (!urlKey) setStatus("offline")
        return
      }

      const driver = new WebSocketSyncDriver(curClient, {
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
      })
      driverRef.current = driver
      driver.connect()
    }

    void start()

    return () => {
      cancelled = true
      unsubWarning()
      if (typeof window !== "undefined" && typeof window.removeEventListener === "function") {
        window.removeEventListener("beforeunload", handleBeforeUnload)
        window.removeEventListener("pagehide", handleBeforeUnload)
      }
      persistence?.save(curClient)
      driverRef.current?.destroy()
      driverRef.current = null
      releaseLock()
    }
  }, [urlKey, storageKey, lockPrefix, chunkSize, applyWelcomeNow, applyRemoteOpsNow])

  const onChange = useCallback(
    (e: ChangeEvent<HTMLTextAreaElement>) => {
      if (readOnly) return
      const nextVal = e.target.value
      if (isComposingRef.current) {
        // Keep controlled textarea synced to browser's live IME composition without mutating CRDT yet!
        setDisplayValue(nextVal)
        return
      }
      const curClient = clientRef.current!
      const res = curClient.applyLocalText(nextVal, chunkSize)
      setDisplayValue(curClient.getText())
      setMetaTick((t) => t + 1)
      if (res.chunks.length > 0) {
        driverRef.current?.sendChunks(res.chunks)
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

      // Capture caret right after composed text before draining buffered remote ops!
      const startOff = curClient.utf16ToOffset(el.selectionStart ?? el.value.length)
      const endOff = curClient.utf16ToOffset(el.selectionEnd ?? startOff)
      let startAnchor = curClient.createAnchor(startOff, "right")
      let endAnchor = curClient.createAnchor(endOff, "right")

      const bufferedWelcome = pendingWelcomeRef.current
      const bufferedOps = pendingRemoteOpsRef.current
      pendingWelcomeRef.current = null
      pendingRemoteOpsRef.current = []

      if (bufferedWelcome) {
        const wRes = curClient.onWelcome(bufferedWelcome, chunkSize)
        startAnchor = wRes.remapAnchor(startAnchor)
        endAnchor = wRes.remapAnchor(endAnchor)
        driverRef.current?.sendChunks(wRes.chunks)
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

  // Read live derived metadata on every render triggered by `displayValue` or `metaTick`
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
    storageWarningVisible,
    dismissStorageWarning,
    goOffline,
    goOnline,
    client,
  }
}
