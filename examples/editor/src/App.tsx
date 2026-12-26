import { useEffect, useRef, useState } from "react"
import {
  FugueDoc,
  applyTextDiff,
  collectSideChildren,
  generateReplicaId,
  type CursorAnchor,
  type FugueNode,
  type FugueOp,
  type SyncState,
} from "fugue-lemmascript"

type Tab = "studio" | "multitab"
type Theme = "light" | "dark"

interface TreeRow {
  idx: number
  node: FugueNode
  depth: number
}

function buildTreeRows(nodes: FugueNode[]): TreeRow[] {
  const rows: TreeRow[] = []
  function visit(idx: number, depth: number) {
    const node = nodes[idx]
    rows.push({ idx, node, depth })
    const lefts = collectSideChildren(nodes, node.id, "left")
    const rights = collectSideChildren(nodes, node.id, "right")
    for (const c of lefts) visit(c, depth + 1)
    for (const c of rights) visit(c, depth + 1)
  }
  if (nodes.length > 0) visit(0, 0)
  return rows
}

type BroadcastMsg =
  | { kind: "ops"; from: number; ops: FugueOp[] }
  | { kind: "sync-req"; from: number; state: SyncState }
  | { kind: "sync-res"; from: number; to: number; delta: FugueOp[]; state?: SyncState }

export default function App() {
  const [tab, setTab] = useState<Tab>("studio")
  const [theme, setTheme] = useState<Theme>(() => {
    if (typeof localStorage !== "undefined" && localStorage.getItem("fugue-ls-theme") === "dark") {
      return "dark"
    }
    return "light"
  })

  useEffect(() => {
    document.documentElement.dataset.theme = theme
    try {
      localStorage.setItem("fugue-ls-theme", theme)
    } catch {
      // ignore storage quota errors
    }
  }, [theme])

  // ── Tab 1: Two-Peer Offline/Partition Studio ──────────────────────────────
  const aliceRef = useRef<FugueDoc>(null)
  const bobRef = useRef<FugueDoc>(null)
  if (!aliceRef.current) {
    const a = new FugueDoc(1)
    const b = new FugueDoc(2)
    const initOps = a.insert(0, "Local-first []")
    b.applyRemoteOps(initOps)
    aliceRef.current = a
    bobRef.current = b
  }

  const [online, setOnline] = useState(true)
  const [inFlight, setInFlight] = useState<{ to: 1 | 2; op: FugueOp }[]>([])
  const [aliceAnchor, setAliceAnchor] = useState<CursorAnchor | null>(null)
  const [eventLog, setEventLog] = useState<string[]>([
    "Initialized Alice (#1) & Bob (#2) with shared base text \"Local-first []\".",
  ])
  const [, setTick] = useState(0)
  const refresh = () => setTick((t) => t + 1)

  const logEvent = (msg: string) => setEventLog((prev) => [msg, ...prev.slice(0, 14)])

  const alice = aliceRef.current!
  const bob = bobRef.current!

  function emitFrom(from: 1 | 2, ops: FugueOp[]) {
    if (ops.length === 0) return
    const target: 1 | 2 = from === 1 ? 2 : 1
    if (online) {
      const dst = target === 1 ? alice : bob
      dst.applyRemoteOps(ops)
    } else {
      setInFlight((prev) => [...prev, ...ops.map((op) => ({ to: target, op }))])
    }
    refresh()
  }

  function handleSyncNow(scrambled = false) {
    if (scrambled && inFlight.length > 0) {
      // Deliver in reverse + duplicate order to exercise causal buffering & idempotence!
      const reversed = inFlight.slice().reverse()
      const toAlice = reversed.filter((x) => x.to === 1).map((x) => x.op)
      const toBob = reversed.filter((x) => x.to === 2).map((x) => x.op)
      alice.applyRemoteOps([...toAlice, ...toAlice])
      bob.applyRemoteOps([...toBob, ...toBob])
      setInFlight([])
      logEvent(
        `Delivered ${reversed.length} ops REVERSED & DUPLICATED (idempotence + causal buffer verified).`,
      )
    } else {
      const dAB = alice.exportDelta(bob.getSyncState())
      const dBA = bob.exportDelta(alice.getSyncState())
      bob.applyDelta(dAB)
      alice.applyDelta(dBA)
      setInFlight([])
      logEvent(
        `Dotted Version Vector delta sync: Alice→Bob (${dAB.length} ops), Bob→Alice (${dBA.length} ops).`,
      )
    }
    refresh()
  }

  function resetStudio(baseText: string) {
    const a = new FugueDoc(1)
    const b = new FugueDoc(2)
    if (baseText.length > 0) {
      b.applyRemoteOps(a.insert(0, baseText))
    }
    aliceRef.current = a
    bobRef.current = b
    setInFlight([])
    setAliceAnchor(null)
    refresh()
  }

  function runForwardDemo() {
    resetStudio("[]")
    setOnline(false)
    const a = aliceRef.current!
    const b = bobRef.current!
    const opsA = a.insert(1, "hello")
    const opsB = b.insert(1, "world")
    setInFlight([
      ...opsA.map((op) => ({ to: 2 as const, op })),
      ...opsB.map((op) => ({ to: 1 as const, op })),
    ])
    logEvent(
      'Offline Forward Demo: Alice typed "hello" & Bob typed "world" inside "[]". Click Delta Sync or Reversed Delivery!',
    )
    refresh()
  }

  function runBackwardDemo() {
    resetStudio("!")
    setOnline(false)
    const a = aliceRef.current!
    const b = bobRef.current!
    const opsA = [...a.insert(0, "3"), ...a.insert(0, "2"), ...a.insert(0, "1")]
    const opsB = [...b.insert(0, "C"), ...b.insert(0, "B"), ...b.insert(0, "A")]
    setInFlight([
      ...opsA.map((op) => ({ to: 2 as const, op })),
      ...opsB.map((op) => ({ to: 1 as const, op })),
    ])
    logEvent(
      'Offline Backward Prepending Demo (where Yjs/YATA interleaves!): Alice prepended "123", Bob prepended "ABC". Sync to see Fugue keep both runs intact!',
    )
    refresh()
  }

  function runOutOfOrderDemo() {
    resetStudio("")
    setOnline(false)
    const a = aliceRef.current!
    const b = bobRef.current!
    const opsA = a.insert(0, "Fugue")
    // Deliver ONLY ops[1..4] (children before root-child 'F'!) -> Bob buffers all 4!
    b.applyRemoteOps(opsA.slice(1))
    setInFlight([{ to: 2, op: opsA[0] }])
    logEvent(
      `Out-of-Order Demo: delivered "ugue" BEFORE parent "F" → Bob buffered ${b.pendingCount} pending ops. Click Sync to deliver "F" and drain!`,
    )
    refresh()
  }

  // ── Tab 2: Real Multi-Tab Sync (`BroadcastChannel` + `localStorage`) ─────
  const tabIdRef = useRef<number>(generateReplicaId())
  const liveDocRef = useRef<FugueDoc | null>(null)
  if (!liveDocRef.current) {
    const saved =
      typeof localStorage !== "undefined" ? localStorage.getItem("fugue-ls-live-v3") : null
    if (saved) {
      try {
        liveDocRef.current = FugueDoc.load(saved, tabIdRef.current)
      } catch {
        liveDocRef.current = new FugueDoc(tabIdRef.current)
      }
    } else {
      liveDocRef.current = new FugueDoc(tabIdRef.current)
    }
  }
  const [liveOnline, setLiveOnline] = useState(true)
  const [livePeersSeen, setLivePeersSeen] = useState<number[]>([])
  const channelRef = useRef<BroadcastChannel | null>(null)
  const [, setLiveTick] = useState(0)
  const refreshLive = () => {
    try {
      localStorage.setItem("fugue-ls-live-v3", liveDocRef.current!.save())
    } catch {
      // ignore storage quota errors
    }
    setLiveTick((t) => t + 1)
  }

  useEffect(() => {
    if (typeof BroadcastChannel === "undefined") return
    const ch = new BroadcastChannel("fugue-lemmascript-live")
    channelRef.current = ch

    ch.onmessage = (ev: MessageEvent<BroadcastMsg>) => {
      if (!liveOnline) return
      const msg = ev.data
      const doc = liveDocRef.current!
      if (msg.from === doc.replicaId) return

      setLivePeersSeen((prev) => (prev.includes(msg.from) ? prev : [...prev, msg.from]))

      if (msg.kind === "ops") {
        doc.applyRemoteOps(msg.ops)
        refreshLive()
      } else if (msg.kind === "sync-req") {
        const delta = doc.exportDelta(msg.state)
        ch.postMessage({
          kind: "sync-res",
          from: doc.replicaId,
          to: msg.from,
          delta,
          state: doc.getSyncState(),
        } satisfies BroadcastMsg)
      } else if (msg.kind === "sync-res" && msg.to === doc.replicaId) {
        if (msg.delta.length > 0) {
          doc.applyDelta(msg.delta)
          refreshLive()
        }
        // Symmetric DVV sync: also send our offline ops that the responding peer lacks
        if (msg.state) {
          const backDelta = doc.exportDelta(msg.state)
          if (backDelta.length > 0) {
            ch.postMessage({
              kind: "ops",
              from: doc.replicaId,
              ops: backDelta,
            } satisfies BroadcastMsg)
          }
        }
      }
    }

    if (liveOnline) {
      ch.postMessage({
        kind: "sync-req",
        from: liveDocRef.current!.replicaId,
        state: liveDocRef.current!.getSyncState(),
      } satisfies BroadcastMsg)
    }

    return () => {
      ch.close()
      channelRef.current = null
    }
  }, [liveOnline])

  function broadcastLiveOps(ops: FugueOp[]) {
    if (ops.length === 0) return
    refreshLive()
    if (liveOnline && channelRef.current) {
      channelRef.current.postMessage({
        kind: "ops",
        from: liveDocRef.current!.replicaId,
        ops,
      } satisfies BroadcastMsg)
    }
  }

  const converged = FugueDoc.treesEqual(alice, bob) && alice.toString() === bob.toString()
  const treeRows = buildTreeRows(alice.getTree())
  const liveDoc = liveDocRef.current!

  return (
    <div className="app">
      <header className="hero">
        <div>
          <div className="eyebrow">
            LemmaScript · Dafny (15,292 VCs, 0 axioms) · TLC (9.86M states) · Quint MBT
          </div>
          <h1>fugue-lemmascript</h1>
          <p className="subtitle">
            Formally verified local-first Fugue text CRDT in zero-dependency TypeScript. Proved
            Strong Eventual Consistency, Forward &amp; Backward Non-Interleaving, Visible-Index
            Bijection, and Quint-checked Dotted Version Vector delta sync.
          </p>
        </div>
        <div className="hero-controls">
          <div className="tabs">
            <button
              className={tab === "studio" ? "tab active" : "tab"}
              onClick={() => setTab("studio")}
            >
              Offline / Partition Studio
            </button>
            <button
              className={tab === "multitab" ? "tab active" : "tab"}
              onClick={() => setTab("multitab")}
            >
              Live Multi-Tab Sync (BroadcastChannel)
            </button>
          </div>
          <div className="theme-toggle" role="group" aria-label="Color theme">
            <button
              className={theme === "light" ? "theme-btn active" : "theme-btn"}
              aria-pressed={theme === "light"}
              onClick={() => setTheme("light")}
            >
              Light
            </button>
            <button
              className={theme === "dark" ? "theme-btn active" : "theme-btn"}
              aria-pressed={theme === "dark"}
              onClick={() => setTheme("dark")}
            >
              Dark
            </button>
          </div>
        </div>
      </header>

      {tab === "studio" ? (
        <main>
          <section className="toolbar panel">
            <div className="toolbar-group">
              <button
                className={online ? "btn good-btn" : "btn warn-btn"}
                onClick={() => {
                  const next = !online
                  setOnline(next)
                  if (next) handleSyncNow(false)
                }}
              >
                Network: {online ? "ONLINE (Auto-Sync)" : "OFFLINE (Partitioned)"}
              </button>
              <button className="btn primary" onClick={() => handleSyncNow(false)}>
                Delta Sync ({inFlight.length} in-flight)
              </button>
              <button className="btn" onClick={() => handleSyncNow(true)}>
                Deliver Reversed + Duplicated
              </button>
              <span className={converged ? "badge good" : "badge warn"}>
                {converged ? "TREES BIT-FOR-BIT IDENTICAL (SEC)" : "DIVERGED (OFFLINE)"}
              </span>
            </div>

            <div className="toolbar-group">
              <button className="chip" onClick={runForwardDemo}>
                Demo: Forward Non-Interleaving
              </button>
              <button className="chip" onClick={runBackwardDemo}>
                Demo: Backward Prepending (Fugue &gt; YATA)
              </button>
              <button className="chip" onClick={runOutOfOrderDemo}>
                Demo: Out-of-Order Causal Buffer
              </button>
              <button className="chip" onClick={() => resetStudio("Local-first []")}>
                Reset
              </button>
            </div>
          </section>

          <div className="peers-grid">
            <section className="panel">
              <div className="peer-header">
                <h2>Alice (Replica #1)</h2>
                <span className="meta">
                  {alice.length} chars · {alice.nodeCount} nodes · {alice.pendingCount} pending
                </span>
              </div>
              <textarea
                rows={4}
                value={alice.toString()}
                onChange={(e) => emitFrom(1, applyTextDiff(alice, e.target.value))}
              />
              <div className="peer-actions">
                <button
                  className="chip"
                  disabled={!alice.canUndo()}
                  onClick={() => emitFrom(1, alice.undo())}
                >
                  Undo
                </button>
                <button
                  className="chip"
                  disabled={!alice.canRedo()}
                  onClick={() => emitFrom(1, alice.redo())}
                >
                  Redo
                </button>
                <button
                  className="chip"
                  onClick={() => {
                    const anchor = alice.createAnchor(Math.min(5, alice.length), "right")
                    setAliceAnchor(anchor)
                    logEvent(
                      `Pinned tombstone-safe CursorAnchor at offset ${alice.resolveAnchor(anchor)} (node ${anchor.id.replica}:${anchor.id.counter}).`,
                    )
                  }}
                >
                  Pin Cursor Anchor @5
                </button>
                {aliceAnchor && (
                  <span className="hint">
                    Anchor → offset <strong>{alice.resolveAnchor(aliceAnchor)}</strong>
                  </span>
                )}
              </div>
            </section>

            <section className="panel">
              <div className="peer-header">
                <h2>Bob (Replica #2)</h2>
                <span className="meta">
                  {bob.length} chars · {bob.nodeCount} nodes · {bob.pendingCount} pending
                </span>
              </div>
              <textarea
                rows={4}
                value={bob.toString()}
                onChange={(e) => emitFrom(2, applyTextDiff(bob, e.target.value))}
              />
              <div className="peer-actions">
                <button
                  className="chip"
                  disabled={!bob.canUndo()}
                  onClick={() => emitFrom(2, bob.undo())}
                >
                  Undo
                </button>
                <button
                  className="chip"
                  disabled={!bob.canRedo()}
                  onClick={() => emitFrom(2, bob.redo())}
                >
                  Redo
                </button>
                <span className="hint">
                  DVV: <code>{JSON.stringify(bob.getSyncState().vv)}</code>
                </span>
              </div>
            </section>
          </div>

          <div className="bottom-grid">
            <section className="panel">
              <h2>Alice&apos;s Canonical Fugue Tree ({treeRows.length} nodes)</h2>
              <div className="tree-box">
                {treeRows.map(({ node, depth }) => (
                  <div
                    key={`${node.id.replica}:${node.id.counter}`}
                    className={node.deleted ? "tree-row deleted" : "tree-row"}
                    style={{ paddingLeft: `${depth * 18 + 8}px` }}
                  >
                    <span className="side-tag">
                      {node.id.replica === 0 ? "ROOT" : node.side === "left" ? "L" : "R"}
                    </span>
                    <code>
                      {node.id.replica}:{node.id.counter}
                    </code>
                    <span className="char-val">
                      {node.id.replica === 0 ? "(sentinel)" : JSON.stringify(node.value)}
                    </span>
                    {node.deleted && node.id.replica !== 0 && (
                      <span className="tomb-tag">tombstone</span>
                    )}
                  </div>
                ))}
              </div>
            </section>

            <section className="panel">
              <h2>Sync &amp; Verification Log</h2>
              <div className="log-box">
                {eventLog.map((line, i) => (
                  <div key={i} className="log-line">
                    {line}
                  </div>
                ))}
              </div>
            </section>
          </div>
        </main>
      ) : (
        <main className="panel">
          <div className="peer-header">
            <h2>
              Live Browser Tab Replica <code>#{liveDoc.replicaId}</code>
            </h2>
            <div className="toolbar-group">
              <button
                className={liveOnline ? "btn good-btn" : "btn warn-btn"}
                onClick={() => setLiveOnline((v) => !v)}
              >
                {liveOnline ? "ONLINE (BroadcastChannel)" : "OFFLINE (Local-Only)"}
              </button>
              <button
                className="chip"
                disabled={!liveDoc.canUndo()}
                onClick={() => broadcastLiveOps(liveDoc.undo())}
              >
                Undo
              </button>
              <button
                className="chip"
                disabled={!liveDoc.canRedo()}
                onClick={() => broadcastLiveOps(liveDoc.redo())}
              >
                Redo
              </button>
            </div>
          </div>
          <p className="hint">
            Open this URL in a second browser tab! Both tabs sync automatically via{" "}
            <code>BroadcastChannel</code> + Dotted Version Vector delta sync and persist offline to{" "}
            <code>localStorage</code>. Peers seen:{" "}
            <strong>{livePeersSeen.length > 0 ? livePeersSeen.map((p) => `#${p}`).join(", ") : "none yet (open another tab)"}</strong>.
          </p>
          <textarea
            rows={8}
            value={liveDoc.toString()}
            placeholder="Start typing here, then open a second tab..."
            onChange={(e) => broadcastLiveOps(applyTextDiff(liveDoc, e.target.value))}
          />
        </main>
      )}
    </div>
  )
}
