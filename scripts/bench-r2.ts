/**
 * Reproducible R2 Interval DVV & Compressed Wire Protocol Benchmark Harness.
 *
 * Compares real JSON wire payload sizes between:
 *   - `v0.2` baseline: flat string-key DVV (`dots: "r:c"[]`, `deleted: "r:c"[]`),
 *     raw `FugueOp[]` deltas/ops/rejected snapshots, and per-op `ack.keys: string[]`
 *   - `v0.3` R2 (`v3` wire protocol): interval DVV (`WireSpanSyncState`),
 *     compact `WirePackedOp[]` tuples, and `ack` ID spans (`inserts`, `deletes`)
 *
 * Exact `v3` wire JSON encoding:
 *   - `hello`:    `{ type: "hello", syncState: { vv: { [r]: prefix }, dots: [r,s,len][], deleted: [r,s,len][] } }`
 *   - `welcome`:  `{ type: "welcome", roomId, delta: WirePackedOp[], serverSyncState: WireSpanSyncState, ... }`
 *   - `ops`:      `{ type: "ops", ops: WirePackedOp[] }`
 *   - `ack`:      `{ type: "ack", inserts: [r,s,len][], deletes: [r,s,len][] }`
 *   - `rejected`: `{ type: "rejected", reason, fullOps: WirePackedOp[], serverSyncState: WireSpanSyncState }`
 *
 * Usage:
 *   npm run bench:r2
 *   tsx scripts/bench-r2.ts --traces-dir /path/to/editing-traces
 *
 * Every workload verifies real JSON round-trip parsing (`parseClientMessage`,
 * `parseServerMessage`) and bit-for-bit tree convergence (`FugueDoc.treesEqual`)!
 */

import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { join } from "node:path"
import { gunzipSync } from "node:zlib"
import { performance } from "node:perf_hooks"
import {
  computeVerifiedSyncState,
  encodeIdSpans,
  encodePackedLog,
  FugueDoc,
  fugueIdLess,
  fugueOpKey,
  packLog,
  packSortedIdsToSpans,
  parseClientMessage,
  parseServerMessage,
  SyncClient,
  SyncRoom,
  type FugueId,
  type FugueOp,
} from "../src/index.js"

function mulberry32(seed: number): () => number {
  let a = seed >>> 0
  return () => {
    a |= 0
    a = (a + 0x6d2b79f5) | 0
    let t = Math.imul(a ^ (a >>> 15), 1 | a)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

function fmtBytes(bytes: number): string {
  if (bytes >= 1024 * 1024) return `${(bytes / (1024 * 1024)).toFixed(2)} MiB`
  if (bytes >= 1024) return `${(bytes / 1024).toFixed(1)} KiB`
  return `${bytes} B`
}

function fmtRatio(before: number, after: number): string {
  const r = before / Math.max(1, after)
  if (r >= 1000) return `${Math.round(r).toLocaleString("en-US")}x`
  if (r >= 100) return `${r.toFixed(0)}x`
  return `${r.toFixed(1)}x`
}

function makeV02WireSyncState(doc: FugueDoc): {
  vv: Record<number, number>
  dots: string[]
  deleted: string[]
} {
  const flat = computeVerifiedSyncState(doc.getTree())
  const vv: Record<number, number> = {}
  for (const e of flat.entries) vv[e.replica] = e.prefix
  return {
    vv,
    dots: flat.dots.map((d) => `${d.replica}:${d.counter}`),
    deleted: flat.deleted.map((d) => `${d.replica}:${d.counter}`),
  }
}

function sortDedupIds(ids: FugueId[]): FugueId[] {
  if (ids.length <= 1) return ids
  ids.sort((a, b) => (fugueIdLess(a, b) ? -1 : a.replica === b.replica && a.counter === b.counter ? 0 : 1))
  const out: FugueId[] = [ids[0]]
  for (let i = 1; i < ids.length; i++) {
    const prev = out[out.length - 1]
    const cur = ids[i]
    if (cur.replica !== prev.replica || cur.counter !== prev.counter) out.push(cur)
  }
  return out
}

function makeV3AckForOps(ops: readonly FugueOp[]) {
  const ins: FugueId[] = []
  const del: FugueId[] = []
  for (let i = 0; i < ops.length; i++) {
    const op = ops[i]
    if (op.tag === "insert") ins.push(op.id)
    else del.push(op.target)
  }
  return {
    type: "ack" as const,
    inserts: encodeIdSpans(packSortedIdsToSpans(sortDedupIds(ins))),
    deletes: encodeIdSpans(packSortedIdsToSpans(sortDedupIds(del))),
  }
}

interface RowResult {
  name: string
  opsCount: number
  v02Hello: number
  r2Hello: number
  v02Welcome: number
  r2Welcome: number
  v02Ack: number
  r2Ack: number
  v02Rejected: number
  r2Rejected: number
  handshakeMs: number
}

function measureWorkload(name: string, ops: FugueOp[]): RowResult {
  const maxNodes = Math.max(60_000, ops.length + 10)
  const packed = packLog(ops)
  const room = SyncRoom.fromPackedBatches([packed], {
    roomId: `bench-${name}`,
    maxNodes,
    maxOpsPerMessage: Math.max(4_000, ops.length),
  })
  const roomDoc = room.getDoc()
  const v02State = makeV02WireSyncState(roomDoc)

  // Returning synced client (already holds room state)
  const returning = new SyncClient({
    roomId: room.getRoomId(),
    replicaId: REPLICA_52BIT + 1,
    causalOps: ops,
  })
  const r2HelloMsg = returning.createHelloMessage()
  const r2HelloJson = JSON.stringify(r2HelloMsg)
  const parsedHello = parseClientMessage(JSON.parse(r2HelloJson), {
    maxSyncStateEntries: maxNodes,
  })
  assert.notEqual(parsedHello, null, `${name}: returning hello failed parseClientMessage`)

  const v02HelloJson = JSON.stringify({ type: "hello", syncState: v02State })

  // Fresh client handshake (hello -> welcome -> onWelcome -> bit-for-bit convergence)
  const fresh = new SyncClient({
    roomId: room.getRoomId(),
    replicaId: REPLICA_52BIT + 2,
  })
  room.connect("fresh")
  const t0 = performance.now()
  const hFresh = room.handleHello("fresh", fresh.createHelloMessage())
  if (!hFresh.ok) throw new Error(`${name}: fresh handleHello failed: ${hFresh.reason}`)
  const r2WelcomeJson = JSON.stringify(hFresh.welcome)
  const parsedWelcome = parseServerMessage(JSON.parse(r2WelcomeJson), {
    maxOps: Math.max(1_000_000, ops.length),
  })
  assert.notEqual(parsedWelcome, null, `${name}: fresh welcome failed parseServerMessage`)
  const wRes = fresh.onWelcome(parsedWelcome as Extract<typeof parsedWelcome, { type: "welcome" }>)
  const handshakeMs = performance.now() - t0
  assert.equal(wRes.mismatch, null)
  assert.equal(fresh.getText(), room.getText(), `${name}: fresh welcome text mismatch`)
  assert.equal(FugueDoc.treesEqual(fresh.getDoc(), roomDoc), true, `${name}: tree diverged`)

  const v02WelcomeJson = JSON.stringify({
    type: "welcome",
    roomId: room.getRoomId(),
    delta: ops,
    serverSyncState: v02State,
    maxNodes,
    maxOpsPerMessage: Math.max(4_000, ops.length),
  })

  // Ack payload for acknowledging all ops in the workload
  const v02AckJson = JSON.stringify({ type: "ack", keys: ops.map(fugueOpKey) })
  const r2AckMsg = makeV3AckForOps(ops)
  const r2AckJson = JSON.stringify(r2AckMsg)
  assert.notEqual(
    parseServerMessage(JSON.parse(r2AckJson), { maxOps: Math.max(1_000_000, ops.length) }),
    null,
    `${name}: ack failed parseServerMessage`,
  )

  // Rejected payload (full canonical room snapshot)
  const r2RejMsg = room.rejectSession("fresh", "document size limit reached")
  const r2RejJson = JSON.stringify(r2RejMsg)
  assert.notEqual(
    parseServerMessage(JSON.parse(r2RejJson), { maxOps: Math.max(1_000_000, ops.length) }),
    null,
    `${name}: rejected failed parseServerMessage`,
  )
  const v02RejJson = JSON.stringify({
    type: "rejected",
    reason: "document size limit reached",
    fullOps: ops,
    serverSyncState: v02State,
  })

  // Sanity-check returning client welcome sends 0 delta ops
  room.connect("ret")
  const hRet = room.handleHello("ret", JSON.parse(r2HelloJson))
  assert.equal(hRet.ok, true)
  if (hRet.ok) {
    assert.equal(hRet.welcome.delta.length, 0, `${name}: returning client should get empty delta`)
  }

  return {
    name,
    opsCount: ops.length,
    v02Hello: Buffer.byteLength(v02HelloJson, "utf8"),
    r2Hello: Buffer.byteLength(r2HelloJson, "utf8"),
    v02Welcome: Buffer.byteLength(v02WelcomeJson, "utf8"),
    r2Welcome: Buffer.byteLength(r2WelcomeJson, "utf8"),
    v02Ack: Buffer.byteLength(v02AckJson, "utf8"),
    r2Ack: Buffer.byteLength(r2AckJson, "utf8"),
    v02Rejected: Buffer.byteLength(v02RejJson, "utf8"),
    r2Rejected: Buffer.byteLength(r2RejJson, "utf8"),
    handshakeMs,
  }
}

const REPLICA_52BIT = 1_234_567_890_123_456

function buildPasteOps(n: number, deleteMode: "none" | "asc" | "desc"): FugueOp[] {
  const ops: FugueOp[] = new Array(deleteMode === "none" ? n : n * 2)
  for (let i = 0; i < n; i++) {
    ops[i] = {
      tag: "insert",
      id: { replica: REPLICA_52BIT, counter: i + 1 },
      parent: i === 0 ? { replica: 0, counter: 0 } : { replica: REPLICA_52BIT, counter: i },
      side: "right",
      value: "a",
    }
  }
  if (deleteMode === "asc") {
    for (let i = 0; i < n; i++) {
      ops[n + i] = { tag: "delete", target: { replica: REPLICA_52BIT, counter: i + 1 } }
    }
  } else if (deleteMode === "desc") {
    for (let i = 0; i < n; i++) {
      ops[n + i] = { tag: "delete", target: { replica: REPLICA_52BIT, counter: n - i } }
    }
  }
  return ops
}

function buildB1Ops(variant: "B1.1" | "B1.2" | "B1.3" | "B1.4"): FugueOp[] {
  const rand = mulberry32(0x12345678)
  const doc = new FugueDoc(REPLICA_52BIT)
  const N = 6_000
  if (variant === "B1.1") {
    for (let i = 0; i < N; i++) doc.insert(i, "a")
  } else if (variant === "B1.2") {
    for (let i = 0; i < N; i++) doc.insert(0, "a")
  } else if (variant === "B1.3") {
    for (let i = 0; i < N; i++) {
      const pos = Math.floor(rand() * (doc.length + 1))
      doc.insert(pos, "a")
    }
  } else {
    for (let i = 0; i < N / 20; i++) {
      const pos = Math.floor(rand() * (doc.length + 1))
      doc.insert(pos, "a".repeat(20))
    }
  }
  return doc.getOpLog()
}

function buildEditingTraceOps(tracePath: string): FugueOp[] {
  const raw = JSON.parse(gunzipSync(readFileSync(tracePath)).toString("utf8")) as {
    startContent: string
    endContent: string
    txns: Array<{ patches: Array<[number, number, string]> }>
  }

  const replica = REPLICA_52BIT
  const nodeCounters: number[] = [0]
  const nodeChars: string[] = [""]
  const firstRightChild = new Int32Array(1_000_000).fill(-1)
  const firstLeftChild = new Int32Array(1_000_000).fill(-1)
  const vis: number[] = []
  const ops: FugueOp[] = []
  let counter = 0

  const insertOne = (visIdx: number, ch: string) => {
    const leftNodeIdx = visIdx > 0 ? vis[visIdx - 1] : 0
    let parentIdx: number
    let side: "left" | "right"
    if (firstRightChild[leftNodeIdx] === -1) {
      parentIdx = leftNodeIdx
      side = "right"
    } else {
      let cur = firstRightChild[leftNodeIdx]
      while (firstLeftChild[cur] !== -1) cur = firstLeftChild[cur]
      parentIdx = cur
      side = "left"
    }
    counter += 1
    const newIdx = nodeCounters.length
    nodeCounters.push(counter)
    nodeChars.push(ch)
    if (side === "right" && firstRightChild[parentIdx] === -1) {
      firstRightChild[parentIdx] = newIdx
    } else if (side === "left" && firstLeftChild[parentIdx] === -1) {
      firstLeftChild[parentIdx] = newIdx
    }
    const parentC = nodeCounters[parentIdx]
    ops.push({
      tag: "insert",
      id: { replica, counter },
      parent: parentC === 0 ? { replica: 0, counter: 0 } : { replica, counter: parentC },
      side,
      value: ch,
    })
    vis.splice(visIdx, 0, newIdx)
  }

  const deleteRange = (pos: number, delLen: number) => {
    for (let k = 0; k < delLen; k++) {
      const nIdx = vis[pos + k]
      ops.push({ tag: "delete", target: { replica, counter: nodeCounters[nIdx] } })
    }
    vis.splice(pos, delLen)
  }

  if (raw.startContent.length > 0) {
    const chars = Array.from(raw.startContent)
    for (let k = 0; k < chars.length; k++) insertOne(k, chars[k])
  }
  for (const txn of raw.txns) {
    for (const [pos, delLen, insText] of txn.patches) {
      if (delLen > 0) deleteRange(pos, delLen)
      if (insText.length > 0) {
        const chars = Array.from(insText)
        for (let k = 0; k < chars.length; k++) insertOne(pos + k, chars[k])
      }
    }
  }
  const finalText = vis.map((idx) => nodeChars[idx]).join("")
  assert.equal(finalText, raw.endContent, `${tracePath}: trace endContent mismatch`)
  return ops
}

const workloads: Array<{ name: string; ops: FugueOp[] }> = [
  { name: "40k ASCII paste", ops: buildPasteOps(40_000, "none") },
  { name: "40k paste + asc delete", ops: buildPasteOps(40_000, "asc") },
  { name: "40k paste + backspace", ops: buildPasteOps(40_000, "desc") },
  { name: "50,001 paste + asc delete", ops: buildPasteOps(50_001, "asc") },
  { name: "250k paste + asc delete", ops: buildPasteOps(250_000, "asc") },
  { name: "B1.1 (6k seq append)", ops: buildB1Ops("B1.1") },
  { name: "B1.2 (6k seq prepend)", ops: buildB1Ops("B1.2") },
  { name: "B1.3 (6k rand 1-char)", ops: buildB1Ops("B1.3") },
  { name: "B1.4 (300x20 rand paste)", ops: buildB1Ops("B1.4") },
]

const tracesIdx = process.argv.indexOf("--traces-dir")
if (tracesIdx >= 0 && process.argv[tracesIdx + 1]) {
  const dir = process.argv[tracesIdx + 1]
  for (const name of ["sveltecomponent", "rustcode", "seph-blog1", "automerge-paper"]) {
    const file = join(dir, `${name}.json.gz`)
    if (!existsSync(file)) continue
    workloads.push({ name: `trace:${name}`, ops: buildEditingTraceOps(file) })
  }
}

const results = workloads.map((w) => measureWorkload(w.name, w.ops))

console.log("R2 Interval DVV & Compressed Wire Protocol Benchmark (v0.2 vs. v0.3 R2 v3)")
console.log("")
console.log("Table 1: `hello` (returning client) & `welcome` (fresh client)")
console.log(
  "| Workload                  |   v0.2 hello |    R2 hello |  Ratio | v0.2 welcome |  R2 welcome |  Ratio | Handshake |",
)
console.log(
  "|---------------------------|-------------:|------------:|-------:|-------------:|------------:|-------:|----------:|",
)
for (const r of results) {
  console.log(
    `| ${r.name.padEnd(25)} | ${fmtBytes(r.v02Hello).padStart(12)} | ${fmtBytes(r.r2Hello).padStart(11)} | ${fmtRatio(r.v02Hello, r.r2Hello).padStart(6)} | ${fmtBytes(r.v02Welcome).padStart(12)} | ${fmtBytes(r.r2Welcome).padStart(11)} | ${fmtRatio(r.v02Welcome, r.r2Welcome).padStart(6)} | ${(r.handshakeMs.toFixed(1) + "ms").padStart(9)} |`,
  )
}

console.log("")
console.log("Table 2: `ack` & `rejected` (full canonical room snapshot)")
console.log(
  "| Workload                  |     v0.2 ack |      R2 ack |  Ratio | v0.2 rejected | R2 rejected |  Ratio |",
)
console.log(
  "|---------------------------|-------------:|------------:|-------:|--------------:|------------:|-------:|",
)
for (const r of results) {
  console.log(
    `| ${r.name.padEnd(25)} | ${fmtBytes(r.v02Ack).padStart(12)} | ${fmtBytes(r.r2Ack).padStart(11)} | ${fmtRatio(r.v02Ack, r.r2Ack).padStart(6)} | ${fmtBytes(r.v02Rejected).padStart(13)} | ${fmtBytes(r.r2Rejected).padStart(11)} | ${fmtRatio(r.v02Rejected, r.r2Rejected).padStart(6)} |`,
  )
}

// Verify 10k live paste ops + ack round-trip explicitly
const liveRoom = new SyncRoom({ roomId: "bench-live-10k", maxNodes: 20_000, maxOpsPerMessage: 10_000 })
const liveClient = new SyncClient({ roomId: "bench-live-10k", replicaId: REPLICA_52BIT })
liveRoom.connect("c")
const hLive = liveRoom.handleHello("c", liveClient.createHelloMessage())
assert.equal(hLive.ok, true)
if (hLive.ok) liveClient.onWelcome(hLive.welcome)
const paste10k = liveClient.insert(0, "a".repeat(10_000), 10_000)
const v02Ops10k = Buffer.byteLength(JSON.stringify({ type: "ops", ops: paste10k.ops }), "utf8")
const r2Ops10k = Buffer.byteLength(JSON.stringify({ type: "ops", ops: paste10k.chunks[0] }), "utf8")
const liveRes = liveRoom.handleOps("c", encodePackedLog(packLog(paste10k.ops)))
assert.equal(liveRes.ok, true)
if (!liveRes.ok) throw new Error("expected ok")
const v02Ack10k = Buffer.byteLength(JSON.stringify({ type: "ack", keys: paste10k.ops.map(fugueOpKey) }), "utf8")
const r2Ack10k = Buffer.byteLength(JSON.stringify(liveRes.ack), "utf8")
console.log("")
console.log(
  `Live 10k paste message: ops ${fmtBytes(v02Ops10k)} -> ${fmtBytes(r2Ops10k)} (${fmtRatio(v02Ops10k, r2Ops10k)}), ack ${fmtBytes(v02Ack10k)} -> ${fmtBytes(r2Ack10k)} (${fmtRatio(v02Ack10k, r2Ack10k)})`,
)
