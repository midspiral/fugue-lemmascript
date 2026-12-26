/**
 * Reproducible R4 Runtime Integration & Evaluation Benchmark Harness.
 *
 * Benchmarks the real span-backed `FugueDoc`, `SyncClient`, and `SyncRoom` (`v0.3` R4)
 * across:
 *   1. Large pastes, full deletes, undo/redo (40k and 250k)
 *   2. 10,000 individual backspaces and 10,000 forward deletes
 *   3. Classic text CRDT microbenchmarks (`B1.1`..`B1.4`)
 *   4. Fragmented histories (`40k/20k` alternating deletes) and adversarial `S = N`
 *   5. 250k `SyncClient` <-> `SyncRoom` persist + ack + fresh reconnect handshake
 *   6. Optional real-world `josephg/editing-traces` (`--traces-dir <path>`) replayed
 *      through REAL `FugueDoc.delete`/`FugueDoc.insert` with exact `endContent` and
 *      `isSpanTreeValid` verification!
 *
 * Usage:
 *   npm run bench:r4
 *   tsx scripts/bench-r4.ts --traces-dir /path/to/editing-traces
 */

import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { join } from "node:path"
import { gunzipSync } from "node:zlib"
import { performance } from "node:perf_hooks"
import {
  FugueDoc,
  isSpanTreeValid,
  SyncClient,
  SyncRoom,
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

function fmtMs(ms: number): string {
  return `${ms.toFixed(1)}ms`
}

function fmtRatio(a: number, b: number): string {
  const r = a / Math.max(1, b)
  if (r >= 1000) return `${Math.round(r).toLocaleString("en-US")}x`
  if (r >= 100) return `${r.toFixed(0)}x`
  return `${r.toFixed(1)}x`
}

const REPLICA_52BIT = 1_234_567_890_123_456

interface BenchRow {
  name: string
  ops: number
  nodes: number
  spans: number
  runs: number
  editMs: number
  saveBytes: number
  loadMs: number
}

function reportDocBench(name: string, doc: FugueDoc, editMs: number): BenchRow {
  assert.equal(isSpanTreeValid(doc.getSpanTree()), true, `${name}: invalid span tree`)
  const client = new SyncClient({
    roomId: `bench-${name}`,
    replicaId: REPLICA_52BIT + 1,
    causalPackedOps: doc.getPackedOpLog(),
  })
  const saved = client.save()
  const saveBytes = Buffer.byteLength(saved, "utf8")
  const tLoad0 = performance.now()
  const reloaded = SyncClient.load(saved, {
    replicaId: REPLICA_52BIT + 2,
    maxOps: Math.max(1_000_000, doc.getOpLogLength()),
  })
  const loadMs = performance.now() - tLoad0
  assert.equal(reloaded.getText(), doc.toString(), `${name}: text mismatch after reload`)
  assert.equal(FugueDoc.treesEqual(reloaded.getDoc(), doc), true, `${name}: treesEqual failed`)

  const row: BenchRow = {
    name,
    ops: doc.getOpLogLength(),
    nodes: doc.nodeCount,
    spans: doc.spanCount,
    runs: doc.getPackedOpLogLength(),
    editMs,
    saveBytes,
    loadMs,
  }
  console.log(
    `| ${row.name.padEnd(28)} | ${String(row.ops).padStart(9)} | ${String(row.nodes).padStart(7)} | ${String(row.spans).padStart(7)} | ${fmtRatio(row.nodes, row.spans).padStart(8)} | ${String(row.runs).padStart(6)} | ${fmtMs(row.editMs).padStart(8)} | ${fmtBytes(row.saveBytes).padStart(9)} | ${fmtMs(row.loadMs).padStart(7)} |`,
  )
  return row
}

console.log("R4 Runtime Integration Benchmark (span-backed FugueDoc + SyncClient + SyncRoom)")
console.log("")
console.log(
  "| Workload                     |       Ops |   Nodes |   Spans | TreeComp |   Runs |     Edit |  Snapshot |    Load |",
)
console.log(
  "|------------------------------|----------:|--------:|--------:|---------:|-------:|---------:|----------:|--------:|",
)

// 1. 40k ASCII paste
{
  const doc = new FugueDoc(REPLICA_52BIT)
  const t0 = performance.now()
  doc.insert(0, "a".repeat(40_000))
  reportDocBench("40k ASCII paste", doc, performance.now() - t0)
}

// 2. 40k paste + full delete
{
  const doc = new FugueDoc(REPLICA_52BIT)
  const t0 = performance.now()
  doc.insert(0, "a".repeat(40_000))
  doc.delete(0, 40_000)
  reportDocBench("40k paste + full delete", doc, performance.now() - t0)
}

// 3. 250k paste + full delete + undo + redo
{
  const doc = new FugueDoc(REPLICA_52BIT)
  const t0 = performance.now()
  doc.insert(0, "a".repeat(250_000))
  doc.delete(0, 250_000)
  doc.undo()
  doc.redo()
  const ms = performance.now() - t0
  assert.equal(doc.toString(), "")
  reportDocBench("250k paste+del+undo+redo", doc, ms)
}

// 4. 10,000 individual backspaces (reviewer's exact benchmark)
{
  const doc = new FugueDoc(REPLICA_52BIT)
  doc.insert(0, "a".repeat(10_000))
  const t0 = performance.now()
  for (let i = 10_000; i > 0; i--) {
    doc.delete(i - 1, 1)
  }
  const bsMs = performance.now() - t0
  assert.equal(doc.toString(), "")
  reportDocBench("10,000 individual backspaces", doc, bsMs)
}

// 5. 10,000 individual forward deletes (at index 0)
{
  const doc = new FugueDoc(REPLICA_52BIT)
  doc.insert(0, "a".repeat(10_000))
  const t0 = performance.now()
  for (let i = 0; i < 10_000; i++) {
    doc.delete(0, 1)
  }
  const fdMs = performance.now() - t0
  assert.equal(doc.toString(), "")
  reportDocBench("10,000 forward deletes", doc, fdMs)
}

// 6. B1.1 .. B1.4
for (const variant of ["B1.1", "B1.2", "B1.3", "B1.4"] as const) {
  const rand = mulberry32(0x12345678)
  const doc = new FugueDoc(REPLICA_52BIT)
  const N = 6_000
  const t0 = performance.now()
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
  const label =
    variant === "B1.1"
      ? "B1.1 (6k seq append)"
      : variant === "B1.2"
        ? "B1.2 (6k seq prepend)"
        : variant === "B1.3"
          ? "B1.3 (6k rand 1-char)"
          : "B1.4 (300x20 rand paste)"
  reportDocBench(label, doc, performance.now() - t0)
}

// 7. Fragmented 40k/20k alternating deletes
{
  const doc = new FugueDoc(REPLICA_52BIT)
  const n = 40_000
  const ops: FugueOp[] = new Array(n + n / 2)
  for (let i = 0; i < n; i++) {
    ops[i] = {
      tag: "insert",
      id: { replica: REPLICA_52BIT, counter: i + 1 },
      parent: i === 0 ? { replica: 0, counter: 0 } : { replica: REPLICA_52BIT, counter: i },
      side: "right",
      value: i % 2 === 0 ? "a" : "b",
    }
  }
  for (let i = 0; i < n / 2; i++) {
    ops[n + i] = { tag: "delete", target: { replica: REPLICA_52BIT, counter: i * 2 + 1 } }
  }
  const t0 = performance.now()
  const res = doc.applyBatchChecked(ops)
  const ms = performance.now() - t0
  assert.equal(res.ok, true)
  assert.equal(doc.length, 20_000)
  reportDocBench("40k/20k alternating deletes", doc, ms)
}

// 8. Adversarial S = N (20k interleaved 2-replica edits, zero coalescing)
{
  const doc = new FugueDoc(REPLICA_52BIT)
  const N = 20_000
  const ops: FugueOp[] = new Array(N)
  let c1 = 0
  let c2 = 0
  let prev = { replica: 0, counter: 0 }
  for (let i = 0; i < N; i++) {
    const rep = i % 2 === 0 ? REPLICA_52BIT : REPLICA_52BIT + 1
    const c = i % 2 === 0 ? ++c1 : ++c2
    const id = { replica: rep, counter: c }
    ops[i] = { tag: "insert", id, parent: prev, side: "right", value: "a" }
    prev = id
  }
  const t0 = performance.now()
  const res = doc.applyBatchChecked(ops)
  const ms = performance.now() - t0
  assert.equal(res.ok, true)
  assert.equal(doc.spanCount, N + 1)
  reportDocBench("Adversarial S=N (20k 2-rep)", doc, ms)
}

// 9. Reconnect + SyncRoom lifecycle at 250k
{
  const N = 250_000
  const room = new SyncRoom({
    roomId: "bench-sync-250k",
    maxNodes: 300_000,
    maxOpsPerMessage: 300_000,
  })
  const c1 = new SyncClient({ roomId: "bench-sync-250k", replicaId: REPLICA_52BIT })
  room.connect("s1")
  const h1 = room.handleHello("s1", c1.createHelloMessage())
  assert.equal(h1.ok, true)
  if (h1.ok) c1.onWelcome(h1.welcome)

  const t0 = performance.now()
  const ins = c1.insert(0, "a".repeat(N), N)
  const r1 = await room.handleOpsAsync("s1", ins.chunks[0], async () => {})
  assert.equal(r1.ok, true)
  if (r1.ok) assert.equal(c1.onAck(r1.ack).needsResync, false)

  const del = c1.delete(0, N, N)
  const r2 = await room.handleOpsAsync("s1", del.chunks[0], async () => {})
  assert.equal(r2.ok, true)
  if (r2.ok) assert.equal(c1.onAck(r2.ack).needsResync, false)

  const c2 = new SyncClient({ roomId: "bench-sync-250k", replicaId: REPLICA_52BIT + 1 })
  room.connect("s2")
  const h2 = room.handleHello("s2", c2.createHelloMessage())
  assert.equal(h2.ok, true)
  if (h2.ok) c2.onWelcome(h2.welcome)
  const totalMs = performance.now() - t0

  assert.equal(FugueDoc.treesEqual(c1.getDoc(), c2.getDoc()), true)
  assert.equal(FugueDoc.treesEqual(c2.getDoc(), room.getDoc()), true)
  console.log("")
  console.log(
    `250k SyncClient<->SyncRoom in-memory sync cycle (paste+ack+delete+ack+fresh welcome, no-op persist): ${fmtMs(totalMs)} (room spans=${room.getDoc().spanCount}, runs=${room.getDoc().getPackedOpLogLength()})`,
  )
}

// 10. Optional real-world `josephg/editing-traces` replayed through REAL `FugueDoc`!
const tracesIdx = process.argv.indexOf("--traces-dir")
if (tracesIdx >= 0 && process.argv[tracesIdx + 1]) {
  const dir = process.argv[tracesIdx + 1]
  console.log("")
  console.log("Real-world editing-traces (replayed live through FugueDoc.insert/delete):")
  console.log(
    "| Trace                        |       Ops |   Nodes |   Spans | TreeComp |   Runs |   Replay |  Snapshot |    Load |",
  )
  console.log(
    "|------------------------------|----------:|--------:|--------:|---------:|-------:|---------:|----------:|--------:|",
  )
  for (const name of ["sveltecomponent", "rustcode", "seph-blog1", "automerge-paper"]) {
    const file = join(dir, `${name}.json.gz`)
    if (!existsSync(file)) continue
    const raw = JSON.parse(gunzipSync(readFileSync(file)).toString("utf8")) as {
      startContent: string
      endContent: string
      txns: Array<{ patches: Array<[number, number, string]> }>
    }
    const doc = new FugueDoc(REPLICA_52BIT)
    const t0 = performance.now()
    if (raw.startContent.length > 0) {
      doc.insert(0, raw.startContent, false)
    }
    for (let ti = 0; ti < raw.txns.length; ti++) {
      const patches = raw.txns[ti].patches
      for (let pi = 0; pi < patches.length; pi++) {
        const [pos, delLen, insText] = patches[pi]
        if (delLen > 0) doc.delete(pos, delLen, false)
        if (insText.length > 0) doc.insert(pos, insText, false)
      }
    }
    const replayMs = performance.now() - t0
    assert.equal(doc.toString(), raw.endContent, `${name}: endContent mismatch`)
    reportDocBench(name, doc, replayMs)
  }
}
