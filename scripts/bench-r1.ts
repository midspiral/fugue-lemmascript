/**
 * Reproducible R1 Operation-Log Compression & Persistence Benchmark Harness.
 *
 * Compares:
 *   - `v0.2` baseline (`SyncClient` version 5 raw `FugueOp[]` JSON)
 *   - `v0.3` R1 (`SyncClient` version 6 compact tuple `PackedOp[]` + `IdSpan[]` JSON)
 *
 * Exact R1 `version: 6` JSON wire/snapshot encoding:
 *   - Insert run: `["i", replica, counter, parentReplica, parentCounter, "l" | "r", text]`
 *   - Delete run: `["d", replica, start, len, 1 | -1]`
 *   - ID span:    `[replica, start, len]`
 *   - Snapshot:   `{ version: 6, roomId, causalLog, unacked: { i, d }, atomicGroups?, pendingPeerBatches? }`
 *
 * Usage:
 *   npm run bench:r1
 *   tsx scripts/bench-r1.mjs --traces-dir /path/to/editing-traces
 *
 * Every workload verifies exact op-by-op round-trip equality across `SyncClient.save()`
 * and `SyncClient.load()`!
 */

import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { join } from "node:path"
import { gunzipSync } from "node:zlib"
import { performance } from "node:perf_hooks"
import {
  encodePackedLog,
  FugueDoc,
  packLog,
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

function opsEqual(a: readonly FugueOp[], b: readonly FugueOp[]): boolean {
  if (a.length !== b.length) return false
  for (let i = 0; i < a.length; i++) {
    const x = a[i]
    const y = b[i]
    if (x.tag !== y.tag) return false
    if (x.tag === "insert" && y.tag === "insert") {
      if (
        x.id.replica !== y.id.replica ||
        x.id.counter !== y.id.counter ||
        x.parent.replica !== y.parent.replica ||
        x.parent.counter !== y.parent.counter ||
        x.side !== y.side ||
        x.value !== y.value
      ) {
        return false
      }
    } else if (x.tag === "delete" && y.tag === "delete") {
      if (x.target.replica !== y.target.replica || x.target.counter !== y.target.counter) {
        return false
      }
    }
  }
  return true
}

function measureSyncClient(
  name: string,
  client: SyncClient,
  opts: { verifyLoad?: boolean } = {},
): void {
  const verifyLoad = opts.verifyLoad ?? true
  const committed = client.getCommittedOpLog()
  const unsynced = client.getUnsyncedOps()
  const allOps = client.getDoc().getOpLog()

  // Exact v0.2 version 5 JSON baseline for identical committed + unsynced state
  const v02Json = JSON.stringify({
    version: 5,
    roomId: client.getRoomId(),
    roomEpoch: client.getRoomEpoch(),
    rejectedRecoveryText: client.getRejectedRecoveryText(),
    committedOps: committed,
    unsyncedOps: unsynced,
  })
  const v02Bytes = Buffer.byteLength(v02Json, "utf8")

  const tSave0 = performance.now()
  const r1Json = client.save()
  const saveMs = performance.now() - tSave0
  const r1Bytes = Buffer.byteLength(r1Json, "utf8")
  const parsed = JSON.parse(r1Json) as { causalLog: unknown[] }

  let loadMs = 0
  if (verifyLoad) {
    const tLoad0 = performance.now()
    const reloaded = SyncClient.load(r1Json, { maxOps: Math.max(1_000_000, allOps.length) })
    loadMs = performance.now() - tLoad0
    assert.equal(reloaded.getText(), client.getText(), `${name}: text mismatch after load`)
    assert.equal(
      opsEqual(reloaded.getDoc().getOpLog(), allOps),
      true,
      `${name}: op log mismatch after load`,
    )
    assert.equal(
      opsEqual(reloaded.getUnsyncedOps(), unsynced),
      true,
      `${name}: unsyncedOps mismatch after load`,
    )
  }

  const ratio = v02Bytes / r1Bytes
  console.log(
    `| ${name.padEnd(28)} | ${String(allOps.length).padStart(9)} | ${String(parsed.causalLog.length).padStart(7)} | ${fmtBytes(v02Bytes).padStart(10)} | ${fmtBytes(r1Bytes).padStart(10)} | ${(ratio.toFixed(1) + "x").padStart(7)} | ${saveMs.toFixed(1).padStart(7)}ms | ${loadMs.toFixed(1).padStart(7)}ms |`,
  )
}

const REPLICA_52BIT = 1_234_567_890_123_456

function makeCommittedClient(roomId: string, ops: FugueOp[]): SyncClient {
  return new SyncClient({
    roomId,
    replicaId: REPLICA_52BIT,
    causalOps: ops,
  })
}

function buildPasteClient(n: number, deleteMode: "none" | "asc" | "desc"): SyncClient {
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
  return makeCommittedClient(`paste-${n}-${deleteMode}`, ops)
}

function buildB1(variant: "B1.1" | "B1.2" | "B1.3" | "B1.4"): SyncClient {
  const rand = mulberry32(0x12345678)
  const doc = new FugueDoc(REPLICA_52BIT)
  const N = 6_000
  if (variant === "B1.1") {
    // Append 6,000 single characters at end (typed sequentially)
    for (let i = 0; i < N; i++) {
      doc.insert(i, "a")
    }
  } else if (variant === "B1.2") {
    // Prepend 6,000 single characters at index 0 (backward prepend)
    for (let i = 0; i < N; i++) {
      doc.insert(0, "a")
    }
  } else if (variant === "B1.3") {
    // 6,000 random single-char inserts (worst-case uncompressible log)
    for (let i = 0; i < N; i++) {
      const pos = Math.floor(rand() * (doc.length + 1))
      doc.insert(pos, "a")
    }
  } else {
    // 300 random 20-char pastes (6,000 chars total)
    for (let i = 0; i < N / 20; i++) {
      const pos = Math.floor(rand() * (doc.length + 1))
      doc.insert(pos, "a".repeat(20))
    }
  }
  return makeCommittedClient(variant, doc.getOpLog())
}

/**
 * Exact O(N) single-replica Fugue simulator for `josephg/editing-traces` sequential traces.
 * Matches `FugueDoc`'s exact `planInsert` parent/side placement (including deleted right-subtrees)
 * and verifies against `raw.endContent` before benchmarking `SyncClient.save()`/`load()`.
 */
function buildEditingTraceOps(tracePath: string): { ops: FugueOp[]; endContent: string } {
  const raw = JSON.parse(gunzipSync(readFileSync(tracePath)).toString("utf8")) as {
    startContent: string
    endContent: string
    txns: Array<{ patches: Array<[number, number, string]> }>
  }

  const replica = REPLICA_52BIT
  const nodeCounters: number[] = [0] // index 0 = ROOT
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
      while (firstLeftChild[cur] !== -1) {
        cur = firstLeftChild[cur]
      }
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
  return { ops, endContent: raw.endContent }
}

console.log("R1 Operation-Log Compression & Persistence Benchmark (v0.2 version 5 vs. v0.3 R1 version 6)")
console.log("R1 encoding: insertRun=[\"i\",r,c,pr,pc,\"l\"|\"r\",text], deleteRun=[\"d\",r,start,len,1|-1], idSpan=[r,start,len]")
console.log("")
console.log(
  "| Workload                     |       Ops |    Runs |       v0.2 |      R1 v6 |   Ratio |    save |    load |",
)
console.log(
  "|------------------------------|----------:|--------:|-----------:|-----------:|--------:|--------:|--------:|",
)

measureSyncClient("40k ASCII paste", buildPasteClient(40_000, "none"))
measureSyncClient("40k paste + asc delete", buildPasteClient(40_000, "asc"))
measureSyncClient("40k paste + backspace", buildPasteClient(40_000, "desc"))
measureSyncClient("250k paste + asc delete", buildPasteClient(250_000, "asc"))
measureSyncClient("B1.1 (6k seq append)", buildB1("B1.1"))
measureSyncClient("B1.2 (6k seq prepend)", buildB1("B1.2"))
measureSyncClient("B1.3 (6k rand 1-char)", buildB1("B1.3"))
measureSyncClient("B1.4 (300x20 rand paste)", buildB1("B1.4"))

// Optional real-world editing traces (`--traces-dir <path>`)
const tracesIdx = process.argv.indexOf("--traces-dir")
if (tracesIdx >= 0 && process.argv[tracesIdx + 1]) {
  const dir = process.argv[tracesIdx + 1]
  for (const name of ["sveltecomponent", "rustcode", "seph-blog1", "automerge-paper"]) {
    const file = join(dir, `${name}.json.gz`)
    if (!existsSync(file)) continue
    const { ops, endContent } = buildEditingTraceOps(file)
    const client = makeCommittedClient(name, ops)
    assert.equal(client.getText(), endContent, `${name}: FugueDoc endContent mismatch`)
    measureSyncClient(`trace:${name}`, client)
  }
}

// Verify SyncRoom.fromPackedBatches round-trip smoke check
const sampleRoom = new SyncRoom({ roomId: "bench-room" })
sampleRoom.connect("s")
const sampleClient = buildB1("B1.4")
sampleRoom.handleOps(
  "s",
  encodePackedLog(packLog(sampleClient.getDoc().getOpLog().slice(0, 100))),
)
const packedRoom = sampleRoom.getPackedOpLog()
const restoredRoom = SyncRoom.fromPackedBatches([packedRoom], { roomId: "bench-room" })
assert.equal(restoredRoom.getText(), sampleRoom.getText())
