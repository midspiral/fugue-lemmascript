// Model-Based Testing (`quint-connect`) bridge for `fugue-lemmascript`.
//
// Replays Quint `--mbt` ITF traces from `specs/sync.qnt` step-by-step against
// TWO real TypeScript `FugueDoc` instances (`src/doc.ts` + Dafny-verified `src/fugue.ts`),
// verifying on every step across offline edits, out-of-order/duplicate delivery,
// causal pending buffers, delta sync, and local undo:
//   - Exact integrated node ID sets & tombstoned delete sets on both peers
//   - Exact `pendingCount` on both peers
//   - Exact bit-for-bit Fugue tree & rendered text convergence whenever peers hold the same ops

import { existsSync } from "node:fs"
import { registerHooks } from "node:module"
import { dirname, resolve } from "node:path"
import { fileURLToPath, pathToFileURL } from "node:url"
import { envWithLocalBins } from "../scripts/tooling.mjs"

process.env.PATH = envWithLocalBins().PATH

registerHooks({
  resolve(specifier, context, nextResolve) {
    if ((specifier.startsWith("./") || specifier.startsWith("../")) && context.parentURL) {
      const base = dirname(fileURLToPath(context.parentURL))
      if (specifier.endsWith(".js")) {
        const jsPath = resolve(base, specifier)
        const tsPath = resolve(base, `${specifier.slice(0, -3)}.ts`)
        if (!existsSync(jsPath) && existsSync(tsPath)) {
          return nextResolve(pathToFileURL(tsPath).href, context)
        }
      } else if (!specifier.endsWith(".ts") && !specifier.endsWith(".mjs")) {
        const candidate = resolve(base, `${specifier}.ts`)
        if (existsSync(candidate)) {
          return nextResolve(pathToFileURL(candidate).href, context)
        }
      }
    }
    return nextResolve(specifier, context)
  },
})

async function loadConnect() {
  for (const dir of [
    process.env.LEMMASCRIPT_QUINT_ROOT,
    ".tooling/lemmascript-quint",
    "../lemmascript-quint",
  ].filter(Boolean)) {
    const local = resolve(dir, "dist/connect.js")
    if (existsSync(local)) return await import(pathToFileURL(local).href)
  }
  return await import("lemmascript-quint/connect")
}

const { runQuintMBT } = await loadConnect()
const { FugueDoc, isValidTree } = await import("../src/index.ts")

function idStr(id) {
  return `${id.replica}:${id.counter}`
}

function getVar(s, name) {
  return s[name] ?? s[`fugue_sync::${name}`]
}

function extractSpecState(s) {
  const nodesMap = getVar(s, "nodes")
  const delMap = getVar(s, "deleted")
  const pendMap = getVar(s, "pending")
  const out = {}
  for (const p of ["1", "2"]) {
    out[p] = {
      nodes: (nodesMap[p] ?? []).map(idStr).sort(),
      deleted: (delMap[p] ?? []).map(idStr).sort(),
      pending: (pendMap[p] ?? []).length,
    }
  }
  return out
}

function createClusterDriver() {
  let docs = null
  let counters = null
  let undoStacks = null
  // Map Quint op key -> exact TS FugueOp generated on origin peer
  let emittedOps = null

  function emitKey(op) {
    return op.tag === "insert"
      ? `I:${op.id.replica}:${op.id.counter}`
      : `D:${op.target.replica}:${op.target.counter}`
  }

  return {
    step(action, picks) {
      if (action === "init") {
        docs = { 1: new FugueDoc(1), 2: new FugueDoc(2) }
        counters = { 1: 0, 2: 0 }
        undoStacks = { 1: [], 2: [] }
        emittedOps = new Map()
        return
      }
      if (action === "localInsert") {
        const peer = picks.peer
        counters[peer] += 1
        const id = { replica: peer, counter: counters[peer] }
        const op = {
          tag: "insert",
          id,
          parent: { replica: picks.parent.replica, counter: picks.parent.counter },
          side: "right",
          value: picks.ch,
        }
        docs[peer].applyRemoteOps([op])
        undoStacks[peer].push(id)
        emittedOps.set(emitKey(op), op)
        return
      }
      if (action === "localDelete") {
        const peer = picks.peer
        const op = {
          tag: "delete",
          target: { replica: picks.target.replica, counter: picks.target.counter },
        }
        docs[peer].applyRemoteOps([op])
        emittedOps.set(emitKey(op), op)
        return
      }
      if (action === "localUndo") {
        const peer = picks.peer
        const lastId = undoStacks[peer].pop()
        const op = { tag: "delete", target: lastId }
        docs[peer].applyRemoteOps([op])
        emittedOps.set(emitKey(op), op)
        return
      }
      if (action === "deliverOne") {
        const toPeer = picks.toPeer
        const qOp = picks.op
        const tsOp =
          qOp.tag === "Ins"
            ? emittedOps.get(`I:${qOp.value.id.replica}:${qOp.value.id.counter}`)
            : emittedOps.get(`D:${qOp.value.target.replica}:${qOp.value.target.counter}`)
        if (!tsOp) throw new Error(`Missing emitted TS op for ${JSON.stringify(qOp)}`)
        docs[toPeer].applyRemoteOps([tsOp])
        return
      }
      if (action === "deltaSync") {
        const fromDoc = docs[picks.fromPeer]
        const toDoc = docs[picks.toPeer]
        const delta = fromDoc.exportDelta(toDoc.getSyncState())
        toDoc.applyDelta(delta)
        return
      }
      throw new Error(`Unknown Quint action: ${action}`)
    },

    getState() {
      const out = {}
      for (const p of [1, 2]) {
        const doc = docs[p]
        const tree = doc.getTree()
        if (!isValidTree(tree)) {
          throw new Error(`Peer ${p} violated isValidTree!`)
        }
        out[String(p)] = {
          nodes: tree.map((n) => idStr(n.id)).sort(),
          deleted: tree
            .filter((n, idx) => idx > 0 && n.deleted)
            .map((n) => idStr(n.id))
            .sort(),
          pending: doc.pendingCount,
        }
      }
      // Whenever both peers hold the same integrated nodes & deletes, verify FULL Fugue SEC convergence!
      if (
        JSON.stringify(out["1"].nodes) === JSON.stringify(out["2"].nodes) &&
        JSON.stringify(out["1"].deleted) === JSON.stringify(out["2"].deleted)
      ) {
        if (!FugueDoc.treesEqual(docs[1], docs[2]) || docs[1].toString() !== docs[2].toString()) {
          throw new Error(
            `SEC divergence! peer1=${JSON.stringify(docs[1].toString())} peer2=${JSON.stringify(docs[2].toString())}`,
          )
        }
      }
      return out
    },
  }
}

const res = await runQuintMBT({
  spec: "specs/sync.qnt",
  nTraces: 60,
  maxSteps: 28,
  seed: "0x42",
  invariant: "SyncSafetyInv",
  decode: { bigint: "number", maps: "object", sets: "array" },
  requiredActions: ["localInsert", "localDelete", "localUndo", "deliverOne", "deltaSync"],
  createDriver: createClusterDriver,
  extractSpecState,
})

console.log(
  `ok   quint-connect MBT: replayed ${res.tracesReplayed} traces (${res.totalSteps} verified steps) against 2 real FugueDoc instances + verified src/fugue.ts`,
)
console.log("     action coverage:", res.actionCounts)
