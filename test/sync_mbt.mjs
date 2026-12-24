// Lossless 400-trace Model-Based Testing (`quint-connect`) bridge for minimal
// DVV-delegating `SyncClient` <-> `SyncRoom` (`src/sync.ts`) against `specs/sync_protocol.qnt`.
//
// Drives REAL `SyncClient` and REAL `SyncRoom` instances on every step, including:
//   - Sync `handleHello` racing with an in-flight async `handleOpsAsync` (`persistBatch`)
//   - Half-open old sockets delivering late packets AFTER BOTH silent drops AND tab reloads
//   - Live cloned tab / second editor sharing `localStorage` WITHOUT Web Locks
//   - Room restart / DO eviction dropping uncommitted writes WITHOUT server replica counters
//   - Read-only viewer revocation, multi-chunk async rejections (multiple `rejected` frames
//     in flight simultaneously), post-rejection resync `hello`, monotonic counter floor,
//     and cumulative rejection recovery preservation!
//
// Checks on EVERY SINGLE STEP:
//   - `SyncClient.isConnected()`, `SyncClient.isAwaitingResync()`, `SyncClient.getReplicaId()`,
//     `SyncClient.getUnsyncedOps()`, and `SyncClient.getRejectedRecoveryText()`
//   - EXACT character counts (asserting NO character is ever doubled!)
//   - EXACT string & bit-for-bit `FugueDoc.treesEqual` convergence whenever synced
//   - Global `PairwiseCompatible` across every op ever minted!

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
const { FugueDoc, SyncClient, SyncRoom, isValidTree } = await import("../src/index.ts")

const CLIENTS = ["a", "b", "c"]

function intentChar(i) {
  if (i === 1) return "A"
  if (i === 2) return "B"
  return "C"
}

function getVar(s, name) {
  return s[name] ?? s[`sync_protocol::${name}`]
}

function sortedChars(str) {
  return Array.from(str).sort().join("")
}

function assertNoDuplicateChars(label, text) {
  const chars = Array.from(text)
  const unique = new Set(chars)
  if (unique.size !== chars.length) {
    throw new Error(`DOUBLED CHARACTER DETECTED in ${label}: ${JSON.stringify(text)}`)
  }
}

function extractSpecState(s) {
  const srvOps = getVar(s, "serverOps")
  const alive = getVar(s, "clientAlive")
  const connected = getVar(s, "clientConnected")
  const awaitingResync = getVar(s, "clientAwaitingResync")
  const replica = getVar(s, "clientReplica")
  const clientOps = getVar(s, "clientOps")
  const unacked = getVar(s, "clientUnacked")
  const recovery = getVar(s, "clientRecoveryIntents")

  const clientSummary = {}
  for (const c of CLIENTS) {
    if (!alive[c]) {
      clientSummary[c] = null
      continue
    }
    const ops = clientOps[c] ?? []
    const uns = unacked[c] ?? []
    const rec = recovery[c] ?? []
    clientSummary[c] = {
      connected: Boolean(connected[c]),
      awaitingResync: Boolean(awaitingResync[c]),
      replica: replica[c] ?? 0,
      exactChars: ops.map((o) => o.ch).sort().join(""),
      unsyncedCount: uns.length,
      recoveryChars: rec.map(intentChar).sort().join(""),
    }
  }

  return {
    serverExactChars: srvOps.map((o) => o.ch).sort().join(""),
    serverOpCount: srvOps.length,
    clients: clientSummary,
  }
}

function createProtocolDriver() {
  let room = null
  let persistedBatches = null
  let clients = null
  let writeAllowed = null
  let wireToServer = null
  let wireAck = null
  let wireBroadcast = null
  let wireRejected = null
  let staleWireById = null
  let currentSessionId = null
  let staleSessionByReplica = null
  let sessionSeq = 0
  let pendingPersist = null
  let nextIntent = 1
  let mintedById = null

  function recordMinted(ops) {
    for (const op of ops) {
      if (op.tag === "insert") {
        const key = `${op.id.replica}:${op.id.counter}`
        const prev = mintedById.get(key)
        if (prev !== undefined && prev !== op.value) {
          throw new Error(`PairwiseCompatible VIOLATION on ${key}: ${prev} vs ${op.value}`)
        }
        mintedById.set(key, op.value)
      }
    }
  }

  function idStr(id) {
    return `${id.replica}:${id.counter}`
  }

  return {
    async step(action, picks) {
      if (action === "init") {
        writeAllowed = { a: true, b: true, c: true }
        persistedBatches = []
        room = new SyncRoom({
          roomId: "mbt-room",
          canWrite: (_sid, meta) => Boolean(writeAllowed[meta]),
        })
        clients = {
          a: new SyncClient({ roomId: "mbt-room", replicaId: 2 }),
          b: new SyncClient({ roomId: "mbt-room", replicaId: 3 }),
          c: null,
        }
        wireToServer = { a: [], b: [], c: [] }
        wireAck = { a: [], b: [], c: [] }
        wireBroadcast = { a: [], b: [], c: [] }
        wireRejected = { a: [], b: [], c: [] }
        staleWireById = new Map()
        staleSessionByReplica = new Map()
        currentSessionId = { a: null, b: null, c: null }
        sessionSeq = 0
        pendingPersist = null
        nextIntent = 1
        mintedById = new Map()
        return
      }

      if (action === "localType") {
        const c = picks.c
        const ch = intentChar(nextIntent)
        nextIntent += 1
        const client = clients[c]
        const res = client.insert(client.getText().length, ch)
        recordMinted(res.ops)
        if (res.opsToSend.length > 0) {
          wireToServer[c].push(...res.opsToSend)
        }
        return
      }

      if (action === "connectAndWelcome") {
        const c = picks.c
        const client = clients[c]
        // Keep any un-delivered packets from old socket alive as half-open stale wire ops!
        for (const op of wireToServer[c]) {
          if (op.tag === "insert") staleWireById.set(`${c}:${idStr(op.id)}`, { sender: c, op })
        }
        const sid = `${c}#${++sessionSeq}`
        room.connect(sid, c)
        currentSessionId[c] = sid
        staleSessionByReplica.set(client.getReplicaId(), sid)
        // Deliberately use synchronous `handleHello` even while `persistBatch` may be in flight!
        const hRes = room.handleHello(sid, client.createHelloMessage())
        if (!hRes.ok) throw new Error(`handleHello failed for ${c}: ${hRes.reason}`)
        const wRes = client.onWelcome(hRes.welcome)
        if (wRes.mismatch) throw new Error(`Unexpected room mismatch: ${wRes.mismatch.reason}`)
        wireToServer[c] = [...wRes.opsToSend]
        wireAck[c] = []
        wireBroadcast[c] = []
        wireRejected[c] = []
        return
      }

      if (action === "serverStartPersist") {
        const c = picks.c
        const targetId = idStr(picks.op.id)
        const sid = currentSessionId[c]
        const idx = wireToServer[c].findIndex(
          (op) => op.tag === "insert" && idStr(op.id) === targetId,
        )
        if (idx < 0) {
          throw new Error(`serverStartPersist: picked op ${targetId} not found in wireToServer[${c}]`)
        }
        const [pickedOp] = wireToServer[c].splice(idx, 1)
        const batch = [pickedOp]

        let resolvePersist
        let rejectPersist
        const persistGate = new Promise((res, rej) => {
          resolvePersist = res
          rejectPersist = rej
        })

        let startedPersist = false
        const promise = room.handleOpsAsync(sid, batch, async (newlyApplied) => {
          startedPersist = true
          await persistGate
          persistedBatches.push(newlyApplied)
        })

        await new Promise((r) => setTimeout(r, 0))

        if (!startedPersist) {
          const res = await promise
          if (!res.ok && res.rejected) {
            // Enqueue async `rejected(fullOps)` message onto the wire (can stack multiple!)
            wireRejected[c].push(res.rejected)
          } else if (res.ok) {
            // Idempotent duplicate batch (no new persist needed) -> resolve in serverFinishPersist
            pendingPersist = {
              c,
              sid,
              promise,
              resolvePersist: () => {},
              rejectPersist: () => {},
              alreadyResolved: res,
            }
          }
        } else {
          pendingPersist = {
            c,
            sid,
            promise,
            resolvePersist,
            rejectPersist,
            alreadyResolved: null,
          }
        }
        return
      }

      if (action === "serverFinishPersist") {
        const commitOk = Boolean(picks.commitOk)
        const active = pendingPersist
        pendingPersist = null
        if (!active) throw new Error("serverFinishPersist called with no pending persist!")

        if (commitOk) {
          active.resolvePersist()
        } else {
          active.rejectPersist(new Error("simulated DB failure"))
        }

        const res = active.alreadyResolved ?? (await active.promise)
        const c = active.c
        if (res.ok) {
          if (clients[c] && clients[c].isConnected()) {
            wireAck[c].push(...res.ack.keys)
          }
          if (res.broadcast) {
            for (const o of CLIENTS) {
              if (o !== c && clients[o] && clients[o].isConnected()) {
                wireBroadcast[o].push(...res.broadcast.ops)
              }
            }
          }
        } else if (res.shouldCloseSocket) {
          room.disconnect(active.sid)
          if (currentSessionId[c] === active.sid) currentSessionId[c] = null
          if (clients[c]) clients[c].onDisconnect()
          wireToServer[c] = []
          wireAck[c] = []
          wireBroadcast[c] = []
          wireRejected[c] = []
        }
        return
      }

      if (action === "serverDeliverStaleOp") {
        const pkt = picks.pkt
        const key = `${pkt.sender}:${idStr(pkt.op.id)}`
        const entry = staleWireById.get(key)
        staleWireById.delete(key)
        if (!entry) return
        const sid = `halfopen#${++sessionSeq}`
        room.connect(sid, entry.sender)
        const res = room.handleOps(sid, [entry.op])
        room.disconnect(sid)
        if (res.ok && res.broadcast) {
          persistedBatches.push(res.persistedOps)
          for (const o of CLIENTS) {
            if (clients[o] && clients[o].isConnected()) {
              wireBroadcast[o].push(...res.broadcast.ops)
            }
          }
        }
        return
      }

      if (action === "deliverAck") {
        const c = picks.c
        const keys = wireAck[c]
        wireAck[c] = []
        clients[c].onAck(keys)
        return
      }

      if (action === "deliverBroadcast") {
        const c = picks.c
        const ops = wireBroadcast[c]
        wireBroadcast[c] = []
        clients[c].onRemoteOps(ops)
        return
      }

      if (action === "deliverRejected") {
        const c = picks.c
        const msg = wireRejected[c].shift()
        if (!msg) throw new Error(`deliverRejected called with no pending reject for ${c}`)
        const wasAwaiting = clients[c].isAwaitingResync()
        if (!wasAwaiting) {
          for (const op of wireToServer[c]) {
            if (op.tag === "insert") staleWireById.set(`${c}:${idStr(op.id)}`, { sender: c, op })
          }
          wireToServer[c] = []
          wireAck[c] = []
          wireBroadcast[c] = []
        }
        const res = clients[c].onRejected(msg)
        if (res.ignored !== wasAwaiting) {
          throw new Error(
            `Expected onRejected.ignored=${wasAwaiting}, got ${res.ignored} for ${c}`,
          )
        }
        return
      }

      if (action === "silentDrop") {
        const c = picks.c
        const drop = Boolean(picks.drop)
        clients[c].onDisconnect()
        if (!drop) {
          for (const op of wireToServer[c]) {
            if (op.tag === "insert") staleWireById.set(`${c}:${idStr(op.id)}`, { sender: c, op })
          }
        }
        wireToServer[c] = []
        wireAck[c] = []
        wireBroadcast[c] = []
        wireRejected[c] = []
        return
      }

      if (action === "roomRestart") {
        if (pendingPersist) {
          pendingPersist.rejectPersist(new Error("process restarted"))
          await pendingPersist.promise.catch(() => {})
          pendingPersist = null
        }
        // Rehydrate ONLY from persisted op batches (NO server replica counter!)
        room = SyncRoom.fromOpBatches(persistedBatches, {
          roomId: "mbt-room",
          canWrite: (_sid, meta) => Boolean(writeAllowed[meta]),
        })
        staleWireById = new Map()
        staleSessionByReplica = new Map()
        for (const c of CLIENTS) {
          currentSessionId[c] = null
          if (clients[c]) clients[c].onDisconnect()
          wireToServer[c] = []
          wireAck[c] = []
          wireBroadcast[c] = []
          wireRejected[c] = []
        }
        return
      }

      if (action === "cloneLiveTab") {
        // Live cloned tab OR second editor on same page: loads ALL ops (NO Web Locks!), fresh replica 4!
        const saved = clients.b.save()
        clients.c = SyncClient.load(saved, { replicaId: 4 })
        wireToServer.c = []
        wireAck.c = []
        wireBroadcast.c = []
        wireRejected.c = []
        return
      }

      if (action === "reloadTabBeforeAck") {
        // Reload tab: old socket remains half-open on server (`staleWireById` KEPT!), fresh replica 4!
        const saved = clients.b.save()
        for (const op of wireToServer.b) {
          if (op.tag === "insert") staleWireById.set(`b:${idStr(op.id)}`, { sender: "b", op })
        }
        currentSessionId.b = null
        clients.b = null
        wireToServer.b = []
        wireAck.b = []
        wireBroadcast.b = []
        wireRejected.b = []
        clients.c = SyncClient.load(saved, { replicaId: 4 })
        wireToServer.c = []
        wireAck.c = []
        wireBroadcast.c = []
        wireRejected.c = []
        return
      }

      if (action === "toggleWriteAccess") {
        writeAllowed.b = !writeAllowed.b
        return
      }

      throw new Error(`Unknown Quint action: ${action}`)
    },

    getState() {
      const serverDoc = room.getDoc()
      if (!isValidTree(serverDoc.getTree())) {
        throw new Error("SyncRoom tree violated isValidTree!")
      }
      const serverText = room.getText()
      assertNoDuplicateChars("SyncRoom", serverText)

      const clientSummary = {}
      for (const c of CLIENTS) {
        const client = clients[c]
        if (!client) {
          clientSummary[c] = null
          continue
        }
        const doc = client.getDoc()
        if (!isValidTree(doc.getTree())) {
          throw new Error(`SyncClient ${c} violated isValidTree!`)
        }
        const text = client.getText()
        assertNoDuplicateChars(`SyncClient(${c})`, text)

        if (
          client.isConnected() &&
          !client.isAwaitingResync() &&
          wireRejected[c].length === 0 &&
          !client.hasUnsyncedOps() &&
          wireToServer[c].length === 0 &&
          wireAck[c].length === 0 &&
          wireBroadcast[c].length === 0
        ) {
          if (text !== serverText || !FugueDoc.treesEqual(doc, serverDoc)) {
            throw new Error(
              `Synced client ${c} diverged from server! client=${JSON.stringify(text)} server=${JSON.stringify(serverText)}`,
            )
          }
        }

        clientSummary[c] = {
          connected: client.isConnected(),
          awaitingResync: client.isAwaitingResync(),
          replica: client.getReplicaId(),
          exactChars: sortedChars(text),
          unsyncedCount: client.getUnsyncedOps().length,
          recoveryChars: sortedChars(client.getRejectedRecoveryText()),
        }
      }

      return {
        serverExactChars: sortedChars(serverText),
        serverOpCount: room.getOpLog().length,
        clients: clientSummary,
      }
    },
  }
}

const res = await runQuintMBT({
  spec: "specs/sync_protocol.qnt",
  main: "sync_protocol",
  nTraces: 400,
  maxSteps: 24,
  seed: "0x2026",
  invariant: "ProtocolSafetyInv",
  decode: { bigint: "number", maps: "object", sets: "array" },
  requiredActions: [
    "localType",
    "connectAndWelcome",
    "serverStartPersist",
    "serverFinishPersist",
    "serverDeliverStaleOp",
    "deliverAck",
    "deliverBroadcast",
    "deliverRejected",
    "silentDrop",
    "roomRestart",
    "cloneLiveTab",
    "reloadTabBeforeAck",
    "toggleWriteAccess",
  ],
  createDriver: createProtocolDriver,
  extractSpecState,
})

console.log(
  `ok   lossless SyncClient<->SyncRoom MBT: replayed ${res.tracesReplayed} traces (${res.totalSteps} verified steps, exact strings + treesEqual + zero doubled chars + cumulative recovery)`,
)
console.log("     action coverage:", res.actionCounts)
