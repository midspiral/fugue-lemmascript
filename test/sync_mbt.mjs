// Lossless 400-trace Model-Based Testing (`quint-connect`) bridge for
// `SyncClient` <-> `SyncRoom` (`src/sync.ts`) against `specs/sync_protocol.qnt`.
//
// ZERO fake driver bookkeeping & ZERO lossy Set projections:
//   - Drives REAL `SyncClient` and REAL `SyncRoom` instances on every step,
//     including async `handleOpsAsync` (`serverStartPersist` / `serverFinishPersist`),
//     half-open stale packets (`serverDeliverStaleOp`), `previousReplicaId` fencing,
//     `roomRestart` (rehydrating via `SyncRoom.fromOpBatches` with persisted `nextReplicaId`),
//     live cloned tabs (`cloneLiveTab`), and reload-before-ack (`reloadTabBeforeAck`)!
//   - Checks on EVERY SINGLE STEP:
//       * `SyncClient.isConnected()`, `SyncClient.getAssignedReplicaId()`,
//         `SyncClient.getUnsyncedOps()`, `SyncRoom.getNextReplicaId()`
//       * EXACT character counts (asserting NO character is ever doubled!)
//       * EXACT string & bit-for-bit `FugueDoc.treesEqual` convergence whenever synced
//       * Global `PairwiseCompatible` across every non-provisional op ever minted!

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
  const nextReplicaId = getVar(s, "nextReplicaId")
  const alive = getVar(s, "clientAlive")
  const connected = getVar(s, "clientConnected")
  const replica = getVar(s, "clientReplica")
  const committed = getVar(s, "clientCommitted")
  const unsynced = getVar(s, "clientUnsynced")

  const clientSummary = {}
  for (const c of CLIENTS) {
    if (!alive[c]) {
      clientSummary[c] = null
      continue
    }
    const commOps = committed[c] ?? []
    const unsOps = unsynced[c] ?? []
    const commIds = new Set(commOps.map((o) => `${o.id.replica}:${o.id.counter}`))
    const allOps = [
      ...commOps,
      ...unsOps.filter((o) => !commIds.has(`${o.id.replica}:${o.id.counter}`)),
    ]
    const exactChars = allOps.map((o) => o.ch).sort().join("")
    clientSummary[c] = {
      connected: Boolean(connected[c]),
      replica: replica[c] ?? 0,
      exactChars,
      unsyncedCount: unsOps.length,
    }
  }

  return {
    nextReplicaId,
    serverExactChars: srvOps.map((o) => o.ch).sort().join(""),
    serverOpCount: srvOps.length,
    clients: clientSummary,
  }
}

function createProtocolDriver() {
  let room = null
  let persistedBatches = null
  let persistedNextReplicaId = 2
  let clients = null
  let writeAllowed = null
  let wireToServer = null
  let wireAck = null
  let wireBroadcast = null
  let staleWireById = null
  let sessionByReplica = null
  let currentSessionId = null
  let sessionSeq = 0
  let pendingPersist = null
  let nextIntent = 1
  let mintedById = null

  function intentChar(i) {
    if (i === 1) return "A"
    if (i === 2) return "B"
    return "C"
  }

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
        persistedNextReplicaId = 2
        room = new SyncRoom({
          initialReplicaId: persistedNextReplicaId,
          canWrite: (_sid, meta) => Boolean(writeAllowed[meta]),
        })
        clients = { a: new SyncClient(), b: new SyncClient(), c: null }
        wireToServer = { a: [], b: [], c: [] }
        wireAck = { a: [], b: [], c: [] }
        wireBroadcast = { a: [], b: [], c: [] }
        staleWireById = new Map()
        sessionByReplica = new Map()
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
        if (res.opsToSend.length > 0) {
          recordMinted(res.opsToSend)
          wireToServer[c].push(...res.opsToSend)
        }
        return
      }

      if (action === "connectAndWelcome") {
        const c = picks.c
        const client = clients[c]
        // Move any un-delivered wire packets from previous connection to staleWireById!
        for (const op of wireToServer[c]) {
          if (op.tag === "insert") staleWireById.set(idStr(op.id), op)
        }
        const sid = `${c}#${++sessionSeq}`
        const { replicaId } = await room.connectAsync(
          sid,
          (nextId) => {
            persistedNextReplicaId = nextId
          },
          c,
        )
        currentSessionId[c] = sid
        sessionByReplica.set(replicaId, sid)
        const hello = client.createHelloMessage()
        const hRes = await room.handleHelloAsync(sid, hello)
        if (!hRes.ok) throw new Error(`handleHelloAsync failed for ${c}: ${hRes.reason}`)
        const wRes = client.onWelcome(hRes.welcome)
        wireToServer[c] = [...wRes.opsToSend]
        wireAck[c] = []
        wireBroadcast[c] = []
        recordMinted(wRes.opsToSend)
        return
      }

      if (action === "serverStartPersist") {
        const c = picks.c
        const sid = currentSessionId[c]
        const batch = wireToServer[c]
        wireToServer[c] = []

        // Check if write is allowed/valid first vs starting async persist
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

        // Flush microtask so `handleOpsAsync` either rejects immediately or parks on `persistGate`
        await new Promise((r) => setTimeout(r, 0))

        if (!startedPersist) {
          const res = await promise
          if (!res.ok && res.rejected) {
            room.disconnect(sid)
            currentSessionId[c] = null
            wireAck[c] = []
            wireBroadcast[c] = []
            if (clients[c]) clients[c].onRejected(res.rejected)
          } else if (res.ok) {
            // Idempotent duplicate batch (no persist needed) -> complete synchronously in finish
            pendingPersist = { c, sid, promise, resolvePersist: () => {}, rejectPersist: () => {}, alreadyResolved: res }
          }
        } else {
          pendingPersist = { c, sid, promise, resolvePersist, rejectPersist, alreadyResolved: null }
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
          // 1011 save-failed socket close!
          room.disconnect(active.sid)
          if (currentSessionId[c] === active.sid) currentSessionId[c] = null
          if (clients[c]) clients[c].onDisconnect()
          wireToServer[c] = []
          wireAck[c] = []
          wireBroadcast[c] = []
        }
        return
      }

      if (action === "serverDeliverStaleOp") {
        const qOp = picks.op
        const key = idStr(qOp.id)
        const op = staleWireById.get(key)
        staleWireById.delete(key)
        if (!op) return
        const oldSid = sessionByReplica.get(op.id.replica)
        if (!oldSid) return
        const res = room.handleOps(oldSid, [op])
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

      if (action === "silentDrop") {
        const c = picks.c
        const drop = Boolean(picks.drop)
        clients[c].onDisconnect()
        if (!drop) {
          for (const op of wireToServer[c]) {
            if (op.tag === "insert") staleWireById.set(idStr(op.id), op)
          }
        }
        wireToServer[c] = []
        wireAck[c] = []
        wireBroadcast[c] = []
        return
      }

      if (action === "roomRestart") {
        // Drop any uncommitted in-flight persist (process crash / DO eviction)
        if (pendingPersist) {
          pendingPersist.rejectPersist(new Error("process restarted"))
          await pendingPersist.promise.catch(() => {})
          pendingPersist = null
        }
        room = SyncRoom.fromOpBatches(persistedBatches, {
          initialReplicaId: persistedNextReplicaId,
          canWrite: (_sid, meta) => Boolean(writeAllowed[meta]),
        })
        sessionByReplica = new Map()
        staleWireById = new Map()
        for (const c of CLIENTS) {
          currentSessionId[c] = null
          if (clients[c]) clients[c].onDisconnect()
          wireToServer[c] = []
          wireAck[c] = []
          wireBroadcast[c] = []
        }
        return
      }

      if (action === "cloneLiveTab") {
        const saved = clients.b.save()
        const clone = SyncClient.load(saved)
        clone.dropUnsyncedOps()
        clients.c = clone
        wireToServer.c = []
        wireAck.c = []
        wireBroadcast.c = []
        return
      }

      if (action === "reloadTabBeforeAck") {
        const saved = clients.b.save()
        if (currentSessionId.b) room.disconnect(currentSessionId.b)
        currentSessionId.b = null
        clients.b = null
        wireToServer.b = []
        wireAck.b = []
        wireBroadcast.b = []
        clients.c = SyncClient.load(saved)
        wireToServer.c = []
        wireAck.c = []
        wireBroadcast.c = []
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
          !client.hasUnsyncedOps() &&
          wireToServer[c].length === 0 &&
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
          replica: client.getAssignedReplicaId() ?? 0,
          exactChars: sortedChars(text),
          unsyncedCount: client.getUnsyncedOps().length,
        }
      }

      return {
        nextReplicaId: room.getNextReplicaId(),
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
  `ok   lossless SyncClient<->SyncRoom MBT: replayed ${res.tracesReplayed} traces (${res.totalSteps} verified steps, exact strings + treesEqual + zero doubled chars)`,
)
console.log("     action coverage:", res.actionCounts)
