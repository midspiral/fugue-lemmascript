// Intent-level 400-trace Model-Based Testing (`quint-connect`) bridge for `v3` R2
// compressed-wire `SyncClient` <-> `SyncRoom` (`src/sync.ts`) against `specs/sync_protocol.qnt`.
//
// Drives REAL `SyncClient` and REAL `SyncRoom` instances over REAL JSON-round-tripped
// `v3` compressed wire messages (`hello`/`welcome` with `WireSpanSyncState`, `ops` with
// `WirePackedOp[]`, `ack` with `WireIdSpan[]`, `rejected` with compressed `fullOps` +
// `serverSyncState`, `SyncRoom.fromPackedBatches` on `roomRestart`, and `maxNodes = 3`
// matching `MAX_SERVER_LOGICAL_NODES = 2` + ROOT).
//
// Scope note: `specs/sync_protocol.qnt` models per-intent persistence (`serverStartPersist(c, op)`),
// so `splitToIntentWireOps` splits multi-intent coalesced reconnect runs from `onWelcome` back into
// per-intent wire messages to match the intent-level model. Transactional batching of real coalesced
// multi-intent reconnect frames at capacity is tested directly in `test/sync.test.ts`; full
// frame-level Quint modeling is tracked as a follow-up.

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
const {
  FugueDoc,
  SyncClient,
  SyncRoom,
  isValidTree,
  parseClientMessage,
  parseServerMessage,
} = await import("../src/index.ts")

const CLIENTS = ["a", "b", "c"]

function intentText(i, runLen = 1) {
  if (i === 1) return "A"
  if (i === 2) return runLen === 2 ? "BY" : "B"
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

function roundTripClientMsg(msg) {
  const parsed = parseClientMessage(JSON.parse(JSON.stringify(msg)))
  if (!parsed) throw new Error(`parseClientMessage rejected valid v3 message: ${JSON.stringify(msg)}`)
  return parsed
}

function roundTripServerMsg(msg) {
  const parsed = parseServerMessage(JSON.parse(JSON.stringify(msg)))
  if (!parsed) throw new Error(`parseServerMessage rejected valid v3 message: ${JSON.stringify(msg)}`)
  return parsed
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
  const allMinted = getVar(s, "allMintedOps") ?? []

  const intentTextMap = new Map()
  for (const op of allMinted) {
    intentTextMap.set(op.intent, op.ch)
  }

  const clientSummary = {}
  for (const c of CLIENTS) {
    if (!alive[c]) {
      clientSummary[c] = null
      continue
    }
    const ops = clientOps[c] ?? []
    const uns = unacked[c] ?? []
    const rec = recovery[c] ?? []
    const unsLogicalCount = uns.reduce((sum, o) => sum + (o.logicalLen ?? 1), 0)
    clientSummary[c] = {
      connected: Boolean(connected[c]),
      awaitingResync: Boolean(awaitingResync[c]),
      replica: replica[c] ?? 0,
      exactChars: sortedChars(ops.map((o) => o.ch).join("")),
      unsyncedLogicalCount: unsLogicalCount,
      recoveryChars: sortedChars(rec.map((i) => intentTextMap.get(i) ?? "").join("")),
    }
  }

  const serverLogicalOps = srvOps.reduce((sum, o) => sum + (o.logicalLen ?? 1), 0)
  return {
    serverExactChars: sortedChars(srvOps.map((o) => o.ch).join("")),
    serverLogicalOps,
    clients: clientSummary,
  }
}

function createProtocolDriver() {
  let room = null
  let persistedBatches = null
  let clients = null
  let writeAllowed = null
  // Per-client FIFO queue of packed wire runs (`WirePackedOp`) where each run is 1 logical intent ("A", "B", or "BY")
  let wireToServer = null
  let wireAck = null
  let wireBroadcast = null
  let wireRejected = null
  let staleWireByKey = null
  let currentSessionId = null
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

  function wireOpText(wop) {
    return wop[0] === "i" ? wop[6] : ""
  }

  // Split a multi-intent `WirePackedOp[]` (from `onWelcome`) back into per-intent `WirePackedOp[]`
  // chunks when a client had 2 consecutive same-replica localType edits compressed into one run,
  // matching Quint's per-intent `serverStartPersist(c, op)` granularity!
  function splitToIntentWireOps(wireOps) {
    const out = []
    for (const wop of wireOps) {
      if (wop[0] !== "i") {
        out.push(wop)
        continue
      }
      const text = wop[6]
      if (text === "A" || text === "B" || text === "BY") {
        out.push(wop)
        continue
      }
      // Split combined "AB", "ABY", "BA", "BYA" back into individual intent insertRuns!
      const [, rep, startC, pRep, pCnt, side] = wop
      const parts = []
      let pos = 0
      while (pos < text.length) {
        if (text.startsWith("BY", pos)) {
          parts.push("BY")
          pos += 2
        } else {
          parts.push(text[pos])
          pos += 1
        }
      }
      let curC = startC
      let curPRep = pRep
      let curPCnt = pCnt
      let curSide = side
      for (const part of parts) {
        out.push(["i", rep, curC, curPRep, curPCnt, curSide, part])
        curPRep = rep
        curPCnt = curC + part.length - 1
        curSide = "r"
        curC += part.length
      }
    }
    return out
  }

  return {
    async step(action, picks) {
      if (action === "init") {
        writeAllowed = { a: true, b: true, c: true }
        persistedBatches = []
        // maxNodes = 3 (ROOT + MAX_SERVER_LOGICAL_NODES=2)
        room = new SyncRoom({
          roomId: "mbt-room",
          maxNodes: 3,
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
        staleWireByKey = new Map()
        currentSessionId = { a: null, b: null, c: null }
        sessionSeq = 0
        pendingPersist = null
        nextIntent = 1
        mintedById = new Map()
        return
      }

      if (action === "localType") {
        const c = picks.c
        const runLen = Number(picks.runLen ?? 1)
        const text = intentText(nextIntent, runLen)
        nextIntent += 1
        const client = clients[c]
        const res = client.insert(client.getText().length, text)
        recordMinted(res.ops)
        if (res.opsToSend.length > 0) {
          const msg = roundTripClientMsg({ type: "ops", ops: res.opsToSend })
          wireToServer[c].push(...msg.ops)
        }
        return
      }

      if (action === "connectAndWelcome") {
        const c = picks.c
        const client = clients[c]
        for (const wop of wireToServer[c]) {
          staleWireByKey.set(`${c}:${wireOpText(wop)}`, { sender: c, wop })
        }
        const sid = `${c}#${++sessionSeq}`
        room.connect(sid, c)
        currentSessionId[c] = sid
        const helloMsg = roundTripClientMsg(client.createHelloMessage())
        const hRes = room.handleHello(sid, helloMsg)
        if (!hRes.ok) throw new Error(`handleHello failed for ${c}: ${hRes.reason}`)
        const welcomeMsg = roundTripServerMsg(hRes.welcome)
        const wRes = client.onWelcome(welcomeMsg)
        if (wRes.mismatch) throw new Error(`Unexpected room mismatch: ${wRes.mismatch.reason}`)
        const splitWire = splitToIntentWireOps(wRes.opsToSend)
        wireToServer[c] = splitWire
        wireAck[c] = []
        wireBroadcast[c] = []
        wireRejected[c] = []
        return
      }

      if (action === "serverStartPersist") {
        const c = picks.c
        const targetCh = picks.op.ch
        const sid = currentSessionId[c]
        const idx = wireToServer[c].findIndex((wop) => wireOpText(wop) === targetCh)
        if (idx < 0) {
          throw new Error(
            `serverStartPersist: picked op ${JSON.stringify(targetCh)} not found in wireToServer[${c}]=${JSON.stringify(wireToServer[c])}`,
          )
        }
        const [pickedWop] = wireToServer[c].splice(idx, 1)
        const wireMsg = roundTripClientMsg({ type: "ops", ops: [pickedWop] })

        let resolvePersist
        let rejectPersist
        const persistGate = new Promise((res, rej) => {
          resolvePersist = res
          rejectPersist = rej
        })

        let startedPersist = false
        const promise = room.handleOpsAsync(sid, wireMsg.ops, async (newlyAppliedPacked) => {
          startedPersist = true
          await persistGate
          persistedBatches.push(newlyAppliedPacked)
        })

        await new Promise((r) => setTimeout(r, 0))

        if (!startedPersist) {
          const res = await promise
          if (!res.ok && res.rejected) {
            wireRejected[c].push(roundTripServerMsg(res.rejected))
          } else if (res.ok) {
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
            wireAck[c].push(roundTripServerMsg(res.ack))
          }
          if (res.broadcast) {
            const bcastMsg = roundTripServerMsg(res.broadcast)
            for (const o of CLIENTS) {
              if (o !== c && clients[o] && clients[o].isConnected()) {
                wireBroadcast[o].push(...bcastMsg.ops)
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
        const key = `${pkt.sender}:${pkt.op.ch}`
        const entry = staleWireByKey.get(key)
        staleWireByKey.delete(key)
        if (!entry) return
        const sid = `halfopen#${++sessionSeq}`
        room.connect(sid, entry.sender)
        const res = room.handleOps(sid, [entry.wop])
        room.disconnect(sid)
        if (res.ok && res.broadcast) {
          persistedBatches.push(res.persistedOps)
          const bcastMsg = roundTripServerMsg(res.broadcast)
          for (const o of CLIENTS) {
            if (clients[o] && clients[o].isConnected()) {
              wireBroadcast[o].push(...bcastMsg.ops)
            }
          }
        }
        return
      }

      if (action === "deliverAck") {
        const c = picks.c
        const acks = wireAck[c]
        wireAck[c] = []
        for (const ack of acks) {
          clients[c].onAck(ack)
        }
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
          for (const wop of wireToServer[c]) {
            staleWireByKey.set(`${c}:${wireOpText(wop)}`, { sender: c, wop })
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
          for (const wop of wireToServer[c]) {
            staleWireByKey.set(`${c}:${wireOpText(wop)}`, { sender: c, wop })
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
        // Rehydrate ONLY from persisted compressed `PackedOp[]` batches!
        room = SyncRoom.fromPackedBatches(persistedBatches, {
          roomId: "mbt-room",
          maxNodes: 3,
          canWrite: (_sid, meta) => Boolean(writeAllowed[meta]),
        })
        staleWireByKey = new Map()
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
        const saved = clients.b.save()
        clients.c = SyncClient.load(saved, { replicaId: 4 })
        wireToServer.c = []
        wireAck.c = []
        wireBroadcast.c = []
        wireRejected.c = []
        return
      }

      if (action === "reloadTabBeforeAck") {
        const saved = clients.b.save()
        for (const wop of wireToServer.b) {
          staleWireByKey.set(`b:${wireOpText(wop)}`, { sender: "b", wop })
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
      if (room.getNodeCount() > 3) {
        throw new Error(`LogicalCapacityInv violated on SyncRoom: nodeCount=${room.getNodeCount()} > 3`)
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
          unsyncedLogicalCount: client.getUnsyncedOps().length,
          recoveryChars: sortedChars(client.getRejectedRecoveryText()),
        }
      }

      return {
        serverExactChars: sortedChars(serverText),
        serverLogicalOps: room.getOpLog().length,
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
  `ok   intent-level v3 R2 SyncClient<->SyncRoom MBT: replayed ${res.tracesReplayed} traces (${res.totalSteps} verified steps, JSON-round-tripped wire msgs + logical capacity + exact strings + treesEqual + zero doubled chars + cumulative recovery)`,
)
console.log("     action coverage:", res.actionCounts)
