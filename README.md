# `fugue-lemmascript` — Formally Verified Local-First Fugue Text CRDT in TypeScript

[![Verify](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml/badge.svg)](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml)
[![Live Demo](https://img.shields.io/badge/Live%20Demo-GitHub%20Pages-2563eb)](https://midspiral.github.io/fugue-lemmascript/)

A local-first collaborative text CRDT in TypeScript with no runtime dependencies. It implements [standard Fugue](FUGUE.md) and stores text as a compressed tree of spans. See [DESIGN_RLE.md](DESIGN_RLE.md) for the representation and benchmarks.

**[Try the live demo](https://midspiral.github.io/fugue-lemmascript/)** · [Tutorial](TUTORIAL.md) · [What is proved?](VERIFICATION.md) · [Retrospective](RETROSPECTIVE.md) · [Lessons](LESSONS.md)

Apps made with fugue-lemmascript:
- [cocount](https://github.com/midspiral/cocount-lemmascript): a collaborative word counter app
- [chorus](https://github.com/midspiral/chorus-lemmascript): local-first, real-time collaborative notes

## What is proved?

If two replicas start from the same valid tree and apply the same compatible operations in causal order, they converge to the same tree and text. For compatible causal histories from that base, the delta theorem shows how each replica can send the operations the other lacks.

[VERIFICATION.md](VERIFICATION.md) walks through two users deleting opposite letters of `aa`. It links each guarantee to its assumptions, proof or test.

- **Dafny** checks the [character core](src/fugue.ts), [compressed log](src/fugue_log.ts) and [span tree](src/fugue_rle.ts) in separate [LemmaScript](https://github.com/midspiral/LemmaScript) modules. Differential tests compare the compressed algorithms with the character core.
- **Quint and TLC** check [ten safety invariants](specs/sync_protocol.qnt) within a finite protocol model. A [separate model](specs/sync.qnt) exercises editing and out-of-order delivery.
- **TypeScript tests** replay model traces against [`FugueDoc`](test/mbt.mjs) and [`SyncClient` and `SyncRoom`](test/sync_mbt.mjs). They also exercise cached edits, undo, persistence callbacks and reconnects.

## Using as a Library (From Source)

`fugue-lemmascript` has **zero runtime dependencies** (`package.json` has no `dependencies` block) and is designed to be consumed directly from source—no npm registry publish needed.

### 1. Add it to your project's `package.json`

From a local sibling checkout:

```json
{
  "dependencies": {
    "fugue-lemmascript": "file:../fugue-lemmascript"
  }
}
```

Or directly from GitHub (pinning a commit/tag recommended):

```json
{
  "dependencies": {
    "fugue-lemmascript": "github:midspiral/fugue-lemmascript"
  }
}
```

Then run `npm install` in your app. See [`examples/editor/`](examples/editor/) for a complete standalone React/Vite app wired up this exact way.

### 2. Import directly in TypeScript (Vite, `tsx`, Bun, esbuild, Next.js)

No build step is needed—the default export (`"."`) points directly to [`src/index.ts`](src/index.ts):

```ts
import { FugueDoc, SyncClient, SyncRoom, applyTextDiff } from "fugue-lemmascript"

const alice = new FugueDoc(1)
const bob = new FugueDoc(2)

// Shared base
bob.applyRemoteOps(alice.insert(0, "[]"))

// Concurrent offline edits at the exact same cursor
alice.insert(1, "hello")
bob.insert(1, "world")

// Dotted Version Vector delta sync (ships only missing ops!)
bob.applyDelta(alice.exportDelta(bob.getSyncState()))
alice.applyDelta(bob.exportDelta(alice.getSyncState()))

alice.toString() // "[helloworld]" (or "[worldhello]") — zero interleaving!
bob.toString()   // identical!
```

For client/server sync across WebSockets, Durable Objects, or Node/Bun servers, wire the full `SyncRoom` + `SyncClient` message loop (`hello`, `welcome`, `ops`, `ack`, `rejected`, `disconnect`, and `shouldCloseSocket`):

```ts
import {
  SyncClient,
  SyncRoom,
  coalesceNextWireBatch,
  parseClientMessage,
  parseServerMessage,
  type WirePackedOp,
} from "fugue-lemmascript"

// ── Server (e.g. Cloudflare Durable Object, Node, Bun) ──────────────────────
const room = SyncRoom.fromPackedBatches(savedPackedBatches, { roomId: noteId, roomEpoch: "1" })

function onServerOpen(sid: string, userMeta: unknown) {
  room.connect(sid, userMeta)
}
async function onServerMessage(sid: string, raw: unknown) {
  const msg = parseClientMessage(raw)
  if (!msg) return
  if (msg.type === "hello") {
    const res = room.handleHello(sid, msg)
    if (res.ok) sendToClient(sid, res.welcome)
    else closeClientSocket(sid, 1011)
  } else if (msg.type === "ops") {
    const res = await room.handleOpsAsync(sid, msg.ops, persistPackedBatch)
    if (res.ok) {
      sendToClient(sid, res.ack)
      if (res.broadcast) broadcastToOthers(sid, res.broadcast)
    } else if (res.rejected) {
      sendToClient(sid, res.rejected)
    } else if (res.shouldCloseSocket) {
      closeClientSocket(sid, 1011) // transient save/session error: client reconnects & resends
    }
  }
}
function onServerClose(sid: string) {
  room.disconnect(sid)
}

// ── Client (browser or Node) ────────────────────────────────────────────────
const client = savedSnapshot
  ? SyncClient.load(savedSnapshot)
  : new SyncClient({ roomId: noteId, roomEpoch: "1" })
let outboundQueue: WirePackedOp[][] = []
let chunkInFlight = false

function pumpQueue() {
  if (chunkInFlight || !client.isConnected()) return
  const next = coalesceNextWireBatch(outboundQueue, client.getServerMaxOpsPerMessage() ?? 1_000)
  if (!next) return
  chunkInFlight = true
  sendToServer({ type: "ops", ops: next })
}
function enqueueChunks(chunks: WirePackedOp[][]) {
  for (const ops of chunks) if (ops.length > 0) outboundQueue.push(ops)
  pumpQueue()
}
function resetQueue() {
  outboundQueue = []
  chunkInFlight = false
}

function onClientOpen() {
  resetQueue()
  sendToServer(client.createHelloMessage())
}
function onLocalInsert(index: number, text: string) {
  const { chunks } = client.insert(index, text)
  if (client.isConnected()) enqueueChunks(chunks)
}
function onClientMessage(raw: unknown) {
  const msg = parseServerMessage(raw)
  if (!msg) return
  if (msg.type === "welcome") {
    resetQueue()
    const w = client.onWelcome(msg)
    if (w.mismatch?.reason === "room_epoch_mismatch") {
      const { resyncHello } = client.resetForRoom(
        w.mismatch.actualRoomId,
        w.mismatch.actualRoomEpoch,
      )
      // Surface `client.getRejectedRecoveryText()` for copy/paste, then handshake with new epoch
      sendToServer(resyncHello)
      return
    }
    if (w.mismatch) {
      closeSocket() // room_id_mismatch: refuse to sync wrong note
      return
    }
    enqueueChunks(w.chunks)
  } else if (msg.type === "ops") {
    client.onRemoteOps(msg.ops)
  } else if (msg.type === "ack") {
    chunkInFlight = false
    if (client.onAck(msg).needsResync) {
      resetQueue()
      sendToServer(client.createHelloMessage())
    } else {
      pumpQueue()
    }
  } else if (msg.type === "rejected") {
    const rb = client.onRejected(msg)
    if (!rb.ignored) {
      resetQueue()
      sendToServer(rb.resyncHello) // recovery text kept in client.getRejectedRecoveryText()
    }
  }
}
function onClientClose() {
  resetQueue()
  client.onDisconnect() // reconnect with backoff
}
```

- **Cloudflare Durable Objects (Hibernatable WebSockets):** Store `{ sid, roomId }` (plus any auth metadata) with `server.serializeAttachment(...)` on WebSocket upgrade. When the DO wakes from hibernation and rebuilds `SyncRoom.fromPackedBatches(...)`, iterate `ctx.getWebSockets()` and call `room.connect(att.sid, att.meta)` (which is idempotent) so already-open sockets can continue sending `ops` seamlessly without an `"unknown session"` close.
- **Offline same-browser tab sync (`BroadcastChannel`):** While `onRemoteOps(ops)` ignores server wire broadcasts unless `connected`, trusted same-room offline peers can integrate ops via `client.applyLocalPeerOps(roomId, ops)` (throws if `roomId` mismatches, fires `subscribe()`, and leaves `unackedOps` intact until server ack).

For low-level local documents, use `applyTextDiff` and `subscribe`:

```ts
const unsub = doc.subscribe((d) => render(d.toString()))

textarea.addEventListener("input", () => {
  const ops = applyTextDiff(doc, textarea.value)
  if (ops.length > 0) sendToPeers(ops)
})
```

### 3. Plain Node.js ESM (no bundler / no `tsx`)

If your consumer runs plain `node` without a TypeScript loader, build the compiled JS + `.d.ts` bundle once inside `fugue-lemmascript`:

```sh
npm run build:lib   # emits dist/index.js + dist/index.d.ts
```

and import `"fugue-lemmascript/dist"`.

## Layout

```
src/fugue.ts          LemmaScript-verified canonical Fugue CRDT tree core
src/fugue.dfy         Generated Dafny + additions-only acyclicity & tree-preservation proofs
proofs/fugue_laws.dfy SEC, Complete Strong List Spec, Non-Interleaving, Anchors, End-to-End DVV Convergence & Bounded Undo Restoration (15,292 total VCs, 0 axioms)
src/fugue_log.ts      LemmaScript-verified R1/R2 operation-log compression, interval DVV & compressed causal delta export
src/fugue_log.dfy     Generated Dafny + additions-only R1/R2 refinement proofs
proofs/fugue_log_laws.dfy Exact R1/R2 round-trip, interval-DVV membership & causal delta proofs (149 total VCs, 0 axioms)
src/fugue_rle.ts      LemmaScript-verified R3 in-memory span-tree refinement (splitting, O(S log S) compaction & child index, prefix-overlap atomic apply, explicit-stack DFS, anchors)
src/fugue_rle.dfy     Generated Dafny + additions-only R3 span-tree proofs
proofs/fugue_rle_laws.dfy Exact R3 span-tree validity, split/coalesce, prefix-overlap, traversal, placement & anchor refinement proofs (872 total VCs, 0 axioms)
src/doc.ts            Ergonomic span-backed `FugueDoc` (incremental `SpanLayout`, compressed `PackedOp[]` log & undo entries, interval-DVV delta sync, causal buffer, cursor anchors, single-press local undo/redo, subscribe, applyTextDiff, JSON persistence)
src/validate.ts       Strict untrusted JSON validators (`parseFugueOp`, `parseSpanSyncState`, `parsePackedLog`, `isSingleCodePoint`) and `chunkOps`
src/sync.ts           Minimal DVV-delegating `SyncClient` & `SyncRoom` (immutable 52-bit CSPRNG replica IDs, `v3` compressed wire protocol, required `roomId`, `roomEpoch` + `resetForRoom`, connected-guarded `onRemoteOps`, document-order visible recovery text persisted across `save`/`load`, post-rejection resync, RBAC `canWrite` + `getOwnerId`, transactional `handleOpsAsync`)
src/index.ts          Public core entrypoint (zero runtime dependencies)
specs/sync.qnt        Quint `FugueDoc` offline/out-of-order/undo sync spec
specs/sync_protocol.qnt Exhaustive TLC protocol spec for `SyncClient` <-> `SyncRoom` (9,977,254 distinct states, depth 39, 10 invariants)
scripts/mutate-protocol.mjs Tests 12 changes to the protocol model against 10 individual invariants
scripts/bench-r1.ts   Reproducible R1 snapshot compression benchmark (`npm run bench:r1`)
scripts/bench-r2.ts   Reproducible R2 wire payload benchmark (`npm run bench:r2`)
scripts/bench-r4.ts   Reproducible R4 span-backed runtime, 250k sync & `editing-traces` benchmark (`npm run bench:r4`)
test/mbt.mjs          `quint-connect` MBT replaying 60 traces (1,740 steps) against real `FugueDoc`s
test/sync_mbt.mjs     Intent-level `quint-connect` MBT replaying 400 traces (10,000 steps) against real `v3` `SyncClient` + `SyncRoom`
test/fugue.test.ts    Non-interleaving, 3-replica chaos fuzzer, anchors, undo/redo (600-run fuzz), DVV, batch fast-path differential check, validators
test/fugue_log.test.ts R1/R2 packed-log, interval-DVV, causal-delta & compact-codec unit, boundary, and differential tests
test/fugue_rle.test.ts R3/R4 span-tree, `IdSpan` algebra, `FugueDoc` vs. `src/fugue.ts` differential fuzzers, 10k-backspace & 250k paste/undo/redo tests
test/sync.test.ts     `SyncClient` / `SyncRoom` scenarios + 200-run (8,000-step) adversarial stateful fuzzer (pre-welcome, reload with half-open socket, live cloned tab, silent drop, sync `handleHello` during `persistBatch`, room restart, required `roomId`, `roomEpoch` + `resetForRoom`, multi-chunk rejection recovery, post-rejection resync, unknown-session close, save failure, RBAC + `getOwnerId`, chunked paste, 400-run reconnect undo fuzz)
examples/editor/      Standalone React + Vite example app consuming `"fugue-lemmascript": "file:../.."` (Offline/Partition Studio + Multi-Tab `BroadcastChannel` editor)
examples/node-sync.ts Minimal Node.js offline sync, undo, and persistence example
VERIFICATION.md       Proofs, model bounds, runtime tests and caller assumptions
DESIGN_RLE.md         Phase 2 (`v0.3`) verified RLE compression & span refinement design and baseline vs. measured R4 benchmarks
FUGUE.md              Provenance, arXiv citation, and exact fidelity comparison against the Fugue paper & FugueMax
TUTORIAL.md           Zero-background hands-on walkthrough of Fugue + LemmaScript/Quint
RETROSPECTIVE.md      Honest verification scorecard, Dafny proof friction, and the DVV gap bug catch
LESSONS.md            Boundary information-loss lessons from building Fugue, CoCount, and Chorus
```

## Commands

```sh
npm run build          # Typecheck + emit compiled JS & .d.ts into dist/
npm run build:lib      # Emit dist/index.js + dist/index.d.ts for plain Node ESM
npm run example:node   # Run minimal Node.js sync example (examples/node-sync.ts)
npm --prefix examples/editor install && npm run dev   # Run standalone React/Vite demo
npm run build:example  # Typecheck + single-file build of examples/editor
npm run verify:core    # Regenerate .dfy.gen & verify all Dafny VCs (src/fugue.ts 15,292 + src/fugue_log.ts 149 + src/fugue_rle.ts 872; CI pins Z3 4.16.0)
npm run quint:check    # Quint typecheck + 5 scenarios + 1,000-trace sync simulation
npm run quint:verify   # Exhaustive TLC model checking of specs/sync_protocol.qnt (9,977,254 states)
npm run test:mutate    # Check 12 changes to the protocol model against 10 individual invariants
npm test               # Core CRDT + fugue_log + fugue_rle + SyncClient/SyncRoom unit, differential, chaos, undo & stateful fuzz suites
npm run test:mbt       # Replay 60 Quint traces (1,740 steps) against 2 real FugueDocs
npm run test:sync-mbt  # Intent-level 400-trace (10,000-step) v3 wire MBT driving real SyncClient <-> SyncRoom
npm run bench:r1       # Run reproducible R1 snapshot compression benchmarks
npm run bench:r2       # Run reproducible R2 wire payload benchmarks
npm run bench:r4       # Run reproducible R4 span-backed runtime, 250k sync & optional --traces-dir benchmarks
npm run check:docs     # Verify local doc links, Markdown heading anchors, and line-anchored source symbols
npm run verify:all     # Everything end-to-end (build, doc links, Dafny, Quint, TLC, mutation, tests, MBT, examples)
```

## Scope & Limitations

- **Replica IDs.** Concurrent writers must avoid conflicting uses of the same `(replica, counter)`. By default `SyncClient` generates a fresh 52-bit replica ID for each instance. A collision is possible. A sync summary records IDs, so it can hide a conflict even when direct submission of the conflicting insert would fail.
- **Room identity.** Use a distinct `roomId` for each document. To protect against stale clients after a purge, set `roomEpoch` from room creation. On an epoch mismatch, `resetForRoom` preserves visible unacknowledged characters as recovery text.
- **Storage.** For durable writes, use `handleOpsAsync` consistently and resolve its callback only after saving the batch and any new replica owners. Synchronous writes bypass the asynchronous queue.
- **Undo remapping is local.** If Bob types text, Alice deletes it and then undoes her delete (minting fresh IDs), Bob's local undo stack still points to his original tombstoned IDs, so Bob pressing Undo will be a no-op on those characters.
- **Ordering.** Standard Fugue sorts siblings by ID. [FUGUE.md](FUGUE.md) compares its ordering rules with FugueMax.
- **Performance.** The span tree compresses contiguous runs. Fragmented histories can still need one span per character. See the [measured workloads](DESIGN_RLE.md).
- **Editor integration.** Text offsets count Unicode code points. Use `utf16ToOffset` and `offsetToUtf16` for browser selections, and pass selection information to `applyTextEdit` to distinguish edits to repeated characters. Rich-text marks and nested JSON objects are outside the scope of this library.
