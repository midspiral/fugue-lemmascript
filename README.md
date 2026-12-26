# `fugue-lemmascript` — Formally Verified Local-First Fugue Text CRDT in TypeScript

[![Verify](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml/badge.svg)](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml)
[![Live Demo](https://img.shields.io/badge/Live%20Demo-GitHub%20Pages-2563eb)](https://midspiral.github.io/fugue-lemmascript/)

A zero-dependency, zero-WASM local-first collaborative text CRDT in pure TypeScript implementing **Fugue** (Weidner & Kleppmann, [*The Art of the Fugue*](https://arxiv.org/abs/2305.00583), 2023 — see **[FUGUE.md](FUGUE.md)** for provenance and fidelity to the paper), verified directly on the runnable TypeScript in **Dafny via [LemmaScript](https://github.com/midspiral/LemmaScript)** (**16,313 VCs across `src/fugue.ts` (15,292), `src/fugue_log.ts` (149), and `src/fugue_rle.ts` (872), 0 errors, 0 axioms**) with RLE span-tree runtime integration (`v0.3`, see **[DESIGN_RLE.md](DESIGN_RLE.md)** — replaying all 259,778 edits of `automerge-paper` in ~85 ms and all 979,844 ops of `rustcode` in ~58 ms with 11–41× span compaction and 32–244× wire/snapshot compression) and paired with a **[Quint](https://quint-lang.org/)** offline/out-of-order sync & undo/redo specification locked directly to `FugueDoc` and `SyncClient`/`SyncRoom` via MBT.

**[Try the live interactive demo →](https://midspiral.github.io/fugue-lemmascript/)** (Offline/Partition Studio + Multi-Tab `BroadcastChannel` editor). New to CRDTs or Fugue? Start with **[TUTORIAL.md](TUTORIAL.md)** (15-minute hands-on guide, zero CRDT/Dafny/Quint background assumed). Also see **[RETROSPECTIVE.md](RETROSPECTIVE.md)** for an honest breakdown of what each verification layer proved, caught, and missed (including the real out-of-order version-vector gap bug caught by our chaos fuzzer).

## What Is Proved Directly on the TypeScript (Zero Axioms)

[`src/fugue.ts`](src/fugue.ts) + [`src/fugue.dfy`](src/fugue.dfy) + [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy) prove the full **Strong List Specification** (Attiya et al., PODC 2016), **Standard Fugue forward & backward non-interleaving**, and **iterative runtime refinement** for **all** replica counts, **all** document lengths, and **all** causally valid delivery permutations:

1. **Idempotence (`ApplyOpIdempotent`):** Re-applying any op is a literal no-op: `applyOp(applyOp(doc, op), op) == applyOp(doc, op)`.
2. **Commutativity (`ApplyOpCommutative`):** Any two compatible, causally ready operations (insert/insert, insert/delete, delete/delete) commute to the **exact same canonical ID-sorted Fugue tree**: `applyOp(applyOp(doc, a), b) == applyOp(applyOp(doc, b), a)`.
3. **Strong Eventual Consistency (`StrongEventualConsistency`):** Assuming unique `(replica, counter)` IDs across concurrent writers (`PairwiseCompatible`), any two causally valid delivery permutations of the same operation multiset converge to the **exact same Fugue tree AND rendered text**.
4. **In-Order Traversal & Visible-Index Bijection (`TraversalBijection`, `VisibleIndexBijection`):** `traverseTree(nodes)` visits every node in a valid Fugue tree **exactly once**, and visible offsets biject with non-deleted node IDs.
5. **Complete Strong List Specification — Cross-Replica Global Order, Exact Visible Contents & Local Insert/Delete (`ReplicasAgreeOnListOrder`, `TraceContents`, `InsertPreservesRelativeOrder`, `PlanInsertExactPlacement`, `RenderAfterDelete`):** Any two replicas with different causally valid, compatible histories agree on the relative order of all shared elements (tombstones included); an element is visible iff it was inserted and never deleted; `planInsert(nodes, visIdx)` splices the new value into `renderText` at exact visible index `visIdx`; deleting at `visIdx` removes only that character from `visibleOrder` and `renderText`.
6. **Subtree Contiguity & Forward + Backward Non-Interleaving (`SubtreeContiguity`, `FugueNonInterleaving`, `PlanInsertAfterFreshNode`, `PlanInsertBeforeFreshNode`):** Every subtree occupies a single contiguous interval in `traverseTree`, so disjoint sibling subtrees can never interleave; both sequential forward typing (`visPos + 1` → right child) and sequential backward prepending (`visPos` → left child) stay inside one contiguous subtree.
7. **Verified Iterative Fast Runtime (`buildChildIndex`, `traverseTreeWithIndex`, `visibleOrderFast`, `renderFromOrderFast`, `planInsertFast`, `resolveAnchorFast`, `binaryFindNode`, `binaryFindInsertPos`, `canApplyOpFast`, `applyOpFast`, `findIdIndex`):** The exact iterative $O(N \log N)$ child-indexed traversal, explicit-stack DFS, visible filter, text renderer, planner, anchor resolver, and binary-search op integration executed at runtime by `FugueDoc` are proved bit-for-bit equal to the recursive specification in `src/fugue.ts`.
8. **Unconditional Anchor Round-Trip & Bounds (`CreateResolveAnchorRoundTrip`, `createAnchor`, `resolveAnchor`):** Because `isValidTree` and `canApplyOp` enforce no left children of `ROOT`, `resolveAnchor(createAnchor(i, bias)) == i` holds unconditionally for all valid trees, all offsets `0..visibleCount`, and both `"left"` and `"right"` biases, and anchors remain in `[0, visibleCount]` after remote deletions.
9. **Undo Stale-ID Hygiene & Bounded Undo Text Restoration (`remapUndoStack`, `RemapStackEliminatesStaleIds`, `UndoSingleInsertRestoresText`, `UndoSingleDeleteRestoresText`, `UndoTwoConsecutiveDeletesRestoresExactOrder`):** Proves stale-ID elimination on remapping AND exact text restoration for undoing a single insert, undoing a single delete, and undoing two consecutive deletes (proving left-neighbor `"right"` anchors never scramble `"hi there"` → `"ih there"`). Arbitrary multi-step undo/redo sequences are covered by 600-run (`FugueDoc`) and 400-run (`SyncClient`) randomized fuzzing plus Quint MBT.
10. **Causal Batch Validation & End-to-End DVV Delta Convergence (`applyOpBatchChecked`, `ApplyOpBatchCheckedExact`, `computeVerifiedSyncState`, `exportDeltaVerified`, `DvvExactMembership`, `ExportDeltaSoundAndComplete`, `ExportDeltaConverges`):** Proves atomic causal-batch validation (rejecting orphan/conflicting batches without mutating the tree), exact DVV membership/export completeness, and end-to-end bidirectional DVV delta sync convergence to identical canonical trees and rendered text.

## Offline Sync, Exhaustive TLC, Per-Invariant Mutation Testing & MBT

- **Minimal DVV-Delegating Sync Architecture ([`src/sync.ts`](src/sync.ts)):** Rather than maintaining a complex unverified protocol for server-assigned replica IDs, provisional-ID remapping, fencing tokens, and browser Web Locks, every `SyncClient` mints a fresh immutable **52-bit CSPRNG `replicaId`** in memory (`1 .. 2^52 - 1`), never restores a `replicaId` from storage for new edits, and **never remaps ops**. Reconnects, reload-before-ack, half-open old sockets, concurrent `handleHello` during an in-flight `persistBatch`, room restarts without server counters, live cloned tabs, and multiple editors for the same note all delegate directly to Dafny's proved theorems (`ApplyOpIdempotent`, `StrongEventualConsistency`, and `ExportDeltaConverges` Theorem 18), paired with the `v3` compressed wire protocol and interval DVV (`src/fugue_log.ts`, 149 VCs, 0 errors, 0 axioms). Both `SyncRoom` and `SyncClient` (including `SyncClient.load()`) **require** a non-empty `roomId` (plus optional `roomEpoch` set from initial room creation for server purge/restore protection) so an offline client can never upload ops across mismatched notes or epochs, and `onRemoteOps` ignores broadcasts unless `connected`. Callers recover from `room_epoch_mismatch` cleanly via `client.resetForRoom(roomId, roomEpoch)` (preserving visible unacked characters in document order as recovery text and keeping the monotonic counter floor). Post-rejection rollbacks enter `awaitingResync` until a fresh `hello` → `welcome` completes (ignoring redundant multi-chunk `rejected` frames and stale acks while resyncing, extracting visible unacked text in document order, accumulating `getRejectedRecoveryText()` until `clearRejectedRecoveryText()`, and persisting recovery text across `save()`/`load()`); `"unknown session"` closes the socket instead of rolling back user edits. Optional `getOwnerId` guards cross-user replica spoofing on the server.
- **Exhaustive TLC Protocol Model Checking ([`specs/sync_protocol.qnt`](specs/sync_protocol.qnt) + [`src/sync.ts`](src/sync.ts)):** Models the minimal immutable-ID DVV protocol (pre-welcome edits, multi-character runs with logical capacity limits, sync `handleHello` racing with an in-flight `persistBatch`, late half-open packets kept live across both `silentDrop` and `reloadTabBeforeAck`, room restarts with zero server counters, live cloned tabs with zero Web Locks, and RBAC revocation with multi-chunk FIFO asynchronous `deliverRejected` frames racing against later server commits + post-rejection resync + cumulative recovery text persistence across reload/clone) and exhaustively checks **10 individually non-vacuous invariants** (`UniqueClientReplicasInv`, `PairwiseCompatibleInv`, `NoLostCommittedOpsInv`, `NoDoubledIntentsOnServerInv`, `NoDoubledIntentsOnClientInv`, `NoLostLiveEditsInv`, `NoUnauthorizedCommitInv`, `NoLostRejectionRecoveryInv`, `SyncedClientMatchesServerInv`, `LogicalCapacityInv`) across **9,977,254 distinct reachable states (103,429,363 states generated, depth 39, 0 states left on queue, 0 violations)** via `lemmascript-quint verify --verifier=tlc`. **Finite TLC bounds:** `3` client slots (`"a"`, `"b"`, `"c"`), up to `2` insert intents (no deletes; intent 2 has logical length `1` or `2` with `MAX_SERVER_LOGICAL_NODES = 2`), immutable client replica IDs `{2, 3, 4}`, up to `2` concurrent queued `rejected` frames, and up to `1` room restart.
- **Individual Per-Invariant Mutation Testing ([`scripts/mutate-protocol.mjs`](scripts/mutate-protocol.mjs)):** Injects **12 real protocol bugs** (including R2 logical-cap bypass, ack-span mismatch, and partial-overlap reconnect loss) into `specs/sync_protocol.qnt` and checks each mutant against its **specific individual target invariant** (`--invariant=<targetInvariant>`), proving TLC catches **12/12** mutants across all **10/10** individual invariants.
- **400-Trace Intent-Level Sync Protocol MBT ([`test/sync_mbt.mjs`](test/sync_mbt.mjs)):** Replays **400 traces / 10,000 verified steps** against real `SyncClient` + `SyncRoom` instances over real JSON-round-tripped `v3` wire messages (covering all 14 actions including multi-chunk async `deliverRejected`, `isAwaitingResync()`, `getRejectedRecoveryText()`, sync `handleHello` during `persistBatch`, half-open stale packets after silent drop and reload, live clones without Web Locks, `SyncRoom.fromPackedBatches` room restarts, and RBAC revocation), asserting exact character multisets (zero doubled chars), exact string equality, `FugueDoc.treesEqual`, and `PairwiseCompatible` on every step. Because `specs/sync_protocol.qnt` models per-intent persistence, the driver splits coalesced multi-intent reconnect runs back into per-intent messages; real coalesced frame-level transactional rejection at capacity is tested directly in `test/sync.test.ts` (full frame-level Quint modeling is a follow-up).
- **Adversarial Stateful Fuzzer & `FugueDoc` Quint MBT ([`test/sync.test.ts`](test/sync.test.ts), [`specs/sync.qnt`](specs/sync.qnt), [`test/mbt.mjs`](test/mbt.mjs)):** Runs a **200-run × 40-step (8,000-step)** adversarial randomized stateful fuzzer over `SyncClient` + `SyncRoom` (chunked pastes, multi-chunk rejections, viewer RBAC toggles, `roomId` switch attempts, `roomEpoch` bumps + `resetForRoom`, clones, reloads, restarts, and DB write failures), simulates **1,000 Quint `FugueDoc` traces**, and replays **60 traces / 1,740 verified steps** directly through `FugueDoc`'s public methods (`insert`, `delete`, `undo`, `redo`, `applyRemoteOps`, `getSyncState`, `exportDelta`, `applyDelta`).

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
scripts/mutate-protocol.mjs Individual per-invariant mutation suite proving TLC catches 12/12 real protocol bugs across 10/10 invariants
scripts/bench-r1.ts   Reproducible R1 snapshot compression benchmark (`npm run bench:r1`)
scripts/bench-r2.ts   Reproducible R2 wire payload benchmark (`npm run bench:r2`)
scripts/bench-r4.ts   Reproducible R4 span-backed runtime, 250k sync & `editing-traces` benchmark (`npm run bench:r4`)
test/mbt.mjs          `quint-connect` MBT replaying 60 traces (1,740 steps) against real `FugueDoc`s
test/sync_mbt.mjs     Intent-level `quint-connect` MBT replaying 400 traces (10,000 steps) against real `v3` `SyncClient` + `SyncRoom`
test/fugue.test.ts    Non-interleaving, 3-replica chaos fuzzer, anchors, undo/redo (600-run fuzz), DVV, batch fast-path differential check, validators
test/fugue_rle.test.ts R3/R4 span-tree, `IdSpan` algebra, `FugueDoc` vs. `src/fugue.ts` differential fuzzers, 10k-backspace & 250k paste/undo/redo tests
test/sync.test.ts     `SyncClient` / `SyncRoom` scenarios + 200-run (8,000-step) adversarial stateful fuzzer (pre-welcome, reload with half-open socket, live cloned tab, silent drop, sync `handleHello` during `persistBatch`, room restart, required `roomId`, `roomEpoch` + `resetForRoom`, multi-chunk rejection recovery, post-rejection resync, unknown-session close, save failure, RBAC + `getOwnerId`, chunked paste, 400-run reconnect undo fuzz)
examples/editor/      Standalone React + Vite example app consuming `"fugue-lemmascript": "file:../.."` (Offline/Partition Studio + Multi-Tab `BroadcastChannel` editor)
examples/node-sync.ts Minimal Node.js offline sync, undo, and persistence example
DESIGN_RLE.md         Phase 2 (`v0.3`) verified RLE compression & span refinement design and baseline vs. measured R4 benchmarks
FUGUE.md              Provenance, arXiv citation, and exact fidelity comparison against the Fugue paper & FugueMax
TUTORIAL.md           Zero-background hands-on walkthrough of Fugue + LemmaScript/Quint
RETROSPECTIVE.md      Honest verification scorecard, Dafny proof friction, and the DVV gap bug catch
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
npm run test:mutate    # Individual per-invariant mutation suite proving TLC catches 12/12 bugs across 10/10 invariants
npm test               # Core CRDT + fugue_log + fugue_rle + SyncClient/SyncRoom unit, differential, chaos, undo & stateful fuzz suites
npm run test:mbt       # Replay 60 Quint traces (1,740 steps) against 2 real FugueDocs
npm run test:sync-mbt  # Intent-level 400-trace (10,000-step) v3 wire MBT driving real SyncClient <-> SyncRoom
npm run bench:r1       # Run reproducible R1 snapshot compression benchmarks
npm run bench:r2       # Run reproducible R2 wire payload benchmarks
npm run bench:r4       # Run reproducible R4 span-backed runtime, 250k sync & optional --traces-dir benchmarks
npm run verify:all     # Everything end-to-end (build, Dafny, Quint, TLC, mutation, tests, MBT, examples)
```

## Scope & Limitations

- **Unique replica ID precondition (`PairwiseCompatible`) & 52-bit CSPRNG trade-offs:** Strong Eventual Consistency requires that no two concurrent writers share the same `replicaId` and mint distinct ops with the same `(replica, counter)`. `SyncClient` enforces this by minting a fresh immutable **52-bit CSPRNG `replicaId`** (`1 .. 2^52 - 1`) per instance in memory and never restoring a `replicaId` from storage for new edits. Honest trade-offs of this design: (1) uniqueness relies on the 52-bit birthday-paradox collision probability $\approx k^2 / 2^{53}$ ($\approx 1.1 \times 10^{-8}$ across 10,000 editing sessions on a single note, same model as Yjs/Automerge) — while `SyncRoom.applyOpBatchChecked` rejects conflicting IDs submitted directly in an `ops` message, on a `welcome` DVV handshake a hypothetical colliding `(replica, counter)` would be treated as already known by `exportDelta` and never sent to the server; (2) each distinct editing session that types at least one character adds one ~15-byte entry to the document's `SyncState.vv` map.
- **Room identity, server purges & browser bindings (`v0.3`):** Both `SyncRoom` and `SyncClient` (including `SyncClient.load()`) require a non-empty `roomId` so an offline client can never upload ops across mismatched notes, and `onRemoteOps` ignores broadcasts unless `connected`. If your server supports note purge/restore, set `roomEpoch` **from initial room creation** (introducing an epoch only at the purge will not stop older clients that stored `roomEpoch: null`); when a client receives `room_epoch_mismatch`, call `client.resetForRoom(roomId, roomEpoch)` to preserve visible unacked characters in document order in `getRejectedRecoveryText()` (persisted across `save()`/`load()`) and resync cleanly with the new epoch. Optional browser/React editor bindings (`localStorage`, WebSockets, `<textarea>`) are intentionally excluded from `v0.2` (preserved on branch `v0.3-browser` for a `v0.3` pure-reducer + Quint/TLC redesign).
- **Verified core vs. thin runtime shell:** `FugueDoc` directly executes the Dafny-verified iterative core in `src/fugue.ts` (`buildChildIndex`, `traverseTreeWithIndex`, `visibleOrderFast`, `renderFromOrderFast`, `planInsertFast`, `createAnchorFromVisible`, `resolveAnchorFast`, `canApplyOpFast`, `applyOpFast`, `applyOpBatchChecked`, `binaryFindInsertPos`, `findIdIndex`, `remapUndoStack`, `computeVerifiedSyncState`, `exportDeltaVerified` — **15,292 VCs, 0 errors, 0 axioms**; CI pins Z3 4.16.0 via `--solver-path`). What stays outside Dafny (verified by real-API Quint MBT + 33 unit/chaos/differential/regression tests including 600-run + 400-run undo fuzzing and 8,000-step adversarial stateful fuzzing) is `src/doc.ts`'s layout cache, Map-indexed batch fast paths for large batches (`> 32` ops, differentially tested against `applyOpFast`/`applyOpBatchChecked`), multi-char batch paste/delete array slicing (`len > 1`), `Map`-backed undo-stack remapping for huge batches (`> 128` IDs), `Set`-accelerated `exportDelta`, causal pending buffer, `applyTextDiff`, JSON persistence, and `src/validate.ts`'s untrusted JSON parsers.
- **Undo remapping is local:** If Bob types text, Alice deletes it and then undoes her delete (minting fresh IDs), Bob's local undo stack still points to his original tombstoned IDs, so Bob pressing Undo will be a no-op on those characters.
- **Standard Fugue vs. FugueMax:** Implements **Standard Fugue** (ID-sorted siblings, preventing both forward and backward sequential interleaving — matching Collabs and Loro). See [FUGUE.md](FUGUE.md).
- **Performance profile:** `FugueDoc` executes the Dafny-verified iterative child-indexed traversal ($O(N \log N)$ index in typical trees—worst-case $O(N^2)$ if thousands of siblings attach directly under one parent due to immutable array spread—plus $O(N)$ explicit-stack DFS, $O(1)$ JS call stack) together with Map-indexed $O((N+M)\log(N+M))$ batch application for `> 32` ops and $O(N)$ `FugueDoc.cloneWithReplica`. It handles 20,000+ characters (40,000+ nodes with tombstones) without stack overflow (1,000-char sync ~3 ms; 20,000-char server batch ~24 ms, first welcome ~9 ms, client reload ~18 ms, empty reconnect 0 ms). Note that the pure recursive reference functions in `src/fugue.ts` (`traverseTree`, `renderText`, `planInsert`) are $O(N^2)$ and recursive—always use `FugueDoc` (or the `*Fast` verified methods) at runtime. Scaling monolithic documents to 100k+ characters at Yjs/Loro speed still requires run-length span compaction (RLE).
- **Unicode, legacy snapshots & `<textarea>` integration:** Newly inserted text stores 1 **Unicode code point** per op (so emoji ops have UTF-16 `op.value.length === 2`; servers validating single-character ops should check `[...op.value].length === 1`, not `op.value.length === 1`). `applyTextDiff` diffs directly over `doc.getVisibleValues()` with surrogate-boundary widening, so both new 1-node emoji docs and legacy snapshots where emoji were stored as two surrogate nodes edit and delete cleanly. Use `doc.utf16ToOffset(idx)` / `doc.offsetToUtf16(offset)` when mapping HTML `<textarea>` UTF-16 `selectionStart`/`selectionEnd` to `createAnchor`/`resolveAnchor`. Rich-text formatting marks (Peritext) and nested JSON/Map CRDTs are outside v1.
