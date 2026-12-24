# `fugue-lemmascript` — Formally Verified Local-First Fugue Text CRDT in TypeScript

[![Verify](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml/badge.svg)](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml)
[![Live Demo](https://img.shields.io/badge/Live%20Demo-GitHub%20Pages-2563eb)](https://midspiral.github.io/fugue-lemmascript/)

A zero-dependency, zero-WASM local-first collaborative text CRDT in pure TypeScript implementing **Fugue** (Weidner & Kleppmann, [*The Art of the Fugue*](https://arxiv.org/abs/2305.00583), 2023 — see **[FUGUE.md](FUGUE.md)** for provenance and fidelity to the paper), verified directly on the runnable TypeScript in **Dafny via [LemmaScript](https://github.com/midspiral/LemmaScript)** (**15,345 VCs, 0 errors, 0 axioms**) and paired with a **[Quint](https://quint-lang.org/)** offline/out-of-order sync & undo/redo specification locked directly to `FugueDoc`'s public API via `quint-connect` MBT.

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
10. **Causal Batch Validation, Op-Level Remapping & End-to-End DVV Delta Convergence (`applyOpBatchChecked`, `ApplyOpBatchCheckedExact`, `remapUnsyncedOps`, `RemapOpsPairwiseCompatible`, `computeVerifiedSyncState`, `exportDeltaVerified`, `DvvExactMembership`, `ExportDeltaSoundAndComplete`, `ExportDeltaConverges`):** Proves atomic causal-batch validation (rejecting orphan/conflicting batches without mutating the tree), op-level remapping onto distinct server-assigned replica IDs structurally discharging `PairwiseCompatible`, exact DVV membership/export completeness, and end-to-end bidirectional DVV delta sync convergence to identical canonical trees and rendered text.

## Offline Sync, Exhaustive TLC, Mutation Testing & Lossless MBT

- **Minimal DVV-Delegating Sync Architecture ([`src/sync.ts`](src/sync.ts), [`src/browser.ts`](src/browser.ts), [`src/react.ts`](src/react.ts)):** Rather than maintaining a complex unverified protocol for server-assigned replica IDs, provisional-ID remapping, fencing tokens, and browser Web Locks, every `SyncClient` mints a fresh immutable **52-bit CSPRNG `replicaId`** in memory (`1 .. 2^52 - 1`), never restores a `replicaId` from storage for new edits, and **never remaps ops**. Reconnects, reload-before-ack, half-open old sockets, concurrent `handleHello` during an in-flight `persistBatch`, room restarts without server counters, live cloned tabs, and two editors for the same note on one page all delegate directly to Dafny's proved theorems (`ApplyOpIdempotent`, `StrongEventualConsistency`, and `ExportDeltaConverges` Theorem 18). `SyncRoom` supports `roomId` and `roomEpoch` in `welcome` so `SyncClient` refuses to upload ops to a different note or undo a server purge/restore; post-rejection rollbacks immediately send a fresh `hello` resync (with `onAck` missing-op resync fallback) and clear all loaded rejected drafts; `"unknown session"` closes the socket instead of rolling back user edits. `StorageSyncPersistence` v5 writes tiny per-instance drafts (`${K}:draft:${instanceId}`) *before* the committed baseline `K` (preserving offline drafts even if a 40k-char baseline hits browser storage quota), supports `userId` key scoping for shared browsers, and drops legacy v1–v4 loaders. Optional `getOwnerId` guards cross-user replica spoofing on the server.
- **Exhaustive TLC Protocol Model Checking ([`specs/sync_protocol.qnt`](specs/sync_protocol.qnt) + [`src/sync.ts`](src/sync.ts)):** Models the minimal immutable-ID DVV protocol (pre-welcome edits, sync `handleHello` racing with an in-flight `persistBatch`, late half-open packets kept live across both `silentDrop` and `reloadTabBeforeAck`, room restarts with zero server counters, live cloned tabs / two editors on one page with zero Web Locks, and RBAC revocation with asynchronous `deliverRejected` snapshots racing against later server commits + post-rejection resync) and exhaustively checks 8 non-vacuous invariants (`UniqueClientReplicasInv`, `PairwiseCompatibleInv`, `NoLostCommittedOpsInv`, `NoDoubledIntentsOnServerInv`, `NoDoubledIntentsOnClientInv`, `NoLostLiveEditsInv`, `NoUnauthorizedCommitInv`, `SyncedClientMatchesServerInv`) across **6,280,452 distinct reachable states (65,535,589 states generated, depth 38, 0 states left on queue, 0 violations)** via `lemmascript-quint verify --verifier=tlc`. **Finite TLC bounds:** `3` client slots (`"a"`, `"b"`, `"c"`), up to `2` insert edits (no deletes), immutable client replica IDs `{2, 3, 4}`, and up to `1` room restart.
- **Negative-Control Mutation Testing ([`scripts/mutate-protocol.mjs`](scripts/mutate-protocol.mjs)):** Injects 7 real protocol bugs (restoring original `replicaId` on clone/second editor, remapping unacked ops to new IDs on reconnect, resetting `clientCounter` after rejection, mutating `serverOps` when `persistBatch` fails, skipping DVV `exportDelta` on `welcome`, omitting RBAC `canWrite` check, and staying connected after a stale rejection snapshot without sending a fresh `hello`) into `specs/sync_protocol.qnt` and proves TLC catches **7/7** mutants (non-vacuous invariants).
- **Lossless 400-Trace Sync Protocol MBT ([`test/sync_mbt.mjs`](test/sync_mbt.mjs)):** Replays **400 traces / 10,000 verified steps** against real `SyncClient` + `SyncRoom` instances (covering all 14 actions including async `deliverRejected`, sync `handleHello` during `persistBatch`, half-open stale packets after silent drop and reload, live clones without Web Locks, room restarts, and RBAC revocation), asserting exact character multisets (zero doubled chars), exact string equality, `FugueDoc.treesEqual`, and `PairwiseCompatible` on every step.
- **`FugueDoc` Quint Spec & Real-API MBT ([`specs/sync.qnt`](specs/sync.qnt) + [`test/mbt.mjs`](test/mbt.mjs)):** Simulates 1,000 traces and replays **60 traces / 1,740 verified steps** directly through `FugueDoc`'s public methods (`insert`, `delete`, `undo`, `redo`, `applyRemoteOps`, `getSyncState`, `exportDelta`, `applyDelta`).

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

No build step is needed—the default export (`"."`) points directly to [`src/index.ts`](src/index.ts), with optional subpath exports `"fugue-lemmascript/browser"` (zero framework deps) and `"fugue-lemmascript/react"` (optional `react`/`react-dom` peer deps):

```ts
import { FugueDoc, applyTextDiff } from "fugue-lemmascript"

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

Wiring a controlled `<textarea>` in React takes two lines via `"fugue-lemmascript/react"` (with `flushSync`, IME composition buffering, CRDT op-union multi-tab/multi-editor persistence without Web Locks, chunked pastes, `Cmd/Ctrl+Z`, and copyable rejected draft recovery built in):

```tsx
import { useFugueTextarea } from "fugue-lemmascript/react"

const editor = useFugueTextarea({ url: wsUrl, storageKey: `note:${id}` })
return <textarea {...editor.textareaProps} />
```

For framework-free apps (Svelte, Vue, Solid, or vanilla DOM), use `"fugue-lemmascript/browser"` (`WebSocketSyncDriver`, `StorageSyncPersistence`, `bindTextarea`), and for low-level local documents use `applyTextDiff` and `subscribe`:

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
proofs/fugue_laws.dfy SEC, Complete Strong List Spec, Non-Interleaving, Anchors, End-to-End DVV Convergence, Op-Remapping & Bounded Undo Restoration (15,345 total VCs, 0 axioms)
src/doc.ts            Ergonomic `FugueDoc` (Dotted Version Vector delta sync, O((N+M) log(N+M)) batch fast paths, causal buffer, cursor anchors, single-press local undo/redo, subscribe, applyTextDiff, JSON persistence)
src/validate.ts       Strict untrusted JSON validators (`parseFugueOp`, `parseSyncState`, `isSingleCodePoint`) and `chunkOps`
src/sync.ts           Minimal DVV-delegating `SyncClient` & `SyncRoom` (immutable 52-bit CSPRNG replica IDs, `roomId`/`roomEpoch` guards, post-rejection resync, RBAC `canWrite` + `getOwnerId`, transactional `handleOpsAsync`)
src/browser.ts        Optional `"fugue-lemmascript/browser"` subpath (zero framework deps, zero Web Locks: `WebSocketSyncDriver` with post-rejection resync & 1011-safe backoff, draft-first `StorageSyncPersistence` v5 with `userId`/`roomId` scoping & rejected-draft cleanup, `bindTextarea`)
src/react.ts          Optional `"fugue-lemmascript/react"` subpath (`useFugueTextarea` with `flushSync`, IME buffering, note-switch & `<StrictMode>`-safe CRDT draft union, `userId`/`roomId` scoping, ref-stable inline `url` callbacks, caret anchors)
src/index.ts          Public core entrypoint (zero runtime dependencies)
specs/sync.qnt        Quint `FugueDoc` offline/out-of-order/undo sync spec
specs/sync_protocol.qnt Exhaustive TLC protocol spec for `SyncClient` <-> `SyncRoom` (6,280,452 distinct states, depth 38, 8 invariants)
scripts/mutate-protocol.mjs Negative-control mutation suite proving TLC catches 7/7 real protocol bugs
test/mbt.mjs          `quint-connect` MBT replaying 60 traces (1,740 steps) against real `FugueDoc`s
test/sync_mbt.mjs     Lossless `quint-connect` MBT replaying 400 traces (10,000 steps) against real `SyncClient` + `SyncRoom`
test/fugue.test.ts    Non-interleaving, 3-replica chaos fuzzer, anchors, undo/redo (600-run fuzz), DVV, batch fast-path differential check, validators
test/sync.test.ts     `SyncClient` / `SyncRoom` scenarios (pre-welcome, reload with half-open socket, live cloned tab, silent drop, sync `handleHello` during `persistBatch`, room restart, `roomId`/`roomEpoch` mismatch, post-rejection resync, unknown-session close, save failure, RBAC + `getOwnerId`, chunked paste, 400-run reconnect undo fuzz)
test/browser.test.ts  `StorageSyncPersistence` v5 multi-draft union, rejected-draft cleanup, `userId` scoping, 40k-char draft-first quota save, 20k committed-blob skip & `WebSocketSyncDriver` chunking/resync/1011-backoff tests
test/browser.spec.mjs Real headless Chromium (Playwright) tests (12 tests: 2 concurrent typists, IME mid-remote-edit, cloned tab without Web Locks, reload-before-ack, 1011 recovery + Delete x2/Undo x2, vanilla `/browser`, 10/10 React `<StrictMode>` draft reload, inline `url` stability, 2 closed offline tabs merging both drafts, 10/10 two live editors on one page under `<StrictMode>`, note switching with zero leak, rejected draft cleanup across 3 reloads)
examples/editor/      Standalone React + Vite example app consuming `"fugue-lemmascript": "file:../.."` (Offline/Partition Studio + Multi-Tab `BroadcastChannel` editor)
examples/node-sync.ts Minimal Node.js offline sync, undo, and persistence example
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
npm run verify:core    # Regenerate src/fugue.dfy.gen & verify all 15,345 Dafny VCs (CI pins Z3 4.16.0)
npm run quint:check    # Quint typecheck + 2 scenarios + 1,000-trace sync simulation
npm run quint:verify   # Exhaustive TLC model checking of specs/sync_protocol.qnt (6,280,452 states)
npm run test:mutate    # Negative-control mutation test proving TLC catches 7/7 protocol bugs
npm test               # Core CRDT + SyncClient/SyncRoom + browser unit, chaos & undo fuzz test suites
npm run test:mbt       # Replay 60 Quint traces (1,740 steps) against 2 real FugueDocs
npm run test:sync-mbt  # Lossless 400-trace (10,000-step) MBT driving real SyncClient <-> SyncRoom
npm run test:browser   # 12 real headless Chromium (Playwright) tests covering /react and /browser
npm run verify:all     # Everything end-to-end (build, Dafny, Quint, TLC, mutation, tests, MBT, Playwright, examples)
```

## Scope & Limitations

- **Unique replica ID precondition (`PairwiseCompatible`) & 52-bit CSPRNG trade-offs:** Strong Eventual Consistency requires that no two concurrent writers share the same `replicaId` and mint distinct ops with the same `(replica, counter)`. `SyncClient` enforces this by minting a fresh immutable **52-bit CSPRNG `replicaId`** (`1 .. 2^52 - 1`) per instance in memory and never restoring a `replicaId` from storage for new edits. Honest trade-offs of this design: (1) uniqueness relies on the 52-bit birthday-paradox collision probability $\approx k^2 / 2^{53}$ ($\approx 1.1 \times 10^{-8}$ across 10,000 editing sessions on a single note, same model as Yjs/Automerge) — while `SyncRoom.applyOpBatchChecked` rejects conflicting IDs submitted directly in an `ops` message, on a `welcome` DVV handshake a hypothetical colliding `(replica, counter)` would be treated as already known by `exportDelta` and never sent to the server; (2) each distinct editing session that types at least one character adds one ~15-byte entry to the document's `SyncState.vv` map.
- **Room identity, server purges & multi-user browsers:** Pass a stable `roomId` to `SyncRoom` (and `roomEpoch` if your server supports note purge/restore) so `SyncClient` refuses to merge or upload ops across mismatched notes or epochs. On shared browsers using `SyncRoom`'s `getOwnerId`, pass `userId` to `useFugueTextarea` / `StorageSyncPersistence` (or include the user ID in `storageKey`) so one user's offline drafts are isolated from another's.
- **Verified core vs. thin runtime shell:** `FugueDoc` directly executes the Dafny-verified iterative core in `src/fugue.ts` (`buildChildIndex`, `traverseTreeWithIndex`, `visibleOrderFast`, `renderFromOrderFast`, `planInsertFast`, `createAnchorFromVisible`, `resolveAnchorFast`, `canApplyOpFast`, `applyOpFast`, `applyOpBatchChecked`, `binaryFindInsertPos`, `findIdIndex`, `remapUnsyncedOps`, `remapUndoStack`, `computeVerifiedSyncState`, `exportDeltaVerified` — **15,345 VCs, 0 errors, 0 axioms**; CI pins Z3 4.16.0 via `--solver-path`). What stays outside Dafny (verified by real-API Quint MBT + 34 unit/chaos/differential/regression tests including 600-run + 400-run undo fuzzing) is `src/doc.ts`'s layout cache, Map-indexed batch fast paths for large batches (`> 32` ops, differentially tested against `applyOpFast`/`applyOpBatchChecked`), multi-char batch paste/delete array slicing (`len > 1`), `Map`-backed undo-stack remapping for huge batches (`> 128` IDs), `Set`-accelerated `exportDelta`, causal pending buffer, `applyTextDiff`, JSON persistence, and `src/validate.ts`'s untrusted JSON parsers.
- **Undo remapping is local:** If Bob types text, Alice deletes it and then undoes her delete (minting fresh IDs), Bob's local undo stack still points to his original tombstoned IDs, so Bob pressing Undo will be a no-op on those characters.
- **Standard Fugue vs. FugueMax:** Implements **Standard Fugue** (ID-sorted siblings, preventing both forward and backward sequential interleaving — matching Collabs and Loro). See [FUGUE.md](FUGUE.md).
- **Performance profile:** `FugueDoc` executes the Dafny-verified iterative child-indexed traversal ($O(N \log N)$ index in typical trees—worst-case $O(N^2)$ if thousands of siblings attach directly under one parent due to immutable array spread—plus $O(N)$ explicit-stack DFS, $O(1)$ JS call stack) together with Map-indexed $O((N+M)\log(N+M))$ batch application for `> 32` ops and $O(N)$ `FugueDoc.cloneWithReplica`. It handles 20,000+ characters (40,000+ nodes with tombstones) without stack overflow (1,000-char sync ~3 ms; 20,000-char server batch ~24 ms, first welcome ~9 ms, client reload ~18 ms, empty reconnect 0 ms). Note that the pure recursive reference functions in `src/fugue.ts` (`traverseTree`, `renderText`, `planInsert`) are $O(N^2)$ and recursive—always use `FugueDoc` (or the `*Fast` verified methods) at runtime. Scaling monolithic documents to 100k+ characters at Yjs/Loro speed still requires run-length span compaction (RLE).
- **Unicode, legacy snapshots & `<textarea>` integration:** Newly inserted text stores 1 **Unicode code point** per op (so emoji ops have UTF-16 `op.value.length === 2`; servers validating single-character ops should check `[...op.value].length === 1`, not `op.value.length === 1`). `applyTextDiff` diffs directly over `doc.getVisibleValues()` with surrogate-boundary widening, so both new 1-node emoji docs and legacy snapshots where emoji were stored as two surrogate nodes edit and delete cleanly. Use `doc.utf16ToOffset(idx)` / `doc.offsetToUtf16(offset)` when mapping HTML `<textarea>` UTF-16 `selectionStart`/`selectionEnd` to `createAnchor`/`resolveAnchor`. Rich-text formatting marks (Peritext) and nested JSON/Map CRDTs are outside v1.
