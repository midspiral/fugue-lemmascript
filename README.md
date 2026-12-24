# `fugue-lemmascript` — Formally Verified Local-First Fugue Text CRDT in TypeScript

[![Verify](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml/badge.svg)](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml)
[![Live Demo](https://img.shields.io/badge/Live%20Demo-GitHub%20Pages-2563eb)](https://midspiral.github.io/fugue-lemmascript/)

A zero-dependency, zero-WASM local-first collaborative text CRDT in pure TypeScript implementing **Fugue** (Weidner & Kleppmann, [*The Art of the Fugue*](https://arxiv.org/abs/2305.00583), 2023 — see **[FUGUE.md](FUGUE.md)** for provenance and fidelity to the paper), verified directly on the runnable TypeScript in **Dafny via [LemmaScript](https://github.com/midspiral/LemmaScript)** (**11,865 VCs, 0 errors, 0 axioms**) and paired with a **[Quint](https://quint-lang.org/)** offline/out-of-order sync & undo/redo specification locked directly to `FugueDoc`'s public API via `quint-connect` MBT.

**[Try the live interactive demo →](https://midspiral.github.io/fugue-lemmascript/)** (Offline/Partition Studio + Multi-Tab `BroadcastChannel` editor). New to CRDTs or Fugue? Start with **[TUTORIAL.md](TUTORIAL.md)** (15-minute hands-on guide, zero CRDT/Dafny/Quint background assumed). Also see **[RETROSPECTIVE.md](RETROSPECTIVE.md)** for an honest breakdown of what each verification layer proved, caught, and missed (including the real out-of-order version-vector gap bug caught by our chaos fuzzer).

## What Is Proved Directly on the TypeScript (Zero Axioms)

[`src/fugue.ts`](src/fugue.ts) + [`src/fugue.dfy`](src/fugue.dfy) + [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy) prove the full **Strong List Specification** (Attiya et al., PODC 2016), **Standard Fugue forward & backward non-interleaving**, and **iterative runtime refinement** for **all** replica counts, **all** document lengths, and **all** causally valid delivery permutations:

1. **Idempotence (`ApplyOpIdempotent`):** Re-applying any op is a literal no-op: `applyOp(applyOp(doc, op), op) == applyOp(doc, op)`.
2. **Commutativity (`ApplyOpCommutative`):** Any two compatible, causally ready operations (insert/insert, insert/delete, delete/delete) commute to the **exact same canonical ID-sorted Fugue tree**: `applyOp(applyOp(doc, a), b) == applyOp(applyOp(doc, b), a)`.
3. **Strong Eventual Consistency (`StrongEventualConsistency`):** Assuming unique `(replica, counter)` IDs across concurrent writers (`PairwiseCompatible`), any two causally valid delivery permutations of the same operation multiset converge to the **exact same Fugue tree AND rendered text**.
4. **In-Order Traversal & Visible-Index Bijection (`TraversalBijection`, `VisibleIndexBijection`):** `traverseTree(nodes)` visits every node in a valid Fugue tree **exactly once**, and visible offsets biject with non-deleted node IDs.
5. **Relative Order Stability & Exact Local Insert/Delete (`InsertPreservesRelativeOrder`, `PlanInsertExactPlacement`, `RenderAfterDelete`):** Integrating any insert or delete preserves the relative order of all existing elements; `planInsert(nodes, visIdx)` inserts at exact visible index `visIdx` and splices the new value into `renderText` at `visIdx`; deleting at `visIdx` removes only that character from `visibleOrder` and `renderText`.
6. **Subtree Contiguity & Forward + Backward Non-Interleaving (`SubtreeContiguity`, `FugueNonInterleaving`, `PlanInsertAfterFreshNode`, `PlanInsertBeforeFreshNode`):** Every subtree occupies a single contiguous interval in `traverseTree`, so disjoint sibling subtrees can never interleave; both sequential forward typing (`visPos + 1` → right child) and sequential backward prepending (`visPos` → left child) stay inside one contiguous subtree.
7. **Verified Iterative Fast Runtime (`buildChildIndex`, `traverseTreeWithIndex`, `visibleOrderFast`, `renderFromOrderFast`, `planInsertFast`, `resolveAnchorFast`, `binaryFindNode`, `binaryFindInsertPos`, `canApplyOpFast`, `applyOpFast`, `findIdIndex`):** The exact iterative $O(N \log N)$ child-indexed traversal, explicit-stack DFS, visible filter, text renderer, planner, anchor resolver, and binary-search op integration executed at runtime by `FugueDoc` are proved bit-for-bit equal to the recursive specification in `src/fugue.ts`.
8. **Unconditional Anchor Round-Trip & Bounds (`CreateResolveAnchorRoundTrip`, `createAnchor`, `resolveAnchor`):** Because `isValidTree` and `canApplyOp` enforce no left children of `ROOT`, `resolveAnchor(createAnchor(i, bias)) == i` holds unconditionally for all valid trees, all offsets `0..visibleCount`, and both `"left"` and `"right"` biases, and anchors remain in `[0, visibleCount]` after remote deletions.
9. **Undo / Redo Stale-ID Hygiene & Exact Text Restoration (`remapUndoStack`, `RemapStackEliminatesStaleIds`, `UndoSingleInsertRestoresText`, `UndoSingleDeleteRestoresText`, `UndoTwoConsecutiveDeletesRestoresExactOrder`):** Proves stale-ID elimination on remapping AND exact text restoration for single insert undo, single delete undo, and consecutive double-delete undo (proving left-neighbor `"right"` anchors never scramble `"hi there"` → `"ih there"`).
10. **Causal Batch Validation, Op-Level Remapping & Exact DVV Sync (`applyOpBatchChecked`, `ApplyOpBatchCheckedExact`, `remapUnsyncedOps`, `RemapOpsPairwiseCompatible`, `computeVerifiedSyncState`, `exportDeltaVerified`, `DvvExactMembership`, `ExportDeltaSoundAndComplete`):** Proves atomic causal-batch validation (rejecting orphan/conflicting batches without mutating the tree), op-level remapping onto distinct server-assigned replica IDs structurally discharging `PairwiseCompatible`, and exact sound-and-complete Dotted Version Vector delta sync.

## Offline Sync, Exhaustive TLC, Mutation Testing & Lossless MBT

- **Exhaustive TLC Protocol Model Checking ([`specs/sync_protocol.qnt`](specs/sync_protocol.qnt) + [`src/sync.ts`](src/sync.ts)):** Models the full `SyncClient` ↔ `SyncRoom` lifecycle (pre-welcome edits, live tab duplication with Web Locks `dropUnsyncedOps()`, reload-before-ack deduplication, silent drops with in-flight ops, write-access revocation/rejection + fresh reconnect) and exhaustively checks 7 non-vacuous invariants (`UniqueActiveReplicasInv`, `PairwiseCompatibleInv`, `NoLostCommittedOpsInv`, `NoDoubledIntentsOnServerInv`, `NoDoubledIntentsOnClientInv`, `NoLostLiveEditsInv`, `SyncedClientMatchesServerInv`) across **960,868 distinct reachable states (4.69M states generated, 0 states left on queue, 0 violations)** via `lemmascript-quint verify --verifier=tlc`.
- **Negative-Control Mutation Testing ([`scripts/mutate-protocol.mjs`](scripts/mutate-protocol.mjs)):** Injects 5 real historical protocol bugs (restoring `replicaId` on clone, skipping `unsyncedOps` while connected, omitting reload-before-ack dedup, cloning without Web Lock drop, reusing `replicaId` after rejection) into `specs/sync_protocol.qnt` and proves TLC catches **5/5** mutants (non-vacuous invariants).
- **Lossless 400-Trace Sync Protocol MBT ([`test/sync_mbt.mjs`](test/sync_mbt.mjs)):** Replays **400 traces / 7,504 verified steps** against real `SyncClient` + `SyncRoom` instances, asserting exact character multisets (zero doubled chars), exact string equality, `FugueDoc.treesEqual`, and `PairwiseCompatible` on every step.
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

Wiring a controlled `<textarea>` in React takes two lines via `"fugue-lemmascript/react"` (with `flushSync`, IME composition buffering, Web Locks cloned-tab dedup, reload-before-ack dedup, chunked pastes, `Cmd/Ctrl+Z`, and copyable rejected draft recovery built in):

```tsx
import { useFugueTextarea } from "fugue-lemmascript/react"

const editor = useFugueTextarea({ url: wsUrl, storageKey: `note:${id}` })
return <textarea {...editor.textareaProps} />
```

For framework-free apps (Svelte, Vue, Solid, or vanilla DOM), use `"fugue-lemmascript/browser"` (`WebSocketSyncDriver`, `claimTabLock`, `StorageSyncPersistence`, `bindTextarea`), and for low-level local documents use `applyTextDiff` and `subscribe`:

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
proofs/fugue_laws.dfy SEC, Strong List Spec, Non-Interleaving, Anchors, Exact DVV, Op-Remapping & Undo Restoration (11,865 total VCs, 0 axioms)
src/doc.ts            Ergonomic `FugueDoc` (Dotted Version Vector delta sync, causal buffer, cursor anchors, single-press local undo/redo, subscribe, applyTextDiff, JSON persistence)
src/validate.ts       Strict untrusted JSON validators (`parseFugueOp`, `parseSyncState`, `isSingleCodePoint`) and `chunkOps`
src/sync.ts           Transport-agnostic `SyncClient` & `SyncRoom` (monotonic replica IDs, reload-before-ack dedup, transactional `handleOpsAsync`, reconnect-surviving undo/redo)
src/browser.ts        Optional `"fugue-lemmascript/browser"` subpath (zero framework deps: `WebSocketSyncDriver`, `claimTabLock`, `StorageSyncPersistence`, `bindTextarea`)
src/react.ts          Optional `"fugue-lemmascript/react"` subpath (`useFugueTextarea` with `flushSync`, IME buffering, Web Locks, caret anchors)
src/index.ts          Public core entrypoint (zero runtime dependencies)
specs/sync.qnt        Quint `FugueDoc` offline/out-of-order/undo sync spec
specs/sync_protocol.qnt Exhaustive TLC protocol spec for `SyncClient` <-> `SyncRoom` (960,868 distinct states, 7 invariants)
scripts/mutate-protocol.mjs Negative-control mutation suite proving TLC catches 5/5 real protocol bugs
test/mbt.mjs          `quint-connect` MBT replaying 60 traces (1,740 steps) against real `FugueDoc`s
test/sync_mbt.mjs     Lossless `quint-connect` MBT replaying 400 traces (7,504 steps) against real `SyncClient` + `SyncRoom`
test/fugue.test.ts    Non-interleaving, 3-replica chaos fuzzer, anchors, undo/redo (600-run fuzz), DVV, validators
test/sync.test.ts     `SyncClient` / `SyncRoom` scenarios (pre-welcome, reload-before-ack, cloned tab, silent drop, save failure, chunked paste, 400-run reconnect undo fuzz)
test/browser.test.ts  `StorageSyncPersistence` latched quota warning & `WebSocketSyncDriver` chunking/reconnect tests
test/browser.spec.mjs Real headless Chromium (Playwright) tests (2 concurrent typists, IME mid-remote-edit, Web Locks cloned tab, reload-before-ack, 1011 recovery + Delete x2/Undo x2, vanilla `/browser`)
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
npm run verify:core    # Regenerate src/fugue.dfy.gen & verify all 11,865 Dafny VCs
npm run quint:check    # Quint typecheck + 2 scenarios + 1,000-trace sync simulation
npm run quint:verify   # Exhaustive TLC model checking of specs/sync_protocol.qnt (960,868 states)
npm run test:mutate    # Negative-control mutation test proving TLC catches 5/5 protocol bugs
npm test               # Core CRDT + SyncClient/SyncRoom unit, chaos & undo fuzz test suites
npm run test:mbt       # Replay 60 Quint traces (1,740 steps) against 2 real FugueDocs
npm run test:sync-mbt  # Lossless 400-trace (7,504-step) MBT driving real SyncClient <-> SyncRoom
npm run test:browser   # 6 real headless Chromium (Playwright) tests covering /react and /browser
npm run verify:all     # Everything end-to-end (build, Dafny, Quint, TLC, mutation, tests, MBT, Playwright, examples)
```

## Scope & Limitations

- **Unique replica ID precondition (`PairwiseCompatible`):** Strong Eventual Consistency requires that no two concurrent writers share the same `replicaId` and mint distinct ops with the same `(replica, counter)`. Every active tab/session must use a distinct `replicaId` (for instance, server-assigned per WebSocket or fresh random IDs per tab — do *not* copy a `replicaId` via `sessionStorage` across duplicated tabs).
- **Verified core vs. thin runtime shell:** `FugueDoc` directly executes the Dafny-verified iterative core in `src/fugue.ts` (`buildChildIndex`, `traverseTreeWithIndex`, `visibleOrderFast`, `renderFromOrderFast`, `planInsertFast`, `createAnchorFromVisible`, `resolveAnchorFast`, `canApplyOpFast`, `applyOpFast`, `applyOpBatchChecked`, `binaryFindInsertPos`, `findIdIndex`, `remapUnsyncedOps`, `remapUndoStack`, `computeVerifiedSyncState`, `exportDeltaVerified` — **11,865 VCs, 0 axioms**). What stays outside Dafny (verified by real-API Quint MBT + 19 unit/chaos/regression test suites including 600-run undo fuzzing) is `src/doc.ts`'s layout cache, multi-char batch paste/delete array slicing (`len > 1`), `Map`-backed undo-stack remapping for huge batches (`> 128` IDs), `Set`-accelerated `exportDelta`, causal pending buffer, `applyTextDiff`, JSON persistence, and `src/validate.ts`'s untrusted JSON parsers.
- **Undo remapping is local:** If Bob types text, Alice deletes it and then undoes her delete (minting fresh IDs), Bob's local undo stack still points to his original tombstoned IDs, so Bob pressing Undo will be a no-op on those characters.
- **Standard Fugue vs. FugueMax:** Implements **Standard Fugue** (ID-sorted siblings, preventing both forward and backward sequential interleaving — matching Collabs and Loro). See [FUGUE.md](FUGUE.md).
- **Performance profile:** `FugueDoc` executes the Dafny-verified iterative child-indexed traversal ($O(N \log N)$ index in typical trees—worst-case $O(N^2)$ if thousands of siblings attach directly under one parent due to immutable array spread—plus $O(N)$ explicit-stack DFS, $O(1)$ JS call stack) and handles 20,000+ characters (40,000+ nodes with tombstones) without stack overflow (1,000-char sync takes ~3.5 ms; 2,000-char paste takes ~1 ms). Note that the pure recursive reference functions in `src/fugue.ts` (`traverseTree`, `renderText`, `planInsert`) are $O(N^2)$ and recursive—always use `FugueDoc` (or the `*Fast` verified methods) at runtime. Scaling monolithic documents to 100k+ characters at Yjs/Loro speed still requires run-length span compaction (RLE).
- **Unicode, legacy snapshots & `<textarea>` integration:** Newly inserted text stores 1 **Unicode code point** per op (so emoji ops have UTF-16 `op.value.length === 2`; servers validating single-character ops should check `[...op.value].length === 1`, not `op.value.length === 1`). `applyTextDiff` diffs directly over `doc.getVisibleValues()` with surrogate-boundary widening, so both new 1-node emoji docs and legacy snapshots where emoji were stored as two surrogate nodes edit and delete cleanly. Use `doc.utf16ToOffset(idx)` / `doc.offsetToUtf16(offset)` when mapping HTML `<textarea>` UTF-16 `selectionStart`/`selectionEnd` to `createAnchor`/`resolveAnchor`. Rich-text formatting marks (Peritext) and nested JSON/Map CRDTs are outside v1.
