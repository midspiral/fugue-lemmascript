# `fugue-lemmascript` — Formally Verified Local-First Fugue Text CRDT in TypeScript

[![Verify](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml/badge.svg)](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml)
[![Live Demo](https://img.shields.io/badge/Live%20Demo-GitHub%20Pages-2563eb)](https://midspiral.github.io/fugue-lemmascript/)

A zero-dependency, zero-WASM local-first collaborative text CRDT in pure TypeScript implementing **Fugue** (Weidner & Kleppmann, [*The Art of the Fugue*](https://arxiv.org/abs/2305.00583), 2023 — see **[FUGUE.md](FUGUE.md)** for provenance and fidelity to the paper), verified directly on the runnable TypeScript in **Dafny via [LemmaScript](https://github.com/midspiral/LemmaScript)** (**2,239 VCs, 0 errors, 0 axioms**) and paired with a **[Quint](https://quint-lang.org/)** offline/out-of-order sync & undo/redo specification locked directly to `FugueDoc`'s public API via `quint-connect` MBT.

**[Try the live interactive demo →](https://midspiral.github.io/fugue-lemmascript/)** (Offline/Partition Studio + Multi-Tab `BroadcastChannel` editor). New to CRDTs or Fugue? Start with **[TUTORIAL.md](TUTORIAL.md)** (15-minute hands-on guide, zero CRDT/Dafny/Quint background assumed). Also see **[RETROSPECTIVE.md](RETROSPECTIVE.md)** for an honest breakdown of what each verification layer proved, caught, and missed (including the real out-of-order version-vector gap bug caught by our chaos fuzzer).

## What Is Proved Directly on the TypeScript (Zero Axioms)

[`src/fugue.ts`](src/fugue.ts) + [`src/fugue.dfy`](src/fugue.dfy) + [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy) prove nine unbounded CRDT & public-API theorems for **all** replica counts, **all** document lengths, and **all** causally valid delivery permutations:

1. **Idempotence (`ApplyOpIdempotent`):** Re-applying any op is a literal no-op: `applyOp(applyOp(doc, op), op) == applyOp(doc, op)`.
2. **Commutativity (`ApplyOpCommutative`):** Any two compatible, causally ready operations (insert/insert, insert/delete, delete/delete) commute to the **exact same canonical ID-sorted Fugue tree**: `applyOp(applyOp(doc, a), b) == applyOp(applyOp(doc, b), a)`.
3. **Strong Eventual Consistency (`StrongEventualConsistency`):** Assuming unique `(replica, counter)` IDs across concurrent writers (`PairwiseCompatible`), any two causally valid delivery permutations of the same operation multiset converge to the **exact same Fugue tree AND rendered text**.
4. **In-Order Traversal Bijection (`TraversalBijection`):** `traverseTree(nodes)` visits every node in a valid Fugue tree **exactly once**.
5. **Subtree Contiguity, `planInsert` Run Grouping & Non-Interleaving (`SubtreeContiguity`, `FugueNonInterleaving`, `PlanInsertAfterFreshNode`, `PlanInsertBeforeLeftmostChild`):** `planInsert` places sequential forward runs and backward prepending runs into a single subtree, and every subtree occupies a single contiguous interval in `traverseTree`—proving concurrent sibling runs never interleave.
6. **Visible-Index ↔ CRDT-ID Bijection & Iterative Fast Core (`VisibleIndexBijection`, `binaryFindNode`, `binaryFindInsertPos`, `canApplyOpFast`, `applyOpFast`):** Exact bijection between visible cursor indices and non-deleted CRDT IDs, plus stack-safe iterative binary-search integration proved identical to the recursive spec.
7. **Anchor Round-Trip & Bounds (`CreateResolveAnchorRoundTrip`, `createAnchor`, `resolveAnchor`):** `resolveAnchor(createAnchor(i, bias)) == i` for all offsets `0..visibleCount` and both `"left"` and `"right"` biases (including `index = 0, bias = "left"`), and anchors stay in `[0, visibleCount]` even after remote deletions.
8. **Undo / Redo Stack ID-Remapping Soundness (`remapUndoStack`, `RemapStackEliminatesStaleIds`):** When undoing a delete or redoing an insert mints fresh CRDT IDs, `remapUndoStack` eliminates all stale tombstoned IDs across both undo and redo stacks (including entry anchors).

## Offline Sync, Real-API MBT & Bugs Caught (`specs/sync.qnt` + `test/mbt.mjs` + `test/fugue.test.ts`)

- **Quint Protocol & Public-API Spec ([`specs/sync.qnt`](specs/sync.qnt)):** Models 2 offline peers executing real `insert` (at any index `0..visLen`, covering both `"left"` and `"right"` Fugue attachments), `delete`, insert/delete `undo`, `redo`, out-of-order & duplicate delivery with causal buffering, and delta sync (2/2 scenarios, 1,000 simulated traces, 0 violations).
- **`quint-connect` Real-API MBT ([`test/mbt.mjs`](test/mbt.mjs)):** Replays **60 traces / 1,740 verified steps** directly through `FugueDoc`'s real public methods (`insert`, `delete`, `undo`, `redo`, `applyRemoteOps`, `getSyncState`, `exportDelta`, `applyDelta`), checking exact node sets, tombstones, `pendingCount`, `canUndo`/`canRedo`, fast-vs-verified `renderText` parity, and bit-for-bit convergence.
- **Real bugs caught & fixed:**
  - *DVV gap bug (caught by 3-replica chaos fuzzing):* Naive `max(counter)` version vectors skipped out-of-order gaps; fixed with a true **Dotted Version Vector** (`vv` + `dots` + `deleted`).
  - *Multi-step undo/redo after delete (caught by adversarial review):* Re-inserting deleted text minted fresh IDs without updating older stack entries; fixed via Dafny-verified `remapUndoStack` and locked down with real-API MBT + a 150-step randomized undo/redo oracle.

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

Wiring a controlled `<textarea>` or reactive UI takes just `applyTextDiff` and `subscribe`:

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
proofs/fugue_laws.dfy SEC, Idempotence, Commutativity, Traversal Bijection, Non-Interleaving, `planInsert` Run Contiguity, Anchor Round-Trip & Undo Remap (2,239 total VCs, 0 axioms)
src/doc.ts            Ergonomic `FugueDoc` (Dotted Version Vector delta sync, causal buffer, cursor anchors, local undo/redo, subscribe, applyTextDiff, JSON persistence)
src/index.ts          Public library entrypoint (zero runtime dependencies)
specs/sync.qnt        Quint offline/out-of-order/undo sync spec
test/mbt.mjs          `quint-connect` MBT replaying 60 traces (1,740 steps) against real `FugueDoc`s
test/fugue.test.ts    Forward & backward non-interleaving, 3-replica chaos fuzzing, anchors, undo/redo, delta sync, subscribe/diff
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
npm run verify:core    # Regenerate src/fugue.dfy.gen & verify all 2,239 Dafny VCs
npm run quint:check    # Quint typecheck + 2 scenarios + 1,000-trace sync simulation
npm test               # Non-interleaving, 3-replica chaos fuzzer, anchors, undo/redo, delta sync, subscribe/diff
npm run test:mbt       # Replay 60 Quint traces (1,740 steps) against 2 real FugueDocs
npm run verify:all     # Everything end-to-end (library build, Dafny, Quint, tests, MBT, Node & editor examples)
```

## Scope & Limitations

- **Unique replica ID precondition (`PairwiseCompatible`):** Strong Eventual Consistency requires that no two concurrent writers share the same `replicaId` and mint distinct ops with the same `(replica, counter)`. Every active tab/session must use a distinct `replicaId` (for instance, server-assigned per WebSocket or fresh random IDs per tab — do *not* copy a `replicaId` via `sessionStorage` across duplicated tabs).
- **Verified core vs. thin runtime shell:** `src/fugue.ts` (tree invariants, SEC, traversal bijection, non-interleaving, `planInsert` run contiguity, `createAnchor`/`resolveAnchor` round-trip, `canApplyOpFast`/`applyOpFast`, `remapUndoStack`) is deductively proved in Dafny (**2,239 VCs, 0 axioms**). `src/doc.ts` delegates integration, anchor creation, and undo-stack remapping directly to `src/fugue.ts` while using an $O(N)$ iterative child-indexed layout cache (differentially tested against `src/fugue.ts` on every MBT step and chaos run) plus Dotted Version Vector delta sync and JSON persistence (tested via real-API `quint-connect` MBT and chaos fuzzing).
- **Standard Fugue vs. FugueMax:** Implements **Standard Fugue** (ID-sorted siblings, preventing both forward and backward sequential interleaving — matching Collabs and Loro). See [FUGUE.md](FUGUE.md).
- **Performance profile:** `FugueDoc` uses an $O(N)$ iterative child-indexed traversal (zero JS recursion stack overflow even beyond 6,000+ nodes with tombstones) and batched $O(N + K)$ multi-character inserts (1,000-char collaborative sync takes ~4 ms; 2,000-char paste + 6,000-node render & reload finishes in ~50 ms in Node). Note that the pure recursive reference functions exported directly from `src/fugue.ts` (`traverseTree`, `renderText`, `planInsert`) are $O(N^2)$ and recursive—always use `FugueDoc` (or `canApplyOpFast`/`applyOpFast`) in production. Scaling single documents to 100k+ characters at Yjs/Loro speed still requires run-length span compaction (RLE).
- **Unicode & plain text:** `FugueDoc.insert`, `delete`, and `applyTextDiff` operate on **Unicode code points** (so concurrent emoji replacements never produce broken UTF-16 surrogates); `utf16ToCodePointOffset` and `codePointToUtf16Offset` are exported for `<textarea>` selection mapping. Rich-text formatting marks (Peritext) and nested JSON/Map CRDTs are outside v1.
