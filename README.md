# `fugue-lemmascript` — Formally Verified Local-First Fugue Text CRDT in TypeScript

[![Verify](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml/badge.svg)](https://github.com/midspiral/fugue-lemmascript/actions/workflows/verify.yml)
[![Live Demo](https://img.shields.io/badge/Live%20Demo-GitHub%20Pages-2563eb)](https://midspiral.github.io/fugue-lemmascript/)

A zero-dependency, zero-WASM local-first collaborative text CRDT in pure TypeScript implementing **Fugue** (Weidner & Kleppmann, [*The Art of the Fugue*](https://arxiv.org/abs/2305.00583), 2023 — see **[FUGUE.md](FUGUE.md)** for provenance and fidelity to the paper), verified directly on the runnable TypeScript in **Dafny via [LemmaScript](https://github.com/midspiral/LemmaScript)** (**2,206 VCs, 0 errors, 0 axioms**) and paired with a **[Quint](https://quint-lang.org/)** offline/out-of-order sync specification locked to `FugueDoc` via `quint-connect` MBT.

**[Try the live interactive demo →](https://midspiral.github.io/fugue-lemmascript/)** (Offline/Partition Studio + Multi-Tab `BroadcastChannel` editor). New to CRDTs or Fugue? Start with **[TUTORIAL.md](TUTORIAL.md)** (15-minute hands-on guide, zero CRDT/Dafny/Quint background assumed). Also see **[RETROSPECTIVE.md](RETROSPECTIVE.md)** for an honest breakdown of what each verification layer proved, caught, and missed (including the real out-of-order version-vector gap bug caught by our chaos fuzzer).

## What Is Proved Directly on the TypeScript (Zero Axioms)

[`src/fugue.ts`](src/fugue.ts) + [`src/fugue.dfy`](src/fugue.dfy) + [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy) prove six unbounded CRDT theorems for **all** replica counts, **all** document lengths, and **all** causally valid delivery permutations:

1. **Idempotence (`ApplyOpIdempotent`):** Re-applying any op is a literal no-op: `applyOp(applyOp(doc, op), op) == applyOp(doc, op)`.
2. **Commutativity (`ApplyOpCommutative`):** Any two causally ready operations (insert/insert, insert/delete, delete/delete) commute to the **exact same canonical ID-sorted Fugue tree**: `applyOp(applyOp(doc, a), b) == applyOp(applyOp(doc, b), a)`.
3. **Strong Eventual Consistency (`StrongEventualConsistency`):** Any two causally valid delivery permutations of the same operation multiset converge to the **exact same Fugue tree AND rendered text**.
4. **In-Order Traversal Bijection (`TraversalBijection`):** `traverseTree(nodes)` visits every node in a valid Fugue tree **exactly once**.
5. **Subtree Contiguity & Forward + Backward Non-Interleaving (`SubtreeContiguity`, `FugueNonInterleaving`):** Every subtree occupies a single contiguous interval in `traverseTree`, proving that both **forward** concurrent typing *and* **backward** concurrent prepending (the classic case where Yjs/YATA interleaves!) stay cleanly grouped.
6. **Visible-Index ↔ CRDT-ID Bijection & Tombstone-Safe Anchors (`VisibleIndexBijection`, `resolveAnchor`, `binaryFindNode`):** Exact bijection between visible editor cursor indices and non-deleted CRDT IDs, $O(\log N)$ binary search proved equal to linear lookup, and cursor anchors guaranteed to stay in `[0, visibleCount]` even after remote deletions.

## Offline Sync & Real-World Catch (`specs/sync.qnt` + `test/mbt.mjs` + `test/fugue.test.ts`)

- **Quint Protocol Spec ([`specs/sync.qnt`](specs/sync.qnt)):** Models 2 offline peers with out-of-order & duplicate delivery, causal ready-queue buffering, Dotted Version Vector delta sync, and local Undo (2/2 scenarios, 1,000 simulated traces, 0 violations).
- **`quint-connect` MBT ([`test/mbt.mjs`](test/mbt.mjs)):** Replays **60 traces / 1,740 verified steps** against two real `FugueDoc` instances, checking exact node sets, tombstones, pending buffer counts, and bit-for-bit tree convergence.
- **Real bug caught during chaos testing:** Our 3-replica chaos fuzzer caught a classic CRDT sync bug in the first draft of `FugueDoc.getSyncState()` — using `max(counter)` per replica caused gaps under out-of-order delivery to be falsely marked as "already synced," stranding dependent ops in `pending`. Fixed by upgrading `SyncState` to a true **Dotted Version Vector** (`vv` contiguous prefix + `dots` above-gap set + `deleted`).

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
proofs/fugue_laws.dfy SEC, Idempotence, Commutativity, Traversal Bijection, Non-Interleaving, & Cursor Bijection (2,206 total VCs, 0 axioms)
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
npm run verify:core    # Regenerate src/fugue.dfy.gen & verify all 2,206 Dafny VCs
npm run quint:check    # Quint typecheck + 2 scenarios + 1,000-trace sync simulation
npm test               # Non-interleaving, 3-replica chaos fuzzer, anchors, undo/redo, delta sync, subscribe/diff
npm run test:mbt       # Replay 60 Quint traces (1,740 steps) against 2 real FugueDocs
npm run verify:all     # Everything end-to-end (library build, Dafny, Quint, tests, MBT, Node & editor examples)
```

## Scope & Limitations

- **Verified core vs. runtime shell:** `src/fugue.ts` (tree invariants, SEC, traversal bijection, non-interleaving, anchors) is deductively proved in Dafny. `src/doc.ts` (Dotted Version Vector delta export, causal pending buffer, local undo/redo stack, JSON persistence) is tested via `quint-connect` MBT (1,740 steps) and 3-replica chaos fuzzing, not formally proved in Dafny.
- **Standard Fugue vs. FugueMax:** Implements **Standard Fugue** (ID-sorted siblings, preventing both forward and backward sequential interleaving). **FugueMax**'s additional reverse-`rightOrigin` sorting on right siblings (for non-sequential multi-origin backward cases) is not yet included.
- **Performance profile:** Because `src/fugue.ts` operates on immutable character-level arrays (`FugueNode[]`) to keep the Dafny core clean and axiom-free, per-edit cost is $O(N)$ (1,000-char collaborative edit + sync takes ~1.4s in Node). Scaling to 100k+ char documents at Yjs/Loro speed requires run-length span compaction (RLE) + an indexed tree cache (planned Phase 2, proved equivalent to `src/fugue.ts`).
- **Plain text only:** Rich-text formatting marks (Peritext) and nested JSON/Map CRDTs are outside v1.
