# Origin & Fidelity to the Original Fugue Paper

## 1. Primary Source & Provenance

`fugue-lemmascript` is a **clean-slate TypeScript implementation** written directly from the tree algorithm in:

- **Paper:** Matthew Weidner and Martin Kleppmann, *"The Art of the Fugue: Minimizing Interleaving in Collaborative Text Editing"*, 2023 — **[arXiv:2305.00583](https://arxiv.org/abs/2305.00583)**.
- **Authors' reference implementation & benchmarks:** **[github.com/mweidner037/fugue](https://github.com/mweidner037/fugue)**.

**No source code was read, copied, or ported from `mweidner037/fugue` or `@collabs/collabs`.** Every data structure, function, proof, and sync layer in this repository was written from scratch around the paper's mathematical tree formulation so that the executable TypeScript could be verified directly in Dafny via [LemmaScript](https://github.com/midspiral/LemmaScript).

---

## 2. Algorithm Correspondence (Paper → `src/fugue.ts`)

The paper formulates **Fugue** as a replicated ordered tree where every inserted element is attached as either a **left child** or a **right child** of an existing node, and document text is read off by an in-order depth-first traversal.

| Paper Concept (arXiv:2305.00583) | `fugue-lemmascript` Implementation ([`src/fugue.ts`](src/fugue.ts)) |
|---|---|
| Element identifier `(sender, counter)` | `FugueId = { replica: number, counter: number }` with lexicographic order `idLess` |
| Root sentinel | Node `0` with `id = { replica: 0, counter: 0 }`, `deleted = true` (`makeInitialTree`) |
| Tree node (`id`, `parent`, `side`, `value`, `isDeleted`) | `FugueNode = { id, parent, side: "left" \| "right", value, deleted }` |
| Ordered traversal: left children (by ID) → node → right children (by ID) | `traverseTree` / `traverseSubtree` / `traverseChildren` using `collectSideChildren` |
| Insertion between `leftOrigin` and `rightOrigin`: attach as right child of `leftOrigin` if it has no right children; otherwise as left child of the leftmost descendant of `leftOrigin`'s first right child | `planInsert(nodes, visibleIndex)` + `leftmostDescendant` |
| Causal integration of insert & delete (tombstones) | `canApplyOp`, `integrateInsert`, `integrateDelete`, `applyOp` |

---

## 3. Standard Fugue vs. FugueMax

The paper introduces two closely related algorithms:

1. **FugueMax:** Proved in the paper to satisfy **maximal non-interleaving** — preventing interleaving even under *non-sequential* concurrent backward insertions that share a `leftOrigin` but have distinct `rightOrigin`s. To achieve this, FugueMax sorts right-side sibling groups in reverse `rightOrigin` order before breaking ties by node ID.
2. **Standard Fugue:** The streamlined tree-only variant that sorts both left and right sibling groups solely by node ID. It still eliminates both **forward** concurrent interleaving and **backward** sequential prepending interleaving (the well-known anomaly in Yjs/YATA).

**`fugue-lemmascript` implements Standard Fugue** (ID-sorted siblings on both sides). FugueMax's reverse-`rightOrigin` right-sibling sort is not included in v1.

---

## 4. Deliberate Differences from the Paper & Production Engines

| Dimension | Paper / `mweidner037/fugue` | `fugue-lemmascript` | Why |
|---|---|---|---|
| **Tree storage** | Mutable pointer/B-tree structure with **run-length encoding (RLE) / spans** ($O(\log N)$ per edit on 100k+ char docs) | Canonical `idLess`-sorted `FugueNode[]` with Dafny-verified iterative $O(N \log N)$ child index (`buildChildIndex`), $O(N)$ explicit-stack DFS (`traverseTreeWithIndex`), and $O(\log N)$ binary search (`canApplyOpFast`/`applyOpFast`) | Makes **Idempotence**, **Commutativity**, and **Strong Eventual Consistency** reduce to literal sequence equality (`applyOp(applyOp(doc, a), b) == applyOp(applyOp(doc, b), a)`) in Dafny with **zero axioms**, while running verified stack-safe iterative code in `FugueDoc` (tested to 20,000+ chars / 40,000+ nodes). |
| **Replica IDs** | Arbitrary string `sender` IDs | Positive integers `replica: number` (matching Yjs's numeric `clientID`) | Gives a clean arithmetic total order in Dafny without string-comparison axioms. |
| **Algorithm variant** | Defines both **Fugue** and **FugueMax** | **Standard Fugue** only | Keeps sibling ordering purely a function of the canonical ID-sorted array. |
| **Sync, Anchors, Undo** | Paper assumes causal broadcast and focuses on list-order semantics | [`src/doc.ts`](src/doc.ts) adds Dotted Version Vector delta sync (`getSyncState`, `exportDelta`, `applyDelta`), causal pending buffer, tombstone-safe `CursorAnchor`s, local-only collaborative `undo`/`redo`, `subscribe`, and `applyTextDiff` | Needed for real offline-first apps; checked via Quint MBT (1,740 steps) and 3-replica chaos fuzzing rather than Dafny. |

---

## 5. Standard CRDT & Fugue Verification Matrix

The paper's theorems are proved by hand on an abstract mathematical presentation. `fugue-lemmascript` mechanizes core CRDT, fast-runtime, DVV, batch validation, op-remapping, and undo/redo properties directly against runnable TypeScript in Dafny ([`src/fugue.dfy`](src/fugue.dfy) + [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy) — **11,865 VCs, 0 errors, 0 axioms**).

Below is the complete scorecard against the standard literature benchmarks — the **Strong List Specification** (Attiya et al., PODC 2016), **Fugue Non-Interleaving** (Kleppmann et al., PaPoC 2019; Weidner & Kleppmann, arXiv:2305.00583), and the **runtime/sync boundary** needed by real collaborative editors:

### 5.1 Strong List Specification (Attiya et al., PODC 2016)

| Standard Property | Requirement | Status in `fugue-lemmascript` |
|---|---|---|
| **Strong Eventual Consistency (SEC)** | Replicas applying the same causally valid op multiset in any order converge identically (`Idempotence` + `Commutativity` + permutation invariance) | **Proved (unbounded)** — `ApplyOpIdempotent`, `ApplyOpCommutative`, `StrongEventualConsistency` (assuming `PairwiseCompatible`: unique `(replica, counter)` IDs) |
| **Traversal & Visible-Index Bijection** | In-order DFS visits every node once; visible offsets biject with non-deleted nodes | **Proved (unbounded)** — `TraversalBijection`, `VisibleIndexBijection` |
| **Relative Order Preservation (Stability)** | Once elements $a$ and $b$ are integrated with $a$ before $b$, no future insert or delete flips their relative order | **Proved (unbounded)** — `TraverseAfterInsert`, `InsertPreservesRelativeOrder`, `TraverseAfterDelete` |
| **Local Insert Placement** | `planInsert(nodes, visIdx)` + `integrateInsert` inserts at exact visible index `visIdx`: `renderText(after) == before[..visIdx] + ch + before[visIdx..]` | **Proved (unbounded)** — `PlanInsertExactPlacement` (proves exact `visibleOrder` splice, `visibleIndexOf == visIdx`, and `renderText` splice for all `0 <= visIdx <= visibleCount(nodes)`) |
| **Local Delete Semantics** | Deleting at `visIdx` removes only `before[visIdx]`, preserves all other chars in order, and is permanent (tombstone monotonicity) | **Proved (unbounded)** — `RenderAfterDelete` (proves unchanged `traverseTree`, exact `visibleOrder` removal, and `renderText` splice for any valid node ID) |

### 5.2 Fugue Non-Interleaving (Weidner & Kleppmann, arXiv:2305.00583)

| Standard Property | Requirement | Status in `fugue-lemmascript` |
|---|---|---|
| **Subtree Contiguity & Forward Non-Interleaving** | Disjoint subtrees occupy disjoint contiguous intervals; sequential forward typing stays inside one subtree so concurrent forward typists never interleave | **Proved (unbounded)** — `SubtreeContiguity`, `FugueNonInterleaving`, `PlanInsertAfterFreshNode` |
| **Backward Prepending Non-Interleaving** | Sequential backward prepending at the same index attaches as left children inside one subtree (separating Fugue from Yjs/YATA) | **Proved (unbounded)** — `PlanInsertBeforeFreshNode` + `FugueNonInterleaving` (prepending at the same `visPos` after a fresh insert always attaches as its `left` child inside one contiguous subtree) |
| **Maximal Non-Interleaving (FugueMax)** | Non-interleaving even for non-sequential backward inserts sharing `leftOrigin` with distinct `rightOrigin`s | **Out of v1 scope** — implements Standard Fugue (ID-sorted siblings) |

### 5.3 Fast Runtime, Editor & Sync Boundary

| Property | Requirement | Status in `fugue-lemmascript` |
|---|---|---|
| **Iterative Fast Runtime Refinement** | $O(N \log N)$ child index, explicit-stack DFS, binary search, and fast anchors match the recursive spec bit-for-bit | **Proved (unbounded)** — `buildChildIndex`, `traverseTreeWithIndex`, `visibleOrderFast`, `renderFromOrderFast`, `planInsertFast`, `resolveAnchorFast`, `binaryFindNode`, `binaryFindInsertPos`, `canApplyOpFast`, `applyOpFast`, `findIdIndex` |
| **Tombstone-Safe Cursor Anchors** | Unconditional `resolveAnchor(createAnchor(i, bias)) == i` for both biases and valid bounds `[0, visibleCount]` | **Proved (unbounded)** — `CreateResolveAnchorRoundTrip`, `createAnchor`, `resolveAnchor` |
| **Undo/Redo Stale-ID Hygiene** | Re-insertion remapping eliminates all stale tombstoned IDs from undo/redo stacks | **Proved (unbounded)** — `remapUndoStack`, `RemapStackEliminatesStaleIds` (`Map`-backed fast path for batches `> 128` tested) |
| **Multi-Step Undo/Redo Text Round-Trip** | `undo(edit(s)) == s` and `redo(undo(s)) == s` across insert, delete, and consecutive multi-delete sequences | **Proved (unbounded, single-user)** — `UndoSingleInsertRestoresText`, `UndoSingleDeleteRestoresText`, `UndoTwoConsecutiveDeletesRestoresExactOrder` (proves left-neighbor `"right"` anchors restore exact order on consecutive deletes, never scrambling `"hi there"` → `"ih there"`), plus 600-run multi-step undo/redo fuzzing (including single-press `replace` undo) |
| **Dotted Version Vector Completeness** | `computeVerifiedSyncState` & `exportDeltaVerified` export every missing op (and no already-present op) in exact causal order | **Proved (unbounded)** — `computeVerifiedSyncState`, `isOpKnownInDvvFast`, `exportDeltaVerified`, `DvvExactMembership`, `ExportDeltaSoundAndComplete` |
| **Causal Batch Validation & Untrusted Input Parsing** | Causal batches preserve `isValidTree` and reject orphan/conflicting batches atomically; untrusted JSON ops/sync states are strictly validated | **Proved (causal core)** — `applyOpBatchChecked`, `BatchEqualsCausalTrace`, `ApplyOpBatchCheckedExact`; plus strict TypeScript validators (`parseFugueOp`, `parseFugueOps`, `parseSyncState`, `isSingleCodePoint`, `chunkOps` in `src/validate.ts`, unit-tested) |
| **Op-Level Remapping & Protocol `PairwiseCompatible`** | Pre-welcome edits, cloned tabs, reload-before-ack, silent drops, and rollbacks never reuse `(replica, counter)` or lose/double edits | **Proved (op-remapping in Dafny) + Exhaustively TLC-Verified (protocol)** — `remapUnsyncedOps` & `RemapOpsPairwiseCompatible` in Dafny; `SyncClient` / `SyncRoom` (`src/sync.ts`) verified exhaustively over **960,868 distinct reachable states** in TLC (`specs/sync_protocol.qnt`), **5/5 real bug mutants caught by TLC** (`scripts/mutate-protocol.mjs`), and **400-trace / 7,504-step lossless MBT** (`test/sync_mbt.mjs`) |
| **Browser & React Editor Runtime** | Two concurrent typists, IME composition mid-remote-edit, live cloned tab (Web Locks), reload-before-ack, `1011` save-failure reconnect, and multi-delete undo | **Playwright-Tested (real headless Chromium)** — `fugue-lemmascript/browser` (`src/browser.ts`, zero framework deps) & `fugue-lemmascript/react` (`src/react.ts`, `useFugueTextarea` with `flushSync` + IME buffering) verified across 6 real-Chromium end-to-end tests (`test/browser.spec.mjs`) |

See [RETROSPECTIVE.md](RETROSPECTIVE.md) for proof engineering details and lessons learned.
