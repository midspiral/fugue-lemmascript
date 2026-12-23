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

## 5. What `fugue-lemmascript` Adds: Machine-Checked Proofs on Executable Code

The paper's theorems are proved by hand on an abstract mathematical presentation. `fugue-lemmascript` mechanizes the core CRDT and fast-runtime properties directly against the runnable TypeScript in Dafny ([`src/fugue.dfy`](src/fugue.dfy) + [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy) — **2,543 VCs, 0 errors, 0 axioms**):

| Property | Mechanized Lemma (`proofs/fugue_laws.dfy` / `src/fugue.dfy`) | Scope |
|---|---|---|
| Idempotence | `ApplyOpIdempotent` | Unbounded (all valid trees & ops) |
| Commutativity | `ApplyOpCommutative` | Unbounded (compatible insert/insert, insert/delete, delete/delete) |
| Strong Eventual Consistency | `StrongEventualConsistency` | Unbounded (all causally valid permutations of any `PairwiseCompatible` op multiset) |
| Traversal Bijection | `TraversalBijection` | Unbounded (every node visited exactly once) |
| Subtree Contiguity & Sibling Non-Interleaving | `SubtreeContiguity`, `FugueNonInterleaving`, `PlanInsertAfterFreshNode` | Unbounded (disjoint subtrees occupy disjoint contiguous intervals; next char after a fresh node at `visPos` attaches as its right child) |
| Verified Iterative Fast Runtime | `buildChildIndex`, `traverseTreeWithIndex`, `visibleOrderFast`, `renderFromOrderFast`, `planInsertFast`, `resolveAnchorFast`, `binaryFindNode`, `binaryFindInsertPos`, `canApplyOpFast`, `applyOpFast`, `findIdIndex` | Unbounded (exact iterative functions run by `FugueDoc` proved bit-for-bit equal to the recursive spec) |
| Unconditional Anchor Round-Trip & Bounds | `CreateResolveAnchorRoundTrip`, `createAnchor`, `resolveAnchor` | Unbounded (`resolveAnchor(createAnchor(i, bias)) == i` for all valid trees and both biases; `0 <= resolveAnchor <= visibleCount`) |
| Undo/Redo Stale-ID Hygiene | `remapUndoStack`, `RemapStackEliminatesStaleIds` | Unbounded (no stale tombstoned IDs remain on either stack after re-insertion remapping) |

**Honest boundary:** `StrongEventualConsistency` assumes unique `(replica, counter)` IDs across concurrent writers (`PairwiseCompatible`). `planInsert`'s exact local-placement theorem (that inserting at `visIdx` always lands at visible index `visIdx`), backward-prepending subtree attachment, multi-char batch splicing (`len > 1`), `Map`-backed remapping for huge batches (`> 128` IDs), and Dotted Version Vector `exportDelta` completeness are verified via real-API Quint MBT (1,740 steps), differential tests, and chaos/oracle tests rather than yet proved in Dafny. See [RETROSPECTIVE.md](RETROSPECTIVE.md) for the full verification scorecard.
