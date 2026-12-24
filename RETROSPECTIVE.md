# Retrospective: Building `fugue-lemmascript`

An honest account of what LemmaScript (Dafny), Quint, `quint-connect` MBT, and chaos testing each proved, caught, and missed while building a clean-slate local-first **Fugue** text CRDT in TypeScript.

---

## 1. Why Fugue?

We built `fugue-lemmascript` specifically to avoid the "textbook toy" trap:
- **TypeScript *is* the real production language** for local-first editors (Yjs, ProseMirror, CodeMirror, Tldraw, Linear).
- **Fugue** (Weidner & Kleppmann, *The Art of the Fugue*, 2023) is a modern list CRDT that fixes a real interleaving anomaly present in Yjs/YATA (backward concurrent prepending), and its original proofs were pen-and-paper—not mechanically verified directly on runnable TypeScript.

---

## 2. The Architecture Choice That Made Dafny Sing (and Its Trade-off)

The single biggest leverage decision was storing the verified tree in [`src/fugue.ts`](src/fugue.ts) as a **canonical `idLess`-sorted `FugueNode[]`** with numeric `(replica, counter)` IDs (matching Yjs's numeric `clientID`):

- **Why it paid off in Dafny:** Because every node occupies a unique canonical slot determined solely by `(replica, counter)`, **Idempotence** (`ApplyOpIdempotent`), **Commutativity** (`ApplyOpCommutative`), and **Strong Eventual Consistency** (`StrongEventualConsistency`) reduce to **literal sequence equality** (`applyOp(applyOp(doc, a), b) == applyOp(applyOp(doc, b), a)`) rather than painful set/permutation equivalence up to tree isomorphism. And because `collectSideChildren` scans the already-sorted array in index order, sibling traversal is deterministically ID-sorted without a separate sort pass.
- **The honest performance trade-off:** Keeping `src/fugue.ts` as an immutable character-level array (`FugueNode[]`) gave us **15,292 Dafny VCs, 0 errors, 0 axioms**, with our initial recursive reference traversal taking ~1.5s for a 1,000-character sync (and blowing the JS stack at ~4,000 nodes). Adding Dafny-verified iterative child-indexed traversal (`buildChildIndex` + `traverseTreeWithIndex`, proved bit-for-bit equal to `traverseTree`) plus Map-indexed batch fast paths (`> 32` ops, differentially verified) brought 1,000-character collaborative sync down to **~3 ms** and 20,000-character room loads / reconnects to **9–24 ms** (stack-safe to 40,000+ nodes). Real Yjs/Loro throughput on 100k-character monolithic documents still requires run-length span compaction (RLE) as a Phase 2 refinement proved equivalent to `src/fugue.ts`.

---

## 3. What Each Verification Layer Actually Caught (and Missed)

### Layer 1 — LemmaScript → Dafny ([`src/fugue.ts`](src/fugue.ts), [`src/fugue.dfy`](src/fugue.dfy), [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy))
**Verified:** **15,292 VCs, 0 errors, 0 warnings, 0 axioms** (~3 min wall-clock on Dafny 4.11.0 / Z3 4.16.0).

- **What it genuinely guaranteed (unbounded across all replicas & document sizes):**
  1. **Tree validity & acyclicity preservation** across `integrateInsert` and `integrateDelete` (guaranteeing DFS traversal terminates).
  2. **Exact Idempotence, Commutativity, and Strong Eventual Consistency** across arbitrary causally valid delivery permutations of the same op multiset.
  3. **In-Order Traversal Bijection** (`traverseTree(nodes)` visits every node in `0..|nodes|` exactly once).
  4. **Subtree Contiguity & Forward + Backward Non-Interleaving** (`FugueNonInterleaving`): every node's subtree forms one contiguous interval in `traverseTree`, mechanically proving *why* concurrent forward typing *and* concurrent backward prepending stay unscrambled.
  5. **Visible-Index ↔ CRDT-ID Bijection** (`VisibleIndexBijection`), $O(\log N)$ `binaryFindNode == findNodeIndex`, and tombstone-safe cursor anchors (`0 <= resolveAnchor <= visibleCount`).
- **Real proof friction we hit along the way:**
  - *Missing depth bound in `AncestorTransitive`:* Dafny caught that proving `IsAncestorMono(..., Depth(c) - Depth(a), |nodes|)` required explicitly discharging `Depth(c) <= |nodes|` via `ValidTreeReachesRoot` + `DepthWithFuelExact`.
  - *Single-expression `//@ decreases` vs. Z3 nonlinear arithmetic:* LemmaScript's `//@ decreases` accepts one expression rather than a tuple, so mutual recursion between `traverseSubtree` and `traverseChildren` used `fuel * (|nodes| + 3)` with a 1-line linearity assertion in `src/fugue.dfy`; in `proofs/fugue_laws.dfy`, switching the ghost lemmas to native Dafny lexicographic `decreases fuel, 0` / `decreases fuel, 1, |children| - pos` immediately eliminated 30-second Z3 timeouts.
  - *Dafny fuel mismatch on `<==>` quantifiers:* `allReachRootFrom_ensures` initially failed on the `false <==> false` branch because Dafny evaluates recursive `reachesRoot` at different fuel levels inside `if` vs. `ensures`. Adding an 8-line constructive counterexample lemma (`AllReachRootFromCounterexample`) solved it cleanly.
  - *Cross-version Z3 stability (Z3 4.12.1 vs. 4.16.0):* An external review on Dafny 4.11.0's bundled Z3 4.12.1 caught timeouts in `PlanInsertBeforeFreshNodeRightBranch` and `TraverseSubtreeAfterInsertSpliceLeft` that passed in <1s locally on Homebrew's Z3 4.16.0. Root cause: passing `|nodes1|` (where `nodes1 := integrateInsert(...)`) into `leftmostDescendant`'s fuel parameter and mixing `Seq#Equal` splicing with `isValidTree`/`integrateInsert` in the same VC triggered a quantifier blowup. Decoupling sequence algebra into pure helpers and switching to `{:fuel 0, 0}` dropped `PlanInsertBeforeFreshNodeRightBranch` from 420 VCs / 11.6M RU (timeout on Z3 4.12.1) to 2 VCs / 653K RU and `UndoTwoConsecutiveDeletesRestoresExactOrder` from 31.1M RU to 3.36M RU.
- **What Dafny missed (and the bigger architectural lesson):** Everything outside `src/fugue.ts`—first `src/doc.ts`'s naive `max(counter)` version vector, and later our first design of `src/sync.ts` and an unverified browser/React glue layer! Our first sync protocol tried to manage server-assigned replica IDs, provisional-ID remapping, `previousReplicaId` fencing, and browser Web Locks—adding ~600 lines of unverified state-machine machinery where bugs kept resurfacing. Deleting that entire layer and delegating directly to Dafny's already-proved `ApplyOpIdempotent` and `ExportDeltaConverges` via immutable **52-bit CSPRNG client `replicaId`s** eliminated the core sync bug class by construction; meanwhile, four remaining text-loss/identity bugs clustered exclusively in the unverified browser/React shell (`localStorage` + WebSocket + React lifecycle), confirming the same lesson: **bugs migrate straight to the first unverified state machine outside the formal boundary.** For `v0.2`, we scoped the library strictly to the formally verified core + TLC-verified `SyncClient`/`SyncRoom`, and moved `/browser` and `/react` to branch `v0.3-browser` to be redesigned as a pure `EditorSession` reducer with its own Quint/TLC spec and stateful fuzzer.

### Layer 2 — 3-Replica Chaos Fuzzer ([`test/fugue.test.ts`](test/fugue.test.ts))
**Caught the #1 real distributed-systems bug in the project!**

Our first draft of `FugueDoc.getSyncState()` summarized each replica by its **maximum** integrated counter:
```ts
if (n.id.counter > prev) vv[n.id.replica] = n.id.counter // BUG!
```
Every single unit test passed under in-order sync! Then the 3-replica chaos fuzzer delivered a random out-of-order subset of ops to Peer #3 before running `deltaSync`:
1. Peer #3 received Alice's op `(1, 5)` (whose parent was `ROOT`, so it was immediately causally ready!) **before** `(1, 1)..(1, 4)`.
2. `getSyncState()` reported `vv[1] = 5` — falsely claiming Peer #3 already had `(1, 1)..(1, 5)`.
3. `exportDelta` checked `op.id.counter > 5` and **skipped `(1, 1)..(1, 4)`**, leaving **24 dependent operations permanently stranded** in Peer #3's pending buffer (`pendingCount === 24 !== 0`).

**Fix:** Replaced the naive max-counter vector with a true **Dotted Version Vector** (`vv` = contiguous prefix `1..k` + `dots` = out-of-order integrated IDs above `k` + `deleted`). The chaos fuzzer then passed cleanly in 5.6 ms with `pendingCount === 0` and bit-for-bit tree equality across all 3 peers.

### Layer 3 — Quint & `quint-connect` MBT ([`specs/sync.qnt`](specs/sync.qnt) + [`test/mbt.mjs`](test/mbt.mjs))
**Checked:** 2/2 unit scenarios, 1,000 simulated traces, 0 violations + **60 MBT traces / 1,740 verified steps** against two real `FugueDoc` instances (`localInsert: 413`, `localDelete: 217`, `localUndo: 258`, `deliverOne: 377`, `deltaSync: 415`).

- **Why Quint didn't catch the `getSyncState` gap bug:** `specs/sync.qnt` modeled `deltaSync` directly over the exact integrated node set `nodes.get(fromPeer)` rather than modeling the compact `max(counter)` encoding optimization. That's a classic formal-methods lesson: **a protocol model only catches bugs in mechanisms you actually represent in the model.** If we had modeled the version-vector compression inside `specs/sync.qnt`, Quint would have found the gap bug in < 1 second as well.
- **What Quint + MBT *did* lock down:** That `FugueDoc`'s causal pending buffer (`applyRemoteOps`), out-of-order fixpoint draining, duplicate op handling, delta sync, and local insert-undo behave identically to the abstract spec across 1,740 interleaved steps—and always maintain `isValidTree` and bit-for-bit convergence.

---

## 4. Scorecard & What Would Take It to Phase 2

| Property | Status | Where |
|---|---|---|
| Tree validity, acyclicity, binary search | **Proved (unbounded)** | `src/fugue.ts` / `src/fugue.dfy` |
| Idempotence, Commutativity, SEC | **Proved (unbounded)** | `proofs/fugue_laws.dfy` |
| Traversal bijection, Forward + Backward Non-Interleaving | **Proved (unbounded)** | `proofs/fugue_laws.dfy` |
| Visible-index bijection & cursor anchor bounds | **Proved (unbounded)** | `src/fugue.ts` / `proofs/fugue_laws.dfy` |
| Out-of-order buffer drain, DVV delta sync, Undo/Redo | **Quint MBT (1,740 steps) + Chaos fuzzed** | `specs/sync.qnt`, `test/mbt.mjs`, `test/fugue.test.ts` |
| Verified iterative runtime (`buildChildIndex`, `traverseTreeWithIndex`, `visibleOrderFast`, `renderFromOrderFast`, `planInsertFast`, `resolveAnchorFast`, `canApplyOpFast`, `applyOpFast`, `findIdIndex`) | **Proved equal to recursive spec (unbounded)** | `src/fugue.ts`, `src/fugue.dfy` |
| Unconditional `createAnchor` ↔ `resolveAnchor` round-trip (both biases) | **Proved (unbounded)** | `src/fugue.ts`, `proofs/fugue_laws.dfy` |
| Undo/Redo stale-ID elimination (`remapUndoStack`) | **Proved (unbounded) + Real-API MBT + 20k-char test** | `src/fugue.ts`, `proofs/fugue_laws.dfy`, `test/mbt.mjs` |
| Complete Strong List Specification (`ReplicasAgreeOnListOrder`, `TraceContents`, `InsertPreservesRelativeOrder`, `PlanInsertExactPlacement`, `RenderAfterDelete`) & Backward-Prepending (`PlanInsertBeforeFreshNode`) | **Proved (unbounded)** | `proofs/fugue_laws.dfy` |
| End-to-End DVV Delta Convergence (`DvvExactMembership`, `ExportDeltaSoundAndComplete`, `ExportDeltaConverges`) | **Proved (unbounded)** | `src/fugue.dfy`, `proofs/fugue_laws.dfy` |
| Sync protocol (`SyncClient` ↔ `SyncRoom`, immutable 52-bit CSPRNG IDs, required `roomId`, `roomEpoch` + `resetForRoom`, DVV delegation, sync `handleHello` during `persistBatch`, half-open sockets, room restarts, multi-chunk async rejection + resync + persisted cumulative recovery) | **Exhaustive TLC (9,857,658 states, depth 39, 9 invariants, 9/9 mutants) + 400-trace MBT (10,000 steps) + 8,000-step stateful fuzzer** | `specs/sync_protocol.qnt`, `scripts/mutate-protocol.mjs`, `test/sync_mbt.mjs`, `test/sync.test.ts` |
| Browser & React editor bindings | **Deferred to `v0.3` (`v0.3-browser` pure-reducer + Quint/TLC redesign)** | — |
| FugueMax reverse-`rightOrigin` right-sibling sort | **Out of v1 scope** | — |
| RLE span compaction + indexed tree cache (100k+ chars) | **Planned Phase 2** | — |

**Takeaway:** Compared to `raft-lemmascript` (where Quint carried the deep protocol subtlety), `fugue-lemmascript` hit the sweet spot for LemmaScript: real, modern, non-trivial CRDT proofs directly on runnable TypeScript—and an immediate, concrete reminder from our chaos fuzzer that **bugs migrate straight to the first unverified optimization outside the proof boundary** (naive `max(counter)` version vectors).
