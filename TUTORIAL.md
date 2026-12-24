# Tutorial: Understanding Fugue & Why Formal Verification Pays Off

**Assumes zero background in CRDTs, Fugue, Dafny, LemmaScript, or Quint.**  
Time to read & run: ~15 minutes.

---

## 1. The Problem: Editing the Same Document Offline

Imagine Alice and Bob open the same note on a flight with no Wi-Fi. The note currently says:

```text
[]
```

While offline, both put their cursor between `[` and `]` (index `1`):
- **Alice** types `hello` → her screen says `[hello]`
- **Bob** types `world` → his screen says `[world]`

When the plane lands and their devices sync, **three things can go horribly wrong** in a naive collaborative editor:

1. **Divergence (the fatal bug):** Alice's device merges into `[helloworld]`, while Bob's device merges into `[worldhello]`. They now have permanently different documents—every future edit drifts further apart.
2. **Character Interleaving (the ugly bug):** Both devices agree on the same text, so technically they "converged"—except it merged into `[hweolrllod]`. Classic early CRDTs (Logoot, LSEQ, naive RGA) actually do this!
3. **Backward Interleaving (the sneaky bug in Yjs/YATA):** Suppose the note says `!`, and both Alice and Bob prepend characters at index `0` right-to-left:
   - Alice inserts `3`, then `2` before it, then `1` before it → `123!`
   - Bob inserts `C`, then `B` before it, then `A` before it → `ABC!`
   Even widely used algorithms like Yjs's YATA can interleave these into `1A2B3C!` instead of `123ABC!` or `ABC123!`.

A **Conflict-free Replicated Data Type (CRDT)** solves Problem #1 by making merges mathematically order-independent (**Strong Eventual Consistency**).  
**Fugue** (Weidner & Kleppmann, *The Art of the Fugue*, 2023) solves **all three**—including backward prepending—using a surprisingly clean tree structure.

---

## 2. How Fugue Works (The Tree Trick)

Instead of identifying characters by shifting array indices (`0, 1, 2...`), Fugue gives every character a **permanent unique ID**: `(replica, counter)`.
- Alice is replica `1`, so her characters get IDs `1:1`, `1:2`, `1:3`, …
- Bob is replica `2`, so his characters get IDs `2:1`, `2:2`, `2:3`, …
- The empty document starts with one invisible sentinel node: `ROOT (0:0)`.

Every character node stores:
- `id`: `(replica, counter)`
- `parent`: the ID of the existing node it attaches to
- `side`: `"left"` or `"right"` (which side of its parent it hangs off)
- `value`: the character (e.g. `"h"`)
- `deleted`: `true` if deleted (a **tombstone**—kept in the tree so remote edits referencing it still know where to attach!)

### Reading the Document (In-Order Tree Walk)
To turn the tree into visible text, walk every node in strict **in-order DFS**:
1. Walk all **`left` children** (sorted by ID `(replica, counter)`).
2. Output the **node itself** (unless `deleted === true`).
3. Walk all **`right` children** (sorted by ID `(replica, counter)`).

### Attaching a New Character (`planInsert` in [`src/fugue.ts`](src/fugue.ts))
When you type a character immediately after `leftOrigin` (or `ROOT` at index `0`):
- **Rule 1:** If `leftOrigin` has **no right children** yet, attach the new character as a **`right` child of `leftOrigin`**.
- **Rule 2:** If `leftOrigin` **already has right children**, walk down the leftmost edge of its first right child to find `rightOrigin` (guaranteed to have no left children!) and attach as a **`left` child of `rightOrigin`**.

### Why Concurrent Words Never Interleave
Look at what happens when Alice types `hello` and Bob concurrently types `world` right after `[` (node `1:1`):

```text
          [ (1:1)
         /       \
       (R)        (R)
    h (1:3)    w (2:1)
       \          \
    e (1:4)    o (2:2)
       \          \
    l (1:5)    r (2:3)
       \          \
    l (1:6)    l (2:4)
       \          \
    o (1:7)    d (2:5)
```

Because `1:3 < 2:1`, the in-order tree walk enters `h`'s subtree and finishes **all of `hello`** before it ever touches `w`'s subtree (`world`)!

And what about **backward prepending** (`3 → 2 → 1` vs. `C → B → A` before `!`)?
- Alice's `3` attaches as a **`left` child** of `!`; then `2` attaches as a **`left` child** of `3`; then `1` attaches as a **`left` child** of `2`. All of `123` lives inside **`3`'s subtree**!
- Bob's `CBA` lives inside **`C`'s separate sibling subtree**!
- The tree walk finishes one entire subtree before entering the other → `123ABC!` or `ABC123!` — **zero interleaving, forward or backward!**

---

## 3. See It Live in 2 Minutes

Run the standalone interactive playground ([`examples/editor/`](examples/editor/), which consumes `fugue-lemmascript` via `"file:../.."` just like an external app):

```sh
cd fugue-lemmascript
npm --prefix examples/editor install
npm run dev
```

*(Want a 1-second CLI walkthrough first? Run `npm install && npm run example:node`.)*

Open the local URL Vite prints and try:
1. **Demo: Forward Non-Interleaving** → Alice types `"hello"` and Bob types `"world"` offline inside `"[]"`. Click **Deliver Reversed + Duplicated** to deliver every packet backwards and twice! Both editors snap to `[helloworld]` with **TREES BIT-FOR-BIT IDENTICAL (SEC)**.
2. **Demo: Backward Prepending (Fugue > YATA)** → Alice prepends `3 → 2 → 1` and Bob prepends `C → B → A` offline before `"!"`. Sync them and inspect the **Canonical Fugue Tree** below to see the two disjoint left-leaning subtrees (`123` and `ABC`).
3. **Demo: Out-of-Order Causal Buffer** → Delivers `"ugue"` to Bob *before* its parent `"F"`. Watch Bob safely buffer `4 pending` ops, then deliver `"F"` and watch the buffer drain in one shot.
4. **Live Multi-Tab Sync tab** → Open the same URL in a **second browser tab**. Type in either tab, toggle one tab **OFFLINE**, keep editing both, and go back **ONLINE** to watch real `BroadcastChannel` Dotted Version Vector delta sync merge your edits!

---

## 4. What Is the Payoff of LemmaScript + Quint?

You might ask: *"Why not just write Fugue in TypeScript and add 20 Jest tests?"*

Because collaborative editors fail in **two fundamentally different ways** that unit tests are bad at catching—and **LemmaScript (Dafny)** + **Quint** attack both directly:

### Payoff #1 — LemmaScript (Dafny): Mathematical Certainty for *All* Inputs
Unit tests only check a handful of 5-character examples. In [`src/fugue.ts`](src/fugue.ts) + [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy), **Dafny proves theorems directly on our runnable TypeScript for *every* possible document length and *every* possible number of replicas (17,215 VCs, 0 errors, 0 axioms, every VC < 15M RU):**

| Theorem in [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy) | Plain-English Guarantee |
|---|---|
| `ApplyOpIdempotent` | Delivering the same op 2× or 100× never duplicates a character or corrupts the tree. |
| `ApplyOpCommutative` | Any two causally ready ops (insert/insert, insert/delete, delete/delete) produce the **literal exact same `FugueNode[]` array** regardless of arrival order. |
| `StrongEventualConsistency` | Any two peers receiving the same multiset of ops in **any** valid causal permutation converge to the **exact same tree and text**—forever, for any $N$. |
| `TraversalBijection` | Every node in a valid tree is visited **exact once** (no lost characters, no infinite loops). |
| `SubtreeContiguity` & `FugueNonInterleaving` | Every subtree occupies a single contiguous slice of the document, proving **both forward and backward concurrent typing runs can never interleave**. |
| `VisibleIndexBijection` & `resolveAnchor` | Editor cursor offsets map 1-to-1 to visible CRDT nodes, and anchored cursors stay in bounds `[0, length]` even when remote peers delete the anchored character. |

Run the entire Dafny proof yourself (requires Dafny ≥ 4.0 and sibling `../LemmaScript`):
```sh
npm run verify:core
# Dafny program verifier finished with 17215 verified, 0 errors
```

### Payoff #2 — Quint + `quint-connect` MBT: Locking Down Offline Sync & Undo
Proving the pure Fugue tree is half the battle. Real local-first apps have a stateful sync shell ([`src/doc.ts`](src/doc.ts)) dealing with:
- Offline editing while disconnected
- Out-of-order network delivery (children arriving before parents → buffered in `pending`)
- Duplicate packet delivery
- Delta sync (`exportDelta` / `applyDelta`)
- Local **Undo** racing with remote edits

[`specs/sync.qnt`](specs/sync.qnt) models two peers doing all five concurrently and checks `SyncSafetyInv` (causal closure, valid tombstones, complete pending-buffer draining, and convergence) across **1,000 simulated traces**. Then [`test/mbt.mjs`](test/mbt.mjs) replays **60 Quint traces (1,740 steps)** step-by-step against **two real TypeScript `FugueDoc` instances**, asserting that the real code matches the model on every single step:

```sh
npm run quint:check   # 2/2 scenarios + 1,000 traces, 0 violations
npm run test:mbt      # 60 traces (1,740 verified steps) against real FugueDoc instances
```

### Payoff #3 — The Real Bug We Caught (and What It Teaches About Proof Boundaries)
Notice **where** the one real bug happened during development: **not** in the Dafny-verified `src/fugue.ts`, but in the unverified sync wrapper `src/doc.ts`!

Our first draft of `FugueDoc.getSyncState()` summarized each peer with `vv[replica] = max(counter)`. Normal tests passed. Then our 3-replica chaos fuzzer (`npm test`) delivered Alice's op `(1, 5)` (child of `ROOT`) to Peer #3 *before* `(1, 1)..(1, 4)`:
- `getSyncState()` reported `vv[1] = 5` — falsely claiming Peer #3 already had `(1, 1)..(1, 4)`!
- `exportDelta` skipped `(1, 1)..(1, 4)`, stranding 24 dependent ops in Peer #3's pending buffer forever.

Upgrading `SyncState` to a true **Dotted Version Vector** (`vv` contiguous prefix + `dots` above-gap set + `deleted`) fixed it completely. See [RETROSPECTIVE.md](RETROSPECTIVE.md) for the full story.

---

## 5. Hands-On Experiment: Try Breaking a Proof!

Want to feel what LemmaScript/Dafny actually protects you from? Try breaking one invariant in [`src/fugue.ts`](src/fugue.ts):

1. Open `src/fugue.ts` and look at `integrateInsert`:
   ```ts
   if (findNodeIndex(nodes, id) >= 0) {
     return nodes
   }
   ```
   Comment out that duplicate-ID guard so duplicate inserts append again, then run:
   ```sh
   npm run verify:core
   ```
   Dafny **immediately rejects** `integrateInsert_ensures` (strict sortedness + uniqueness violated) AND `ApplyOpIdempotent`!
2. Undo that edit, then run the full verification stack end-to-end:
   ```sh
   npm run verify:all
   ```
   It typechecks and compiles the library, verifies all **17,215 Dafny VCs**, simulates **1,000 Quint sync traces**, exhaustively TLC-checks **5,225,550 sync-protocol states** and **8/8 protocol bug mutants**, runs all **32 unit/chaos/differential/undo-fuzz tests**, replays **1,740 `FugueDoc` MBT steps** and **8,154 `SyncClient`/`SyncRoom` MBT steps**, runs **9 real headless Chromium Playwright tests**, runs the Node example, and builds the standalone React/Vite editor example.

---

## 6. Where to Go Next

- Read [`src/fugue.ts`](src/fugue.ts) (the verified core) alongside [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy) (the six CRDT theorems).
- Read [`RETROSPECTIVE.md`](RETROSPECTIVE.md) for an honest breakdown of proof friction, trust boundaries, and what Phase 2 (run-length span compaction + FugueMax) would add.
