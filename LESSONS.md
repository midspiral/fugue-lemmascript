# Lessons Learned: Building Verified Libraries and Real Apps with LemmaScript & Quint

An honest synthesis of what we learned building a formally verified text CRDT library (`fugue-lemmascript`) and shipping two live collaborative web apps (`cocount-lemmascript` and `chorus-lemmascript`) on top of it—using **LemmaScript (Dafny)**, **`lemmascript-quint` (TLC)**, **Quint**, **model-based testing (MBT)**, **negative-control mutation testing**, **differential fuzzing**, and **real-browser E2E testing**.

The goal of this document is forward-looking: to capture the architectural and verification lessons that transfer to **future verified libraries and apps**—using an **incremental computing framework for spreadsheet-like apps** as a concrete design testbed.

> For the Fugue-specific Dafny proof details and `v0.1`→`v0.2` scorecard, see [`RETROSPECTIVE.md`](RETROSPECTIVE.md). For the detailed Waves 1–3 commit/deploy audit trail across all three repos, see [`WAVE_INTERNAL.md`](WAVE_INTERNAL.md).

---

## 1. The Governing Discovery: The Verification Boundary Problem

Across roughly eight rounds of adversarial external review against our live Cloudflare Workers + SQLite Durable Objects + React apps:

- **Zero counterexamples** were found in the Dafny-verified Fugue core (15,292 VCs, 0 axioms) or its core CRDT theorems.
- **Every serious production bug** (lost text, doubled text, scrambled concurrent edits, bricked rooms, note-to-note leaks, migration data loss, auth bypasses) lived **just outside the verified boundary**:
  1. **Input translation:** Turning UI events into core operations (a value-only diff adapter silently broke Fugue's proved non-interleaving so two peers converged cleanly to `cdog at apple` instead of `cat dog apple`).
  2. **Multi-channel async glue:** Coordinating `BroadcastChannel` + `WebSocket`, `HTTP` + `WebSocket` + `Durable Object` permissions, React StrictMode lifecycles, and browser storage quotas.
  3. **Runtime & resource cliffs:** Recursion stack overflows at 3,000 characters, variadic `push(...ops)` stack overflows at 150,000 ops, quadratic undo caret resolution at 40,000 characters, and a hardcoded 50,000-entry parser limit under a 250,000-node room cap.
  4. **Storage & schema evolution:** KV → SQLite migrations swallowing transient write errors into an empty writable room, or dropping malformed/conflicting legacy operations.
  5. **Model-to-code & model-to-reality drift:** Vacuous Quint invariants, unmodeled failure paths (half-open sockets, room restarts, multi-chunk rejections), and MBT drivers that reimplemented app logic instead of calling the real client.

**The rule of thumb this established:**
> *Formal verification does not reduce bugs uniformly across an application. It drives bugs to near-zero inside the proof boundary and concentrates almost all remaining failures onto the first unverified translator, state machine, or resource assumption outside it.*

That isn't an argument against formal verification—the core CRDT stayed rock-solid while everything around it churned—it's a blueprint for **where to put your formal boundaries and how to design the rest of the stack around them**.

---

## 2. What Each Verification Layer Actually Gives You (and How It Lies to You)

Building the full stack taught us to treat each tool as a specialist with specific blind spots rather than a silver bullet.

| Layer | Best Used For | Concrete Failure Modes It Missed | How to Keep It Honest |
|---|---|---|---|
| **LemmaScript (Dafny on runnable TS)** | Unbounded algebraic & structural laws over pure core algorithms: termination, bijections, commutativity, idempotence, and proving fast iterative code equal to a simple recursive spec. | JS call-stack depth, wall-clock complexity (`O(N²)` loops around proved helpers), JS runtime quirks (`NaN`, `-0`, UTF-16 surrogates, variadic spread limits), and callers violating preconditions (e.g., reusing replica IDs). | Prove iterative/stack-safe paths early; pin the exact Z3 solver version (`--solver-path`) in CI; isolate brittle assertions (`{:isolate_assertions}`, `{:fuel 0, 0}`); enforce preconditions at API boundaries. |
| **Quint + `lemmascript-quint` (TLC)** | Exhaustive finite-state model checking of concurrent protocols, retries, crashes, half-open channels, restarts, and async ordering interleavings (e.g., 9.86M states at depth 39). | Anything abstracted out of the spec (shared storage, late packets from closed sockets, room restarts, multi-chunk rejections); scale bugs beyond small bounds (`N=3`); **vacuous invariants** that can never fail. | Pair every TLC invariant with a **negative-control mutation suite** (inject real bugs and verify TLC catches every one). Explicitly document model bounds. Add hostile environment actions from day 1. |
| **Model-Based Testing (MBT)** | Checking that real TypeScript state machines match the Quint specification across hundreds of randomized interleaved traces. | Bugs skipped by a driver that mocks/reimplements client logic; bugs hidden by lossy observers (e.g., comparing character `Set`s hides duplicated text); low trace counts (we hit a real bug at trace 65 of 400). | Drive the **actual** public client/server classes; observe exact outputs, not projections; run `>= 400` traces; wire **every** MBT suite into `verify:all` so spec and code cannot drift. |
| **Differential & Chaos Fuzzing** | Catching bugs in unproved optimizations, wire/compression encodings, and **user-intent semantics** where internal consistency still holds. | Real browser DOM/React/WebSocket quirks and persistence quota errors. | Always fuzz against a **naive reference oracle** checking *expected output*, not just consistency (`treesEqual`). Our chaos fuzzer caught a real `max(counter)` DVV gap bug in 5 ms, and a 10k-history oracle caught 472 subtle redo reorderings that satisfied convergence. |
| **Real-Runtime Adversarial E2E** | Everything mocks omit: Chromium DOM/IME/React StrictMode/batching (`flushSync`), real WebSocket close codes, `localStorage`/`sessionStorage` quotas, SQLite write limits, and real worker restarts. | Combinatorial protocol depth (too slow for millions of states). | Keep thin adapters; turn every real-world repro into a permanent automated Chromium + real-backend regression test. |

### Three Subtle Tooling Traps We Learned the Hard Way

1. **Vacuous invariants feel identical to proved safety.**
   An invariant in Chorus checked whether `unsent` overlapped `serverOps`, when `unsent` was defined by excluding `serverOps`—so mutating the model to commit unauthorized viewer edits still passed 1,000 traces. **Never trust a green Quint invariant without a mutation test that breaks it.**
2. **Convergence (or cache consistency) is not correctness.**
   Both `cdog at apple` (lossy diff) and `ba` instead of `ab` (stale redo anchor) passed every convergence check (`treesEqual == true`). Internal consistency proofs must always be paired with **end-to-end user-intent specifications** (what output the user should actually see).
3. **Solver portability matters.**
   Proofs that verified in `< 1 s` locally on Homebrew Z3 4.16.0 timed out on CI's bundled Z3 4.12.1 inside Dafny 4.11.0. Pinning `--solver-path` in CI, decoupling sequence-splicing helpers, and running CI on draft PRs early avoids late verification surprises.

---

## 3. Six Architectural Principles for Future Verified Systems

### Principle 1: Delete state machines by delegating to proved algebra
Our worst pre-`v0.2` bug factory was ~600 lines of unverified sync machinery: server-assigned replica IDs, provisional ID remapping, `previousReplicaId` fencing, resume tokens, and browser Web Locks. Every fix created a new edge case.

Replacing that entire layer with **immutable 52-bit CSPRNG client IDs** delegated reconnect deduplication, half-open sockets, and cloned tabs directly to Dafny's already-proved `ApplyOpIdempotent` and `ExportDeltaConverges`. Entire classes of bugs vanished by construction.

**Takeaway:** Whenever glue code accumulates locks, fencing tokens, remapping tables, or coordination flags, pause and ask: *Can a stronger algebraic invariant in the verified core eliminate this state machine altogether?*

### Principle 2: Choose canonical representations in LemmaScript, then prove fast paths equal
Storing Fugue nodes in an immutable, `idLess`-sorted array made Commutativity, Idempotence, and Strong Eventual Consistency reduce to literal sequence equality (`==`) in Dafny instead of isomorphism proofs. When that recursive representation proved too slow and blew the JS stack at ~4,000 nodes, we didn't abandon the clean model—we kept it as the specification and proved an **iterative indexed traversal** equal to it in Dafny (`traverseTreeWithIndex == traverseTree`).

**Takeaway:** Separate *clarity of specification* from *runtime data structure* via **refinement proofs** (in Dafny when feasible, or strict differential fuzzing against the verified scalar path when using mutable JS `Map`/index caches).

### Principle 3: Make the UI-to-core translator a pure, specified library component
Never let ad-hoc React or DOM event handlers synthesize core operations directly. Putting a pure planner (`planTextEdit(prev, next, hint?)`) inside the library with two explicit properties—(1) *soundness*: applying the plan reproduces the target state, and (2) *intent fidelity*: whenever a valid UI hint is provided, the edit lands at that exact location—eliminated a subtle class of semantic bugs across *both* downstream apps at once.

### Principle 4: Enforce a clean 3-tier split—and don't leave multi-channel glue ad-hoc
Both multi-channel glue layers we patched informally (CoCount's `BroadcastChannel + WebSocket` deferral and Chorus's `UserIndex HTTP + WS + NoteRoom` revocation) took **four adversarial rounds** to stabilize, because fixing one timing interleaving exposed another. Meanwhile, `SyncClient`/`SyncRoom`—designed as a pure event-driven state machine backed by Quint/TLC—stabilized rapidly.

Structure future projects into three strict tiers:
1. **Tier 1 — Pure Verified Core (LemmaScript → Dafny):** Data structures, algebraic laws, refinement to iterative/stack-safe algorithms, and exact input-planning logic.
2. **Tier 2 — Pure Protocol / Session Reducer (Quint + `lemmascript-quint` TLC + Mutants + MBT):** All multi-step state transitions (sync, retries, async scheduling, cross-tab coordination, undo/redo stacks, revocation/offline queues) written as a **pure reducer returning effects as data**, with zero inline DOM/network/storage side effects.
3. **Tier 3 — Razor-Thin Runtime Adapters (Chromium + Real-Backend E2E):** React hooks, DOM listeners, WebSocket transport, IndexedDB/`localStorage`, SQLite Workers. No protocol decisions live here—only translating host events into Tier 2 actions and executing returned effects.

*Sub-rule:* Don't ship `/react` or `/browser` wrappers as part of `v0.1`/`v0.2` until their headless session reducer has a Quint/TLC spec.

### Principle 5: Model hostile environments in Quint from day 1
Every realistic client-server or multi-tab Quint spec should include hostile environment actions up front instead of bolting them on after bugs appear:
- Late/duplicate deliveries from half-open or closed channels
- Dual-channel reordering (e.g., HTTP vs. WebSocket, `BroadcastChannel` vs. WebSocket, worker response vs. newer user edit)
- Async persistence failures mid-flight (and concurrent handshakes while a write is queued)
- Process/server restarts where only persisted state survives
- Multi-step rejections, cancellations, and storage quota failures

### Principle 6: Propagate limits end-to-end and fail closed on persistence/migration
- Keep size/depth/rate caps in one shared config propagated across client preflight, wire parsers, server validation, and storage (avoiding silent cliffs like a 50k parser limit under a 250k room cap).
- Resist general multi-message transactions when single-message atomicity + preflight covers the common case cleanly; state explicit limits for oversized inputs.
- Never catch a storage or migration failure and silently fall back to an empty writable state. Validate and check semantic compatibility *before* writing migrated rows or deleting legacy data.

---

## 4. Applying This Playbook: An Incremental Computing Framework for Spreadsheet-Like Apps

To make these lessons concrete, here is how we would architect and verify a **LemmaScript + Quint incremental computing framework** (in the family of Salsa / Adapton / Jane Street Incremental) powering spreadsheet-like web apps—avoiding every trap we hit with Fugue.

### 4.1 Tier 1 — What to Prove in LemmaScript (Dafny)

Just like Fugue's canonical sorted array gave Dafny huge leverage, design the incremental dependency graph with a clean canonical pure model first, then prove the fast incremental engine refines it.

1. **The Master Theorem — From-Scratch Equivalence (the spreadsheet analog of SEC):**
   - Define a tiny, obviously correct, unoptimized `evaluateFromScratch(inputs, formulas)` reference semantics.
   - Prove that for *any* sequence of input mutations, formula edits, memo cache hits, early cutoffs, and dynamic dependency rewirings:
     $$\forall c \in \text{cleanCells},\quad \text{incrementalValue}(c) = \text{evaluateFromScratch}(c)$$
   - This guarantees **user intent**, not merely internal graph consistency.
2. **Sound & Complete Cycle Detection and Recovery:**
   - Dynamic formulas (`=IF(A1>0, B1, C1)`, `=INDIRECT(...)`) can form and break cycles at runtime.
   - Prove that evaluation always terminates on arbitrary directed graphs, marks every node on or reachable from a cycle with `#CYCLE!` (never infinite-looping or returning stale pre-cycle values), and cleanly recovers when an edit breaks the cycle.
3. **Dirty Propagation, Topological Order, and Early Cutoff (Backdating):**
   - Prove **no stale reads**: a dirty node is never evaluated while any of its active dependencies are still dirty.
   - Prove **early-cutoff soundness**: when a recomputed cell produces the same value as before, skipping downstream recomputation preserves from-scratch equivalence.
   - **Watch JS edge cases inside the proof/spec from day 1:** Specify exact value equality (`Object.is`-style: `NaN == NaN` so `#NUM!`/`NaN` doesn't defeat early cutoff and trigger infinite churn, and `-0` vs `+0` handled intentionally!).
4. **Dynamic Dependency Cleanup (No Ghost Edges):**
   - Prove that when `=IF(A1, B1, C1)` switches branches from `B1` to `C1`, `B1` is completely unsubscribed—later edits to `B1` neither waste work nor cause false cycle errors.
5. **Iterative, Stack-Safe Evaluation Proved Equal to the Recursive Spec (Day 1!):**
   - Learning from Fugue's 3,000-char recursion stack overflow: a spreadsheet with a 10,000-row chain (`A2 = A1 + 1 ... A10000 = A9999 + 1`) will instantly blow the JS call stack on a naive recursive DFS.
   - Keep the recursive evaluator as the Dafny specification, and prove an **explicit-stack iterative topological / height-ordered evaluator** bit-for-bit equal to it right in `v0.1`.
6. **Structural Reference Rewriting Bijection (The Spreadsheet Analog of `createAnchor` ↔ `resolveAnchor`):**
   - Inserting/deleting rows or columns (`insertRow(r)`, `deleteCol(c)`) rewrites cell/range references (`A1:B10`, `$A$1`, `#REF!`).
   - Prove in LemmaScript that rewriting references preserves exact cell bindings for surviving cells and marks deleted targets deterministically.

### 4.2 Tier 2 — What to Model in Quint + `lemmascript-quint` (TLC) + Mutants + MBT

Once the pure incremental DAG engine is proved in Dafny, **bugs will immediately migrate to scheduling, async evaluation, undo/redo, and multi-user/multi-tab state.** Put a pure `SheetSession` reducer in Tier 2 and check it exhaustively with TLC:

1. **Glitch Freedom Under Batched & Async Computations:**
   - If a sheet supports async cells (`=FETCH(...)`, WebWorker offloading for heavy recalcs, or streaming data), model **epochs/generations** and in-flight worker cancellations in Quint.
   - *Key invariants:*
     - **GlitchFreedomInv:** No committed UI snapshot ever exposes two cells evaluated against different input generations (e.g., `C1 = A1 + B1` never flashes `new(A1) + old(B1)`).
     - **NoStaleWorkerCommitInv:** A slow WebWorker finishing a superseded generation can never overwrite a newer edit or mark a dirty cell clean.
     - **EventualQuiescenceInv / NoStarvedDirtyCellInv:** Once edits stop and async jobs finish or cancel, every reachable cell reaches the exact from-scratch value.
2. **Undo/Redo Over Value Edits, Formulas, and Structural Ops:**
   - Model undo/redo alongside concurrent external/async updates (avoiding our Wave 3 collaborative redo pitfalls) and verify via MBT against the real `SheetSession`.
3. **Collaborative / Local-First Spreadsheets (If Paired with Sync/CRDT):**
   - Model concurrent formula edits creating a **distributed cycle** (`Alice: A1 = B1`, `Bob: B1 = A1`), concurrent `insertRow` vs. formula edits, offline edits, and rejected batches—using immutable IDs/epochs to keep sync stateless like `fugue-lemmascript` `v0.2`.
4. **Negative-Control Mutation Suite (`mutate-sheet-protocol.mjs`) From Day 1:**
   - Inject concrete bugs into the Quint spec and confirm TLC catches every single one:
     - *M1:* Async worker commits a stale generation result.
     - *M2:* UI observes a partially propagated batch (glitch).
     - *M3:* Dynamic branch switch forgets to unsubscribe old dependency.
     - *M4:* Early cutoff skips propagation even when error/value changed.
     - *M5:* Storage failure mutates in-memory committed state anyway.

### 4.3 Tier 3 — Anticipating the Exact "Fugue Traps" in Spreadsheet Clients

Every P1/P2 boundary bug we hit in CoCount and Chorus has a direct spreadsheet twin. Guard against all of them up front:

| What Bit Us in Fugue / CoCount / Chorus | Direct Twin in a Spreadsheet Framework + App | How to Prevent It Up Front |
|---|---|---|
| Value-only `applyTextDiff` broke non-interleaving (`cdog at apple`) | Formula bar / paste / autofill UI silently mis-translating relative vs. absolute refs, locales, or partial edits | Put a pure, property-tested `planSheetEdit` / formula-rewrite planner in the library with soundness + intent-fidelity invariants. |
| React batching race (`flushSync` lost typing), StrictMode double-mount Web Lock, IME clobbering (`ni你好`) | Rapid `Tab`/`Enter` grid navigation racing with async calc worker updates; StrictMode double-subscribing reactive observers; IME composition in active cell clobbered by background recalc | Keep active cell edit draft isolated in Tier 2 reducer; defer external cell repaint while editing/composing; use explicit owner tokens instead of refcounted locks. |
| 3k recursion stack overflow, 40k quadratic caret, 150k variadic `push(...ops)` | 10,000-deep formula chain (`A1 → ... → A10000`), wide range fan-out (`SUM(A1:A100000)` creating 100k edges), bulk paste/delete of 50k cells | Prove iterative worklist in v0.1; represent range dependencies (`A1:A100000`) as interval/range nodes instead of O(cells) individual edges; ban variadic `...spread` on arbitrary-size arrays; benchmark 10k-deep + 100k-wide sheets in CI early. |
| 50k parser cap vs. 250k room cap; `localStorage` 5MB `QuotaExceededError` | Workbook formula/AST/node limits out of sync between parser, worker, and persistence; silent save failure on large workbooks | Single shared limits config propagated end-to-end; write small pending edits/deltas before large snapshots; surface persistence errors explicitly. |
| KV → SQLite migration silently dropping corrupt/conflicting data or opening empty | Workbook schema upgrades silently opening a blank sheet on a transient IndexedDB/SQLite error | Parse, validate, and dry-run into a fresh engine *before* writing new storage or deleting old snapshots; fail closed on write errors. |
| Checking `treesEqual` while user text was wrong | Testing only "no dirty nodes remain" without comparing against naive evaluation | **The Golden Oracle:** Fuzz 10,000+ random histories (edits, dynamic `IF`/`INDIRECT`, cycles, row inserts, undo/redo, worker cancellations) against a 40-line `evaluateFromScratch` oracle! |

---

## 5. A Concrete Start-Right Checklist for the Next Project

If we started an incremental computing framework tomorrow with LemmaScript and Quint, we would follow this exact sequence:

1. **Write the 40-line naive oracle first** (`evaluateFromScratch`) and state the *user-intent* correctness theorem before writing any optimization.
2. **Build the canonical pure core in LemmaScript (Dafny)** — including iterative/stack-safe algorithms proved equal to the recursive spec and explicit JS value-equality semantics (`NaN`, `-0`, errors). Pin Z3 in CI on commit #1.
3. **Design out unnecessary protocol state** before writing a spec (prefer immutable IDs, monotonic generations/epochs, and idempotent deltas over locks and mutable tokens).
4. **Specify the headless session/scheduler reducer in Quint + `lemmascript-quint` (TLC)** with hostile async/failure actions included from the start, plus a **negative-control mutation suite** proving every invariant can fail.
5. **Bind real TypeScript to Quint via MBT (`>= 400` traces, real API, exact observations)** and add **differential chaos + scale fuzzers** (deep chains, wide ranges, dynamic cycles, undo/redo) against the naive oracle.
6. **Build razor-thin UI/storage adapters** (zero protocol or scheduling logic inside React hooks) and add **real-Chromium + real-storage E2E tests** (StrictMode, IME, rapid input, worker delays, quota exhaustion, storage failures) before calling it done.
