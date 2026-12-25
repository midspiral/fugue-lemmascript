# Lessons from Building Verified Apps with LemmaScript & Quint

This note records what we learned from building a formally verified text CRDT library (`fugue-lemmascript`) and shipping two live collaborative web apps (`cocount-lemmascript` and `chorus-lemmascript`) on top of it—using **LemmaScript (Dafny)**, **`lemmascript-quint` (TLC)**, **Quint**, **model-based testing (MBT)**, **mutation testing**, **differential fuzzing**, and **real-browser E2E testing**.

One recurring pattern explained almost every hard bug we hit: **information loss at abstraction boundaries—two semantically different histories becoming indistinguishable to the next layer.** Once an upstream layer discards a distinction, no verification inside the downstream layer can recover it.

---

## 1. Converging Perfectly to `cdog at apple`

Start with `apple`. Alice types `cat ` at the start, character by character. Concurrently, Bob types `dog ` at the start.

Both live apps were backed by a Dafny-verified Fugue CRDT (15,292 verification conditions, 0 axioms), including a mechanized non-interleaving theorem proving that concurrent insertions at the same position do not interleave. Yet in Chromium against real Cloudflare Workers and SQLite Durable Objects, both apps merged to:

```text
cdog at apple
```

Every replica agreed. `FugueDoc.treesEqual` was `true`. No Dafny theorem failed.

The fault lived in the editor adapter (`applyTextDiff`), which saw only `(prevText, nextText)` and ran a longest-prefix diff. When Alice typed the second `a` (`capple` → `caapple`), the diff could not tell whether she had inserted the new `a` *before* `apple`'s `a` or *after* it—so it placed the edit to the right of `apple`'s `a`, splitting her word before the operation ever reached Fugue. Deleting opposite characters in `aa` broke the same way: both peers deleted the second node, leaving `a` instead of `""`.

We fixed both apps by capturing the selection before the edit and using it only when it explained the resulting text. The verified core remained unchanged.

That incident sums up what roughly eight rounds of adversarial external review showed us:

- **What happened empirically:** No counterexample was found to any inspected Dafny theorem in the Fugue core; every serious failure we uncovered—scrambled concurrent edits, lost or doubled text, note-to-note leaks, bricked rooms, migration data loss, and auth bypasses—lived outside that verified core (in input translation, multi-channel async glue, runtime limits, storage migrations, or unmodeled protocol edges).
- **What verification actually gave us:** Going from one project to "verification eliminates bugs inside the boundary" overreaches the evidence. The concrete, undeniable benefit we experienced is narrower and still huge: **verification made it possible to pinpoint precisely which assumption failed.** When `cdog at apple` appeared, we did not have to suspect Fugue's tree ordering; the non-interleaving proof pointed straight to the translator feeding operations into Fugue. Earlier, when documents diverged (`hello` vs. `BOBlo`), `PairwiseCompatible` pointed straight to replica-ID reuse rather than the merge algorithm.

---

## 2. Information Loss at Boundaries: Six Examples

Across all three repositories—and inside our own models and tests—we ran into that exact boundary collapse six separate times:

1. **UI → Core translation:** Passing only `(prevText, nextText)` collapsed "insert `a` before `apple`" and "insert `a` after `a` in `apple`" into the same diff (`cdog at apple`). Later, inferring edit targets from the DOM selection during browser-native `historyUndo` collapsed a history revert of `abcx` into a full-selection replacement, resurrecting a character a peer had deleted.
2. **Core → Undo/Redo history:** When Alice typed `b`, Bob prepended `a` (`ab`), and Alice ran Undo then Redo, keeping the original pre-delete anchor collapsed "placed before Bob's `a`" and "placed after Bob's `a`" onto the wrong side, yielding `ba` instead of `ab` while both replicas converged cleanly.
3. **Core → Sync summaries & identity:** Summarizing a peer's integrated ops with `max(counter)` collapsed `{1, 2, 3, 4, 5}` and `{5}` into the same vector `5`, permanently stranding `1..4`. Reusing default or cloned-tab replica IDs collapsed distinct operations onto the same `(replica, counter)` ID. Omitting `roomId` let an offline draft from note 1 look identical to a draft for note 2.
4. **Runtime → MBT observer:** Projecting rendered text to a `Set` of characters collapsed `hi there` and `hi there there` into the same observation, so MBT passed while cloned tabs doubled text. Tracking `connected` in the test driver instead of observing the real client hid pre-`welcome` edits.
5. **Dual async channels → Client state:** Without a monotonic `UserIndex` revision or `NoteRoom` `403`/`404` confirmation, a stale HTTP or initial WebSocket sidebar snapshot looked indistinguishable from genuine access revocation, discarding an authorized user's offline edits.
6. **Storage → Recovery:** Swallowing a transient SQLite failure during KV → SQLite migration made "fresh empty room" and "temporarily unreadable legacy room" indistinguishable—so the next edit silently shadowed the original note.

This kept forcing us to separate two independent verification obligations:
- **Boundary translation:** User actions, host events, and persisted schemas map into the core's representation without collapsing distinct intents or states.
- **Core evaluation & coordination:** Given those operations, the core algorithm and stateful protocol compute, persist, and synchronize results soundly.

Proving the second obligation in Dafny or Quint never checked the first.

---

## 3. Practical Lessons Across the Stack

### LemmaScript (Dafny)
- **Canonical models make proofs tractable; prove fast paths equal to them.** Storing Fugue nodes in an `idLess`-sorted array turned Commutativity and Strong Eventual Consistency into literal sequence equality (`==`). When recursive traversal blew the JS call stack around 3,000–4,000 characters, keeping the recursive spec and proving an iterative indexed traversal equal to it (`traverseTreeWithIndex == traverseTree`) fixed the cliff without giving up the clean proof.
- **Know what Dafny does not model.** It does not model JS call-stack depth, wall-clock complexity (calling proved `resolveAnchor` in a loop made 40k-character undo take 3.3 s), JS runtime quirks (`arr.push(...ops)` throwing `RangeError` at 150k ops, UTF-16 surrogate pairs), or solver version drift (proofs passing in `< 1 s` on Z3 4.16.0 timed out on CI's bundled Z3 4.12.1 until we pinned `--solver-path` and decoupled splicing helpers with `{:fuel 0, 0}`). Any unproved JS fast path (such as a `Map`-indexed batch path for `> 32` ops) requires differential testing back to the verified path.

### Shrinking Stateful Protocols Before Modeling Them
- Our most fragile pre-`v0.2` code was ~600 lines of unverified coordination machinery: server-assigned replica IDs, provisional ID remapping, fencing tokens, resume tokens, and browser Web Locks.
- Switching to **immutable 52-bit CSPRNG client `replicaId`s** removed that coordination machinery by delegating reconnect deduplication to Dafny's proved `ApplyOpIdempotent` and `ExportDeltaConverges`. `SyncRoom` remains stateful (persisted op log / DVV state, active sessions, RBAC, capacity caps, room identity/epoch, and a serialized `persistBatch` queue), but removing unnecessary client-ID coordination made the remaining protocol small enough to model check exhaustively.

### Quint, `lemmascript-quint` (TLC), and Mutation Testing
- **Multi-channel glue resists informal patching.** Both CoCount's `BroadcastChannel` + `WebSocket` deferral and Chorus's `UserIndex` HTTP + `WebSocket` + `NoteRoom` revocation took four adversarial rounds to stabilize, whereas `SyncClient`/`SyncRoom`—modeled in Quint and checked exhaustively with TLC—stabilized far faster.
- **Model hostile behavior and state bounds explicitly.** TLC missed half-open socket packets, room restarts, shared storage, and multi-chunk rejections only while they were absent from `specs/sync_protocol.qnt`. Once modeled, TLC caught them in seconds. Document the finite bounds (e.g., 3 clients, 2 edits) so bounded checks are never confused with scale guarantees.
- **Separate safety from liveness.** Plain TLC invariants check safety ("no bad state is reachable"). Properties like eventual delivery or quiescence are liveness properties that require explicit fairness/progress assumptions and temporal checks.
- **Check invariants individually for vacuity.** An early Chorus invariant (`NoUnauthorizedCommitInv`) could never fail by construction. Our mutation script (`scripts/mutate-protocol.mjs`) catches injected bugs against the *conjunction* `ProtocolSafetyInv`, which proves the conjunction detects those mutants—but does not by itself prove every individual conjunct is non-vacuous. Checking each invariant individually against a targeted mutant closes that gap.

### MBT, Fuzzing, and Real-Runtime E2E
- **Keep MBT observers faithful and scale trace budgets empirically.** Drive the real public APIs, observe exact outputs (not character `Set`s), and run *every* MBT suite on every change (in Wave 3, `test:sync-mbt` stayed green while `test:mbt` caught Quint model drift on trace 39/60). Our 20-trace suite missed a real cloned-tab bug that showed up at trace 65 of 400—trace counts are an empirical budget to tune to the state space, not a universal constant.
- **Fuzz intent, not just consistency.** Differential chaos fuzzing caught the `max(counter)` DVV gap bug in 5 ms, and checking 10,000 seeded undo/redo histories against expected text caught 472 reorderings that still satisfied `treesEqual`.
- **Test thin UI and storage adapters in the real runtime.** Real Chromium against real Workers and SQLite caught bugs no mock or formal model represented: React batching races (`flushSync`), StrictMode double-mounts, synthetic `onBeforeInput` skipping `Backspace`/`Delete`, IME clobbering (`ni你好`), `WebSocket.close(1008)` throwing `InvalidAccessError`, `sessionStorage` 5 MB `QuotaExceededError`, mismatched `50k` parser vs. `250k` room limits, and KV → SQLite migration failures. Propagating limits from one config and failing closed on storage/migration errors prevented the worst silent-data-loss paths.

---

## 4. What to Carry Into the Next Project

Before writing the next LemmaScript + Quint library and its clients, four concrete habits from this project are worth keeping:

1. **Audit every abstraction boundary for information loss**—whether UI-to-core translation, wire summaries, undo anchors, test observers, dual async channels, or storage error handling.
2. **Treat boundary translation and core evaluation as separate checks**—do not expect proofs of internal consistency or equivalence to catch a translator that already misencoded the user's action.
3. **Eliminate avoidable coordination state first, then model the remaining stateful core (including hostile channels)**—and validate each safety invariant individually so vacuous invariants cannot hide in a conjunction.
4. **Keep browser, React, and storage adapters thin and test them against the real runtime early**, alongside stack-depth and large-input checks that Dafny and bounded TLC do not cover.
