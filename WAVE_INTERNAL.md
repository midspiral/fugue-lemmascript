# Internal Audit Log: Hardening Waves 1–3 Across Fugue, CoCount, and Chorus

An internal maintainer companion to [`RETROSPECTIVE.md`](RETROSPECTIVE.md), [`LESSONS.md`](LESSONS.md), and [`LOG.md`](LOG.md) documenting the post-`v0.2` adversarial review, hardening, and deployment cycle across three repositories:

- **`fugue-lemmascript`** (`bea68fa` → `d15299f` / `db84d97`)
- **`cocount-lemmascript`** (`dd11b05` → `7a14793`, live at `https://cocount-lemmascript.namin.workers.dev`)
- **`chorus-lemmascript`** (`41ca5a5` → `cbcb55f`, live at `https://chorus-lemmascript.namin.workers.dev`)

---

## 1. The Starting Point

When `v0.2` landed and both downstream apps migrated onto `SyncClient` + `SyncRoom` + SQLite op batches, the core proofs and protocol checks were already green: **15,292 Dafny VCs (0 axioms)**, **9.86M TLC states**, and **610 model-based traces**.

An external adversarial review then exercised both live apps in real Chromium against Cloudflare Workers and SQLite Durable Objects. Its headline verdict set the direction for the entire cycle:

- **Zero counterexamples** were found to any inspected Dafny theorem or the Fugue tree architecture.
- **Five real P1 correctness issues** (plus a clear list of storage migration, scale, and undo/redo issues) lived **immediately outside the verified core**—in the browser-to-CRDT editing adapter, cross-tab `BroadcastChannel` forwarding, wire chunking boundaries, limit propagation, and sidebar/revocation UI state.

Rather than redesigning the CRDT or introducing multi-message server transactions, we split the work into **three tightly scoped waves**, pausing after each wave for independent adversarial re-testing and deploying each wave to Cloudflare once verified.

---

## 2. The Three Waves at a Glance

| Wave | Scope | Final Commits (`fugue` / `cocount` / `chorus`) | Deployed Cloudflare Versions |
|---|---|---|---|
| **Wave 1** (incl. 1.1, 1.2, 1.3) | Selection-aware edit planning (`planTextEdit` + native `beforeinput`), atomic & persisted `BroadcastChannel` peer-batch deferral with boundary-preserving chunking, single-message replacement atomicity + `maxNodes` preflight, consistent `250k` `syncState` bounds, Chorus revocation recovery decoupled from active selection + `UserIndex` monotonic `rev` + `NoteRoom` `403`/`404` confirmation + in-memory quota fallback + per-request `Symbol` cancellation, and fitting mixed reconnect delta atomicity. | `0f31ced` / `88de540` / `a8941de` | CoCount `57aa2339…`<br>Chorus `d2f765f5…` |
| **Wave 2** (incl. follow-up) | Stack-safe loops in `FugueDoc.undo()`/`redo()` (150k chars), `O(N + K log N)` bulk `FugueDoc.resolveAnchors` (40k `SyncClient` undo **3,333 ms → 24 ms**), and crash-safe KV → SQLite migration in both apps (propagating SQLite write failures, checking `pendingCount === 0`, `parseFugueOps` validation, and `applyBatchChecked` conflict checks before deleting legacy KV). | `a701d28` / `e7e9ba8` / `e459d99` | CoCount `940cd88b…`<br>Chorus `6d110f36…` |
| **Wave 3** (incl. follow-up) | Collaborative redo preserving peer deletions (recording only visible removed characters and refreshing `inverseAnchor` on every non-empty removal), Quint `specs/sync.qnt` empty-inverse parity (`60/60` document MBT), legacy 2-node emoji undo normalization + 2-to-1 ID remapping under strict live parsing (`allowLegacySurrogate: false`), and one-time read-only pre-v5 Chorus `sessionStorage` draft recovery. | `d15299f` / `7a14793` / `cbcb55f` | CoCount `33e2df4a…`<br>Chorus `f03651d7…` |

---

## 3. Five Engineering Lessons Worth Anchoring

### 1. A verified CRDT can converge bit-for-bit to the wrong document if the editor adapter guesses edit locations

The single most instructive finding of the entire review was:

- Start with `apple`. Alice and Bob concurrently type `cat ` and `dog ` character by character at offset 0.
- Both apps merged to **`cdog at apple`**—and `FugueDoc.treesEqual` was `true` across all replicas.

The bug wasn't in Fugue. Value-only `applyTextDiff` saw `capple → caapple` and blamed the second `a` instead of the first, shifting the insertion right of the original `a` before the operation even reached the CRDT. Opposite deletions in `aa` similarly collapsed to deleting the same node, leaving `a` instead of `""`.

**What fixed it—and what bit us along the way:**
- Exporting pure `planTextEdit(prevText, nextText, hint?)` verified against **two** distinct properties: (1) applying the plan reproduces `nextText`, and (2) whenever a valid edit hint is supplied, the plan respects that exact location.
- Wiring native DOM `el.addEventListener("beforeinput", ...)` instead of React's synthetic `onBeforeInput` (which does not fire for `Backspace`/`Delete` in Chromium).
- Excluding `inputType === "historyUndo"` and `"historyRedo"` from selection inference—otherwise selecting all of `abcx` and invoking browser-native Undo treated `[0, 4]` as a full replacement and recreated characters deleted concurrently by a peer (`abc` instead of `ac`).

### 2. Every "small glue layer" outside the verified boundary is a distributed state machine in disguise

Both of the trickiest multi-round bugs lived in ~50–150 lines of seemingly mundane glue:

1. **CoCount cross-tab `BroadcastChannel` forwarding (4 rounds to converge):**
   - *Round 0:* `applyLocalPeerOps` merged peer ops without adding them to `unackedOps` or forwarding them online, so dependent edits failed parent checks once the offline tab closed.
   - *Round 1.1:* When `BroadcastChannel` beat the WebSocket carrying a parent `P`, `applyRemoteOps` applied the destructive delete of a replacement while buffering its insert as an orphan. Fixed by deferring whole batches atomically via `applyBatchChecked` + `pendingPeerBatches`.
   - *Round 1.2:* `pendingPeerBatches` lived only in memory (lost on reload before `P` arrived) and silently evicted batch #1 at 256 (cascading to lose all 257 dependent keystrokes). Fixed by persisting `pendingPeerBatches` in v5 `save()`/`load()`, calling `notify()` on defer, and removing silent eviction.
   - *Round 1.3a:* Coalescing drained batches blindly concatenated two deferred edits past `maxOpsPerMessage`, splitting an otherwise atomic replacement and committing 3,000 characters before rejection. Fixed with boundary-preserving `chunkBatchesForWire`.
   - *Round 1.3b:* Splitting a fitting mixed reconnect delta (a deferred replacement + its offline undo) at room capacity allowed the replacement to commit while undo rejected, publishing undone text. Fixed by keeping any fitting mixed reconnect delta (`<= serverMaxOpsPerMessage`) in one message while still splitting oversized deltas on edit boundaries.

2. **Chorus sidebar + revocation recovery (4 rounds to converge):**
   - *Round 0:* Sidebar auto-switch replaced `clientRef` before the user could copy their unacked draft. Fixed by persisting author-only drafts separately from note selection (`chorus_revoked_drafts_v1_<email>`).
   - *Round 1.1:* Three races appeared: (a) a delayed initial HTTP `GET /api/notes` wiped an authorized owner's offline delete; (b) revoking during `awaitingResync` called `onRejected`, which was ignored during resync and dropped text typed while resyncing; (c) revoking a non-selected note left its body in storage and dropped its draft. Fixed via `resetForRoom`, per-note sweeps, and non-authoritative initial HTTP.
   - *Round 1.2:* The *inverse* sidebar race—initial WebSocket `W1 = []` could itself be older than HTTP `[Note]`, and an immortal `pendingCreatedNotesRef` kept externally deleted new notes stuck in the sidebar. Fixed by adding a persisted monotonic `rev` to `UserIndex` (`GET /notes`, WS frames, and `POST /api/notes` `indexRev`) **and** confirming `403`/`404` against `NoteRoom` before destroying any snapshot on a sidebar diff.
   - *Round 1.3a:* When `sessionStorage` filled after 6 characters, switching `selectedId` while the async `403` confirmation was in flight overwrote `clientRef`, losing 4,900 in-memory characters. Fixed via `pendingRemovalClientsRef`, `inMemoryFallbackRef`, and freeing the removed note's storage keys before persisting `revokedDrafts`.
   - *Round 1.3b:* Revoke → delay `403` → restore → append 5 characters → revoke again allowed the stale first `403` to recover only 6/11 characters and cancel the second check. Fixed by keying `confirmingRemovalRef` with a per-request `Symbol` invalidated whenever a live sidebar list restores the note.

**Takeaway:** Whenever two async channels (`BroadcastChannel` + `WebSocket`, or `UserIndex` HTTP + WS + `NoteRoom`) mutate shared state, informal patches converge slowly. In `v0.3`, this state machine belongs in a pure reducer with its own Quint/TLC model—just like `SyncClient`/`SyncRoom`.

### 3. Limits must propagate end-to-end, and storage faults must never degrade into an empty writable room

- **Hidden limit cliffs:** CoCount raised `maxNodes` to `250,000`, but `parseSyncState` still defaulted to `50,000` deleted IDs—silently bricking every handshake after 50,001 tombstones even while every write chunk returned `ack`. Propagating `maxSyncStateEntries` from `maxNodes`/`maxOps`, advertising `maxNodes` and `maxOpsPerMessage` in `welcome`, and surfacing handshake errors explicitly closed that gap.
- **Migration safety:** Both KV → SQLite migrations had quiet data-loss traps: swallowing a transient SQLite write error opened an empty writable room whose first write shadowed the legacy KV key forever; valid JSON with a missing parent left ops in `pending` outside `getOpLog()` and deleted the KV source; partial overlaps checked only IDs (`exportDelta`) rather than content compatibility (`applyBatchChecked`) and didn't validate legacy ops against the SQLite reader's strict `parseFugueOps`.
- **Invariant now enforced in both workers:** Parse and validate (`parseFugueOps` + `pendingCount === 0` + `applyBatchChecked` conflict check) *before* writing SQLite or deleting legacy KV, and propagate every storage failure (`500` / `1011`) so the room retries instead of opening empty.

### 4. Runtime and performance assumptions outside the formal model matter in real browsers

- Variadic `allOps.push(...step.ops)` threw `RangeError` at 150,000 characters *after* mutating `this.nodes` (and `deferredWsOps.push(...msg.ops)` had the same latent hazard in CoCount).
- Calling scalar `resolveAnchor` once per op made `SyncClient.undo()` quadratic (**3,333 ms → 24 ms** at 40,000 characters once `FugueDoc.resolveAnchors` switched to a single-traversal `O(N + K log N)` prefix-sum pass for `> 32` anchors while keeping the Dafny-verified scalar path for small edits).
- Browser `WebSocket.close(1008)` throws `InvalidAccessError` in Chromium even though `1008` is valid on the Cloudflare Worker side.
- Deleting a legacy 2-node UTF-16 surrogate pair emoji and pressing Undo emitted two lone surrogates that failed strict live `SyncRoom` parsing (`allowLegacySurrogate: false`) and skipped stack/anchor remapping because `prepared.ids.length !== entry.ids.length`. Normalizing restored surrogate pairs into single valid code points with 2-to-1 ID remapping fixed both.

### 5. Check *intent* (expected text) as well as *convergence* (`treesEqual`), and keep every MBT suite in the loop

- In Wave 3, `FugueDoc.undo()` correctly stopped pushing empty redo entries when a peer had already deleted every target character—and `test:sync-mbt` stayed green, while `npm run test:mbt` (the `specs/sync.qnt` document MBT) failed on trace 39/60 because the Quint model hadn't been updated in lockstep. Running **all** MBT targets (`quint:check`, `test:mbt`, `test:sync-mbt`) on every Fugue change is now non-negotiable.
- Checking `FugueDoc.treesEqual` alone missed both `cdog at apple` (Wave 1) and **472 / 10,000** undo-all/redo-all reorderings (`b` → Bob prepends `a` → `ab` → Undo → Redo → `ba`, Wave 3) because both replicas converged cleanly to the wrong string. Checking expected strings across 10,000 seeded histories caught the stale anchor condition immediately and drove it to **0 / 10,000**.

---

## 4. Verification Growth (Before Wave 1 → After Wave 3)

| Suite | Pre-Wave 1 (`bea68fa` / `dd11b05` / `41ca5a5`) | Post-Wave 3 (`d15299f` / `7a14793` / `cbcb55f`) |
|---|---|---|
| `fugue-lemmascript` unit tests | 33 | **41** (+ 150k undo/redo, 20k redo-history fuzz, strict legacy emoji live sync, deferred batch boundaries, reconnect undo) |
| `fugue-lemmascript` Quint & MBT | 2 Quint scenarios, 60 doc MBT + 400 sync MBT | **5 Quint scenarios** (1,000 traces), **60 doc MBT** (1,740 steps), **400 sync MBT** (10,000 steps) |
| `cocount-lemmascript` unit tests | 14 | **15** (+ 6 KV migration fault-injection / conflict / malformed-op checks) |
| `cocount-lemmascript` Chromium Playwright | 5 | **13** (real Chromium: non-interleaving, opposite deletes, BC forwarding, 50,001-tombstone hello, late-parent deferral, native undo, 257 deferred keystrokes, reload-before-parent, collaborative redo) |
| `chorus-lemmascript` integration + MBT | 2 integration + 150 DO MBT | **2 integration** (+ orphan KV retention & conflicting-ID SQLite/KV preservation verified via raw DO storage inspection) + **150 DO MBT** (3,150 steps) + **1,000 Quint traces** |
| `chorus-lemmascript` Chromium Playwright | 0 | **13** (real Miniflare Worker + SQLite DOs + Chromium: non-interleaving, opposite deletes, 12k-cap replace + preflight persistence, revocation across switch/reload/resync/full-storage/delayed-403-restore, stale HTTP & inverse WS sidebar races, external delete of new note, native undo, pre-v5 `sessionStorage` recovery) |

**What made the process work:**
- **Resisting protocol complexity:** Keeping single-message replacement atomicity + client `maxNodes` preflight instead of adding multi-message server transactions kept `SyncRoom` minimal and easy to reason about.
- **Executable browser reproductions:** Every single P1/P2 finding was turned into a permanent automated regression test against real Chromium and real SQLite Durable Objects, preventing any wave from regressing an earlier fix.
- **Strict wave boundaries:** Deferring lower-priority follow-ups cleanly kept diffs small enough to audit line by line.

---

## 5. Deliberately Deferred Open Items (Post-Wave 3 / `v0.3`)

Recorded in [`LOG.md`](LOG.md) and intentionally kept outside Wave 3:

1. **Multi-run undo groups for interior peer edits:** If Alice inserts `abc` in one edit and Bob replaces `b` with `X` (`aXc`), Alice's Undo → Redo yields `acX` rather than `aXc` because one anchor cannot place two separated runs around Bob's text.
2. **Value-only fallback diff on legacy 4-node surrogate-pair emoji:** Removing opposite emoji from an old 4-node `😀😁` snapshot *without* selection hints recreates the surviving emoji under a fresh ID (`😁` instead of `""`). With selection hints or modern 1-node code points it already merges to `""`.
3. **Preserving unrecognized Chorus `version: 2` (`docJson`/`pendingEdits`) payloads:** Pre-v3 snapshots sharing the `chorus_room_v2_*` key are currently cleared on mount rather than retained until confirmed removal or sign-out.
4. **`v0.3` roadmap:**
   - Pure-reducer browser/React `EditorSession` (with its own Quint/TLC model covering `BroadcastChannel`, storage quota, IME deferral, ack-based backoff, and multi-channel sidebar ordering).
   - Compact wire/storage representation & RLE span compaction for 100k+ character documents.
   - Switching `fugue-lemmascript` package exports to compiled `dist/` ahead of npm publishing.
