# `fugue-lemmascript` Integration & Issue Log

Running log of real-world integration issues, API friction, and design lessons discovered while migrating downstream apps (`cocount-lemmascript`, `chorus-lemmascript`) onto `fugue-lemmascript` `v0.2`—used to harden `main` and inform the `v0.3` pure-reducer browser/React layer.

---

## 2026-12-24 — Migrating `cocount-lemmascript` onto `v0.2` (`SyncClient` + `SyncRoom`)

### 1. `globalThis.crypto` TypeScript error under `@cloudflare/workers-types` + silent `Math.random()` fallback — **DONE (`4e4a8a7`, `10ac6f5`)**
- **Symptom:** `tsc -p tsconfig.worker.json --noEmit` in `cocount-lemmascript` (`"lib": ["ES2022"], "types": ["@cloudflare/workers-types"]`, without `DOM` or `@types/node`) failed with 6× `TS2339: Property 'crypto' does not exist on type 'typeof globalThis'` in `node_modules/fugue-lemmascript/src/sync.ts`. Separately, `generateReplicaId()` silently fell back to non-cryptographic `Math.random()` if Web Crypto was absent.
- **Root cause:** Because `fugue-lemmascript` currently exports `.ts` source directly (`"default": "./src/index.ts"`), TypeScript's `skipLibCheck` does not skip imported `.ts` files, and `@cloudflare/workers-types` declares `crypto` as a bare global rather than on `typeof globalThis`.
- **What was done:**
  - Narrow structural `getWebCrypto()` accessor in `src/sync.ts` (`4e4a8a7`).
  - Removed the silent `Math.random()` fallback in `generateReplicaId()`: now throws if `crypto.getRandomValues` is unavailable, while explicit `replicaId` options still work in runtimes without Web Crypto (`10ac6f5`, unit-tested).
  - Added `tsconfig.portable.json` (`"lib": ["ES2022"], "types": []`) and wired `npm run typecheck:portable` into `npm run typecheck` / `npm run build` / CI so source exports can never assume `DOM`, `@types/node`, or `@cloudflare/workers-types` globals (`10ac6f5`).
- **Remaining (when publishing to npm):** Switch `"."` export to compiled `./dist/index.js` + `./dist/index.d.ts` before publishing to npm so consumers never compile raw `.ts` internals at all.

### 2. `SyncClient.onRemoteOps()` connected guard vs. offline `BroadcastChannel` sync — **DONE (`10ac6f5`, `cocount@dd11b05`)**
- **Symptom:** `SyncClient.onRemoteOps()` returns `{ applied: 0 }` unless `this.connected === true` (the right guard for unverified WebSocket broadcasts before `welcome` or after a room mismatch). However, `cocount` also syncs multiple tabs of the same room **offline** over `BroadcastChannel` while disconnected, which initially forced a workaround calling `sync.getDoc().applyRemoteOps()` + manual `persist()` behind `SyncClient`'s back.
- **What was done:**
  - Added `SyncClient.applyLocalPeerOps(roomId, ops)` in `src/sync.ts` (`10ac6f5`): asserts `roomId === this.roomId` (throws on mismatch), works offline and online, fires `subscribe()` uniformly, and preserves `unackedOps` (never mistaking a local tab broadcast for durable server persistence). Unit-tested in `test/sync.test.ts`.
  - Removed the workaround in `cocount-lemmascript/src/sync.ts` (`dd11b05`), calling `this.sync.applyLocalPeerOps(this.roomId, ops)` directly.

### 3. Cloudflare Durable Object hibernation wakeup & `SyncRoom` session registration — **DONE (`10ac6f5`)**
- **Symptom:** When a Cloudflare Durable Object wakes from hibernation on an existing WebSocket's `webSocketMessage`, `this.room` is recreated from SQLite with an empty `sessions` map, and the already-connected client sends `ops` directly without a new `hello`. Without re-registering `sid`, `room.handleOpsAsync()` returns `"unknown session"` (`shouldCloseSocket: true`), forcing an unnecessary reconnect after every hibernation.
- **What was done:**
  - Documented `SyncRoom.connect(sessionId, meta?)` explicitly as idempotent in `src/sync.ts` JSDoc, added a hibernation-wakeup regression test in `test/sync.test.ts`, and documented the `serializeAttachment` / `deserializeAttachment` + `ctx.getWebSockets()` DO recipe in `README.md` (`10ac6f5`).

### 4. Reconnect backoff must reset on `ack` (not `welcome`) when edits are pending — **DEFERRED TO `v0.3` (browser/WS layer)**
- **Symptom:** During a persistent server storage outage, `hello` → `welcome` (read-only) succeeds, then sending pending `ops` fails `persistBatch` and triggers `1011` close. Resetting reconnect backoff in `welcome` would retry at the minimum delay forever instead of backing off.
- **Pattern in `cocount`:** Reset `reconnectDelayMs` and clear transient save-error banners on `welcome` **only** when `res.chunks.length === 0`; when ops are sent, reset backoff and clear the error banner only on `ack`.
- **Planned for `v0.3`:** Encode this rule directly into the `v0.3` pure `EditorSession` reducer and its Quint/TLC spec.

### 5. IME composition deferral must cover `welcome`, WS `ops`, `BroadcastChannel` ops, and `rejected` — **DEFERRED TO `v0.3` (browser/React layer)**
- **Symptom:** Any synchronous `flushSync` DOM update triggered mid-IME composition (`compositionstart`..`compositionend`) breaks CJK / mobile preedit text (e.g., leaving `ni你好`).
- **Pattern in `cocount`:** Buffer all four remote message paths (`deferredWelcome`, `deferredWsOps`, `deferredBcOps`, `deferredRejects`) while `composing === true`, render local `composingText` without mutating `SyncClient`, and on `compositionend` commit `applyText(finalValue)` followed immediately by `setComposing(false)` to flush buffered remote state with `CursorAnchor` + `flushSync`.
- **Planned for `v0.3`:** Model `composing` deferral as a first-class state in the `v0.3` pure `EditorSession` reducer.

### 6. Default `SyncRoom` limits (`maxNodes: 50_000`) vs. large-doc apps — **APP CONFIG NOTE (NO LIB CHANGE NEEDED)**
- **Observation:** `cocount` supports 80,000+ character rooms, which would hit `SyncRoom`'s default `maxNodes: 50_000`. Explicitly passing `maxNodes: 250_000` and `maxOpsPerMessage: 4_000` in shared `COCOUNT_ROOM_OPTIONS` (and using `chunkOps(ops, 2_000)` for SQLite batch rows) avoids cap regressions.

### 7. Upgrading legacy app snapshots (`FugueDoc.save()` → `SyncClient.save()`) — **APP MIGRATION NOTE (NO LIB CHANGE NEEDED)**
- **Observation:** `SyncClient.load()` intentionally stays strictly v5-only with required `roomId`. Existing deployed apps with legacy v1 `FugueDoc.save()` snapshots in `localStorage` should provide a small app-level fallback (`FugueDoc.load(saved, 1)` → `new SyncClient({ roomId, committedOps: [], unsyncedOps: legacy.getOpLog() })`) so users' offline drafts survive the upgrade.

---

## 2026-12-25 — Migrating `chorus-lemmascript` onto `v0.2` (`SyncClient` + `SyncRoom`)

### 8. Persisting `(replicaId, ownerId)` bindings atomically with op batches — **DONE (`c56f57f`)**
- **Symptom:** Multi-user apps using `SyncRoom`'s `getOwnerId` spoofing guard need to persist newly bound `(replicaId, ownerId)` pairs to SQLite **inside the same atomic transaction** as the op batch in `handleOpsAsync(..., persistBatch)`. Previously `persistBatch` only received `newlyApplied: FugueOp[]`, so apps either had to re-derive owner bindings from ops + session metadata themselves or persist them in a separate non-atomic write.
- **What was done:**
  - Exported `PersistBatchMeta = { newReplicaOwners: Array<[number, string]> }` in `src/sync.ts` and passed `{ newReplicaOwners }` as the optional second argument to `persistBatch(newlyApplied, meta)` (containing only strictly new `replicaId` bindings not already present in `replicaOwners`). Existing 1-arg `persistBatch(ops)` callbacks stay 100% compatible (`c56f57f`, unit-tested in `test/sync.test.ts`).

### 9. Strict `parseCursorAnchor` validator & descriptive oversized-batch rejection reason — **DONE (`bea68fa`)**
- **Symptom:** Apps broadcasting collaborative `CursorAnchor` presence had to hand-roll anchor validation (old `chorus` accidentally allowed invalid `{ replica: 0, counter: 5 }` IDs), and `SyncRoom` returned generic `"invalid ops payload"` when `rawOps.length > maxOpsPerMessage` (or silently dropped oversized batches if a server gated on `parseClientMessage` before calling `handleOpsAsync`).
- **What was done:**
  - Exported `parseCursorAnchor(raw)` in `src/validate.ts` (enforcing `parseFugueId(id, { allowRoot: true })` and `bias === "left" | "right"`).
  - Updated `SyncRoom.validateOpsForSession` to check `Array.isArray(rawOps) && rawOps.length > this.maxOpsPerMessage` before `parseFugueOps`, returning `"batch size limit (<N> ops) exceeded"`.
  - Pattern for servers: dispatch `parsed.type === "ops"` directly to `room.handleOpsAsync(sid, parsed.ops, persistBatch)` so oversized or invalid batches always produce structured `{ type: "rejected" }` responses rather than silent drops.

### 10. Wire/storage footprint of 52-bit replica IDs & `rejected.fullOps` on large documents — **NOTE FOR `v0.3` / FUTURE**
- **Observation:** With 16-digit 52-bit `replicaId` values, a JSON-serialized `FugueOp` is ~115 bytes. At Chorus's `12,000`-node cap, `SyncClient.save()` and `rejected.fullOps` are ~1.38 MB (comfortable inside browser 5 MB `sessionStorage`/`localStorage` and WebSocket frames). At `50,000`+ nodes, however, a single `rejected.fullOps` frame reaches ~5.75 MB (exceeding typical WebSocket frame limits and browser storage quotas).
- **Future improvement:** Consider compact tuple/delta encoding for `save()` / `welcome` / `rejected`, or allowing `rejected` to trigger a chunked `welcome` resync without inlining `fullOps` in one frame.

### 11. Migration outcome (`chorus-lemmascript`) — **ZERO WORKAROUNDS**
- **Result:** Deleted all 575 lines of hand-rolled `src/roomClient.ts` (provisional IDs, op remapping, custom undo stack), ~65 lines of Web Locks (`navigator.locks`) in `src/App.tsx`, and ~150 lines of duplicate op/DVV/causal validators in `worker/index.ts`. `NoteRoom` now stores SQLite `fugue_batches` (no `AUTOINCREMENT`) + `replica_owners` atomically in `transactionSync`, seamlessly migrates legacy KV `"doc"` notes, and passes 400-trace / 8,400-step real-DO MBT + all Miniflare integration tests with zero workarounds.

---

## 2026-12-25 — External Review Wave 1 (5 P1 Fixes: `fugue@927a6f2`, `cocount@78851e4`, `chorus@a2de3a7`)

### 12. Selection-aware editing adapter (`planTextEdit` / `applyTextEdit`) — **DONE (`927a6f2`, `78851e4`, `a2de3a7`)**
- **Symptom:** Value-only `applyTextDiff` shifted ambiguous edits into identical neighboring characters (`apple` + concurrent `cat ` & `dog ` → `cdog at apple`; `aa` deleting opposite characters → `a`), defeating Fugue's proved non-interleaving before ops even reached the CRDT.
- **What was done:** Exported pure `planTextEdit(prevText, nextText, hint?)`, `applyTextEdit(doc, nextText, hint?)`, and `SyncClient.applyTextEdit(nextText, hint?)` verified against two explicit properties (soundness + valid-hint location faithfulness) with automatic fallback to `applyTextDiff`. Wired native `beforeinput` + selection tracking into both CoCount and Chorus with real Chromium E2E tests.

### 13. Online forwarding of unconfirmed `BroadcastChannel` peer ops (`applyLocalPeerOps`) — **DONE (`927a6f2`, `78851e4`)**
- **Symptom:** `SyncClient.applyLocalPeerOps` integrated peer ops without adding them to `unackedOps` or returning outbound `chunks`, so an online tab appended dependent edits before the peer's op reached the server and lost the closed offline tab's edit on rejection.
- **What was done:** `applyLocalPeerOps` now records newly integrated peer ops in exact causal order (`getOpLogSlice`) into `unackedOps` and returns `{ applied, opsToSend, chunks }` so CoCount online tabs forward peer ops immediately before dependent writes (verified in Chromium).

### 14. Single-message replacement atomicity & insert-first `replace` — **DONE (`927a6f2`, `78851e4`, `a2de3a7`)**
- **Symptom:** Splitting a 1,001-op replacement at `maxNodes` (`1,000` deletes + `1` insert) across two 1,000-op chunks let the deletes commit before the insert rejected.
- **What was done:** `SyncRoom` advertises `maxNodes` and `maxOpsPerMessage` in `welcome`; `SyncClient` preserves mixed insert+delete replacements in a single message (live and on reconnect) whenever `ops.length <= maxOpsPerMessage`; `FugueDoc.replace` emits inserts before deletes for oversized replacements paired with client ack-paced chunking and deterministic `maxNodes` preflight in Chorus.

### 15. Consistent `maxSyncStateEntries` & `SyncClient.load` op limits — **DONE (`927a6f2`, `78851e4`)**
- **Symptom:** `parseSyncState` defaulted to `50_000` entries even when `SyncRoom` allowed `250_000` nodes (bricking handshake after 50,001 deleted IDs), and `SyncClient.load` capped at `200_000` ops.
- **What was done:** Propagated `maxSyncStateEntries` through `parseClientMessage`, `parseServerMessage`, and `SyncRoom.handleHello` (scaling with `maxNodes`/`maxOps`), raised `SyncClient.load`'s default `maxOps` to `1_000_000`, surfaced failed handshakes explicitly in CoCount, and verified 50,001-tombstone join & reload in Chromium.

### 16. Chorus revocation draft recovery decoupled from active note — **DONE (`a2de3a7`)**
- **Symptom:** Sidebar auto-selection after member revocation replaced `clientRef` and wiped the author's unacknowledged recovery banner.
- **What was done:** Stored revoked-note author drafts separately in per-user `sessionStorage` (`chorus_revoked_drafts_v1_<email>`, never retaining the revoked note body), rescued from both `NoteRoom` `revoked` and `UserIndex` sidebar removal regardless of WS arrival order, and verified in Chromium across sidebar switch and reload.
- **Queued for Wave 2 / Wave 3 (intentionally deferred out of Wave 1 / Wave 1.1):**
  - Wave 2: CoCount & Chorus KV migration data-loss hazards; 150k-char undo `RangeError` (`allOps.push(...step.ops)` → loop).
  - Wave 3: Collaborative redo (`ab`, B deletes `b`) & legacy 2-node emoji undo remapping; optional old Chorus `sessionStorage` upgrade recovery; realistic large-doc capacity & compact wire/storage representation.

---

## 2026-12-25 — External Review Wave 1.1 (3 Blocking + 5 Nonblocking Follow-ups: `fugue@6891e6b`, `cocount@9745c13`, `chorus@e81edb8`)

### 17. Atomic late-parent peer batch deferral (`applyLocalPeerOps` / `onRemoteOps` / `onWelcome`) — **DONE (`6891e6b`, `9745c13`)**
- **Symptom:** When CoCount `BroadcastChannel` beat WebSocket carrying an insertion's parent (`PX`, Tab A replaces `X` → `A` and closes, Tab B receives `[insert A, delete X]` before `P`), `applyRemoteOps` applied the delete while buffering the insert as an orphan, so Tab B forwarded only the destructive delete before appending `B` (`P` instead of `PAB`).
- **What was done:** `SyncClient.applyLocalPeerOps` now validates and integrates each peer batch atomically via `applyBatchChecked`, deferring the whole batch in `pendingPeerBatches` when any parent is missing. `onRemoteOps` (returning `peerOpsToSend` / `peerChunks`), `onWelcome` (before `exportDelta`), and subsequent `applyLocalPeerOps` drain ready peer batches in causal order. CoCount preserves per-batch boundaries across IME deferral (`deferredBcOps: FugueOp[][]`) and relays `peerChunks` immediately on `onRemoteOps` (verified in Chromium Test 9 → `PAB`).

### 18. Chorus sidebar & revocation recovery races — **DONE (`e81edb8`)**
- **Symptom:** Three races remained in `chorus-lemmascript/src/App.tsx`: (a) a delayed initial HTTP `GET /api/notes` arriving after live `UserIndex` WS updates wiped an authorized owner's offline deletion; (b) revoking access while `awaitingResync === true` called `onRejected` (ignored during resync), losing text typed during resync (`SECOND`); (c) revoking access after switching to another note failed to rescue the removed note's draft or clear its stored snapshot.
- **What was done:** Marked initial HTTP `/api/notes` non-authoritative and ignored it once any live `UserIndex` WS frame arrives; tracked `knownLiveNotesRef` + `pendingCreatedNotesRef` and unified removal handling through `rescueAndClearRemovedNote(noteId)` using `rc.resetForRoom(noteId)` across `handleRevoked`, `deleted`, and every note removed in authoritative `UserIndex` pushes (plus sweeping stranded `sessionStorage` keys). Verified all three races in real-Miniflare Chromium Playwright Tests 5–7.

### 19. Native browser Undo/Redo selection-inference exclusion — **DONE (`6891e6b`, `9745c13`, `e81edb8`)**
- **Symptom:** Selecting all of `abcx` and invoking native browser Undo (`inputType: "historyUndo"`) while a peer deleted `b` treated the selection `[0, 4]` as the replacement target, recreating `a`, `b`, `c` under fresh IDs and converging to `abc` instead of `ac`.
- **What was done:** Excluded `historyUndo` and `historyRedo` from selection inference in `planTextEdit` so native history commands fall back to minimal diffing (`abcx` → `abc` deletes only `x`). Verified in Fugue unit tests and real Chromium E2E tests in both CoCount (Test 10) and Chorus (Test 8).

### 20. Wave 1.1 nonblocking polish — **DONE (`6891e6b`, `9745c13`, `e81edb8`)**
- Replaced invalid browser `ws.close(1008, ...)` with `ws.close()` in both CoCount (`src/sync.ts`) and Chorus (`src/App.tsx`).
- Capped `SyncClient.chunkForWire` default chunk size to `Math.min(1_000, serverMaxOpsPerMessage)` when a room advertises `maxOpsPerMessage < 1_000`.
- Persisted Chorus `preflightDraftText` per note in `sessionStorage` across note switches/reload (cleared on Dismiss/Sign Out, rescued on revocation), and moved revoked-draft `copied: true` inside the clipboard `try` block.
- Clarified reconnect single-message replacement atomicity in `chorus-lemmascript/DESIGN.md` (applies when the full reconnect delta fits within `4,000` ops).
- Strengthened CoCount browser Test 8 (`50,001` tombstones) with an explicit in-page WS drop/reconnect asserting `hello.syncState.deleted.length >= 50_001`.

---

## 2026-12-25 — External Review Wave 1.2 (2 Remaining Data-Loss Cases + Deleted-Note Ghost: `fugue@265e08b`, `cocount@c3ab71f`, `chorus@fc123ef`)

### 21. Persisted, uncapped deferred peer batches (`fugue-lemmascript` + `cocount-lemmascript`) — **DONE (`265e08b`, `c3ab71f`)**
- **Symptom:** `SyncClient.pendingPeerBatches` lived only in memory (lost if the receiving tab disconnected & reloaded before a missing parent arrived) and silently evicted the oldest batch at 256 (cascading to lose all 257 dependent keystrokes).
- **What was done:**
  - Serialized `pendingPeerBatches` optionally inside the v5 `SyncClient.save()` / `SyncClient.load()` snapshot (validated against `maxOps`), removed the 256-batch silent eviction, fired `notify()` when deferring so CoCount persists immediately to `localStorage`, included pending peer batches in `hasUnsyncedOps()`, and coalesced drained batches in `drainPendingPeerBatches` into a single `recordLocalOps` call.
  - Added Fugue unit tests and CoCount Chromium Tests 11 (257 dependent BroadcastChannel keystrokes arriving before parent `P` → all 257 survive) & 12 (receiving tab disconnects & reloads before `P` arrives → replacement survives and commits `PA`).

### 22. Chorus inverse sidebar race & deleted newly-created note — **DONE (`fc123ef`)**
- **Symptom:** An initial `UserIndex` WebSocket frame (`W1 = []`) older than the HTTP `GET /api/notes` response (`[Note]`), followed by `W2 = [Note]` in original order, ran the snapshot cleanup loop on `W1` and wiped an authorized editor's offline deletion (`abc` → `ac` reverted to `abc`). Separately, `pendingCreatedNotesRef` only cleared when a WS frame contained the created ID, leaving a newly created note visible forever if another client deleted it before that frame arrived.
- **What was done:**
  - Added a persisted monotonic `rev` counter to `UserIndex` (returned in `GET /notes`, WS `notes` frames, and `POST /api/notes` `indexRev`) so `App.tsx` drops any strictly older HTTP or WS snapshot (`rev < latestIndexRevRef`).
  - Replaced direct sidebar-diff snapshot destruction with `confirmAndRescueRemovedNote`, which confirms `403`/`404` against `NoteRoom` (the source of truth for ACL and existence) before destroying any stored snapshot in `sessionStorage` (while direct `NoteRoom` `revoked`/`deleted` WS messages still rescue immediately).
  - Removed `pendingCreatedNotesRef`; `handleCreateNote` now coordinates strictly via `indexRev` and `latestIndexRevRef` so external deletion removes newly created notes cleanly.
  - Added real-Miniflare Chromium Tests 9 (inverse sidebar race with genuine `W1=[]`, `W2=[Note]` plus unversioned fallback check) & 10 (newly created note deleted by another client).

---

## 2026-12-25 — External Review Wave 1.3 (Closing Wave 1: `fugue@644dcd0`, `cocount@c34fe54`, `chorus@27820c6`)

### 23. Boundary-preserving deferred batch chunking (`fugue-lemmascript`) — **DONE (`644dcd0`, `c34fe54`)**
- **Symptom:** Combining two deferred peer batches (e.g. a 3,501-op atomic replacement + a 1,000-op insert) exceeded `maxOpsPerMessage` (`4,000`), causing `chunkForWire` to split the otherwise atomic replacement into `1,000`-op chunks and commit 3,000 characters before rejection.
- **What was done:** Added `SyncClient.chunkBatchesForWire` and `recordLocalBatches` preserving per-batch boundaries across `onRemoteOps`, `applyLocalPeerOps`, and `onWelcome` so atomic replacements (`<= maxOpsPerMessage`) are never merged across neighbors or split, while small plain batches (e.g. 260 single-keystroke edits) still coalesce into a single chunk. Added unit test covering both `onRemoteOps` and `onWelcome`.

### 24. Preserving in-memory Chorus drafts across full `sessionStorage` + revocation — **DONE (`27820c6`)**
- **Symptom:** When `sessionStorage` filled after 6 saved characters and a user added 4,900 more characters in memory, a `UserIndex` sidebar switch immediately overwrote `clientRef.current` before the async `403`/`404` confirmation completed, falling back to the stale 6-character `sessionStorage` snapshot.
- **What was done:** Retained the live `SyncClient` in `pendingRemovalClientsRef` across async removal confirmation and in `inMemoryFallbackRef` whenever `sessionStorage.setItem` throws `QuotaExceededError`; freed the removed note's storage keys before recording `revokedDrafts`; verified all 4,906 characters survive via Chromium Test 11.

### 25. Wave 1.3 patch follow-ups (`fugue@0f31ced`, `cocount@88de540`, `chorus@a8941de`) — **DONE**
- **Fugue reconnect after deferred replacement + offline undo (`0f31ced`, `88de540`):** In `SyncClient.onWelcome`, keep a fitting mixed reconnect delta (`opsToSend.length <= serverMaxOpsPerMessage`) in one message via `chunkForWire` so a replacement and its offline undo cannot split at room capacity and publish the undone edit, while still preserving edit boundaries via `chunkBatchesForWire` when the delta exceeds `maxOpsPerMessage`. Verified with unit tests and `reconnect-undo.test.mjs` (both default and `FULL_ROOM=1` at 250k nodes).
- **Chorus repeated revoke → restore → revoke with delayed 403 (`a8941de`):** Keyed `confirmingRemovalRef` by a per-request `Symbol` and invalidated both the pending request token and `pendingRemovalClientsRef` whenever an authoritative live sidebar list restores the note, ensuring a delayed `403` from an earlier revocation can neither rescue an older draft nor suppress a later confirmation. Verified with Chromium Test 12 and `repeated-removal.test.mjs`.

---

## 2026-12-25 — External Review Wave 2 (Large-Undo Stack Safety + CoCount & Chorus KV Migration Hardening: `fugue@c5bca07`, `cocount@581518e`, `chorus@05a41ba`)

### 26. Stack-safe large `undo()` / `redo()` (`fugue-lemmascript`) — **DONE (`c5bca07`)**
- **Symptom:** Undoing (or redoing) a 150,000-character paste threw `RangeError: Maximum call stack size exceeded` in `FugueDoc.undo()` / `redo()` on `allOps.push(...step.ops)` after mutating `this.nodes`.
- **What was done:** Replaced both variadic spreads in `src/doc.ts` with index loops (and audited all three repos, also replacing `this.deferredWsOps.push(...msg.ops)` in `cocount-lemmascript/src/sync.ts`). Added a 150,000-character paste + undo + redo test in `test/fugue.test.ts` (~280ms, zero `RangeError`).

### 27. CoCount KV migration data-loss hazard (`cocount-lemmascript`) — **DONE (`581518e`)**
- **Symptom:** `CocountRoom.ensureRoom` caught and swallowed errors during legacy `fugue_doc_v1` KV → SQLite migration, opening an empty writable room whose first write shadowed the legacy KV document on subsequent loads; it also did not check `pendingCount` before deleting KV.
- **What was done:** Extracted `loadAndMigrateCocountRoom` into `worker/storage.ts`, propagating parse, unresolved-pending (`pendingCount > 0`), and SQLite write failures (returning HTTP `500` on WS upgrade and closing `1011` on hibernated messages so `ensureRoom` resets `this.loading = null` and retries cleanly), plus crash-safe delta recovery if a crash occurs between SQLite commit and KV delete. Added 4 fault-injection unit tests in `test/cocount.test.ts`.

### 28. Chorus KV migration unresolved-pending hazard (`chorus-lemmascript`) — **DONE (`05a41ba`)**
- **Symptom:** Valid JSON in legacy KV `"doc"` containing an op with a missing parent left that op in `legacyDoc.pending` outside `getOpLog()`; `NoteRoom` then wrote no SQLite batches and deleted `"doc"`, losing the note.
- **What was done:** Verified `legacyDoc.pendingCount === 0` and `migratedRoom.getDoc().pendingCount === 0` BEFORE mutating SQLite or deleting `"doc"`, added crash-safe missing-op delta recovery when SQLite rows already exist alongside `"doc"`, and verified in real Miniflare (`test/integration.test.ts`) that an orphan legacy KV `"doc"` returns `500` before and after restart while retaining the exact `"doc"` payload with 0 SQLite rows.

### 29. Wave 2 follow-up patches (`fugue@a701d28`, `cocount@e7e9ba8`, `chorus@e459d99`) — **DONE**
- **Bulk caret resolution (`a701d28`):** Added `FugueDoc.resolveAnchors` (retaining scalar `resolveAnchorFast` for `<= 32` anchors; single-traversal `O(N + K log N)` prefix-sum lookup for larger batches) and wired `SyncClient.anchorAfterLocalOps` through it, cutting 40,000-character `SyncClient.undo()` from ~3.3s to ~24ms while matching scalar resolution across biases, tombstones, and missing IDs.
- **Migration content validation & conflict detection (`e7e9ba8`, `e459d99`):** Validated legacy KV ops (and Chorus SQLite rows) with `parseFugueOps(..., { maxOps: 500_000, allowLegacySurrogate: true })` before writing to SQLite, and replaced `exportDelta` overlap checks with `applyBatchChecked` so conflicting inserts sharing an ID fail and preserve both stores intact.

---

## 2026-12-25 — External Review Wave 3 (Collaborative Redo + Legacy 2-Node Emoji Undo + Chorus Pre-v5 Recovery: `fugue@e5959c6`, `cocount@76f75dc`, `chorus@f602891`)

### 30. Collaborative redo preserving peer deletions (`fugue-lemmascript`, `cocount-lemmascript`) — **DONE (`e5959c6`, `76f75dc`)**
- **Symptom:** When A inserted `ab`, B deleted `b`, and A received the deletion then pressed Undo → Redo, `applyInverseEntry` built the redo entry from all original IDs (`ab`) instead of only the characters actually deleted by Undo (`a`), resurrecting B's deleted `b`.
- **What was done:** In `FugueDoc.applyInverseEntry`, recorded only visible (`!cur.deleted`) characters actually removed during delete-mode undo/redo, re-anchored the inverse to the first removed character when an earlier character was already deleted remotely, skipped empty inverse entries (never pushing broken 0-length entries onto `redoStack`/`undoStack`), and ensured `FugueDoc`/`SyncClient` notify listeners when a no-op undo/redo pops an entry. Verified in Fugue unit tests (single insert, first-char deleted + middle insert, all-deleted no-op, symmetric delete/undo/redo, and compound `replace()`) and CoCount Chromium Test 13 (`ab` → B deletes `b` → A Undo → Redo → `a`).

### 31. Legacy 2-node emoji undo normalization & 2-to-1 ID remapping (`fugue-lemmascript`) — **DONE (`e5959c6`)**
- **Symptom:** Deleting a legacy 2-node UTF-16 surrogate pair (`"\uD83D"`, `"\uDE00"`), getting acked, and pressing Undo re-inserted two lone surrogates that failed strict live `SyncRoom` wire parsing (`allowLegacySurrogate: false`), and skipped stack/anchor remapping because `prepared.ids.length !== entry.ids.length`.
- **What was done:** Added `normalizeRestoredUnits` (combining adjacent high+low surrogate pairs into single valid Unicode code points and normalizing isolated lone surrogates to `U+FFFD` while leaving non-surrogate edits on the zero-overhead verified path) and `remapStackWithMap` / `remapGroupedStackWithMap` (remapping 2-to-1 IDs cleanly across `undoStack`, `redoStack`, `extraEntries`, and `CursorAnchor`s). Verified in both `FugueDoc` unit tests and a strict live `SyncClient` ↔ `SyncRoom` (`allowLegacySurrogate: false`) round-trip test.

### 32. One-time pre-v5 `sessionStorage` upgrade recovery (`chorus-lemmascript`) — **DONE (`f602891`)**
- **Symptom:** Reloading a tab holding a previous-release `chorus_room_v2_<noteId>_<email>` (`version: 3`) snapshot left any unsynced draft orphaned under the old key while opening the upgraded v5 client blank.
- **What was done:** Added read-only `extractLegacyRoomDraft` in `chorus-lemmascript/src/App.tsx` to extract ONLY the author's visible unsynced inserted characters (never replaying legacy provisional `999_999_999` IDs and never exposing committed text), delete the obsolete `chorus_room_v2_*` key immediately, and surface a one-time Copy/Dismiss banner persisted in `chorus_legacy_drafts_v1_<email>` (cleared on Dismiss and Sign Out). Verified in real-Miniflare Chromium Test 13.

### 33. Wave 3 follow-up patches (`fugue@d15299f`, `cocount@7a14793`, `chorus@cbcb55f`) — **DONE**
- **Quint empty-inverse parity (`d15299f`):** Updated `specs/sync.qnt` `localUndo` / `localRedo` delete branches so an already-deleted target pops without emitting a duplicate `Del` or pushing an empty inverse entry, adding `undoAfterPeerDeleteTest` and `redoAfterPeerDeleteTest` and restoring 60/60 document MBT (`npm run test:mbt`, 1,740 verified steps).
- **Redo anchor refresh on all removals (`d15299f`):** Refreshed `inverseAnchor` to `createAnchor(resolveAnchor({ id: removedIds[0], bias: "left" }), "right")` for every non-empty removal in `FugueDoc.applyInverseEntry` (with matching `inverseAtRemoval` and `redoKeepsPeerPrefixTest` in `specs/sync.qnt`), cutting `redo-histories.test.mjs` failures from 472/10,000 to 0/10,000 while keeping 40k/150k undo/redo fast.
- **Separate open follow-ups (intentionally outside Wave 3):**
  - Multi-run undo groups for redo around an interior peer insertion/replacement (`abc` → B replaces `b` with `X` → `aXc` → A Undo → Redo).
  - Fallback value-only diff (`applyTextEdit` without selection hints) on legacy 4-node surrogate-pair emoji snapshots (`😀😁` opposite deletes).
  - Preserving unrecognized pre-v3 (`version: 2`, `docJson`/`pendingEdits`) payloads under `chorus_room_v2_*` until confirmed removal or sign-out.
- **Separate future milestone (`v0.3`):** Compact wire/storage representation & realistic large-document capacity scaling, plus pure-reducer browser/React layer (`EditorSession`).

---

## Waves 1–3 Summary & Verification Growth

| Wave | Final Commits (`fugue` / `cocount` / `chorus`) | Deployed Cloudflare Versions |
|---|---|---|
| **Wave 1** (1.0–1.3) | `0f31ced` / `88de540` / `a8941de` | CoCount `57aa2339…` / Chorus `d2f765f5…` |
| **Wave 2** (+ follow-up) | `a701d28` / `e7e9ba8` / `e459d99` | CoCount `940cd88b…` / Chorus `6d110f36…` |
| **Wave 3** (+ follow-up) | `d15299f` / `7a14793` / `cbcb55f` | CoCount `33e2df4a…` / Chorus `f03651d7…` |

| Suite | Pre-Wave 1 (`bea68fa` / `dd11b05` / `41ca5a5`) | Post-Wave 3 (`d15299f` / `7a14793` / `cbcb55f`) |
|---|---|---|
| `fugue-lemmascript` unit tests | 33 | **41** |
| `fugue-lemmascript` Quint & MBT | 2 Quint scenarios, 60 doc MBT + 400 sync MBT | **5 Quint scenarios** (1,000 traces), **60 doc MBT** (1,740 steps), **400 sync MBT** (10,000 steps) |
| `cocount-lemmascript` unit tests | 14 | **15** |
| `cocount-lemmascript` Chromium Playwright | 5 | **13** |
| `chorus-lemmascript` integration + MBT | 2 integration + 150 DO MBT | **2 integration** + **150 DO MBT** (3,150 steps) + **1,000 Quint traces** |
| `chorus-lemmascript` Chromium Playwright | 0 | **13** |
