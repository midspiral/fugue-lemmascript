# Changelog

All notable changes to `fugue-lemmascript` are documented in this file.

## [0.3.0] — 2026-12-26

Phase 2 clean-break release adding Dafny-verified RLE operation-log compression, interval DVV wire sync, and an in-memory span-tree refinement backing `FugueDoc`, `SyncClient`, and `SyncRoom` (see [DESIGN_RLE.md](DESIGN_RLE.md)). The character-level reference core (`src/fugue.ts`, `src/fugue.dfy`, `proofs/fugue_laws.dfy`) remains completely untouched.

### Breaking Changes

- **Compressed `v3` wire protocol (`src/validate.ts`, `src/sync.ts`):** No backward compatibility, protocol negotiation, or `v2` fallback.
  - `hello` / `welcome` / `rejected` exchange interval DVV `WireSpanSyncState` (`{ vv, dots: [replica, start, len][], deleted: [replica, start, len][] }`) instead of per-ID dot/delete strings.
  - `welcome`, `ops`, and `rejected` carry compact `WirePackedOp` tuples (`["i", replica, counter, parentReplica, parentCounter, "l" | "r", text]` and `["d", replica, start, len, 1 | -1]`) instead of per-character `FugueOp` objects.
  - `ack` carries compressed ID spans (`{ type: "ack", inserts: WireIdSpan[], deletes: WireIdSpan[] }`) instead of per-op `"I:r:c"` / `"D:r:c"` string key lists. `SyncClient.onAck` now takes a `SyncAckPayload` (`{ inserts, deletes }`) rather than `string[]`.
- **Snapshot & server persistence format (`version: 6`):**
  - `SyncClient.save()` / `SyncClient.load()` now serialize a single compressed `causalLog: WirePackedOp[]`, `unacked: { i, d }`, explicit `atomicGroups` (preserving replacement atomicity across reconnect and persistence), and separate `pendingPeerBatches: WirePackedOp[][]`. Pre-`v6` snapshots are rejected.
  - Server rehydration uses `SyncRoom.fromPackedBatches(batches, options)` over compressed `PackedOp[]` batches (strictly validating causal ordering, safe integers, capacity bounds, and Unicode scalars). Downstream apps (`cocount-lemmascript`, `chorus-lemmascript`) switch to fresh storage tables/namespaces (`fugue_packed_batches_v3`, `cocount:v3:room:*`, `chorus_sync_v6_*`).
- **Strict Unicode scalar values everywhere:** Live inserts, replacements, wire parsing, snapshots, and `SyncRoom.fromPackedBatches` reject lone UTF-16 surrogates (no `allowLegacySurrogate` migration flag in `v3` wire/snapshot paths).
- **Integer local edit coordinates:** `FugueDoc.insert`, `delete`, and `replace` now throw `RangeError` on non-integer indices or counts before mutating state.
- **Opaque transactional staging handle:** `FugueDoc.stagePackedBatchChecked` returns a single-use handle (no exposed `baseSpans`/`nextSpans`; each read of `appliedPacked` returns a fresh defensive clone), and `commitStagedPackedBatch` rejects stale, reused, or foreign handles.

### Added

- **R1/R2 Verified Operation-Log Compression & Interval DVV (`src/fugue_log.ts`, `src/fugue_log.dfy`, `proofs/fugue_log_laws.dfy` — 149 VCs, 0 errors, 0 axioms):**
  - Verified bidirectional `PackedOp` runs (`insertRun` and ascending/descending `deleteRun`), overflow-safe interval checks, iterative stack-safe validators, `UnpackPackRoundTrip`, `AppendPackedOpRefinesConcat`, `CompactPackedLogPreservesUnpack`, `PackedLogLogicalLenExact`, `SpanDvvExactTreeMembership`, `CompressSyncStateMembershipEquiv`, and `ExportSpanDeltaExact`.
- **R3 Verified In-Memory Span-Tree Refinement (`src/fugue_rle.ts`, `src/fugue_rle.dfy`, `proofs/fugue_rle_laws.dfy` — 872 VCs, 0 errors, 0 axioms):**
  - Verified `SpanNode[]` representation (`isSpanTreeValid`, `expandSpans`), splitting, bounded coalescing, $O(S \log S)$ `compactSpans` and `buildSpanChildIndex`, `CompatibleRightChainOverlapIsPrefix`, validate-before-split `applySpanOpChecked` (literal no-op on full duplicates), explicit-stack DFS traversal, rendering, $O(1)$ interior `planInsertSpan`, and span anchor resolution.
  - Total verified Dafny VCs across `src/fugue.ts` (15,292), `src/fugue_log.ts` (149), and `src/fugue_rle.ts` (872): **16,313 VCs, 0 errors, 0 axioms**.
- **Expanded Protocol & Differential Verification:**
  - Exhaustive TLC checks **10** individually non-vacuous invariants (adding `LogicalCapacityInv` for multi-char runs) across **9,977,254 distinct reachable states**; `scripts/mutate-protocol.mjs` verifies **12/12** mutants against their individual target invariants.
  - **71** unit, differential, chaos, undo, and stateful fuzz tests (`test/fugue_log.test.ts`, `test/fugue_rle.test.ts`, `test/sync.test.ts`), including 500-seed differential fuzzing against untouched `src/fugue.ts`.
  - Reproducible benchmark harnesses: `npm run bench:r1`, `npm run bench:r2`, and `npm run bench:r4` (supporting `--traces-dir` for `josephg/editing-traces`).
- **Hardening since `0.2.1` (Waves 1–3 & Batch A/B):** Selection-aware `planTextEdit` / `applyTextEdit` (preserving Fugue non-interleaving in real editors), causal `applyLocalPeerOps` deferral, single-message replacement atomicity + `atomicGroups`, collaborative redo preserving peer deletions, `coalesceNextWireBatch`, `peekUndoInsertCount` / `peekRedoInsertCount`, and post-rejection `SyncRoom` session fencing.

### Changed & Performance

- **Span-backed `FugueDoc`, `SyncClient`, and `SyncRoom` (`src/doc.ts`, `src/sync.ts`):**
  - `FugueDoc` now executes directly over `SpanNode[]`, an incremental $O(\log S)$ `SpanLayout` cache (eliminating per-keystroke full index rebuilds and eager full-string rendering), a compressed `PackedOp[]` causal log, and `OrderedIdRun[]`-compressed undo/redo stacks with linear $O(S + D)$ fragmented bulk deletes.
  - `SyncClient` and `SyncRoom` operate span-natively on `IdSpanPair` and `PackedOp[]` with zero `getTree()` expansion on hot paths (`onAck`, `save()`, `load()`, `handleHello`, `handleOps`, `handleOpsAsync`, and indexed atomic-group reconnect chunking).
  - Measured improvements (`v0.2` → `v0.3`, see [DESIGN_RLE.md](DESIGN_RLE.md)):
    - `B1.1`–`B1.4`: `1,720–5,558 ms` → **`0.9–8.9 ms`**.
    - Real-world `editing-traces` (`sveltecomponent`, `rustcode`, `seph-blog1`, `automerge-paper`): `>5 s` local replay and `18.35–105.85 MiB` logs → **`19.2–93.9 ms`** live replay and **`522 KiB–1.35 MiB`** snapshots (11.3×–41.5× span compaction).
    - 250k paste + delete + undo + redo (1M ops): **`55.0 ms`** edit, **`4.1 ms`** load, **`493.1 KiB`** snapshot (27 spans); 250k `SyncClient` ↔ `SyncRoom` in-memory sync cycle (no-op persist): **`29.2 ms`**.
    - Chromium `localStorage` persistence in `cocount-lemmascript`: 200k paste + delete persists at **196.5 KiB** with zero `QuotaExceededError` (previously failed at 40k chars).

## [0.2.1] — 2026-12-24

### Fixed
- Guard `globalThis.crypto` access via a narrow structural type in `src/sync.ts` so importing `fugue-lemmascript` directly from TypeScript source compiles cleanly under `"lib": ["ES2022"]` + `@cloudflare/workers-types` without requiring `DOM` or `@types/node` globals.

## [0.2.0] — 2026-12-24

### Added

#### Dafny Core Proofs (2,622 → 15,292 VCs, 0 errors, 0 axioms)
- **Complete Strong List Specification (`proofs/fugue_laws.dfy`):**
  - Cross-replica global list order agreement (`ReplicasAgreeOnListOrder`, Theorem 17a) and exact visible contents (`TraceContents`, Theorem 17b) across arbitrary causally valid, compatible histories.
  - Relative order stability across future inserts (`TraverseAfterInsert`, `InsertPreservesRelativeOrder`).
  - Exact local insert placement (`PlanInsertExactPlacement`) and exact delete semantics (`RenderAfterDelete`).
- **Backward-Prepending Non-Interleaving (`PlanInsertBeforeFreshNode`):** Proves sequential backward prepending attaches as left children inside a single contiguous subtree, mechanically separating Standard Fugue from Yjs/YATA.
- **Bounded Undo Text Restoration (`UndoSingleInsertRestoresText`, `UndoSingleDeleteRestoresText`, `UndoTwoConsecutiveDeletesRestoresExactOrder`):** Proves left-neighbor `"right"` anchoring restores exact text order for single insert, single delete, and two consecutive deletes.
- **Atomic Causal Batch Validation & End-to-End DVV Delta Sync (`src/fugue.ts`, `src/fugue.dfy`, `proofs/fugue_laws.dfy`):**
  - Added Dafny-verified `applyOpBatchChecked`, `computeVerifiedSyncState`, `isOpKnownInDvvFast`, and `exportDeltaVerified`.
  - Proved `BatchEqualsCausalTrace`, `ApplyOpBatchCheckedExact`, `DvvExactMembership`, `ExportDeltaSoundAndComplete`, and `ExportDeltaConverges` (Theorem 18: bidirectional DVV delta sync converges peers to identical canonical trees and rendered text).

#### Strict Wire Validators (`src/validate.ts`)
- Added zero-dependency untrusted JSON parsers (`parseFugueOp`, `parseFugueOps`, `parseSyncState`, `toWireSyncState`, `fromWireSyncState`, `isSingleCodePoint`) and outbound op chunking (`chunkOps`).

#### Minimal DVV-Delegating Sync Protocol (`src/sync.ts`)
- Added transport-agnostic `SyncClient` and `SyncRoom` backed directly by the Dafny-verified core:
  - Immutable 52-bit CSPRNG `replicaId` per client instance (never server-assigned, never restored from storage for new edits, never remapped), delegating reconnects, half-open sockets, in-flight `persistBatch` races, room restarts, and cloned tabs directly to `ApplyOpIdempotent` and `ExportDeltaConverges`.
  - Required non-empty `roomId` on `SyncRoom`, `SyncRoom.fromOpBatches`, `SyncClient`, `SyncClient.load()`, and `welcome` messages; `SyncClient.load()` rejects conflicting `options.roomId` / `options.roomEpoch` (options may only fill missing fields).
  - Optional `roomEpoch` (set from initial room creation for server purge/restore protection) with clean `SyncClient.resetForRoom(roomId, roomEpoch)` recovery.
  - Connected-guarded `onRemoteOps` (ignores unverified broadcasts arriving before `welcome` or after a room/epoch mismatch).
  - Multi-chunk / repeated rejection safety: `awaitingResync` ignores redundant `rejected` frames and stale `onAck`s until a fresh `hello` → `welcome` completes; extracts visible unacked characters in document order (excluding deleted text) before rollback/reset; accumulates `getRejectedRecoveryText()` until `clearRejectedRecoveryText()`; persists recovery text across `save()`/`load()`.
  - Authoritative `SyncRoom` with RBAC `canWrite`, optional cross-user `getOwnerId` replica-ownership binding, `maxNodes` / `maxOpsPerMessage` limits, FIFO-serialized transactional `handleOpsAsync` (`shouldCloseSocket: true` on transient save/session failures), and `SyncRoom.fromOpBatches` restart rehydration.

#### Protocol Verification, Mutation Testing & Fuzzing
- **Exhaustive TLC Model Checking (`specs/sync_protocol.qnt`, `npm run quint:verify`):** Exhaustively verifies 9 invariants (`UniqueClientReplicasInv`, `PairwiseCompatibleInv`, `NoLostCommittedOpsInv`, `NoDoubledIntentsOnServerInv`, `NoDoubledIntentsOnClientInv`, `NoLostLiveEditsInv`, `NoUnauthorizedCommitInv`, `NoLostRejectionRecoveryInv`, `SyncedClientMatchesServerInv`) over **9,857,658 distinct reachable states** (104,175,173 generated, depth 39, 0 violations).
- **Negative-Control Mutation Suite (`scripts/mutate-protocol.mjs`, `npm run test:mutate`):** Injects 9 real protocol bugs into `specs/sync_protocol.qnt` and proves TLC catches **9/9**.
- **Lossless Sync Protocol MBT (`test/sync_mbt.mjs`, `npm run test:sync-mbt`):** Replays **400 traces / 10,000 verified steps** against real `SyncClient` + `SyncRoom` instances.
- **Expanded Test & Fuzz Suites (`test/sync.test.ts`, `test/fugue.test.ts`):** 32 tests including 600-run `FugueDoc` undo fuzzing, 400-run `SyncClient` reconnect undo fuzzing, 200-run × 40-step (8,000-step) adversarial stateful protocol fuzzing, and differential checks of large-batch fast paths against `applyOpFast` / `applyOpBatchChecked`.

### Changed

- **`FugueDoc` (`src/doc.ts`):**
  - Added single-press undo/redo for `replace()` (grouped undo entries) and fixed consecutive-delete undo anchoring (left-neighbor `"right"` bias).
  - Added $O((N+M)\log(N+M))$ Map-indexed batch fast paths for `> 32` ops in `applyRemoteOps` / `applyBatchChecked`, $O(N)$ `FugueDoc.cloneWithReplica`, `setMinCounter`, and `getVisibleNodes()`.
- **CI & Tooling (`.github/workflows/verify.yml`, `scripts/verify.mjs`, `scripts/tooling.mjs`):**
  - Pinned Z3 `4.16.0` via `DAFNY_SOLVER_PATH` (`--solver-path`) for deterministic cross-environment Dafny verification (every VC under 15M RU).
  - Split CI into parallel `dafny` and `protocol-and-tests` jobs and allowed Quint/MBT scripts to run without `LemmaScript` installed.
- **Documentation (`README.md`, `FUGUE.md`, `RETROSPECTIVE.md`, `TUTORIAL.md`):** Updated verification counts, scope/limitations, and added a complete end-to-end `SyncRoom` + `SyncClient` message loop in `README.md`.

### Deferred

- Optional browser storage, WebSocket, and React `<textarea>` bindings were prototyped during `v0.2` development and moved to branch `v0.3-browser` to be redesigned in `v0.3` as a pure reducer with its own Quint/TLC spec and stateful fuzzer.

## [0.1.0] — 2026-12-23

Initial formally verified release of `fugue-lemmascript`:
- Clean-slate Standard Fugue text CRDT core (`src/fugue.ts`, `src/fugue.dfy`, `proofs/fugue_laws.dfy`) verified in Dafny via LemmaScript (**2,622 VCs, 0 errors, 0 axioms**): `ApplyOpIdempotent`, `ApplyOpCommutative`, `StrongEventualConsistency`, `TraversalBijection`, `SubtreeContiguity`, `FugueNonInterleaving`, `PlanInsertAfterFreshNode`, `VisibleIndexBijection`, `CreateResolveAnchorRoundTrip`, `RemapStackEliminatesStaleIds`, and verified iterative fast-runtime refinement (`buildChildIndex`, `traverseTreeWithIndex`, `visibleOrderFast`, `renderFromOrderFast`, `planInsertFast`, `resolveAnchorFast`, `binaryFindNode`, `binaryFindInsertPos`, `canApplyOpFast`, `applyOpFast`, `findIdIndex`).
- Ergonomic `FugueDoc` (`src/doc.ts`) with Dotted Version Vector delta sync, causal pending buffer, tombstone-safe `CursorAnchor`s, collaborative local undo/redo, `applyTextDiff`, `subscribe`, Unicode code-point & legacy surrogate handling, and JSON persistence.
- Quint offline/out-of-order/undo spec (`specs/sync.qnt`), 60-trace / 1,740-step real-API MBT (`test/mbt.mjs`), chaos/scale/differential test suite (`test/fugue.test.ts`), Node sync example (`examples/node-sync.ts`), and standalone React/Vite demo (`examples/editor/`).
