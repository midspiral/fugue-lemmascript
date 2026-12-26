# Phase 2 Design (`v0.3`): Verified RLE Compression & Span Refinement for `fugue-lemmascript`

This document specifies a clean-break **`v0.3`** architecture for `fugue-lemmascript` that derives an efficient, run-length-encoded (RLE) collaborative text CRDT from the existing Dafny-verified character-level core ([`src/fugue.ts`](src/fugue.ts), [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy)) through **successive, independently reviewable verified refinements**.

**Proof reuse:** We do **not** rewrite or re-prove any theorem in [`src/fugue.ts`](src/fugue.ts), [`src/fugue.dfy`](src/fugue.dfy), or [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy). Those files stay untouched and remain verified in CI. All existing CRDT theorems—`StrongEventualConsistency`, `ApplyOpCommutative`, `FugueNonInterleaving`, `ReplicasAgreeOnListOrder`, `TraceContents`, `PlanInsertExactPlacement`, `CreateResolveAnchorRoundTrip`, and `ExportDeltaConverges`—are **reused directly** by importing and invoking them from the new refinement proof files. Each new milestone proves only the compact bridge lemmas connecting the compressed representation (packed logs, interval DVVs, or span trees) back to `src/fugue.ts` (see §6 for the exact theorem-transfer matrix).

---

## 1. Motivation & Clean-Break Scope (`v0.3`)

In `v0.2`, `fugue-lemmascript` stores documents as canonical per-character `FugueNode[]` arrays, exchanges per-character `FugueOp`s and per-ID `"I:replica:counter"` ack keys, and sends per-character `deleted: string[]` lists in `SyncState`. External capacity tests on `cocount-lemmascript` (with 16-digit 52-bit replica IDs) measured the resulting storage and wire overhead:

| Workload | `hello` (`SyncState`) | Fresh `welcome` | Saved snapshot |
|---|---:|---:|---:|
| 40k ASCII paste | — | — | 5.62 MiB |
| 40k paste then delete | 0.94 MiB | 9.27 MiB | 8.32 MiB |
| 50,001 paste then delete | 1.18 MiB | 11.59 MiB | 10.41 MiB |
| 250k paste then delete | 6.09 MiB | 58.70 MiB | 52.61 MiB |

Chromium threw `QuotaExceededError` trying to persist a 40,000-character document in `localStorage` before any deletions.

### Baseline against standard CRDT benchmarks (`v0.2` at `84f7084`)

Measuring `fugue-lemmascript` `v0.2` against both `crdt-benchmarks` B1 (`N = 6,000`) and the four standard real-world human editing traces from `josephg/editing-traces` (with 16-digit 52-bit replica IDs, verifying exact `endContent` match on all four traces via `v0.2` `applyRemoteOps`) quantifies both bottlenecks—**serialized size** and **per-keystroke layout rebuild**—and gives empirical compression ratios for R1–R3 on real human typing:

| Benchmark / Trace | Total Ops | Nodes ($N$) | Live Chars | `v0.2` Local | `v0.2` Batch Apply | `v0.2` `hello` → R2 `hello` | `v0.2` Log → R1 Packed Log | Packed Runs ($K$) | Tree Spans ($S$, $N/S$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `B1.1` append 6k chars | 6,000 | 6,000 | 6,000 | 1,720 ms | 3 ms | 55 B → 64 B | 853.3 KiB → **5.9 KiB** (144×) | 1 | 1 (6,000×) |
| `B1.2` random 6k chars | 6,000 | 6,000 | 6,000 | 2,664 ms | 4 ms | 55 B → 64 B | 849.4 KiB → 512.0 KiB (1.7×) | 5,993 | 5,999 (1.0×) |
| `B1.3` prepend 6k chars | 6,000 | 6,000 | 6,000 | 1,839 ms | 3 ms | 55 B → 64 B | 847.4 KiB → 513.4 KiB (1.7×) | 6,000 | 6,000 (1.0×) |
| `B1.4` type+backspace 6k | 12,000 | 6,000 | 0 | 5,558 ms | 6 ms | 139.6 KiB → **89 B** (1,606×) | 1.23 MiB → **6.0 KiB** (211×) | 2 | 1 (6,000×) |
| Paste+del 40k ASCII | 80,000 | 40,000 | 0 | 24 ms | 50 ms | 965.8 KiB → **91 B** (10,868×) | 8.32 MiB → **39.6 KiB** (215×) | 8 | 1 (40,000×) |
| `sveltecomponent` (18k txns) | 169,517 | 93,984 | 18,451 | >5 s (1.05 ms/txn) | 142 ms | 1.79 MiB → **5.8 KiB** (316×) | 18.35 MiB → **756.8 KiB** (24.8×) | 10,152 | 5,813 (16.2×) |
| `rustcode` (37k txns) | 979,844 | 522,531 | 65,218 | >5 s (7.79 ms/txn) | 1,266 ms | 11.24 MiB → **26.3 KiB** (437×) | 105.85 MiB → **1.81 MiB** (58.6×) | 19,854 | 12,505 (41.8×) |
| `seph-blog1` (137k txns) | 368,209 | 212,489 | 56,769 | >5 s (0.83 ms/txn) | 333 ms | 3.78 MiB → **92.6 KiB** (41.8×) | 40.79 MiB → **1.87 MiB** (21.9×) | 25,220 | 18,222 (11.7×) |
| `automerge-paper` (260k txns) | 259,778 | 182,315 | 104,852 | >5 s (0.49 ms/txn) | 239 ms | 1.86 MiB → **71.5 KiB** (26.6×) | 31.12 MiB → **1.09 MiB** (28.5×) | 13,584 | 12,387 (14.7×) |

Three concrete findings from this baseline directly shape R1–R4:
1. **R1 + R2 bring every real editing trace comfortably under Chromium's ~5 MiB `localStorage` limit** (even `rustcode`'s ~1M ops shrink from 105.85 MiB to 1.81 MiB, and `automerge-paper` shrinks from 31.12 MiB to 1.09 MiB with a 71.5 KiB `hello`).
2. **R3 achieves 11.7×–41.8× span reduction on real human editing** (e.g., 522,531 nodes → 12,505 spans on `rustcode`; 182,315 nodes → 12,387 spans on `automerge-paper`), while adversarial `B1.2` random inserts and `B1.3` prepends stay at 1.0× as expected.
3. **Why `v0.2` local replay is slow while batch apply is fast (239 ms for all 260k `automerge-paper` ops vs. 0.49–7.79 ms/txn locally):** `FugueDoc` invalidates and rebuilds its entire `ChildIndex`, DFS order, and rendered string on every single keystroke. R3 reduces rebuild size by $N/S$ (12×–42×), and R4 should also avoid eager full-string rendering on every edit and maintain incremental visible-span layout caches so local keystrokes do not rebuild the full index per character.

### Measured `v0.3` R4 results (`96da0ba`, `npm run bench:r4`)

After completing R1–R4 (span-backed `FugueDoc` with incremental `SpanLayout`, compressed `PackedOp[]` log, and span-native `SyncClient`/`SyncRoom`), re-running [`scripts/bench-r4.ts`](scripts/bench-r4.ts) (`npm run bench:r4 -- --traces-dir <editing-traces>`, 16-digit 52-bit replica IDs, Node.js v26 on Apple Silicon) measures:

| Workload | Ops | Nodes ($N$) | Spans ($S$) | Tree Comp. ($N/S$) | Packed Runs | Edit / Replay | Snapshot (`v6`) | Reload |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 40k ASCII paste | 40,000 | 40,001 | 2 | 20,001× | 4 | 2.5 ms | 39.4 KiB | 0.6 ms |
| 40k paste + full delete | 80,000 | 40,001 | 2 | 20,001× | 8 | 3.5 ms | 39.5 KiB | 0.3 ms |
| 250k paste + del + undo + redo | 1,000,000 | 500,001 | 27 | 18,519× | 100 | 55.0 ms | 493.1 KiB | 4.1 ms |
| 10,000 individual backspaces | 20,000 | 10,001 | 42 | 238× | 2 | 7.5 ms | 9.9 KiB | 0.2 ms |
| 10,000 forward deletes | 20,000 | 10,001 | 1,586 | 6.3× | 2 | 22.2 ms | 9.9 KiB | 0.1 ms |
| `B1.1` (6k seq append) | 6,000 | 6,001 | 2 | 3,001× | 1 | 3.2 ms | 6.0 KiB | 0.1 ms |
| `B1.2` (6k seq prepend) | 6,000 | 6,001 | 6,001 | 1.0× | 6,000 | 4.0 ms | 337.8 KiB | 6.0 ms |
| `B1.3` (6k rand 1-char) | 6,000 | 6,001 | 5,999 | 1.0× | 5,988 | 8.9 ms | 336.2 KiB | 6.1 ms |
| `B1.4` (300×20 rand paste) | 6,000 | 6,001 | 561 | 10.7× | 300 | 0.9 ms | 22.4 KiB | 0.3 ms |
| 40k/20k alternating deletes | 60,000 | 40,001 | 40,001 | 1.0× | 20,004 | 40.7 ms | 678.5 KiB | 18.9 ms |
| Adversarial $S = N$ (20k 2-rep) | 20,000 | 20,001 | 20,001 | 1.0× | 20,000 | 20.3 ms | 1.10 MiB | 23.4 ms |
| `sveltecomponent` (18k txns) | 169,517 | 93,985 | 6,452 | 14.6× | 10,152 | **19.2 ms** | **522.2 KiB** | 16.6 ms |
| `rustcode` (37k txns) | 979,844 | 522,532 | 12,599 | 41.5× | 19,855 | **63.6 ms** | **1.35 MiB** | 53.7 ms |
| `seph-blog1` (137k txns) | 368,209 | 212,490 | 18,744 | 11.3× | 25,222 | **74.5 ms** | **1.28 MiB** | 51.2 ms |
| `automerge-paper` (260k txns) | 259,778 | 182,316 | 13,154 | 13.9× | 13,584 | **93.9 ms** | **793.2 KiB** | 18.4 ms |

*(Node counts include the root sentinel; `B1.1`–`B1.4` labels above follow [`scripts/bench-r4.ts`](scripts/bench-r4.ts).)*

Additional end-to-end R4 measurements:
- **250k `SyncClient` ↔ `SyncRoom` in-memory sync cycle** (paste + ack + delete + ack + fresh client `welcome`, no-op persistence callbacks): **29.2 ms** (`room spans = 26`, `runs = 50`).
- **Real Chromium `localStorage` (`cocount-lemmascript` Browser Test 17):** 200,000-character paste + delete persists in `cocount:v3:room:*` at **196.5 KiB** with zero `QuotaExceededError` and reloads cleanly (compared to `QuotaExceededError` at 40k chars in `v0.2`).
- **Real Chromium `sessionStorage` (`chorus-lemmascript` Browser Test 13):** 10,000-character note persists in `chorus_sync_v6_*` at **9.9 KiB** and reloads cleanly.

### Clean-break `v0.3` policy
Because we control both downstream applications (`cocount-lemmascript` and `chorus-lemmascript`) and will upgrade them together, **`v0.3` makes a clean break with zero backward-compatibility machinery**:

- **Single format:** One wire format, one snapshot format, and one interval DVV representation.
- **No legacy code paths:** No `v2` op/snapshot parsers, no migration adapters, no protocol negotiation, no mixed-version testing, and no `allowLegacySurrogate` escape hatch.
- **Strict Unicode everywhere:** Every character value must be a valid Unicode scalar value (one code point, never empty, never a lone UTF-16 surrogate).
- **Fresh app namespaces:** CoCount and Chorus switch to fresh storage keys/namespaces upon upgrading to `v0.3`.
- **Reference spec preserved:** [`src/fugue.ts`](src/fugue.ts) and [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy) remain intact as the **reference specification and differential testing oracle**. Public APIs in `src/doc.ts`, `src/sync.ts`, and `src/validate.ts` may be simplified where a clean `v0.3` design warrants it.

### Explicit non-goals (deferred to separate projects)
- **FugueMax** (right-origin sibling sorting for non-sequential backward inserts).
- **Weight-balanced persistent B-trees / order-statistic trees** over spans for $O(\log S)$ worst-case fragmented keystrokes.
- **Tombstone text garbage collection / scrubbing** (tombstone character values are retained throughout `v0.3` to preserve literal `expandSpans` equality and `PairwiseCompatible` conflict checking on late duplicates).

---

## 2. Two Separate Representations: Operation-Log Spans vs. Tree Spans

A central design distinction is separating **operation-log spans** from **tree spans**. They serve different purposes, have completely different invariants, and deliver value independently:

| Dimension | Operation-Log Spans (`PackedOp[]`, R1–R2) | Tree Spans (`SpanNode[]`, R3–R4) |
|---|---|---|
| **What it compresses** | Consecutive operations in **exact causal application order** | Contiguous forward right-chains in the **current document tree** |
| **Tree knowledge needed** | **None** — pure sequence compression (`unpack(pack(ops)) == ops`) | Full structural invariants (splitting on interior attach/delete, bounded coalescing, span DFS) |
| **Fragmentation behavior** | A 40k paste stays compressed in history even if later remote edits fragment the live tree | Splits wherever remote inserts or partial deletes cut across the span |
| **Convergence proof link** | Plugs **directly** into `ExportDeltaConverges` (Theorem 18), which operates on causal logs | Refines `applyOpBatchChecked`, `traverseTree`, `renderText`, `planInsert`, and `resolveAnchor` |
| **Immediate payoff** | Solves `localStorage`, snapshot, SQLite, and WebSocket wire bloat (~140–210× smaller on pastes) | Reduces in-memory tree size and traversal/rebuild time from $O(N \log N)$ to $O(S \log S)$ |

An independent experiment against `84f7084` confirmed that **operation-log compression alone** (with exact op-by-op round-trip checks) slashes serialized snapshot sizes immediately:

| Workload | Current (`v0.2`) | Packed log (`R1`) | Reduction |
|---|---:|---:|---:|
| 40k ASCII paste | 5.62 MiB | 39.7 KiB | ~145× |
| 40k paste then delete | 8.32 MiB | 40.0 KiB | ~213× |
| 250k paste then delete | 52.61 MiB | 249.7 KiB | ~216× |

Splitting R1 (log compression & persistence) and R2 (interval DVV & wire protocol) ahead of R3–R4 (in-memory tree spans) solves the measured storage and wire bottlenecks first, with much smaller proof obligations at each review checkpoint.

---

## 3. Operation-Log Compression (`src/fugue_log.ts`, Milestone R1)

### 3.1 Core Types & Bidirectional Delete Runs

```ts
export type DeleteDirection = 1 | -1

export type PackedOp =
  | {
      tag: "insertRun"
      id: FugueId       // first character ID: { replica, counter: start }
      parent: FugueId   // parent of the first character `id`
      side: Side        // side of the first character `id`
      values: string[]  // length >= 1; each element is one Unicode scalar value
    }
  | {
      tag: "deleteRun"
      replica: number   // > 0
      start: number     // first deleted counter (>= 1)
      len: number       // >= 1
      step: DeleteDirection // +1 for ascending (selection delete), -1 for descending (repeated Backspace)
    }
```

**Why both `step = +1` and `step = -1`:**
- Deleting a selected range produces ascending target counters `(r, c), (r, c+1), ..., (r, c+len-1)` (`step = +1`).
- Holding **Backspace** over newly typed text produces descending target counters `(r, c), (r, c-1), ..., (r, c-len+1)` (`step = -1`).
- Supporting both directions compresses both editing patterns while preserving **exact operation order** (zero reordering). For `len === 1`, `step` canonicalizes to `1`.

**Why `values: string[]` inside verified code and packed `text: string` in JSON:**
JavaScript `string.length` counts UTF-16 code units (`"😀".length === 2`), whereas Dafny 4 (`--unicode-char:true`) counts Unicode scalar values (`"😀"` has length `1`). Keeping `values: string[]` (one scalar value per slot) inside LemmaScript-verified code prevents JS/Dafny indexing divergence on astral characters; the JSON codec packs `values.join("")` on encode and unpacks via strict `splitUnicodeScalars(text)` on decode.

### 3.2 Overflow-Safe Interval Arithmetic

Every interval bound check avoids overflowing `Number.MAX_SAFE_INTEGER` (`9_007_199_254_740_991`) by checking **before** performing any addition or subtraction:
- `insertRun` / ascending `deleteRun` (`step === 1`):
  `start >= 1 && len >= 1 && len <= MAX_SAFE_INT && start <= MAX_SAFE_INT - (len - 1)`
- descending `deleteRun` (`step === -1`):
  `len >= 1 && start >= len && start <= MAX_SAFE_INT`

This predicate (`isValidPackedOp`) is shared across the Dafny core and untrusted wire/snapshot parsers.

### 3.3 Exact Round-Trip & Bounded Append Specification

- `unpackOp(p: PackedOp): FugueOp[]`:
  - `insertRun`: emits `k = 0 .. values.length - 1` where `k = 0` has `(id, parent, side, values[0])` and `k >= 1` has `({ replica, counter: id.counter + k }, { replica, counter: id.counter + k - 1 }, "right", values[k])`.
  - `deleteRun`: emits `k = 0 .. len - 1` of `{ tag: "delete", target: { replica, counter: start + k * step } }`.
- `unpackLog(log: PackedOp[]): FugueOp[]`: concatenates `unpackOp(p)` in exact order.
- `packLog(ops: FugueOp[], maxRunLen: number): PackedOp[]`: single linear $O(N)$ pass coalescing adjacent compatible inserts (`side === "right"`, `parent === prev.id`, `id === prev.id + 1`) and adjacent ascending/descending deletes up to `maxRunLen`.
- `appendPackedOp(log: PackedOp[], op: FugueOp, maxCoalesceLen: number): PackedOp[]`: bounded incremental append. Coalesces into the last `PackedOp` **only while `last.len < maxCoalesceLen`** (e.g., `maxCoalesceLen = 256` for live keystrokes), bounding per-keystroke **character-payload (`values: string[]`) copying** to $O(1)$ ($\le 256$ entries) and eliminating quadratic $O(L^2)$ payload copying inside long runs. *(Note: an immutable outer `PackedOp[]` array copy still costs $O(K_{\text{log}})$ over the array of runs; in R4, `FugueDoc`'s encapsulated runtime shell appends runs in place to its private array—costing $O(1)$ amortized per run—while pure `PackedOp[]` functions operate on immutable slices for verification and export.)* Full compaction (`compactPackedLog`) runs in one $O(N)$ pass on save/export.

**R1 proof obligations (`proofs/fugue_log_laws.dfy`):**
1. **`UnpackPackRoundTrip`:** For any valid `ops: seq<FugueOp>` and `maxRunLen >= 1`, `unpackLog(packLog(ops, maxRunLen)) == ops`.
2. **`AppendPackedOpRefinesConcat`:** `unpackLog(appendPackedOp(log, op, maxCoalesceLen)) == unpackLog(log) + [op]`.
3. **`CompactPackedLogPreservesUnpack`:** `unpackLog(compactPackedLog(log, maxRunLen)) == unpackLog(log)`.
4. **`PackedLogLogicalLenExact`:** `logicalOpCount(log) == |unpackLog(log)|` (ensuring logical capacity limits never depend on compression ratio).
5. **`IterativeValidatorsExact`:** Iterative stack-safe runtime validators (`isValidSortedIdSpans`, `isValidSortedIds`, `isValidPackedLog`, `allSafeFugueOps`) agree identically with their recursive specifications.
6. **`applyPackedBatchChecked` composition (not a separate Dafny lemma):** Implemented in [`src/fugue_log.ts`](src/fugue_log.ts) as a direct one-line TypeScript composition `applyOpBatchChecked(nodes, unpackLog(batch))` of two independently Dafny-verified functions (`unpackLog` in `src/fugue_log.dfy` and `applyOpBatchChecked` in `src/fugue.dfy`), keeping `src/fugue_log.dfy` free of cross-file `{:axiom}` stubs and `src/fugue.dfy` untouched.

### 3.4 Snapshot Semantics: Single Causal Log + Unacked & Atomic-Boundary Metadata

Operation order alone is **not** sufficient to preserve replacement atomicity across reconnect or persistence. Consider starting from `x` with `maxNodes = 5` and `maxOpsPerMessage = 3` under two distinct offline histories (a pre-existing boundary bug reproduced on `84f7084`):

- **History A:** Insert `pq`, then replace `x` with `AB` → emits `[I(p), I(q), I(A), I(B), D(x)]`. Expected after capacity rejection: `pqx` (because `[I(A), I(B), D(x)]` is one 3-op atomic replacement that exceeds `maxNodes = 5` and must be rejected as a whole).
- **History B:** Insert `pqA`, then replace `x` with `B` → emits the **exact same 5 ops** `[I(p), I(q), I(A), I(B), D(x)]`. Expected after capacity rejection: `pqAx`.

Because `v0.2` stored only a flat `unackedOps` sequence without atomic group boundaries, both histories produced byte-identical snapshots and reconnect chunking split History A's replacement, leaving `pqAx` instead of `pqx`.

A second subtlety arises when local and remote ops interleave: if Alice's local insert `X` is still unacknowledged when Bob's dependent remote insert `Y` arrives, Alice's full log `[X, Y]` is causal, while the committed subset `[Y]` alone is **not** causal (it depends on unacked `X`). Storing `committedOps` separately forces the loader to rely on orphan-buffer recovery and blocks log compression across committed/unacked transitions.

**`v3` `SyncClientSnapshot` representation (solves both problems cleanly):**
1. **`causalLog: PackedOp[]`** — **one single compressed causal operation log** containing all integrated operations (committed and unacked) in exact causal application order. Always satisfies `CausalTrace(makeInitialTree(), unpackLog(causalLog))`, compresses seamlessly across individual keystrokes and committed/unacked boundaries, and reloads in one pass without orphan buffering.
2. **`unacked: { inserts: IdSpan[]; deletes: IdSpan[] }`** — compact interval membership identifying which operations in `causalLog` are still awaiting server acknowledgment.
3. **`atomicGroups: Array<{ inserts: IdSpan[]; deletes: IdSpan[] }>`** — explicit metadata recording each indivisible unacked replacement unit (History A records `{ inserts: [(r, 3, 2)], deletes: [(srv, 1, 1)] }`; History B records `{ inserts: [(r, 4, 1)], deletes: [(srv, 1, 1)] }`). Used **both** in memory during `onWelcome` delta chunking (keeping every remaining op of a group in one outbound message whenever the group fits within `maxOpsPerMessage`) and persisted verbatim in `save()`/`load()`. Groups are pruned as their ops are acknowledged or rolled back; oversized replacements (`> maxOpsPerMessage`) keep the existing explicit insert-first fallback outside single-message atomicity.
4. **`pendingPeerBatches: PackedOp[][]`** — kept strictly separate from `causalLog` (not yet causally integrated), with each deferred peer batch packed independently to preserve exact peer batch boundaries across save/load.
5. **`roomId`, `roomEpoch`, `counterFloor`, `rejectedRecoveryText`** — preserved unchanged; `SyncClient.load()` and `SyncRoom.fromPackedBatches()` validate logical node/op bounds and strict Unicode scalar values before accepting any snapshot.

**Exact R1 compact JSON encoding (`version: 6`, implemented in [`src/validate.ts`](src/validate.ts), benchmarked in [`scripts/bench-r1.ts`](scripts/bench-r1.ts)):**
- `WirePackedOp` insert run: `["i", replica, counter, parentReplica, parentCounter, "l" | "r", text]` where `text` is the UTF-16 concatenation of valid Unicode scalar values (lone surrogates rejected on both encode and decode).
- `WirePackedOp` delete run: `["d", replica, start, len, 1 | -1]`.
- `WireIdSpan`: `[replica, start, len]` (strictly sorted & disjoint within `{ i: WireIdSpan[], d: WireIdSpan[] }`).
- Snapshot payload: `{ version: 6, roomId, roomEpoch?, rejectedRecoveryText?, causalLog: WirePackedOp[], unacked: { i, d }, atomicGroups?: [{ i, d }, ...], pendingPeerBatches?: WirePackedOp[][] }`.
- Atomic groups are preserved through `onAck`, `onRemoteOps`, `onWelcome` filtering, and `save()`/`load()` as long as at least one unacked op remains in the group—including when only inserts or only deletes remain.

---

## 4. Interval DVV & Compressed Wire Protocol (Milestone R2)

### 4.1 Interval DVV Representation (`VerifiedSpanSyncState`)

```ts
export interface IdSpan {
  replica: number // > 0
  start: number   // >= 1
  len: number     // >= 1; start <= MAX_SAFE_INT - (len - 1)
}

export interface VerifiedSpanSyncState {
  entries: DvvEntry[] // sorted by replica, prefix >= 1 (contiguous 1..prefix)
  dots: IdSpan[]      // sorted, disjoint, coalesced out-of-order intervals > prefix
  deleted: IdSpan[]   // sorted, disjoint, coalesced deleted intervals
}
```

### 4.2 Preserving Theorem 18 (`ExportDeltaConverges`)

In [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy), Theorem 18 (`ExportDeltaConverges`) operates on **causal operation logs** from a shared valid `base` tree under `PairwiseCompatible`:
- `isValidTree(base)`
- `CausalTrace(base, logA) && CausalTrace(base, logB)`
- `PairwiseCompatible(logA + logB)`
- Valid op IDs (`isValidNodeId(op.id)` / `!isRootId(op.target)`)

Critically, ID-sorted tree order is **not** causal order (for example, replica 1's node can have replica 2's node as its parent). Exporting deltas by iterating over the **compressed causal log (`PackedOp[]`)**—not the ID-sorted tree—preserves causal order directly and reuses Theorem 18 cleanly.

We connect compressed DVV and compressed delta export to the existing verified functions via **membership equivalence** (avoiding unnecessarily strong representation equality on `dots`/`deleted`):

1. **`SpanDvvExactTreeMembership` & `CompressSyncStateMembershipEquiv` (in `proofs/fugue_log_laws.dfy`):**
   - For every valid safe sorted tree `nodes` and safe op `op`, `isOpKnownInSpanDvv(computeSpanSyncState(nodes), op)` holds iff `op` is present (for inserts) or deleted (for deletes) in `nodes` — the exact tree-membership specification proved for `computeVerifiedSyncState` by `DvvExactMembership` in `proofs/fugue_laws.dfy`.
   - For every valid flat `VerifiedSyncState` `flat` and safe op `op`, `isOpKnownInSpanDvv(compressSyncState(flat), op) == isOpKnownInFlatDvvSpec(flat, op)`.

2. **`ExportSpanDeltaExact` (in `proofs/fugue_log_laws.dfy`):**
   `exportSpanDelta(packedLog, remoteSpanState, maxRunLen): PackedOp[]` walks `packedLog` in exact causal order, using $O(\log R + \log S)$ fast paths (`rangeStatusInIdSpans`) for 100%-known and 100%-unknown runs and subtracting overlapping intervals element-wise on partial overlaps (preserving `step: 1 | -1` on remaining delete sub-runs):
   ```text
   unpackLog(exportSpanDelta(packedLog, remoteSpanState, maxRunLen))
     == filterUnpackedDeltaSpec(unpackLog(packedLog), remoteSpanState, 0)
   ```
   *(Because `src/fugue.dfy` and `src/fugue_log.dfy` are separate LemmaScript modules so `src/fugue.ts`, `src/fugue.dfy`, and `proofs/fugue_laws.dfy` remain completely untouched with zero cross-module axioms, lifting Theorem 18 `ExportDeltaConverges` across the two Dafny compilation units is a direct compositional corollary of `SpanDvvExactTreeMembership` + `ExportSpanDeltaExact` + `DvvExactMembership` + `ExportDeltaConverges`, and is additionally differentially fuzzed across 500 seeds directly against untouched `computeVerifiedSyncState` and `exportDeltaVerified`.)*

### 4.3 Complete `v3` Wire Message Set

Every wire message in `src/sync.ts` is compressed consistently so no single message type remains a per-character bottleneck:

| Message | `v3` Payload | Notes |
|---|---|---|
| `hello` | `{ type: "hello", syncState: WireSpanSyncState }` | `{ vv: Record<number, number>, dots: WireIdSpan[], deleted: WireIdSpan[] }` with `[replica, start, len]` tuples |
| `welcome` | `{ type: "welcome", delta: WirePackedOp[], serverSyncState: WireSpanSyncState, roomId, roomEpoch?, maxNodes?, maxOpsPerMessage? }` | Causal compressed delta + room identity/epoch + logical caps |
| `ops` | `{ type: "ops", ops: WirePackedOp[] }` | Used for both client→server and server broadcast; preserves single-message replacement boundaries |
| `ack` | `{ type: "ack", inserts: WireIdSpan[], deletes: WireIdSpan[] }` | Replaces per-op `keys: string[]` (collapses a 10k paste ack from ~260 KiB to ~55 B); client matches against unacked ops and retains O(log N) `needsResync` stale-rollback check |
| `rejected` | `{ type: "rejected", reason, fullOps: WirePackedOp[], serverSyncState: WireSpanSyncState }` | Compressed canonical room log; preserves cumulative document-order recovery text and post-rejection `awaitingResync` fence |

**Logical limits & atomicity:**
- `SyncRoom` enforces `maxNodes` on **logical characters** (`doc.getNodeCount()`), `maxOpsPerMessage` on **logical operations** (`wirePackedLogLogicalLen(ops)`), and `maxRunLen` / byte size on untrusted wire frames (`src/validate.ts`), so compression never bypasses room capacity limits.
- `coalesceNextWireBatch` operates on `WirePackedOp[][]` batches (re-packing coalesced plain runs via `packLog`) while keeping mixed insert+delete replacement batches atomic and isolated.
- `specs/sync_protocol.qnt`, exhaustive TLC, **individual per-invariant mutation checks** (`scripts/mutate-protocol.mjs`, 12 mutants across all 10 individual invariants including logical-cap bypass, partial-overlap loss, and ack-span mismatch), and intent-level `v3` MBT (`test/sync_mbt.mjs`, splitting coalesced multi-intent reconnect runs to match Quint's per-intent persistence granularity; full frame-level Quint modeling is a follow-up) cover multi-character runs, `ack` spans, logical capacity caps, partial-overlap reconnects, and compressed rejection recovery.

---

## 5. Verified In-Memory Span-Tree Refinement (`src/fugue_rle.ts`, Milestone R3)

### 5.1 Span-Tree Representation & Invariant (`isSpanTreeValid`)

```ts
export interface SpanNode {
  id: FugueId       // first character ID: { replica, counter: start }
  len: number       // >= 1; safe-int checked: id.counter <= MAX_SAFE_INT - (len - 1)
  parent: FugueId   // parent of the FIRST character `id`
  side: Side        // attachment side of the FIRST character `id`
  values: string[]  // length === len; valid Unicode scalar values (or [""] for ROOT)
  deleted: boolean  // uniform deletion status across all `len` characters
}
```

**Abstraction function `expandSpans(spans: SpanNode[]): FugueNode[]`:**
Each `SpanNode` `s` expands to `s.len` consecutive `FugueNode`s: offset `0` uses `(s.id, s.parent, s.side, s.values[0], s.deleted)`, and each offset `k` (`1 <= k < s.len`) uses `({ replica: s.id.replica, counter: s.id.counter + k }, { replica: s.id.replica, counter: s.id.counter + k - 1 }, "right", s.values[k], s.deleted)`. `expandSpans` concatenates `expandSpan(spans[i])`.

**Validity invariant `isSpanTreeValid(spans)`:**
1. **Root sentinel:** `spans.length >= 1`, `spans[0]` is ROOT (`id = (0,0)`, `len = 1`, `parent = (0,0)`, `side = "right"`, `values = [""]`, `deleted = true`).
2. **Well-formed spans:** For every `i >= 1`, `isValidNodeId(spans[i].id)`, `spans[i].len >= 1`, `spans[i].values.length === spans[i].len`, and overflow-safe `spans[i].id.counter <= MAX_SAFE_INT - (spans[i].len - 1)`.
3. **Disjoint & strictly ordered ID intervals:** For every `0 <= i < j < spans.length`:
   `spans[i].id.replica < spans[j].id.replica || (spans[i].id.replica === spans[j].id.replica && spans[i].id.counter + spans[i].len <= spans[j].id.counter)`.
   *(Guarantees `expandSpans(spans)` is automatically `strictlySortedById`.)*
4. **No left children of root:** No `i >= 1` has `isRootId(spans[i].parent) && spans[i].side === "left"`.
5. **Canonical attachment (exact span-DFS invariant):** Every `j >= 1` has `i = findSpanContaining(spans, spans[j].parent) >= 0`, AND:
   - **Left-only-at-start:** `spans[j].side === "left" ==> spans[j].parent.counter === spans[i].id.counter`.
   - **Right-only-at-end:** `spans[j].side === "right" ==> spans[j].parent.counter === spans[i].id.counter + spans[i].len - 1`.
6. **Acyclicity:** Every span reaches root span `0` within `spans.length` parent hops.

### 5.2 Splitting & Bounded Coalescing

- **`splitSpanAt(spans, idx, offset)` (`0 < offset < spans[idx].len`):**
  Splits `spans[idx]` into left `[0 .. offset)` (retaining original `(parent, side)`) and right `[offset .. len)` (attaching to left's last ID with `side = "right"`). Preserves `isSpanTreeValid` unconditionally and satisfies literal **`expandSpans(splitSpanAt(spans, idx, offset)) == expandSpans(spans)`**.
- **`coalesceSpanAt(spans, idx)` (merging `A = spans[idx]` and `B = spans[idx + 1]`):**
  Allowed iff `idx >= 1`, same replica, `A.id.counter + A.len === B.id.counter`, `A.deleted === B.deleted`, `B.parent === A.endId && B.side === "right"`, no span attaches `"left"` to `B.id`, and no span `k != idx + 1` attaches `"right"` to `A.endId`. Preserves `isSpanTreeValid` and **`expandSpans(coalesceSpanAt(spans, idx)) == expandSpans(spans)`**.
- **Bounded coalescing policy (preventing quadratic copying):**
  Live keystroke coalescing only merges while `A.len + B.len <= MAX_COALESCE_SPAN_LEN` (e.g., `256`), guaranteeing $O(1)$ character copy per keystroke. Larger pastes enter as a single allocated span up to `MAX_RUN_LEN`; full $O(S \log S + N)$ compaction (`compactSpans`, using a single attachment-degree prepass plus linear run accumulation) can run on demand or snapshot rebuild.

### 5.3 Prefix-Overlap Lemma & Atomic Span Application (`applySpanOpChecked`)

We refine [`applyOpBatchChecked`](src/fugue.ts) directly as the atomic specification for applying a `PackedOp` (or `PackedOp[]` batch) to `SpanNode[]`:
- `res.ok === canApplyBatchFrom(expandSpans(spans), unpackOp(op), 0)`
- `res.ok ==> expandSpans(res.spans) === applyOpBatchFrom(expandSpans(spans), unpackOp(op), 0)`
- `!res.ok ==> res.spans === spans` (unchanged on failure)
- `isSpanTreeValid(res.spans)`

#### Soundness Check: The Prefix-Overlap Lemma (`CompatibleRightChainOverlapIsPrefix`)

**Statement:** Let `nodes` satisfy `isValidTree(nodes)` and let `op = insertRun(id = (r, c), parent = P, side = S, values = [v_0, ..., v_{L-1}])` be a well-formed right-chain insert (`L >= 1`, valid IDs, `!(isRootId(P) && S === "left")`). Suppose every ID `id_k = (r, c + k)` (`0 <= k < L`) that already exists in `nodes` is compatible with `e_k` (matching `parent_k`, `side_k`, and `value_k`). Then the set of indices `{ k | 0 <= k < L && findNodeIndex(nodes, id_k) >= 0 }` is a **contiguous prefix `[0 .. p)`** (`0 <= p <= L`).

**Proof sketch (checked for tombstones & cycles):**
- Suppose `id_k` (`1 <= k < L`) exists in `nodes`. By compatibility, its stored parent is `parent_k = id_{k-1}`.
- Because `isValidTree(nodes)` implies `parentsExist(nodes)` and `id_k` is non-root, `id_{k-1}` must also exist in `nodes`. Tombstones preserve `parentsExist(nodes)` permanently because deleted nodes are never removed from `nodes`.
- By downward induction from `k` to `0`, all of `id_0, ..., id_k` exist in `nodes`.
- **Rejection cases checked:**
  - If any `id_k` (`k > 0`) exists in `nodes` while some earlier `id_j` (`0 <= j < k`) is absent, then by the contrapositive of the lemma, some existing ID in `[j+1 .. k]` **must** be incompatible with `op`, so `canApplyBatchFrom(nodes, unpackOp(op), 0)` is guaranteed `false`.
  - If `P` itself lies inside `[c .. c + L - 1]`: either `P` is absent (fails at `e_0`), or `P = id_m` exists while `id_0` is absent (fails by contrapositive at `e_m`), or both `id_0` and `id_m` exist compatibly—impossible in an acyclic tree (`allReachRoot` rules out cycles `id_0 -> id_m -> ... -> id_0`). Thus `canApplyBatchFrom` is guaranteed `false`.

**Resulting `insertRun` algorithm (validate before split, zero arbitrary gap logic):**
1. **Validate first (read-only, zero mutation):**
   - Check `isValidPackedOp(op)`, `!(isRootId(op.parent) && op.side === "left")`, and `findSpanContaining(spans, op.parent) >= 0`.
   - Binary-search the overlapping span range for `op.id.replica` intersecting `[c .. c + L - 1]`.
   - Walk overlapping spans from `c` forward: if any gap appears before an existing span, or any existing character disagrees on `(parent, side, value)`, return `{ ok: false, spans }` immediately (unchanged!).
   - This yields an exact validated prefix length `p` (`0 <= p <= L`) with **zero** existing IDs in `[p .. L)`.
2. **Complete duplicate (`p === L`):** Return `{ ok: true, spans }` immediately — **literal no-op, zero splitting, zero allocation**.
3. **Single missing suffix (`0 <= p < L`):**
   - Suffix parent is `op.parent` (with `op.side`) if `p === 0`, or `(r, c + p - 1)` (with `side = "right"`) if `p > 0`.
   - Split the parent's span at most once (only if required by Left-only-at-start / Right-only-at-end) and splice **at most one** new `SpanNode` for `[p .. L)`.

#### Atomic `deleteRun` (`step: 1 | -1`)
1. Normalize target interval `[lo .. hi]` (`lo = step === 1 ? start : start - len + 1`, `hi = step === 1 ? start + len - 1 : start`).
2. **Validate first:** Verify via binary search that existing spans for `replica` cover **every** counter in `[lo .. hi]` with zero gaps. If any counter is missing, return `{ ok: false, spans }` unchanged.
3. **Already deleted fast path:** If every overlapping span is already `deleted === true`, return `{ ok: true, spans }` as a literal no-op (zero splitting!).
4. **Apply:** Split the first overlapping span at `lo` (if `first.start < lo`) and the last at `hi + 1` (if `last.end > hi`), then mark covered spans `deleted = true`. *(Because `delete` is commutative and idempotent on distinct targets in `src/fugue.ts`, applying the normalized interval refines both ascending and descending `deleteRun`s identically!)*

### 5.4 Span Traversal, Rendering, Insert Planning & Anchors

- **`buildSpanChildIndex(spans)` & `traverseSpansFast(spans, index)`:** $O(S \log S)$ index build + $O(S)$ explicit-stack DFS over spans (proving `expandSpanOrder(traverseSpansFast(spans)) == traverseTree(expandSpans(spans))`).
- **`renderSpanText(spans, index)`:** Concatenates `s.values` for non-deleted spans in DFS order (proved equal to `renderText(expandSpans(spans))`).
- **`planInsertSpan(spans, index, visIdx)`:**
  - If `visIdx - 1` lands at interior offset `0 <= off < s.len - 1` of a live span `s`: by Right-only-at-end and Left-only-at-start, returns `{ parent: { replica: s.id.replica, counter: s.id.counter + off + 1 }, side: "left" }` in $O(1)$ without touching the child index!
  - If it lands at the end of a span (`off === s.len - 1`): checks `index.rights[sIdx]` exactly as `planInsertFast` does.
  - Proved bit-for-bit equal to `planInsert(expandSpans(spans), visIdx)`.
- **`resolveSpanAnchor(spans, index, anchor)`:** Resolves `{ id, bias }` directly against span visible prefix lengths (proved equal to `resolveAnchor(expandSpans(spans), anchor)`).

---

## 6. Exact Theorem Transfer Matrix

Because LemmaScript translates each verified `.ts` module (`src/fugue.ts`, `src/fugue_log.ts`, `src/fugue_rle.ts`) into an independent self-contained Dafny file, `proofs/fugue_log_laws.dfy` and `proofs/fugue_rle_laws.dfy` prove mechanized refinement obligations against handwritten Dafny `Ref*` mirrors of the character-level core in [`src/fugue.ts`](src/fugue.ts) rather than importing [`src/fugue.dfy`](src/fugue.dfy) directly in one Dafny compilation unit. The correspondence between the `Ref*` mirrors and the untouched character core is checked by direct inspection and 500-seed / 45,000+ executable differential tests against `src/fugue.ts`.

Each refinement milestone establishes explicit obligations that lift specific named theorems from [`proofs/fugue_laws.dfy`](proofs/fugue_laws.dfy) under this compositional mirror-plus-differential-testing argument:

| Existing Theorem (`proofs/fugue_laws.dfy`) | Hypotheses Required | New Refinement Obligation | Transferred Guarantee |
|---|---|---|---|
| `ApplyOpBatchCheckedExact` | `isValidTree(nodes)` | `applyPackedBatchChecked` 1-line TS composition of verified `unpackLog` + `applyOpBatchChecked` (R1); `ApplySpanOpCheckedRefinesBatch` (R3) | Atomic accept/reject, unchanged state on failure, validity preservation for packed batches and span trees |
| `ApplyOpIdempotent`, `ApplyOpCommutative`, `StrongEventualConsistency` | `isValidTree(base)`, `CausalTrace(base, ops1)`, `CausalTrace(base, ops2)`, `multiset(ops1) == multiset(ops2)`, `PairwiseCompatible(ops1 + ops2)` | `UnpackPackRoundTrip` (R1), `ApplySpanOpCheckedRefinesBatch` (R3) | Any causal delivery permutation of compatible packed/span ops with equal expanded op multisets converges to identical `expandSpans` trees and rendered text |
| `TraversalBijection`, `VisibleIndexBijection`, `ReplicasAgreeOnListOrder` (17a), `TraceContents` (17b), `SubtreeContiguity`, `FugueNonInterleaving` | `isValidTree`, `CausalTrace`, `PairwiseCompatible` (per theorem) | `ValidSpanTreeExpandsValid`, `TraverseSpansRefinesCore`, `RenderSpanTextRefinesCore` (R3) | Full Strong List Specification and forward + backward non-interleaving hold for `SpanNode[]` |
| `PlanInsertExactPlacement`, `PlanInsertAfterFreshNode`, `PlanInsertBeforeFreshNode`, `RenderAfterDelete` | `isValidTree(nodes)`, `0 <= visIdx <= visibleCount(nodes)`, `isValidNodeId(newId)`, `findNodeIndex(nodes, newId) < 0` (fresh ID) | `PlanInsertSpanRefinesCore`, `ApplySpanOpCheckedRefinesBatch` (R3) | Exact local insert/delete placement and non-interleaving attachment on `SpanNode[]` |
| `CreateResolveAnchorRoundTrip` | `isValidTree(nodes)`, `0 <= visIdx <= visibleCount(nodes)`, valid `bias` | `CreateSpanAnchorRefinesCore` (if anchor creation is reimplemented on `SpanNode[]`) + `ResolveSpanAnchorRefinesCore` (R3) | Unconditional `resolveSpanAnchor(s, createSpanAnchor(s, i, bias)) == i` round-trip on `SpanNode[]` |
| `DvvExactMembership`, `ExportDeltaConverges` (Theorem 18) | `isValidTree(base)`, `CausalTrace` on unpacked causal logs `logA` and `logB`, `PairwiseCompatible(logA + logB)`, valid op IDs | `SpanDvvExactTreeMembership`, `CompressSyncStateMembershipEquiv`, `ExportSpanDeltaExact` (R2, `proofs/fugue_log_laws.dfy`; compositional cross-module corollary + 500-seed differential fuzzing against untouched `src/fugue.ts`) | Bidirectional compressed delta exchange via `VerifiedSpanSyncState` and `PackedOp[]` converges identically |

---

## 7. Complexity & Memory Cost Accounting

We explicitly distinguish three separate cost categories (where $N$ = logical characters including tombstones, $S$ = spans, $M$ = incoming characters, $K$ = incoming spans):

| Operation | Structural work | Character payload work | Allocation / copying |
|---|---|---|---|
| Local keystroke append | $O(S)$ array copy (or amortized $O(S)$) | $O(1)$ | Bounded $\le \text{MAX\_COALESCE\_SPAN\_LEN}$ ($O(1)$) |
| Local paste ($M$ chars) | $O(S)$ | $O(M)$ code-point split | 1 `SpanNode` + 1 `PackedOp` ($O(M)$ once) |
| Remote `insertRun` / `deleteRun` | $O(\log S)$ search + $O(S)$ splice | $O(M)$ validate/copy | $O(S + M)$ (0 on duplicate) |
| Full tree layout rebuild | $O(S \log S)$ index + $O(S)$ DFS | $O(N_{\text{vis}})$ string join | $O(S)$ index + $O(N_{\text{vis}})$ string |
| Snapshot save / wire encode | $O(K_{\text{log}})$ runs | $O(N)$ JSON string | $O(K_{\text{log}} + N)$ (~140–215× smaller than `v0.2` on pastes) |
| Adversarial fragmented ($S = N$) | $O(N \log N)$ rebuild | $O(N)$ | Same order as `v0.2` (requires Stage 3 B-tree to improve) |

In **R4**, runtime memory cleanup also addresses non-tree per-character structures in `FugueDoc` and `SyncClient`:
- `FugueDoc` op log stored as `PackedOp[]` (not `FugueOp[]`).
- `UndoEntry` target IDs compressed as `IdSpan[]` (preserving exact undo/redo order via `step: 1 | -1`).
- `SyncClient.unackedOps` stored as packed batches and ack-matched against `AckSpan[]` (eliminating per-character `unackedKeys: Set<string>` of 250k `"I:replica:counter"` strings).
- `FugueDoc` local edit path defers full-string materialization until `toString()` and updates cached visible-span offsets without rebuilding `ChildIndex` on every single keystroke (closing the `v0.2` per-keystroke local replay gap observed on `B1.1`–`B1.4` and `editing-traces`).

---

## 8. Milestone Plan & Acceptance Criteria

Each milestone delivers an independently useful, benchmarked, and reviewable result with zero regressions in existing verification (`npm run verify:all`, Dafny 4.11.0 + Z3 4.16.0, zero axioms).

### R1 · Verified Operation-Log Compression & Persistence
- **Deliverables:** `src/fugue_log.ts`, `proofs/fugue_log_laws.dfy`, `v3` snapshot encoder/decoder in `src/validate.ts` and `src/sync.ts`.
- **Proofs:** `UnpackPackRoundTrip`, `AppendPackedOpRefinesConcat`, `CompactPackedLogPreservesUnpack`, `PackedLogLogicalLenExact`, `PackSortedIdsMembershipExact`, `IterativeValidatorsExact`, plus overflow-safe interval checks (`applyPackedBatchChecked` is an unannotated 1-line TS composition of verified `unpackLog` and verified `applyOpBatchChecked`).
- **Preserved semantics:** Single compressed `causalLog`, `unacked` ID spans, explicit `atomicGroups` (fixing the History A vs. History B replacement-boundary bug both in memory and across `save()`/`load()`), separate `pendingPeerBatches`, non-causal committed-subset reload, `roomId`, `roomEpoch`, `rejectedRecoveryText`, and strict Unicode scalar values.
- **Acceptance:** Full Dafny verification + regression tests for History A vs. History B (in-memory reconnect and save/load) and non-causal committed `[Y]` with unacked `[X]` + differential round-trip fuzzing (including repeated Backspace descending deletes, emoji, and `MAX_SAFE_INT` edge cases) + measured snapshot benchmarks on 40k/250k pastes and real `editing-traces`.

### R2 · Verified Interval DVV & Compressed Wire Protocol
- **Deliverables:** `IdSpan`, `VerifiedSpanSyncState`, `isValidDvvEntries`, `isValidSpanSyncState`, `lookupDvvPrefixBinary`, `isOpKnownInSpanDvv`, `compressSyncState`, `computeSpanSyncState`, `rangeStatusInIdSpans`, `exportSpanDelta` in `src/fugue_log.ts`, proofs in `proofs/fugue_log_laws.dfy`, complete `v3` wire messages (`hello`, `welcome`, `ops`, `ack` spans, `rejected`) in `src/validate.ts`, `src/doc.ts`, and `src/sync.ts`, plus committed wire benchmark harness `scripts/bench-r2.ts`.
- **Proofs:** `SpanDvvExactTreeMembership`, `CompressSyncStateMembershipEquiv`, `ExportSpanDeltaExact`, `SpanDvvValidatorsExact` (zero cross-module axioms; compositional corollary lifting Theorem 18 `ExportDeltaConverges`).
- **Protocol verification:** Updated `specs/sync_protocol.qnt`, exhaustive TLC (`ProtocolSafetyInv` across all 10 invariants), **individual per-invariant mutation checks** (`scripts/mutate-protocol.mjs`, 12/12 mutants across 10/10 individual invariants including logical-cap bypass, ack-span mismatch, and partial-overlap reconnect loss), and intent-level `v3` MBT replay (`test/sync_mbt.mjs`; full frame-level Quint modeling is a follow-up, while real coalesced multi-intent and atomic-group reconnect batching at capacity is tested directly in `test/sync.test.ts`).
- **Acceptance:** All Dafny, TLC, individual per-invariant mutants, MBT, differential fuzzing, and `scripts/bench-r2.ts` wire payload benchmarks pass (measuring `hello`, `welcome`, `ack`, and `rejected` sizes at 40k/50k/250k, `B1.1`–`B1.4`, and real `editing-traces`).

### R3 · Verified In-Memory Span-Tree Refinement
- **Deliverables:** `src/fugue_rle.ts`, `proofs/fugue_rle_laws.dfy`, standalone differential test suite against `src/fugue.ts`.
- **Proofs:** `ValidSpanTreeExpandsValid`, `SplitPreservesSemantics`, `CoalescePreservesSemantics`, `CompatibleRightChainOverlapIsPrefix`, `ApplySpanOpCheckedRefinesBatch` (validate-before-split, literal no-op duplicate, single missing suffix, atomic reject), `TraverseSpansRefinesCore`, `RenderSpanTextRefinesCore`, `PlanInsertSpanRefinesCore`, `ResolveSpanAnchorRefinesCore`.
- **Acceptance:** Zero axioms/timeouts in Dafny + 500-seed multi-replica differential fuzzer comparing `SpanNode[]` vs. `FugueNode[]` under mid-span inserts, fragmented ascending/descending deletes, prefix overlaps, incompatible ID conflicts, and astral code points.

### R4 · Runtime Integration, Memory Cleanup & App Evaluation
- **Deliverables:** Back `FugueDoc` with verified `SpanNode[]` + `PackedOp[]` log; compress `UndoEntry` IDs and `SyncClient` unacked tracking; upgrade CoCount and Chorus together to `v0.3` on fresh storage namespaces.
- **Benchmarks & E2E:** Measure memory, payload sizes, and latency across realistic typing, 40k/250k pastes, repeated backspace, fragmented histories, reconnects, and adversarial $S = N$ workloads, plus full CoCount and Chorus Chromium E2E suites (including `localStorage` persistence at 40k–250k characters).
