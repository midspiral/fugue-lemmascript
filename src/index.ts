/**
 * `fugue-lemmascript` — Formally Verified Local-First Fugue Text CRDT in TypeScript.
 *
 * Exports:
 *   - `src/fugue.ts`:     Dafny-verified Fugue CRDT tree core (15,292 VCs, 0 errors, 0 axioms)
 *   - `src/fugue_log.ts`: Dafny-verified R1/R2 operation-log compression, interval DVV, and
 *                         compressed causal delta export (149 VCs, 0 errors, 0 axioms)
 *   - `src/fugue_rle.ts`: Dafny-verified R3 in-memory span-tree refinement (span validity,
 *                         split/coalesce, O(S log S) compaction & child index, prefix-overlap
 *                         atomic apply, explicit-stack DFS, rendering, O(1) interior
 *                         `planInsertSpan`, anchors; 872 VCs, 0 axioms)
 *   - `src/doc.ts`:       `FugueDoc` high-level collaborative document (interval-DVV delta sync,
 *                         causal buffer, tombstone-safe cursor anchors, atomic undo/redo, JSON persistence)
 *   - `src/validate.ts`:  Strict untrusted JSON parsers (`parseFugueOp`, `parseSpanSyncState`,
 *                         `parsePackedLog`, `isSingleCodePoint`) and `chunkOps`
 *   - `src/sync.ts`:      Minimal DVV-delegating `SyncClient` & `SyncRoom` (immutable 52-bit CSPRNG
 *                         replica IDs, `v3` compressed wire protocol, required `roomId`, `roomEpoch`,
 *                         multi-chunk rejection recovery; TLC-verified over 9.98M distinct states)
 */

export * from "./fugue.js"
export * from "./fugue_log.js"
export * from "./fugue_rle.js"
export * from "./doc.js"
export * from "./validate.js"
export * from "./sync.js"
