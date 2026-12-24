/**
 * `fugue-lemmascript` — Formally Verified Local-First Fugue Text CRDT in TypeScript.
 *
 * Exports:
 *   - `src/fugue.ts`:    Dafny-verified Fugue CRDT tree core (11,865 VCs, 0 errors, 0 axioms)
 *   - `src/doc.ts`:      `FugueDoc` high-level collaborative document (delta sync, causal buffer,
 *                        tombstone-safe cursor anchors, single-press local undo/redo, JSON persistence)
 *   - `src/validate.ts`: Strict untrusted JSON parsers (`parseFugueOp`, `parseSyncState`,
 *                        `isSingleCodePoint`) and `chunkOps`
 *   - `src/sync.ts`:     Transport-agnostic `SyncClient` & `SyncRoom` (TLC-verified protocol)
 */

export * from "./fugue.js"
export * from "./doc.js"
export * from "./validate.js"
export * from "./sync.js"
