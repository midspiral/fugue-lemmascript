/**
 * `fugue-lemmascript` — Formally Verified Local-First Fugue Text CRDT in TypeScript.
 *
 * Exports:
 *   - `src/fugue.ts`: Dafny-verified Fugue CRDT tree core (8,105 VCs, 0 errors, 0 axioms)
 *   - `src/doc.ts`:   `FugueDoc` high-level collaborative document (delta sync, causal buffer,
 *                     tombstone-safe cursor anchors, local undo/redo, JSON persistence)
 */

export * from "./fugue.js"
export * from "./doc.js"
