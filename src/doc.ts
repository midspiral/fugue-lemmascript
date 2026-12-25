/**
 * `FugueDoc` — Ergonomic Local-First Collaborative Text Document
 * backed by the Dafny-verified Fugue CRDT core (`src/fugue.ts`, 15,292 VCs, 0 errors, 0 axioms).
 *
 * Core CRDT operations execute Dafny-verified executable TypeScript directly from
 * `src/fugue.ts`:
 *   - `buildChildIndex` / `traverseTreeWithIndex` / `visibleOrderFast` / `renderFromOrderFast`
 *     (O(N log N) child index + O(N) explicit-stack DFS, proved equal to `traverseTree` / `renderText`)
 *   - `planInsertFast` (proved equal to `planInsert`), `createAnchorFromVisible` (unconditional round-trip),
 *     `resolveAnchorFast` (proved equal to `resolveAnchor`)
 *   - `canApplyOpFast` / `applyOpFast` / `applyOpBatchChecked` / `binaryFindNode` / `binaryFindInsertPos`
 *     for single ops and batches up to 32 ops
 *   - `computeVerifiedSyncState` / `exportDeltaVerified` (exact DVV membership & end-to-end convergence)
 *   - `remapUndoStack` (stale-ID elimination for batches up to 128 IDs)
 *
 * What stays outside Dafny in this TypeScript shell (covered by differential tests,
 * 3-replica chaos fuzzing, 600-run undo fuzzing, and Quint MBT):
 *   - Layout caching, `subscribe` notifications, causal pending buffer, `applyTextDiff`, JSON persistence
 *   - Equivalent O((N + M) log(N + M)) Map-indexed fast paths for large batches (`> 32` ops) in
 *     `applyRemoteOps` / `applyBatchChecked`, Set-accelerated `exportDelta`, and Map-backed undo
 *     remapping (`> 128` IDs).
 */

import {
  applyOpBatchChecked,
  applyOpFast,
  binaryFindInsertPos,
  binaryFindNode,
  buildChildIndex,
  canApplyOpFast,
  computeVerifiedSyncState,
  createAnchorFromVisible,
  exportDeltaVerified as coreExportDeltaVerified,
  idEq,
  idLess,
  makeInitialTree,
  planInsertFast,
  remapIdFast,
  remapUndoStack,
  renderFromOrderFast,
  resolveAnchorFast,
  traverseTreeWithIndex,
  visibleOrderFast,
  type AnchorBias,
  type ChildIndex,
  type CursorAnchor,
  type FugueId,
  type FugueNode,
  type FugueOp,
  type UndoEntry,
  type VerifiedSyncState,
} from "./fugue.js"
import { parseFugueOps, toWireSyncState, type ParseOpsOptions } from "./validate.js"

export type { ChildIndex, CursorAnchor, UndoEntry }

export interface SyncState {
  /** Contiguous causal prefix per replica: every counter `1..vv[r]` is integrated. */
  vv: Record<number, number>
  /** Out-of-order integrated dots above `vv[r]` (true Dotted Version Vector). */
  dots: string[]
  /** Set of deleted node IDs encoded as `"replica:counter"`. */
  deleted: string[]
}

interface TreeLayout {
  index: ChildIndex
  order: number[]
  vis: number[]
  text: string
}

function idKey(id: FugueId): string {
  return `${id.replica}:${id.counter}`
}

function opKey(op: FugueOp): string {
  return op.tag === "insert"
    ? `I:${op.id.replica}:${op.id.counter}`
    : `D:${op.target.replica}:${op.target.counter}`
}

function isPlainRecord(raw: unknown): raw is Record<string, unknown> {
  return typeof raw === "object" && raw !== null && !Array.isArray(raw)
}

function assertSafeInt(value: number, name: string): void {
  if (typeof value !== "number" || !Number.isSafeInteger(value)) {
    throw new Error(`${name} must be a safe integer (got ${String(value)})`)
  }
}

function assertSafeNonNegInt(value: number, name: string): void {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) {
    throw new Error(`${name} must be a non-negative safe integer (got ${String(value)})`)
  }
}

function cloneId(id: FugueId): FugueId {
  return { replica: id.replica, counter: id.counter }
}

function cloneNode(node: FugueNode): FugueNode {
  return {
    id: cloneId(node.id),
    parent: cloneId(node.parent),
    side: node.side,
    value: node.value,
    deleted: node.deleted,
  }
}

function cloneOp(op: FugueOp): FugueOp {
  return op.tag === "insert"
    ? {
        tag: "insert",
        id: cloneId(op.id),
        parent: cloneId(op.parent),
        side: op.side,
        value: op.value,
      }
    : {
        tag: "delete",
        target: cloneId(op.target),
      }
}

function isHighSurrogate(code: number): boolean {
  return code >= 0xd800 && code <= 0xdbff
}

function isLowSurrogate(code: number): boolean {
  return code >= 0xdc00 && code <= 0xdfff
}

/**
 * Remap an undo/redo stack using either Dafny-verified `remapUndoStack` (small batches)
 * or an equivalent O(M + K) Map-backed pass (huge batches like 20,000-char delete-undo).
 */
function remapStackFast(
  stack: UndoEntry[],
  oldIds: FugueId[],
  newIds: FugueId[],
): UndoEntry[] {
  if (stack.length === 0 || oldIds.length === 0 || oldIds.length !== newIds.length) {
    return stack
  }
  if (oldIds.length <= 128) {
    return remapUndoStack(stack, oldIds, newIds)
  }
  const map = new Map<string, FugueId>()
  for (let i = 0; i < oldIds.length; i++) {
    const key = idKey(oldIds[i])
    if (!map.has(key)) {
      map.set(key, newIds[i])
    }
  }
  const out: UndoEntry[] = new Array(stack.length)
  for (let i = 0; i < stack.length; i++) {
    const entry = stack[i]
    const nextIds: FugueId[] = new Array(entry.ids.length)
    for (let j = 0; j < entry.ids.length; j++) {
      const cur = entry.ids[j]
      nextIds[j] = map.get(idKey(cur)) ?? cur
    }
    const anchorMapped = map.get(idKey(entry.anchor.id)) ?? entry.anchor.id
    out[i] = {
      kind: entry.kind,
      ids: nextIds,
      values: entry.values,
      anchor: { id: anchorMapped, bias: entry.anchor.bias },
    }
  }
  return out
}

function remapGroupedStackFast(
  stack: UndoEntry[][],
  oldIds: FugueId[],
  newIds: FugueId[],
): UndoEntry[][] {
  if (stack.length === 0 || oldIds.length === 0 || oldIds.length !== newIds.length) {
    return stack
  }
  return stack.map((group) => remapStackFast(group, oldIds, newIds))
}

export class FugueDoc {
  readonly replicaId: number
  private nodes: FugueNode[]
  private counter = 0
  private pending: FugueOp[] = []
  private pendingKeys = new Set<string>()
  private opHistory: FugueOp[] = []
  private opHistoryKeys = new Set<string>()
  private undoStack: UndoEntry[][] = []
  private redoStack: UndoEntry[][] = []
  private listeners = new Set<(doc: FugueDoc) => void>()

  // Lazily computed from Dafny-verified `buildChildIndex` + `traverseTreeWithIndex` + `visibleOrderFast`
  private cachedLayout: TreeLayout | null = null

  constructor(replicaId: number) {
    if (typeof replicaId !== "number" || !Number.isSafeInteger(replicaId) || replicaId <= 0) {
      throw new Error(`replicaId must be a positive safe integer (got ${String(replicaId)})`)
    }
    this.replicaId = replicaId
    this.nodes = makeInitialTree()
  }

  private invalidateCache(): void {
    this.cachedLayout = null
  }

  private ensureLayout(): TreeLayout {
    if (this.cachedLayout === null) {
      const index = buildChildIndex(this.nodes)
      const order = traverseTreeWithIndex(this.nodes, index)
      const vis = visibleOrderFast(this.nodes, order)
      const text = renderFromOrderFast(this.nodes, vis)
      this.cachedLayout = { index, order, vis, text }
    }
    return this.cachedLayout
  }

  private notify(): void {
    for (const listener of this.listeners) {
      listener(this)
    }
  }

  /**
   * Subscribe to document mutations (local edits, undo/redo, and applied remote ops).
   * Returns an unsubscribe function.
   */
  subscribe(listener: (doc: FugueDoc) => void): () => void {
    this.listeners.add(listener)
    return () => {
      this.listeners.delete(listener)
    }
  }

  private recordOp(op: FugueOp): void {
    const key = opKey(op)
    if (!this.opHistoryKeys.has(key)) {
      this.opHistoryKeys.add(key)
      this.opHistory.push(cloneOp(op))
    }
  }

  /** Visible node count (code points for newly inserted text; excludes tombstones). */
  get length(): number {
    return this.ensureLayout().vis.length
  }

  /** Number of buffered out-of-order operations awaiting causal parents. */
  get pendingCount(): number {
    return this.pending.length
  }

  /** Total internal Fugue tree nodes (including root sentinel & tombstones). */
  get nodeCount(): number {
    return this.nodes.length
  }

  /** Current visible document text (computed by Dafny-verified `renderFromOrderFast`). */
  toString(): string {
    return this.ensureLayout().text
  }

  /** Returns the ordered array of visible node values (1 element per visible Fugue node). */
  getVisibleValues(): string[] {
    const layout = this.ensureLayout()
    const out: string[] = new Array(layout.vis.length)
    for (let i = 0; i < layout.vis.length; i++) {
      out[i] = this.nodes[layout.vis[i]].value
    }
    return out
  }

  /**
   * Convert a UTF-16 code-unit offset (e.g. HTML `<textarea>` `selectionStart`)
   * to a visible node offset on this document. Works identically for both new
   * 1-node-per-code-point emoji and legacy 2-node-surrogate documents.
   */
  utf16ToOffset(utf16Index: number): number {
    assertSafeInt(utf16Index, "utf16Index")
    const layout = this.ensureLayout()
    const clamped = Math.max(0, utf16Index)
    let utf16 = 0
    for (let i = 0; i < layout.vis.length; i++) {
      if (utf16 >= clamped) return i
      utf16 += this.nodes[layout.vis[i]].value.length
    }
    return layout.vis.length
  }

  /**
   * Convert a visible node offset (e.g. from `resolveAnchor`) back to a UTF-16
   * code-unit offset for HTML `<textarea>` `setSelectionRange`.
   */
  offsetToUtf16(nodeOffset: number): number {
    assertSafeInt(nodeOffset, "nodeOffset")
    const layout = this.ensureLayout()
    const clamped = Math.max(0, Math.min(nodeOffset, layout.vis.length))
    let utf16 = 0
    for (let i = 0; i < clamped; i++) {
      utf16 += this.nodes[layout.vis[i]].value.length
    }
    return utf16
  }

  /** Returns the current monotonic local counter for `this.replicaId`. */
  getCounter(): number {
    return this.counter
  }

  /** Advance the local counter floor (never moving backward) so dropped ops never reuse IDs. */
  setMinCounter(minCounter: number): void {
    assertSafeNonNegInt(minCounter, "minCounter")
    if (minCounter > this.counter) {
      this.counter = minCounter
    }
  }

  /**
   * Fast O(N) clone of an existing `FugueDoc` under a (possibly new) `replicaId`,
   * avoiding O(N^2) op-log replay on reconnect / `onWelcome`.
   */
  static cloneWithReplica(
    source: FugueDoc,
    replicaId: number,
    preserveCounter = false,
  ): FugueDoc {
    const doc = new FugueDoc(replicaId)
    doc.nodes = source.nodes.slice()
    doc.opHistory = source.opHistory.slice()
    doc.opHistoryKeys = new Set(source.opHistoryKeys)
    if (source.pending.length > 0) {
      doc.pending = source.pending.slice()
      doc.pendingKeys = new Set(source.pendingKeys)
    }
    let maxForReplica = preserveCounter ? source.counter : 0
    for (let i = 1; i < doc.nodes.length; i++) {
      const id = doc.nodes[i].id
      if (id.replica === replicaId && id.counter > maxForReplica) {
        maxForReplica = id.counter
      }
    }
    doc.counter = maxForReplica
    return doc
  }

  /** Returns a deep-cloned copy of the canonical ID-sorted Fugue tree. */
  getTree(): FugueNode[] {
    const out: FugueNode[] = new Array(this.nodes.length)
    for (let i = 0; i < this.nodes.length; i++) {
      out[i] = cloneNode(this.nodes[i])
    }
    return out
  }

  /** Returns deep-cloned visible (non-deleted) Fugue nodes in canonical document order. */
  getVisibleNodes(): FugueNode[] {
    const layout = this.ensureLayout()
    const out: FugueNode[] = new Array(layout.vis.length)
    for (let i = 0; i < layout.vis.length; i++) {
      out[i] = cloneNode(this.nodes[layout.vis[i]])
    }
    return out
  }

  /** Returns a deep-cloned copy of the full operation log in causal application order (for sync/inspection). */
  getOpLog(): FugueOp[] {
    const out: FugueOp[] = new Array(this.opHistory.length)
    for (let i = 0; i < this.opHistory.length; i++) {
      out[i] = cloneOp(this.opHistory[i])
    }
    return out
  }

  /**
   * Purely prepare a local insertion batch without mutating `this` until committed.
   * Ensures both `insert` and `undo`/`redo` are atomic (never half-mutated on error).
   */
  private prepareInsert(
    index: number,
    units: string[],
  ): {
    ops: FugueOp[]
    ids: FugueId[]
    anchor: CursorAnchor
    nextNodes: FugueNode[]
    nextCounter: number
  } {
    assertSafeInt(index, "index")
    if (units.length > Number.MAX_SAFE_INTEGER - this.counter) {
      throw new Error(
        `FugueDoc counter overflow: counter (${this.counter}) + insert length (${units.length}) exceeds Number.MAX_SAFE_INTEGER`,
      )
    }
    const layout = this.ensureLayout()
    const clamped = Math.max(0, Math.min(index, layout.vis.length))
    const rawAnchor = createAnchorFromVisible(this.nodes, layout.vis, clamped, "right")
    const anchor: CursorAnchor = { id: cloneId(rawAnchor.id), bias: rawAnchor.bias }
    const firstPlan = planInsertFast(this.nodes, layout.index, layout.vis, clamped)

    const ops: FugueOp[] = new Array(units.length)
    const ids: FugueId[] = new Array(units.length)
    const newNodes: FugueNode[] = new Array(units.length)

    let nextCounter = this.counter
    let prevId: FugueId | null = null
    for (let i = 0; i < units.length; i++) {
      const ch = units[i]
      nextCounter += 1
      const id: FugueId = { replica: this.replicaId, counter: nextCounter }
      const parent = i === 0 ? cloneId(firstPlan.parent) : cloneId(prevId!)
      const side = i === 0 ? firstPlan.side : "right"
      ops[i] = { tag: "insert", id: cloneId(id), parent: cloneId(parent), side, value: ch }
      ids[i] = cloneId(id)
      newNodes[i] = { id, parent, side, value: ch, deleted: false }
      prevId = id
    }

    let nextNodes: FugueNode[]
    if (ops.length === 1) {
      // Single-char edit delegates directly to Dafny-verified `applyOpFast`
      nextNodes = applyOpFast(this.nodes, cloneOp(ops[0]))
    } else {
      const pos = binaryFindInsertPos(this.nodes, newNodes[0].id)
      const lastNewId = newNodes[newNodes.length - 1].id
      if (
        pos <= this.nodes.length &&
        (pos === this.nodes.length || idLess(lastNewId, this.nodes[pos].id))
      ) {
        nextNodes = [...this.nodes.slice(0, pos), ...newNodes, ...this.nodes.slice(pos)]
      } else {
        nextNodes = this.nodes
        for (const op of ops) {
          nextNodes = applyOpFast(nextNodes, op)
        }
      }
    }

    return { ops, ids, anchor, nextNodes, nextCounter }
  }

  /**
   * Insert `text` at visible node offset `index` (`0 <= index <= this.length`).
   * Splits `text` by Unicode code point (never splitting UTF-16 surrogate pairs).
   */
  insert(index: number, text: string, recordUndo = true): FugueOp[] {
    assertSafeInt(index, "index")
    const units = Array.from(text)
    if (units.length === 0) return []

    const prepared = this.prepareInsert(index, units)
    this.nodes = prepared.nextNodes
    this.counter = prepared.nextCounter
    for (const op of prepared.ops) {
      this.recordOp(op)
    }
    this.invalidateCache()
    if (recordUndo) {
      this.undoStack.push([
        {
          kind: "insert",
          ids: prepared.ids,
          values: units,
          anchor: prepared.anchor,
        },
      ])
      this.redoStack = []
    }
    this.notify()
    return prepared.ops
  }

  /** Delete `count` visible nodes starting at `index`. */
  delete(index: number, count = 1, recordUndo = true): FugueOp[] {
    const res = this.deleteInternal(index, count)
    if (res.ops.length === 0) return []
    if (recordUndo && res.entry) {
      this.undoStack.push([res.entry])
      this.redoStack = []
    }
    this.notify()
    return res.ops
  }

  private deleteInternal(
    index: number,
    count: number,
  ): { ops: FugueOp[]; entry: UndoEntry | null } {
    assertSafeInt(index, "index")
    assertSafeInt(count, "count")
    const layout = this.ensureLayout()
    const len = layout.vis.length
    if (index < 0 || index >= len || count <= 0) return { ops: [], entry: null }
    const actualCount = Math.min(count, len - index)

    const rawAnchor = createAnchorFromVisible(this.nodes, layout.vis, index, "right")
    const anchor: CursorAnchor = { id: cloneId(rawAnchor.id), bias: rawAnchor.bias }
    const ids: FugueId[] = new Array(actualCount)
    const values: string[] = new Array(actualCount)
    const ops: FugueOp[] = new Array(actualCount)

    if (actualCount === 1) {
      const node = this.nodes[layout.vis[index]]
      ids[0] = cloneId(node.id)
      values[0] = node.value
      const op: FugueOp = { tag: "delete", target: cloneId(node.id) }
      ops[0] = op
      this.nodes = applyOpFast(this.nodes, op)
      this.recordOp(op)
    } else {
      const nextNodes = this.nodes.slice()
      for (let i = 0; i < actualCount; i++) {
        const nodeIdx = layout.vis[index + i]
        const node = nextNodes[nodeIdx]
        ids[i] = cloneId(node.id)
        values[i] = node.value
        const op: FugueOp = { tag: "delete", target: cloneId(node.id) }
        ops[i] = op
        nextNodes[nodeIdx] = {
          id: node.id,
          parent: node.parent,
          side: node.side,
          value: node.value,
          deleted: true,
        }
        this.recordOp(op)
      }
      this.nodes = nextNodes
    }

    this.invalidateCache()
    return { ops, entry: { kind: "delete", ids, values, anchor } }
  }

  /**
   * Atomically replace `deleteCount` visible nodes at `index` with `text`.
   * Records a single compound undo entry so Cmd/Ctrl+Z restores the replaced
   * selection in ONE press with no empty intermediate state.
   */
  replace(index: number, deleteCount: number, text: string, recordUndo = true): FugueOp[] {
    assertSafeInt(index, "index")
    assertSafeInt(deleteCount, "deleteCount")
    const units = Array.from(text)
    if (units.length > Number.MAX_SAFE_INTEGER - this.counter) {
      throw new Error(
        `FugueDoc counter overflow: counter (${this.counter}) + insert length (${units.length}) exceeds Number.MAX_SAFE_INTEGER`,
      )
    }
    if (deleteCount <= 0 && units.length === 0) return []
    if (deleteCount <= 0) return this.insert(index, text, recordUndo)
    if (units.length === 0) return this.delete(index, deleteCount, recordUndo)

    const delRes = this.deleteInternal(index, deleteCount)
    const prepared = this.prepareInsert(index, units)
    this.nodes = prepared.nextNodes
    this.counter = prepared.nextCounter
    for (const op of prepared.ops) {
      this.recordOp(op)
    }
    this.invalidateCache()

    if (recordUndo) {
      const group: UndoEntry[] = []
      if (delRes.entry) group.push(delRes.entry)
      group.push({
        kind: "insert",
        ids: prepared.ids,
        values: units,
        anchor: prepared.anchor,
      })
      this.undoStack.push(group)
      this.redoStack = []
    }
    const allOps = [...delRes.ops, ...prepared.ops]
    if (allOps.length > 0) this.notify()
    return allOps
  }

  /**
   * Create a tombstone-safe cursor anchor at visible node offset `index`.
   * Delegates directly to Dafny-verified `createAnchorFromVisible` (honors `bias`
   * at all offsets including `index === 0` with `bias === "left"`).
   */
  createAnchor(index: number, bias: AnchorBias = "right"): CursorAnchor {
    assertSafeInt(index, "index")
    const layout = this.ensureLayout()
    const anchor = createAnchorFromVisible(this.nodes, layout.vis, index, bias)
    return { id: cloneId(anchor.id), bias: anchor.bias }
  }

  /** Resolve a cursor anchor using Dafny-verified `resolveAnchorFast`. */
  resolveAnchor(anchor: CursorAnchor): number {
    const layout = this.ensureLayout()
    return resolveAnchorFast(this.nodes, layout.order, anchor.id, anchor.bias)
  }

  /**
   * Apply remote operations in ANY order (including duplicates or out-of-order ops
   * whose causal parents have not yet arrived).
   *   - Small batches (`<= 32` ops) execute Dafny-verified `canApplyOpFast` / `applyOpFast` directly.
   *   - Larger batches use an equivalent O((N + M) log(N + M)) Map-indexed pass + single `idLess` sort
   *     so loading or syncing 20,000+ ops finishes in milliseconds instead of O(N^2).
   *
   * Note: Strong Eventual Consistency requires unique `(replica, counter)` IDs across
   * concurrent writers (`PairwiseCompatible` in `proofs/fugue_laws.dfy`).
   */
  applyRemoteOps(ops: FugueOp[]): { applied: number; pending: number } {
    for (const op of ops) {
      const key = opKey(op)
      if (!this.pendingKeys.has(key)) {
        this.pendingKeys.add(key)
        this.pending.push(cloneOp(op))
      }
    }

    if (this.pending.length > 32) {
      return this.applyPendingBatchFast()
    }

    let applied = 0
    let progressed = true
    while (progressed) {
      progressed = false
      const stillPending: FugueOp[] = []
      const stillKeys = new Set<string>()

      for (const op of this.pending) {
        if (canApplyOpFast(this.nodes, op)) {
          const beforeLen = this.nodes.length
          const isDup =
            (op.tag === "insert" && binaryFindNode(this.nodes, op.id) >= 0) ||
            (op.tag === "delete" &&
              binaryFindNode(this.nodes, op.target) >= 0 &&
              this.nodes[binaryFindNode(this.nodes, op.target)].deleted)

          this.nodes = applyOpFast(this.nodes, op)
          if (op.tag === "insert" && op.id.replica === this.replicaId) {
            this.counter = Math.max(this.counter, op.id.counter)
          }
          this.recordOp(op)
          if (!isDup || this.nodes.length !== beforeLen) {
            applied += 1
          }
          progressed = true
        } else {
          const key = opKey(op)
          if (!stillKeys.has(key)) {
            stillKeys.add(key)
            stillPending.push(op)
          }
        }
      }

      this.pending = stillPending
      this.pendingKeys = stillKeys
    }

    if (applied > 0) {
      this.invalidateCache()
      this.notify()
    }
    return { applied, pending: this.pending.length }
  }

  /**
   * O((N + M) log(N + M)) batch equivalent of `applyRemoteOps` enforcing the exact
   * same `canApplyOp` rules (valid positive IDs, no left child of ROOT, causal parent
   * existence, duplicate compatibility) with a single final canonical `idLess` sort.
   */
  private applyPendingBatchFast(): { applied: number; pending: number } {
    const byId = new Map<string, FugueNode>()
    for (let i = 0; i < this.nodes.length; i++) {
      byId.set(idKey(this.nodes[i].id), this.nodes[i])
    }

    let applied = 0
    let mutated = false
    let progressed = true
    while (progressed) {
      progressed = false
      const stillPending: FugueOp[] = []
      const stillKeys = new Set<string>()

      for (const op of this.pending) {
        if (op.tag === "insert") {
          const validId = op.id.replica > 0 && op.id.counter > 0
          const badLeftRoot =
            op.parent.replica === 0 && op.parent.counter === 0 && op.side === "left"
          if (!validId || badLeftRoot || !byId.has(idKey(op.parent))) {
            const k = opKey(op)
            if (!stillKeys.has(k)) {
              stillKeys.add(k)
              stillPending.push(op)
            }
            continue
          }
          const kId = idKey(op.id)
          const existing = byId.get(kId)
          if (existing) {
            const compatible =
              idEq(existing.parent, op.parent) &&
              existing.side === op.side &&
              existing.value === op.value
            if (!compatible) {
              const k = opKey(op)
              if (!stillKeys.has(k)) {
                stillKeys.add(k)
                stillPending.push(op)
              }
              continue
            }
            if (op.id.replica === this.replicaId) {
              this.counter = Math.max(this.counter, op.id.counter)
            }
            this.recordOp(op)
            progressed = true
          } else {
            byId.set(kId, {
              id: op.id,
              parent: op.parent,
              side: op.side,
              value: op.value,
              deleted: false,
            })
            if (op.id.replica === this.replicaId) {
              this.counter = Math.max(this.counter, op.id.counter)
            }
            this.recordOp(op)
            applied += 1
            mutated = true
            progressed = true
          }
        } else {
          const validTarget = op.target.replica > 0 && op.target.counter > 0
          const existing = validTarget ? byId.get(idKey(op.target)) : undefined
          if (!existing) {
            const k = opKey(op)
            if (!stillKeys.has(k)) {
              stillKeys.add(k)
              stillPending.push(op)
            }
            continue
          }
          if (!existing.deleted) {
            byId.set(idKey(op.target), {
              id: existing.id,
              parent: existing.parent,
              side: existing.side,
              value: existing.value,
              deleted: true,
            })
            applied += 1
            mutated = true
          }
          this.recordOp(op)
          progressed = true
        }
      }

      this.pending = stillPending
      this.pendingKeys = stillKeys
    }

    if (mutated) {
      const nextNodes = Array.from(byId.values())
      nextNodes.sort((a, b) => (idLess(a.id, b.id) ? -1 : idEq(a.id, b.id) ? 0 : 1))
      this.nodes = nextNodes
      this.invalidateCache()
      this.notify()
    }
    return { applied, pending: this.pending.length }
  }

  /**
   * Atomically validate and apply a causally ordered batch of ops.
   *   - Small batches (`<= 32` ops) execute Dafny-verified `applyOpBatchChecked` directly.
   *   - Larger batches execute an equivalent O((N + M) log(N + M)) staged validation pass
   *     so server ingestion of 10k-char pastes finishes in milliseconds without mutating on failure.
   */
  applyBatchChecked(ops: FugueOp[]): { ok: boolean; applied: FugueOp[] } {
    const clonedOps = ops.map(cloneOp)
    if (clonedOps.length <= 32) {
      const res = applyOpBatchChecked(this.nodes, clonedOps)
      if (!res.ok) return { ok: false, applied: [] }
      const newlyApplied: FugueOp[] = []
      for (const op of clonedOps) {
        const key = opKey(op)
        if (!this.opHistoryKeys.has(key)) {
          newlyApplied.push(cloneOp(op))
          this.recordOp(op)
        }
        if (op.tag === "insert" && op.id.replica === this.replicaId) {
          this.counter = Math.max(this.counter, op.id.counter)
        }
      }
      this.nodes = res.nodes
      if (newlyApplied.length > 0) {
        this.invalidateCache()
        this.notify()
      }
      return { ok: true, applied: newlyApplied }
    }

    const byId = new Map<string, FugueNode>()
    for (let i = 0; i < this.nodes.length; i++) {
      byId.set(idKey(this.nodes[i].id), this.nodes[i])
    }

    const newlyApplied: FugueOp[] = []
    const stagedHistoryKeys = new Set<string>()
    let mutated = false

    for (const op of clonedOps) {
      if (op.tag === "insert") {
        if (op.id.replica <= 0 || op.id.counter <= 0) return { ok: false, applied: [] }
        if (op.parent.replica === 0 && op.parent.counter === 0 && op.side === "left") {
          return { ok: false, applied: [] }
        }
        if (!byId.has(idKey(op.parent))) return { ok: false, applied: [] }
        const kId = idKey(op.id)
        const existing = byId.get(kId)
        if (existing) {
          if (
            !idEq(existing.parent, op.parent) ||
            existing.side !== op.side ||
            existing.value !== op.value
          ) {
            return { ok: false, applied: [] }
          }
        } else {
          byId.set(kId, {
            id: op.id,
            parent: op.parent,
            side: op.side,
            value: op.value,
            deleted: false,
          })
          mutated = true
        }
      } else {
        if (op.target.replica <= 0 || op.target.counter <= 0) return { ok: false, applied: [] }
        const kId = idKey(op.target)
        const existing = byId.get(kId)
        if (!existing) return { ok: false, applied: [] }
        if (!existing.deleted) {
          byId.set(kId, {
            id: existing.id,
            parent: existing.parent,
            side: existing.side,
            value: existing.value,
            deleted: true,
          })
          mutated = true
        }
      }

      const key = opKey(op)
      if (!this.opHistoryKeys.has(key) && !stagedHistoryKeys.has(key)) {
        stagedHistoryKeys.add(key)
        newlyApplied.push(cloneOp(op))
      }
    }

    // Batch is 100% causally valid — commit atomically!
    for (const op of clonedOps) {
      this.recordOp(op)
      if (op.tag === "insert" && op.id.replica === this.replicaId) {
        this.counter = Math.max(this.counter, op.id.counter)
      }
    }
    if (mutated) {
      const nextNodes = Array.from(byId.values())
      nextNodes.sort((a, b) => (idLess(a.id, b.id) ? -1 : idEq(a.id, b.id) ? 0 : 1))
      this.nodes = nextNodes
      this.invalidateCache()
      this.notify()
    }
    return { ok: true, applied: newlyApplied }
  }

  /** Dafny-verified Dotted Version Vector summary (`computeVerifiedSyncState`, Theorem 15a). */
  getVerifiedSyncState(): VerifiedSyncState {
    const state = computeVerifiedSyncState(this.nodes)
    return {
      entries: state.entries,
      dots: state.dots.map(cloneId),
      deleted: state.deleted.map(cloneId),
    }
  }

  /** Compact wire Dotted Version Vector sync summary (backed by Dafny-verified `computeVerifiedSyncState`). */
  getSyncState(): SyncState {
    return toWireSyncState(computeVerifiedSyncState(this.nodes))
  }

  /**
   * Export only the operations missing from a Dafny-verified `VerifiedSyncState`
   * using Dafny-verified `exportDeltaVerified` (Theorem 15b).
   */
  exportDeltaVerified(remoteState: VerifiedSyncState): FugueOp[] {
    return coreExportDeltaVerified(this.opHistory, remoteState).map(cloneOp)
  }

  /**
   * Export only the operations missing from `remoteState` in causal order!
   * Safe even when `remoteState` has out-of-order gaps (Dotted Version Vector).
   */
  exportDelta(remoteState: SyncState): FugueOp[] {
    const remoteDots = new Set(remoteState.dots)
    const remoteDeleted = new Set(remoteState.deleted)
    const out: FugueOp[] = []
    for (const op of this.opHistory) {
      if (op.tag === "insert") {
        const prefix = remoteState.vv[op.id.replica] ?? 0
        if (op.id.counter > prefix && !remoteDots.has(idKey(op.id))) {
          out.push(cloneOp(op))
        }
      } else {
        if (!remoteDeleted.has(idKey(op.target))) {
          out.push(cloneOp(op))
        }
      }
    }
    return out
  }

  /** Apply an exported delta from another peer. */
  applyDelta(delta: FugueOp[]): { applied: number; pending: number } {
    return this.applyRemoteOps(delta)
  }

  canUndo(): boolean {
    return this.undoStack.length > 0
  }

  canRedo(): boolean {
    return this.redoStack.length > 0
  }

  private applyInverseEntry(
    entry: UndoEntry,
    mode: "undo" | "redo",
    otherUndo: UndoEntry[][],
    otherRedo: UndoEntry[][],
    extraEntries: UndoEntry[],
  ): {
    ops: FugueOp[]
    inverse: UndoEntry
    nextUndo: UndoEntry[][]
    nextRedo: UndoEntry[][]
    nextExtra: UndoEntry[]
  } {
    const isDeleteAction =
      (mode === "undo" && entry.kind === "insert") ||
      (mode === "redo" && entry.kind === "delete")

    if (isDeleteAction) {
      const ops: FugueOp[] = []
      const nextNodes = this.nodes.slice()
      for (const id of entry.ids) {
        const idx = binaryFindNode(nextNodes, id)
        if (idx >= 0) {
          const cur = nextNodes[idx]
          const op: FugueOp = { tag: "delete", target: cloneId(id) }
          if (!cur.deleted) {
            nextNodes[idx] = {
              id: cur.id,
              parent: cur.parent,
              side: cur.side,
              value: cur.value,
              deleted: true,
            }
          }
          ops.push(op)
        }
      }
      this.nodes = nextNodes
      for (const op of ops) this.recordOp(op)
      this.invalidateCache()
      return {
        ops,
        inverse: entry,
        nextUndo: otherUndo,
        nextRedo: otherRedo,
        nextExtra: extraEntries,
      }
    }

    // Re-insert using left-neighbor "right" anchor and remap all stale IDs atomically
    const pos = this.resolveAnchor(entry.anchor)
    const prepared = this.prepareInsert(pos, entry.values)
    const nextUndo = remapGroupedStackFast(otherUndo, entry.ids, prepared.ids)
    const nextRedo = remapGroupedStackFast(otherRedo, entry.ids, prepared.ids)
    const nextExtra = remapStackFast(extraEntries, entry.ids, prepared.ids)
    const remappedAnchor: CursorAnchor = {
      id:
        prepared.ids.length === entry.ids.length
          ? remapIdFast(entry.anchor.id, entry.ids, prepared.ids)
          : entry.anchor.id,
      bias: entry.anchor.bias,
    }

    this.nodes = prepared.nextNodes
    this.counter = prepared.nextCounter
    for (const op of prepared.ops) this.recordOp(op)
    this.invalidateCache()
    return {
      ops: prepared.ops,
      inverse: {
        kind: entry.kind,
        ids: prepared.ids,
        values: entry.values,
        anchor: remappedAnchor,
      },
      nextUndo,
      nextRedo,
      nextExtra,
    }
  }

  /**
   * Atomic, stack-safe local-only collaborative Undo:
   *   - Undoing an insert deletes those node IDs (tombstones).
   *   - Undoing a delete re-inserts at its left-neighbor `"right"` anchor (Theorem 16)
   *     and remaps stale IDs across both stacks.
   *   - Undoing a `replace` (e.g. from `applyTextDiff`) reverses insert + delete in ONE press.
   */
  undo(): FugueOp[] {
    if (this.undoStack.length === 0) return []
    const group = this.undoStack[this.undoStack.length - 1]
    let nextUndo = this.undoStack.slice(0, -1)
    let nextRedo = this.redoStack
    let remaining = group.slice()
    const inverseReversed: UndoEntry[] = []
    const allOps: FugueOp[] = []

    while (remaining.length > 0) {
      const entry = remaining[remaining.length - 1]
      const tail = remaining.slice(0, -1)
      const step = this.applyInverseEntry(entry, "undo", nextUndo, nextRedo, [
        ...tail,
        ...inverseReversed,
      ])
      allOps.push(...step.ops)
      nextUndo = step.nextUndo
      nextRedo = step.nextRedo
      remaining = step.nextExtra.slice(0, tail.length)
      inverseReversed.splice(0, inverseReversed.length, ...step.nextExtra.slice(tail.length), step.inverse)
    }

    this.undoStack = nextUndo
    this.redoStack = [...nextRedo, inverseReversed.reverse()]
    if (allOps.length > 0) this.notify()
    return allOps
  }

  /** Atomic, stack-safe local-only collaborative Redo. */
  redo(): FugueOp[] {
    if (this.redoStack.length === 0) return []
    const group = this.redoStack[this.redoStack.length - 1]
    let nextUndo = this.undoStack
    let nextRedo = this.redoStack.slice(0, -1)
    let remaining = group.slice()
    const inverseForward: UndoEntry[] = []
    const allOps: FugueOp[] = []

    while (remaining.length > 0) {
      const entry = remaining[0]
      const tail = remaining.slice(1)
      const step = this.applyInverseEntry(entry, "redo", nextUndo, nextRedo, [
        ...tail,
        ...inverseForward,
      ])
      allOps.push(...step.ops)
      nextUndo = step.nextUndo
      nextRedo = step.nextRedo
      remaining = step.nextExtra.slice(0, tail.length)
      inverseForward.splice(0, inverseForward.length, ...step.nextExtra.slice(tail.length), step.inverse)
    }

    this.undoStack = [...nextUndo, inverseForward]
    this.redoStack = nextRedo
    if (allOps.length > 0) this.notify()
    return allOps
  }

  /** Serialize document state cleanly to JSON for localStorage / IndexedDB / disk. */
  save(): string {
    return JSON.stringify({
      version: 1,
      replicaId: this.replicaId,
      counter: this.counter,
      ops: this.opHistory,
      pending: this.pending,
    })
  }

  /** Restore a `FugueDoc` from a saved JSON snapshot (optionally assigning a new replicaId). */
  static load(
    json: string,
    overrideReplicaId?: number,
    options: ParseOpsOptions = {},
  ): FugueDoc {
    const raw: unknown = JSON.parse(json)
    if (!isPlainRecord(raw)) {
      throw new Error("Invalid FugueDoc snapshot: expected a JSON object")
    }
    if (raw.version !== 1) {
      throw new Error(`Invalid FugueDoc snapshot: expected version 1 (got ${String(raw.version)})`)
    }
    if (typeof raw.replicaId !== "number" || !Number.isSafeInteger(raw.replicaId) || raw.replicaId <= 0) {
      throw new Error(
        `Invalid FugueDoc snapshot: replicaId must be a positive safe integer (got ${String(raw.replicaId)})`,
      )
    }
    if (typeof raw.counter !== "number" || !Number.isSafeInteger(raw.counter) || raw.counter < 0) {
      throw new Error(
        `Invalid FugueDoc snapshot: counter must be a non-negative safe integer (got ${String(raw.counter)})`,
      )
    }
    const maxOps = options.maxOps ?? 200_000
    assertSafeNonNegInt(maxOps, "maxOps")
    const parseOpts: ParseOpsOptions = {
      maxOps,
      allowLegacySurrogate: options.allowLegacySurrogate ?? false,
    }
    const ops = parseFugueOps(raw.ops, parseOpts)
    if (!ops) {
      throw new Error("Invalid FugueDoc snapshot: malformed ops array")
    }
    let pending: FugueOp[] = []
    if (raw.pending !== undefined) {
      const parsedPending = parseFugueOps(raw.pending, parseOpts)
      if (!parsedPending) {
        throw new Error("Invalid FugueDoc snapshot: malformed pending array")
      }
      pending = parsedPending
    }
    const effectiveReplicaId = overrideReplicaId ?? raw.replicaId
    const doc = new FugueDoc(effectiveReplicaId)
    doc.applyRemoteOps(ops)
    if (pending.length > 0) {
      doc.applyRemoteOps(pending)
    }
    for (const op of doc.pending) {
      if (op.tag === "insert" && op.id.replica === effectiveReplicaId) {
        doc.counter = Math.max(doc.counter, op.id.counter)
      }
    }
    if (overrideReplicaId === undefined || overrideReplicaId === raw.replicaId) {
      doc.counter = Math.max(doc.counter, raw.counter)
    }
    return doc
  }

  /** Convenience helper: compare exact canonical Fugue trees between two docs. */
  static treesEqual(a: FugueDoc, b: FugueDoc): boolean {
    const ta = a.nodes
    const tb = b.nodes
    if (ta.length !== tb.length) return false
    for (let i = 0; i < ta.length; i++) {
      if (
        !idEq(ta[i].id, tb[i].id) ||
        !idEq(ta[i].parent, tb[i].parent) ||
        ta[i].side !== tb[i].side ||
        ta[i].value !== tb[i].value ||
        ta[i].deleted !== tb[i].deleted
      ) {
        return false
      }
    }
    return true
  }
}

/** Convert a UTF-16 code-unit offset (e.g. HTML `<textarea>` `selectionStart`) to a code-point offset. */
export function utf16ToCodePointOffset(text: string, utf16Offset: number): number {
  assertSafeInt(utf16Offset, "utf16Offset")
  const clamped = Math.max(0, Math.min(utf16Offset, text.length))
  let cp = 0
  let i = 0
  while (i < clamped) {
    const code = text.codePointAt(i)!
    i += code > 0xffff ? 2 : 1
    cp += 1
  }
  return cp
}

/** Convert a code-point offset back to a UTF-16 code-unit offset. */
export function codePointToUtf16Offset(text: string, cpOffset: number): number {
  assertSafeInt(cpOffset, "cpOffset")
  let cp = 0
  let i = 0
  while (i < text.length && cp < cpOffset) {
    const code = text.codePointAt(i)!
    i += code > 0xffff ? 2 : 1
    cp += 1
  }
  return i
}

/**
 * Minimal prefix / suffix diff over `doc`'s actual visible node values, translating
 * a controlled `<textarea>` or `<input>` update (`nextText`) into exact Fugue CRDT ops.
 *
 * Works seamlessly on BOTH:
 *   - New 1-node-per-code-point documents (concurrent emoji edits never split surrogates)
 *   - Legacy v1 snapshots where an emoji was stored as two UTF-16 surrogate nodes
 */
export function applyTextDiff(doc: FugueDoc, nextText: string): FugueOp[] {
  const prevText = doc.toString()
  if (prevText === nextText) return []

  const prevUnits = doc.getVisibleValues()
  let start = 0
  let nextStart = 0
  while (
    start < prevUnits.length &&
    nextStart + prevUnits[start].length <= nextText.length &&
    nextText.startsWith(prevUnits[start], nextStart)
  ) {
    nextStart += prevUnits[start].length
    start += 1
  }

  let prevEnd = prevUnits.length
  let nextEnd = nextText.length
  while (
    prevEnd > start &&
    nextEnd - prevUnits[prevEnd - 1].length >= nextStart &&
    nextText.endsWith(prevUnits[prevEnd - 1], nextEnd)
  ) {
    nextEnd -= prevUnits[prevEnd - 1].length
    prevEnd -= 1
  }

  // Never split a UTF-16 surrogate pair in either `prevUnits` (legacy 2-node emoji) or `nextText`
  if (start > 0 && nextStart > 0) {
    const prevCh = prevUnits[start - 1]
    const prevEndsHigh =
      prevCh.length > 0 && isHighSurrogate(prevCh.charCodeAt(prevCh.length - 1))
    const prevStartsLow =
      start < prevUnits.length &&
      prevUnits[start].length > 0 &&
      isLowSurrogate(prevUnits[start].charCodeAt(0))
    const nextStartsLow =
      nextStart < nextText.length && isLowSurrogate(nextText.charCodeAt(nextStart))
    if (prevEndsHigh && (prevStartsLow || nextStartsLow)) {
      start -= 1
      nextStart -= prevCh.length
    }
  }

  if (prevEnd < prevUnits.length && nextEnd < nextText.length) {
    const nextCh = prevUnits[prevEnd]
    const nextStartsLow = nextCh.length > 0 && isLowSurrogate(nextCh.charCodeAt(0))
    const prevEndsHigh =
      prevEnd > start &&
      prevUnits[prevEnd - 1].length > 0 &&
      isHighSurrogate(prevUnits[prevEnd - 1].charCodeAt(prevUnits[prevEnd - 1].length - 1))
    const nextEndsHigh =
      nextEnd > nextStart && isHighSurrogate(nextText.charCodeAt(nextEnd - 1))
    if (nextStartsLow && (prevEndsHigh || nextEndsHigh)) {
      nextEnd += nextCh.length
      prevEnd += 1
    }
  }

  const delCount = prevEnd - start
  const insText = nextText.slice(nextStart, nextEnd)
  return doc.replace(start, delCount, insText)
}
