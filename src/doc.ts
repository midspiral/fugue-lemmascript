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
import {
  computeSpanSyncState,
  DEFAULT_MAX_RUN_LEN,
  exportSpanDelta,
  packLog,
  unpackLog,
  type PackedOp,
  type VerifiedSpanSyncState,
} from "./fugue_log.js"
import {
  encodePackedLog,
  fromWireSpanSyncState,
  isStrictPackedOp,
  parsePackedLog,
  splitUnicodeScalarsStrict,
  toWireSpanSyncState,
  type WireSpanSyncState,
} from "./validate.js"

export type { ChildIndex, CursorAnchor, UndoEntry }

/** Compact `v3` wire Dotted Version Vector (`{ vv, dots: WireIdSpan[], deleted: WireIdSpan[] }`). */
export type SyncState = WireSpanSyncState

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

function cloneFugueOp(op: FugueOp): FugueOp {
  if (op.tag === "insert") {
    return {
      tag: "insert",
      id: { replica: op.id.replica, counter: op.id.counter },
      parent: { replica: op.parent.replica, counter: op.parent.counter },
      side: op.side,
      value: op.value,
    }
  }
  return {
    tag: "delete",
    target: { replica: op.target.replica, counter: op.target.counter },
  }
}

function cloneFugueOpList(ops: readonly FugueOp[]): FugueOp[] {
  const out: FugueOp[] = new Array(ops.length)
  for (let i = 0; i < ops.length; i++) {
    out[i] = cloneFugueOp(ops[i])
  }
  return out
}

function cloneFugueNode(n: FugueNode): FugueNode {
  return {
    id: { replica: n.id.replica, counter: n.id.counter },
    parent: { replica: n.parent.replica, counter: n.parent.counter },
    side: n.side,
    value: n.value,
    deleted: n.deleted,
  }
}

function clonePackedOp(op: PackedOp): PackedOp {
  if (op.tag === "insertRun") {
    return {
      tag: "insertRun",
      id: { replica: op.id.replica, counter: op.id.counter },
      parent: { replica: op.parent.replica, counter: op.parent.counter },
      side: op.side,
      values: op.values.slice(),
    }
  }
  return {
    tag: "deleteRun",
    replica: op.replica,
    start: op.start,
    len: op.len,
    step: op.step,
  }
}

function clonePackedLog(log: readonly PackedOp[]): PackedOp[] {
  const out: PackedOp[] = new Array(log.length)
  for (let i = 0; i < log.length; i++) {
    out[i] = clonePackedOp(log[i])
  }
  return out
}

function isHighSurrogate(code: number): boolean {
  return code >= 0xd800 && code <= 0xdbff
}

function isLowSurrogate(code: number): boolean {
  return code >= 0xdc00 && code <= 0xdfff
}

function isLoneHighSurrogate(s: string): boolean {
  return s.length === 1 && isHighSurrogate(s.charCodeAt(0))
}

function isLoneLowSurrogate(s: string): boolean {
  return s.length === 1 && isLowSurrogate(s.charCodeAt(0))
}

/**
 * Normalize legacy 2-node UTF-16 surrogate pairs (e.g. `["\uD83D", "\uDE00"]`) into valid
 * single Unicode code points (`["😀"]`) before re-inserting on undo/redo so restored
 * insert ops always satisfy strict live wire parsing (`isSingleCodePoint`).
 */
function normalizeRestoredUnits(
  ids: FugueId[],
  values: string[],
): {
  units: string[]
  unitIndexForOld: number[]
  normalized: boolean
} {
  let needsNormalization = false
  for (let i = 0; i < values.length; i++) {
    const v = values[i]
    if (v.length === 1) {
      const code = v.charCodeAt(0)
      if (isHighSurrogate(code) || isLowSurrogate(code)) {
        needsNormalization = true
        break
      }
    }
  }
  if (!needsNormalization) {
    return { units: values, unitIndexForOld: [], normalized: false }
  }

  const units: string[] = []
  const unitIndexForOld: number[] = new Array(ids.length)
  let i = 0
  while (i < values.length) {
    const v = values[i]
    if (isLoneHighSurrogate(v) && i + 1 < values.length && isLoneLowSurrogate(values[i + 1])) {
      const unitIdx = units.length
      units.push(v + values[i + 1])
      if (i < ids.length) unitIndexForOld[i] = unitIdx
      if (i + 1 < ids.length) unitIndexForOld[i + 1] = unitIdx
      i += 2
    } else if (isLoneHighSurrogate(v) || isLoneLowSurrogate(v)) {
      const unitIdx = units.length
      units.push("\uFFFD")
      if (i < ids.length) unitIndexForOld[i] = unitIdx
      i += 1
    } else {
      const unitIdx = units.length
      units.push(v)
      if (i < ids.length) unitIndexForOld[i] = unitIdx
      i += 1
    }
  }
  return { units, unitIndexForOld, normalized: true }
}

function remapStackWithMap(
  stack: UndoEntry[],
  idMap: Map<string, FugueId>,
  collapsedValueByNewId: Map<string, string>,
): UndoEntry[] {
  if (stack.length === 0 || idMap.size === 0) return stack
  const out: UndoEntry[] = new Array(stack.length)
  for (let i = 0; i < stack.length; i++) {
    const entry = stack[i]
    const nextIds: FugueId[] = []
    const nextValues: string[] = []
    let j = 0
    while (j < entry.ids.length) {
      const mapped = idMap.get(idKey(entry.ids[j])) ?? entry.ids[j]
      const mappedKey = idKey(mapped)
      const collapsedVal = collapsedValueByNewId.get(mappedKey)
      if (collapsedVal !== undefined) {
        if (j + 1 < entry.ids.length) {
          const nextMapped = idMap.get(idKey(entry.ids[j + 1])) ?? entry.ids[j + 1]
          if (idEq(mapped, nextMapped)) {
            nextIds.push(mapped)
            nextValues.push(collapsedVal)
            j += 2
            continue
          }
        }
        if (nextIds.length === 0 || !idEq(nextIds[nextIds.length - 1], mapped)) {
          nextIds.push(mapped)
          nextValues.push(collapsedVal)
        }
        j += 1
        continue
      }
      nextIds.push(mapped)
      nextValues.push(entry.values[j])
      j += 1
    }
    const anchorMapped = idMap.get(idKey(entry.anchor.id)) ?? entry.anchor.id
    out[i] = {
      kind: entry.kind,
      ids: nextIds,
      values: nextValues,
      anchor: { id: anchorMapped, bias: entry.anchor.bias },
    }
  }
  return out
}

function remapGroupedStackWithMap(
  stack: UndoEntry[][],
  idMap: Map<string, FugueId>,
  collapsedValueByNewId: Map<string, string>,
): UndoEntry[][] {
  if (stack.length === 0 || idMap.size === 0) return stack
  return stack.map((group) => remapStackWithMap(group, idMap, collapsedValueByNewId))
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
  private cachedPackedOpLog: PackedOp[] | null = null
  private undoStack: UndoEntry[][] = []
  private redoStack: UndoEntry[][] = []
  private listeners = new Set<(doc: FugueDoc) => void>()

  // Lazily computed from Dafny-verified `buildChildIndex` + `traverseTreeWithIndex` + `visibleOrderFast`
  private cachedLayout: TreeLayout | null = null

  constructor(replicaId: number) {
    if (!Number.isInteger(replicaId) || replicaId <= 0) {
      throw new Error(`replicaId must be a positive integer (got ${replicaId})`)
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
      this.opHistory.push(op)
      this.cachedPackedOpLog = null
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
    if (Number.isInteger(minCounter) && minCounter > this.counter) {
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

  /** Returns a defensive copy of the canonical ID-sorted Fugue tree. */
  getTree(): FugueNode[] {
    const out: FugueNode[] = new Array(this.nodes.length)
    for (let i = 0; i < this.nodes.length; i++) {
      out[i] = cloneFugueNode(this.nodes[i])
    }
    return out
  }

  /** Returns defensive copies of all visible (non-deleted) Fugue nodes in canonical document order. */
  getVisibleNodes(): FugueNode[] {
    const layout = this.ensureLayout()
    return layout.vis.map((i) => cloneFugueNode(this.nodes[i]))
  }

  /** Returns a defensive copy of the full operation log in causal application order (for sync/inspection). */
  getOpLog(): FugueOp[] {
    return cloneFugueOpList(this.opHistory)
  }

  /** Returns the current length of the applied operation log in O(1). */
  getOpLogLength(): number {
    return this.opHistory.length
  }

  /** Returns defensive copies of applied operations from `start` onward in exact causal application order. */
  getOpLogSlice(start: number): FugueOp[] {
    if (start >= this.opHistory.length) return []
    const begin = Math.max(0, start)
    const out: FugueOp[] = new Array(this.opHistory.length - begin)
    for (let i = begin; i < this.opHistory.length; i++) {
      out[i - begin] = cloneFugueOp(this.opHistory[i])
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
    const layout = this.ensureLayout()
    const clamped = Math.max(0, Math.min(index, layout.vis.length))
    const anchor = createAnchorFromVisible(this.nodes, layout.vis, clamped, "right")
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
      const parent = i === 0 ? firstPlan.parent : prevId!
      const side = i === 0 ? firstPlan.side : "right"
      ops[i] = { tag: "insert", id, parent, side, value: ch }
      ids[i] = id
      newNodes[i] = { id, parent, side, value: ch, deleted: false }
      prevId = id
    }

    let nextNodes: FugueNode[]
    if (ops.length === 1) {
      // Single-char edit delegates directly to Dafny-verified `applyOpFast`
      nextNodes = applyOpFast(this.nodes, ops[0])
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
   * Splits `text` by Unicode scalar value (rejecting lone UTF-16 surrogates so
   * invalid values can never enter history or break subsequent `save()` calls).
   */
  insert(index: number, text: string, recordUndo = true): FugueOp[] {
    const units = splitUnicodeScalarsStrict(text)
    if (!units) {
      throw new Error("Invalid Unicode string: lone UTF-16 surrogates are not allowed")
    }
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
    const layout = this.ensureLayout()
    const len = layout.vis.length
    if (index < 0 || index >= len || count <= 0) return { ops: [], entry: null }
    const actualCount = Math.min(count, len - index)

    const anchor = createAnchorFromVisible(this.nodes, layout.vis, index, "right")
    const ids: FugueId[] = new Array(actualCount)
    const values: string[] = new Array(actualCount)
    const ops: FugueOp[] = new Array(actualCount)

    if (actualCount === 1) {
      const node = this.nodes[layout.vis[index]]
      ids[0] = node.id
      values[0] = node.value
      const op: FugueOp = { tag: "delete", target: node.id }
      ops[0] = op
      this.nodes = applyOpFast(this.nodes, op)
      this.recordOp(op)
    } else {
      const nextNodes = this.nodes.slice()
      for (let i = 0; i < actualCount; i++) {
        const nodeIdx = layout.vis[index + i]
        const node = nextNodes[nodeIdx]
        ids[i] = node.id
        values[i] = node.value
        const op: FugueOp = { tag: "delete", target: node.id }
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
   * Emits inserts BEFORE deletes so servers enforcing `maxNodes` reject over-capacity
   * replacements before committing any destructive deletion, and records a single
   * compound undo entry so Cmd/Ctrl+Z restores the replaced selection in ONE press.
   */
  replace(index: number, deleteCount: number, text: string, recordUndo = true): FugueOp[] {
    const units = splitUnicodeScalarsStrict(text)
    if (!units) {
      throw new Error("Invalid Unicode string: lone UTF-16 surrogates are not allowed")
    }
    if (deleteCount <= 0 && units.length === 0) return []
    if (deleteCount <= 0) return this.insert(index, text, recordUndo)
    if (units.length === 0) return this.delete(index, deleteCount, recordUndo)

    const clamped = Math.max(0, Math.min(index, this.length))
    const prepared = this.prepareInsert(clamped, units)
    this.nodes = prepared.nextNodes
    this.counter = prepared.nextCounter
    for (const op of prepared.ops) {
      this.recordOp(op)
    }
    this.invalidateCache()

    const delRes = this.deleteInternal(clamped + units.length, deleteCount)

    if (recordUndo) {
      const group: UndoEntry[] = [
        {
          kind: "insert",
          ids: prepared.ids,
          values: units,
          anchor: prepared.anchor,
        },
      ]
      if (delRes.entry) group.push(delRes.entry)
      this.undoStack.push(group)
      this.redoStack = []
    }
    const allOps = new Array<FugueOp>(prepared.ops.length + delRes.ops.length)
    let k = 0
    for (let i = 0; i < prepared.ops.length; i++) allOps[k++] = prepared.ops[i]
    for (let i = 0; i < delRes.ops.length; i++) allOps[k++] = delRes.ops[i]
    if (allOps.length > 0) this.notify()
    return allOps
  }

  /**
   * Create a tombstone-safe cursor anchor at visible node offset `index`.
   * Delegates directly to Dafny-verified `createAnchorFromVisible` (honors `bias`
   * at all offsets including `index === 0` with `bias === "left"`).
   */
  createAnchor(index: number, bias: AnchorBias = "right"): CursorAnchor {
    const layout = this.ensureLayout()
    return createAnchorFromVisible(this.nodes, layout.vis, index, bias)
  }

  /** Resolve a cursor anchor using Dafny-verified `resolveAnchorFast`. */
  resolveAnchor(anchor: CursorAnchor): number {
    const layout = this.ensureLayout()
    return resolveAnchorFast(this.nodes, layout.order, anchor.id, anchor.bias)
  }

  /** Resolve a group against one layout, keeping the scalar resolver for small edits. */
  resolveAnchors(anchors: readonly CursorAnchor[]): number[] {
    if (anchors.length <= 32) return anchors.map((anchor) => this.resolveAnchor(anchor))
    const { order, vis } = this.ensureLayout()
    // Use the same prefix counts as resolveAnchorFast, including tombstones.
    const before = new Array<number>(this.nodes.length)
    let visible = 0
    for (const i of order) {
      before[i] = visible
      if (!this.nodes[i].deleted) visible++
    }
    return anchors.map(({ id, bias }) => {
      const i = binaryFindNode(this.nodes, id)
      if (i < 0 || before[i] === undefined) return vis.length
      return before[i] + (bias === "right" && !this.nodes[i].deleted ? 1 : 0)
    })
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
        this.pending.push(op)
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
    if (ops.length <= 32) {
      const res = applyOpBatchChecked(this.nodes, ops)
      if (!res.ok) return { ok: false, applied: [] }
      const newlyApplied: FugueOp[] = []
      for (const op of ops) {
        const key = opKey(op)
        if (!this.opHistoryKeys.has(key)) {
          newlyApplied.push(op)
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

    for (const op of ops) {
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
        newlyApplied.push(op)
      }
    }

    // Batch is 100% causally valid — commit atomically!
    for (const op of ops) {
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

  private getCachedPackedOpLog(): readonly PackedOp[] {
    if (!this.cachedPackedOpLog) {
      this.cachedPackedOpLog = packLog(this.opHistory, DEFAULT_MAX_RUN_LEN)
    }
    return this.cachedPackedOpLog
  }

  /**
   * Return a fresh deep copy of the document's causal op log compressed via Dafny-verified `packLog`
   * (backed by an internal cache at default `maxRunLen`; mutating the returned array, runs, or IDs
   * cannot corrupt internal document state).
   */
  getPackedOpLog(maxRunLen = DEFAULT_MAX_RUN_LEN): PackedOp[] {
    if (maxRunLen === DEFAULT_MAX_RUN_LEN) {
      return clonePackedLog(this.getCachedPackedOpLog())
    }
    return clonePackedLog(packLog(this.opHistory, maxRunLen))
  }

  /** Dafny-verified character-level DVV reference oracle (`computeVerifiedSyncState`, Theorem 15a). */
  getVerifiedSyncState(): VerifiedSyncState {
    return computeVerifiedSyncState(this.nodes)
  }

  /** Dafny-verified interval DVV summary (`computeSpanSyncState`, Theorem R2.1). */
  getSpanSyncState(): VerifiedSpanSyncState {
    return computeSpanSyncState(this.nodes)
  }

  /** Compact `v3` wire interval DVV sync summary (backed by Dafny-verified `computeSpanSyncState`). */
  getSyncState(): SyncState {
    return toWireSpanSyncState(computeSpanSyncState(this.nodes))
  }

  /**
   * Export only the operations missing from a Dafny-verified `VerifiedSyncState`
   * using Dafny-verified `exportDeltaVerified` (Theorem 15b reference oracle).
   */
  exportDeltaVerified(remoteState: VerifiedSyncState): FugueOp[] {
    return cloneFugueOpList(coreExportDeltaVerified(this.opHistory, remoteState))
  }

  /**
   * Export only the operations missing from `remoteState` as a fresh compressed `PackedOp[]`
   * in exact causal order, backed directly by Dafny-verified `exportSpanDelta` (Theorem R2.3).
   * Always returns defensive copies so caller mutations cannot corrupt internal caches or history.
   */
  exportPackedDelta(remoteState: SyncState, maxRunLen = DEFAULT_MAX_RUN_LEN): PackedOp[] {
    const source =
      maxRunLen === DEFAULT_MAX_RUN_LEN
        ? (this.getCachedPackedOpLog() as PackedOp[])
        : packLog(this.opHistory, maxRunLen)
    return clonePackedLog(exportSpanDelta(source, fromWireSpanSyncState(remoteState), maxRunLen))
  }

  /**
   * Export only the operations missing from `remoteState` in causal order!
   * Backed by Dafny-verified `exportSpanDelta` + `unpackLog`, returning defensive copies.
   */
  exportDelta(remoteState: SyncState): FugueOp[] {
    return cloneFugueOpList(
      unpackLog(
        exportSpanDelta(
          this.getCachedPackedOpLog() as PackedOp[],
          fromWireSpanSyncState(remoteState),
          DEFAULT_MAX_RUN_LEN,
        ),
      ),
    )
  }

  /** Apply an exported delta from another peer. */
  applyDelta(delta: FugueOp[]): { applied: number; pending: number } {
    return this.applyRemoteOps(delta)
  }

  /** Apply a compressed `PackedOp[]` delta from another peer. */
  applyPackedDelta(delta: PackedOp[]): { applied: number; pending: number } {
    return this.applyRemoteOps(unpackLog(delta))
  }

  /** Atomically validate and apply a compressed `PackedOp[]` batch. */
  applyPackedBatchChecked(batch: PackedOp[]): { ok: boolean; applied: FugueOp[] } {
    if (!Array.isArray(batch)) return { ok: false, applied: [] }
    for (let i = 0; i < batch.length; i++) {
      if (!isStrictPackedOp(batch[i])) return { ok: false, applied: [] }
    }
    return this.applyBatchChecked(unpackLog(batch))
  }

  canUndo(): boolean {
    return this.undoStack.length > 0
  }

  canRedo(): boolean {
    return this.redoStack.length > 0
  }

  private static countRestoredNodes(group: UndoEntry[] | undefined, mode: "undo" | "redo"): number {
    if (!group) return 0
    let count = 0
    for (let i = 0; i < group.length; i++) {
      const entry = group[i]
      // Undo of a delete (or redo of an insert, which was recorded with kind "insert" when undone) re-inserts nodes
      const willInsert = mode === "undo" ? entry.kind === "delete" : entry.kind === "insert"
      if (willInsert) {
        count += normalizeRestoredUnits(entry.ids, entry.values).units.length
      }
    }
    return count
  }

  /** Number of new CRDT nodes the next `undo()` call would insert (for capacity preflight). */
  peekUndoInsertCount(): number {
    return FugueDoc.countRestoredNodes(this.undoStack[this.undoStack.length - 1], "undo")
  }

  /** Number of new CRDT nodes the next `redo()` call would insert (for capacity preflight). */
  peekRedoInsertCount(): number {
    return FugueDoc.countRestoredNodes(this.redoStack[this.redoStack.length - 1], "redo")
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
      const removedIds: FugueId[] = []
      const removedValues: string[] = []
      const nextNodes = this.nodes.slice()
      for (let i = 0; i < entry.ids.length; i++) {
        const id = entry.ids[i]
        const idx = binaryFindNode(nextNodes, id)
        if (idx >= 0) {
          const cur = nextNodes[idx]
          if (!cur.deleted) {
            const op: FugueOp = { tag: "delete", target: id }
            nextNodes[idx] = {
              id: cur.id,
              parent: cur.parent,
              side: cur.side,
              value: cur.value,
              deleted: true,
            }
            ops.push(op)
            removedIds.push(id)
            removedValues.push(cur.value)
          }
        }
      }
      // Capture the current gap before removal. Even if the first character survived,
      // a peer may have deleted its original left neighbor in a different undo group.
      let inverseAnchor = entry.anchor
      if (removedIds.length > 0) {
        const firstIdx = this.resolveAnchor({ id: removedIds[0], bias: "left" })
        inverseAnchor = this.createAnchor(firstIdx, "right")
      }
      if (ops.length > 0) {
        this.nodes = nextNodes
        for (const op of ops) this.recordOp(op)
        this.invalidateCache()
      }
      return {
        ops,
        inverse: {
          kind: entry.kind,
          ids: removedIds,
          values: removedValues,
          anchor: inverseAnchor,
        },
        nextUndo: otherUndo,
        nextRedo: otherRedo,
        nextExtra: extraEntries,
      }
    }

    // Re-insert using left-neighbor "right" anchor and remap all stale IDs atomically.
    // Normalize any legacy 2-node UTF-16 surrogate pairs into valid code points so live
    // wire parsing accepts the restored ops, remapping 2-to-1 IDs across stacks and anchors.
    if (entry.values.length === 0) {
      return {
        ops: [],
        inverse: entry,
        nextUndo: otherUndo,
        nextRedo: otherRedo,
        nextExtra: extraEntries,
      }
    }

    const norm = normalizeRestoredUnits(entry.ids, entry.values)
    const pos = this.resolveAnchor(entry.anchor)
    const prepared = this.prepareInsert(pos, norm.units)

    let nextUndo: UndoEntry[][]
    let nextRedo: UndoEntry[][]
    let nextExtra: UndoEntry[]
    let remappedAnchor: CursorAnchor

    if (!norm.normalized) {
      nextUndo = remapGroupedStackFast(otherUndo, entry.ids, prepared.ids)
      nextRedo = remapGroupedStackFast(otherRedo, entry.ids, prepared.ids)
      nextExtra = remapStackFast(extraEntries, entry.ids, prepared.ids)
      remappedAnchor = {
        id:
          prepared.ids.length === entry.ids.length
            ? remapIdFast(entry.anchor.id, entry.ids, prepared.ids)
            : entry.anchor.id,
        bias: entry.anchor.bias,
      }
    } else {
      const idMap = new Map<string, FugueId>()
      const collapsedValueByNewId = new Map<string, string>()
      for (let i = 0; i < entry.ids.length; i++) {
        const unitIdx = norm.unitIndexForOld[i]
        if (unitIdx !== undefined && unitIdx < prepared.ids.length) {
          const newId = prepared.ids[unitIdx]
          idMap.set(idKey(entry.ids[i]), newId)
          if (
            (i + 1 < entry.ids.length && norm.unitIndexForOld[i + 1] === unitIdx) ||
            norm.units[unitIdx] !== entry.values[i]
          ) {
            collapsedValueByNewId.set(idKey(newId), norm.units[unitIdx])
          }
        }
      }
      nextUndo = remapGroupedStackWithMap(otherUndo, idMap, collapsedValueByNewId)
      nextRedo = remapGroupedStackWithMap(otherRedo, idMap, collapsedValueByNewId)
      nextExtra = remapStackWithMap(extraEntries, idMap, collapsedValueByNewId)
      remappedAnchor = {
        id: idMap.get(idKey(entry.anchor.id)) ?? entry.anchor.id,
        bias: entry.anchor.bias,
      }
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
        values: norm.units,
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
   *   - Undoing a `replace` (e.g. from `applyTextEdit` / `applyTextDiff`) reverses
   *     insert + delete in ONE press.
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
      for (let i = 0; i < step.ops.length; i++) allOps.push(step.ops[i])
      nextUndo = step.nextUndo
      nextRedo = step.nextRedo
      remaining = step.nextExtra.slice(0, tail.length)
      inverseReversed.splice(
        0,
        inverseReversed.length,
        ...step.nextExtra.slice(tail.length),
        ...(step.inverse.ids.length > 0 ? [step.inverse] : []),
      )
    }

    this.undoStack = nextUndo
    this.redoStack =
      inverseReversed.length > 0 ? [...nextRedo, inverseReversed.reverse()] : nextRedo
    this.notify()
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
      for (let i = 0; i < step.ops.length; i++) allOps.push(step.ops[i])
      nextUndo = step.nextUndo
      nextRedo = step.nextRedo
      remaining = step.nextExtra.slice(0, tail.length)
      inverseForward.splice(
        0,
        inverseForward.length,
        ...step.nextExtra.slice(tail.length),
        ...(step.inverse.ids.length > 0 ? [step.inverse] : []),
      )
    }

    this.undoStack =
      inverseForward.length > 0 ? [...nextUndo, inverseForward] : nextUndo
    this.redoStack = nextRedo
    this.notify()
    return allOps
  }

  /** Serialize document state cleanly to compressed RLE JSON (`version: 2`) for storage/disk. */
  save(): string {
    return JSON.stringify({
      version: 2,
      replicaId: this.replicaId,
      counter: this.counter,
      ops: encodePackedLog(this.getCachedPackedOpLog()),
      ...(this.pending.length > 0
        ? { pending: encodePackedLog(packLog(this.pending, DEFAULT_MAX_RUN_LEN)) }
        : {}),
    })
  }

  /** Restore a `FugueDoc` from a saved compressed JSON snapshot (`version: 2`). */
  static load(json: string, overrideReplicaId?: number, maxOps = 1_000_000): FugueDoc {
    const parsed = JSON.parse(json) as {
      version?: unknown
      replicaId?: unknown
      counter?: unknown
      ops?: unknown
      pending?: unknown
    }
    if (
      typeof parsed !== "object" ||
      parsed === null ||
      Array.isArray(parsed) ||
      parsed.version !== 2 ||
      typeof parsed.replicaId !== "number" ||
      !Number.isSafeInteger(parsed.replicaId) ||
      parsed.replicaId <= 0 ||
      typeof parsed.counter !== "number" ||
      !Number.isSafeInteger(parsed.counter) ||
      parsed.counter < 0
    ) {
      throw new Error("Invalid serialized FugueDoc snapshot (expected version 2)")
    }
    const packedOps = parsePackedLog(parsed.ops, { maxOps })
    if (!packedOps) {
      throw new Error("Invalid serialized FugueDoc snapshot")
    }
    const packedPending =
      parsed.pending === undefined
        ? []
        : parsePackedLog(parsed.pending, { maxOps })
    if (!packedPending) {
      throw new Error("Invalid serialized FugueDoc snapshot")
    }
    const doc = new FugueDoc(overrideReplicaId ?? parsed.replicaId)
    const ops = unpackLog(packedOps)
    if (ops.length > 0) {
      const checked = doc.applyBatchChecked(ops)
      if (!checked.ok) {
        throw new Error("Invalid serialized FugueDoc snapshot: non-causal or conflicting ops")
      }
    }
    if (packedPending.length > 0) {
      doc.applyRemoteOps(unpackLog(packedPending))
    }
    if (overrideReplicaId === undefined || overrideReplicaId === parsed.replicaId) {
      doc.counter = Math.max(doc.counter, parsed.counter)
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

export interface TextEditHint {
  /** UTF-16 `selectionStart` captured immediately BEFORE the browser mutated the editor. */
  prevSelectionStart: number
  /** UTF-16 `selectionEnd` captured immediately BEFORE the browser mutated the editor. */
  prevSelectionEnd: number
  /** Optional `InputEvent.inputType` (e.g. `"insertText"`, `"deleteContentBackward"`, `"deleteContentForward"`). */
  inputType?: string
  /** Optional UTF-16 `selectionStart` observed immediately AFTER the browser mutated the editor. */
  nextSelectionStart?: number
  /** Optional UTF-16 `selectionEnd` observed immediately AFTER the browser mutated the editor. */
  nextSelectionEnd?: number
}

export interface PlannedTextEdit {
  /** UTF-16 start offset in `prevText` where the splice begins. */
  utf16Start: number
  /** UTF-16 end offset in `prevText` (exclusive) where the deleted range ends. */
  utf16End: number
  /** Replacement text inserted at `utf16Start`. */
  insertText: string
  /** Whether the plan came from the selection/input hint (`"selection"`) or prefix/suffix fallback (`"diff"`). */
  source: "selection" | "diff"
}

function isMidSurrogatePair(text: string, utf16Offset: number): boolean {
  return (
    utf16Offset > 0 &&
    utf16Offset < text.length &&
    isHighSurrogate(text.charCodeAt(utf16Offset - 1)) &&
    isLowSurrogate(text.charCodeAt(utf16Offset))
  )
}

function clampUtf16(n: number, max: number): number {
  if (!Number.isFinite(n)) return 0
  return Math.max(0, Math.min(Math.trunc(n), max))
}

function isBackwardDeleteInputType(inputType?: string): boolean {
  return (
    inputType === "deleteContentBackward" ||
    inputType === "deleteWordBackward" ||
    inputType === "deleteSoftLineBackward" ||
    inputType === "deleteHardLineBackward" ||
    inputType === "deleteByCut"
  )
}

function isForwardDeleteInputType(inputType?: string): boolean {
  return (
    inputType === "deleteContentForward" ||
    inputType === "deleteWordForward" ||
    inputType === "deleteSoftLineForward" ||
    inputType === "deleteHardLineForward"
  )
}

/**
 * Pure, selection-aware browser edit planner connecting a textarea/input state
 * transition `(prevText -> nextText)` + optional pre/post-edit selection & `inputType`
 * to an exact UTF-16 splice `(utf16Start, utf16End, insertText)`.
 *
 * Explicit specification:
 *   1. Returns `null` iff `prevText === nextText`.
 *   2. Soundness: whenever it returns `p`, `0 <= p.utf16Start <= p.utf16End <= prevText.length`
 *      and `prevText.slice(0, p.utf16Start) + p.insertText + prevText.slice(p.utf16End) === nextText`.
 *   3. Surrogate safety: `p.utf16Start` and `p.utf16End` never bisect a valid UTF-16 surrogate pair
 *      in `prevText` or `nextText`.
 *   4. Disambiguation: when a browser selection / `inputType` explains `nextText` (e.g. typing `a`
 *      at `c|apple` -> `caapple`, or deleting opposite characters of `aa`), returns the user's exact
 *      splice position rather than shifting into identical neighboring characters (preserving Fugue's
 *      non-interleaving guarantee). Falls back to minimal prefix/suffix diff for unknown edits.
 */
export function planTextEdit(
  prevText: string,
  nextText: string,
  hint?: TextEditHint,
): PlannedTextEdit | null {
  if (prevText === nextText) return null

  const verifySplice = (uStart: number, uEnd: number): PlannedTextEdit | null => {
    if (uStart < 0 || uEnd < uStart || uEnd > prevText.length) return null
    const suffixLen = prevText.length - uEnd
    const insEnd = nextText.length - suffixLen
    if (insEnd < uStart || insEnd > nextText.length) return null
    if (
      isMidSurrogatePair(prevText, uStart) ||
      isMidSurrogatePair(prevText, uEnd) ||
      isMidSurrogatePair(nextText, uStart) ||
      isMidSurrogatePair(nextText, insEnd)
    ) {
      return null
    }
    if (prevText.slice(0, uStart) !== nextText.slice(0, uStart)) return null
    if (prevText.slice(uEnd) !== nextText.slice(insEnd)) return null
    return {
      utf16Start: uStart,
      utf16End: uEnd,
      insertText: nextText.slice(uStart, insEnd),
      source: "selection",
    }
  }

  if (hint && hint.inputType !== "historyUndo" && hint.inputType !== "historyRedo") {
    const rawStart = clampUtf16(hint.prevSelectionStart, prevText.length)
    const rawEnd = clampUtf16(hint.prevSelectionEnd, prevText.length)
    const selStart = Math.min(rawStart, rawEnd)
    const selEnd = Math.max(rawStart, rawEnd)
    const hasNextSel =
      typeof hint.nextSelectionStart === "number" && Number.isFinite(hint.nextSelectionStart)
    const nextSelStart = hasNextSel
      ? clampUtf16(hint.nextSelectionStart!, nextText.length)
      : undefined
    const nextSelEnd =
      typeof hint.nextSelectionEnd === "number" && Number.isFinite(hint.nextSelectionEnd)
        ? clampUtf16(hint.nextSelectionEnd, nextText.length)
        : nextSelStart

    if (selStart < selEnd) {
      // Non-collapsed selection replaced, deleted, cut, or pasted over
      const direct = verifySplice(selStart, selEnd)
      if (direct) return direct
    } else if (nextText.length >= prevText.length) {
      // Collapsed caret insertion (including paste & IME composition commit)
      const direct = verifySplice(selStart, selStart)
      if (direct) return direct
    } else {
      // Collapsed caret deletion (Backspace vs Delete disambiguated via inputType & nextSelectionStart)
      const delLen = prevText.length - nextText.length
      const wantBackward =
        isBackwardDeleteInputType(hint.inputType) ||
        (!isForwardDeleteInputType(hint.inputType) &&
          nextSelStart !== undefined &&
          nextSelStart === selStart - delLen)
      const wantForward =
        isForwardDeleteInputType(hint.inputType) ||
        (!isBackwardDeleteInputType(hint.inputType) &&
          nextSelStart !== undefined &&
          nextSelStart === selStart)

      if (wantBackward && !wantForward) {
        const back = verifySplice(selStart - delLen, selStart)
        if (back) return back
      } else if (wantForward && !wantBackward) {
        const fwd = verifySplice(selStart, selStart + delLen)
        if (fwd) return fwd
      } else {
        const back = verifySplice(selStart - delLen, selStart)
        if (back) return back
        const fwd = verifySplice(selStart, selStart + delLen)
        if (fwd) return fwd
      }
    }

    // Secondary anchor using observed post-edit caret when pre-edit selection was stale
    if (nextSelStart !== undefined && nextSelStart === nextSelEnd) {
      if (nextText.length > prevText.length) {
        const insLen = nextText.length - prevText.length
        const byNext = verifySplice(nextSelStart - insLen, nextSelStart - insLen)
        if (byNext) return byNext
      } else if (nextText.length < prevText.length) {
        const delLen = prevText.length - nextText.length
        const byNext = verifySplice(nextSelStart, nextSelStart + delLen)
        if (byNext) return byNext
      }
    }
  }

  // Fallback: minimal prefix / suffix diff (surrogate-safe)
  let start = 0
  const minLen = Math.min(prevText.length, nextText.length)
  while (start < minLen && prevText.charCodeAt(start) === nextText.charCodeAt(start)) {
    start += 1
  }
  let prevEnd = prevText.length
  let nextEnd = nextText.length
  while (
    prevEnd > start &&
    nextEnd > start &&
    prevText.charCodeAt(prevEnd - 1) === nextText.charCodeAt(nextEnd - 1)
  ) {
    prevEnd -= 1
    nextEnd -= 1
  }
  if (isMidSurrogatePair(prevText, start) || isMidSurrogatePair(nextText, start)) {
    start -= 1
  }
  if (isMidSurrogatePair(prevText, prevEnd) || isMidSurrogatePair(nextText, nextEnd)) {
    prevEnd += 1
    nextEnd += 1
  }
  return {
    utf16Start: start,
    utf16End: prevEnd,
    insertText: nextText.slice(start, nextEnd),
    source: "diff",
  }
}

/**
 * Selection-aware replacement for `applyTextDiff`: uses `planTextEdit` to convert the
 * browser's actual pre/post-edit selection and `inputType` into exact node offsets via
 * `doc.utf16ToOffset` and `doc.replace`, preserving Fugue's non-interleaving guarantee
 * on identical neighboring characters. Falls back cleanly to `applyTextDiff` if no
 * selection hint explains the mutation or if legacy surrogate nodes don't align.
 */
export function applyTextEdit(
  doc: FugueDoc,
  nextText: string,
  hint?: TextEditHint,
): FugueOp[] {
  const prevText = doc.toString()
  if (prevText === nextText) return []

  const plan = planTextEdit(prevText, nextText, hint)
  if (!plan) return []

  if (plan.source === "selection") {
    const nodeStart = doc.utf16ToOffset(plan.utf16Start)
    const nodeEnd = doc.utf16ToOffset(plan.utf16End)
    if (
      doc.offsetToUtf16(nodeStart) === plan.utf16Start &&
      doc.offsetToUtf16(nodeEnd) === plan.utf16End
    ) {
      return doc.replace(nodeStart, nodeEnd - nodeStart, plan.insertText)
    }
  }

  return applyTextDiff(doc, nextText)
}
