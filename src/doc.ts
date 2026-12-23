/**
 * `FugueDoc` — Ergonomic Local-First Collaborative Text Document
 * backed by the Dafny-verified Fugue CRDT core (`src/fugue.ts`, 2,239 VCs, 0 axioms).
 *
 * Capabilities:
 *   - `insert(index, text)` / `delete(index, length)` / `toString()` / `length` (Unicode code-point safe)
 *   - `subscribe(listener)` change notifications for reactive UIs
 *   - `applyTextDiff(doc, nextText)` minimal code-point prefix/suffix diff helper for controlled inputs
 *   - O(N) iterative child-indexed traversal & batched multi-char inserts (stack-safe to 10,000+ nodes)
 *   - Causal pending buffer (`applyRemoteOps`) delegating to verified `canApplyOpFast` / `applyOpFast`
 *   - Dotted Version Vector delta sync (`getSyncState`, `exportDelta`, `applyDelta`)
 *   - Tombstone-safe anchored cursors delegating to verified `createAnchorFromVisible` (`createAnchor`, `resolveAnchor`)
 *   - Local-only collaborative Undo / Redo (`undo`, `redo`) with verified `remapUndoStack` ID remapping
 *   - Compact JSON snapshot persistence (`save`, `FugueDoc.load`)
 */

import {
  applyOpFast,
  binaryFindInsertPos,
  binaryFindNode,
  canApplyOpFast,
  createAnchorFromVisible,
  idEq,
  idLess,
  makeInitialTree,
  remapId,
  remapUndoStack,
  type AnchorBias,
  type CursorAnchor,
  type FugueId,
  type FugueNode,
  type FugueOp,
  type InsertPlan,
  type UndoEntry,
} from "./fugue.js"

export type { CursorAnchor, UndoEntry }

export interface SyncState {
  /** Contiguous causal prefix per replica: every counter `1..vv[r]` is integrated. */
  vv: Record<number, number>
  /** Out-of-order integrated dots above `vv[r]` (true Dotted Version Vector). */
  dots: string[]
  /** Set of deleted node IDs encoded as `"replica:counter"`. */
  deleted: string[]
}

interface TreeLayout {
  lefts: number[][]
  rights: number[][]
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

/**
 * O(N) iterative child-indexed Fugue in-order traversal (O(1) JS call stack).
 * Because `nodes` is strictly sorted by `idLess`, scanning `1..N-1` in order
 * produces exact `idLess`-sorted child lists matching `collectSideChildren` and
 * `traverseTree` in `src/fugue.ts` without recursion or O(N^2) scans.
 */
function buildTreeLayout(nodes: FugueNode[]): TreeLayout {
  const n = nodes.length
  const lefts: number[][] = new Array(n)
  const rights: number[][] = new Array(n)
  const idToIdx = new Map<string, number>()

  for (let i = 0; i < n; i++) {
    lefts[i] = []
    rights[i] = []
    idToIdx.set(idKey(nodes[i].id), i)
  }

  for (let i = 1; i < n; i++) {
    const pIdx = idToIdx.get(idKey(nodes[i].parent))
    if (pIdx !== undefined) {
      if (nodes[i].side === "left") {
        lefts[pIdx].push(i)
      } else {
        rights[pIdx].push(i)
      }
    }
  }

  // Iterative in-order DFS: left children (in ID order) -> node -> right children (in ID order)
  const order: number[] = []
  const vis: number[] = []
  const parts: string[] = []

  // Explicit stack frames: positive `idx` means expand node; negative `-(idx + 1)` means emit node
  const stack: number[] = n > 0 ? [0] : []
  while (stack.length > 0) {
    const frame = stack.pop()!
    if (frame < 0) {
      const idx = -frame - 1
      order.push(idx)
      if (!nodes[idx].deleted) {
        vis.push(idx)
        parts.push(nodes[idx].value)
      }
      continue
    }
    const r = rights[frame]
    for (let j = r.length - 1; j >= 0; j--) {
      stack.push(r[j])
    }
    stack.push(-(frame + 1))
    const l = lefts[frame]
    for (let j = l.length - 1; j >= 0; j--) {
      stack.push(l[j])
    }
  }

  return { lefts, rights, order, vis, text: parts.join("") }
}

/** O(1)-stack iterative equivalent of `planInsert(nodes, visIdx)` using a cached `TreeLayout`. */
function planInsertWithLayout(nodes: FugueNode[], layout: TreeLayout, visIdx: number): InsertPlan {
  const leftIdx = visIdx === 0 ? 0 : layout.vis[visIdx - 1]
  const rights = layout.rights[leftIdx]
  if (rights.length === 0) {
    return { parent: nodes[leftIdx].id, side: "right" }
  }
  let cur = rights[0]
  while (layout.lefts[cur].length > 0) {
    cur = layout.lefts[cur][0]
  }
  return { parent: nodes[cur].id, side: "left" }
}

/** O(N) iterative equivalent of `resolveAnchor(nodes, anchorId, bias)` using `layout.order`. */
function resolveAnchorWithOrder(
  nodes: FugueNode[],
  order: number[],
  anchorId: FugueId,
  bias: AnchorBias,
): number {
  let count = 0
  for (let i = 0; i < order.length; i++) {
    const node = nodes[order[i]]
    const isVis = !node.deleted
    if (idEq(node.id, anchorId)) {
      return bias === "right" && isVis ? count + 1 : count
    }
    if (isVis) count += 1
  }
  return count
}

export class FugueDoc {
  readonly replicaId: number
  private nodes: FugueNode[]
  private counter = 0
  private pending: FugueOp[] = []
  private pendingKeys = new Set<string>()
  private opHistory: FugueOp[] = []
  private opHistoryKeys = new Set<string>()
  private undoStack: UndoEntry[] = []
  private redoStack: UndoEntry[] = []
  private listeners = new Set<(doc: FugueDoc) => void>()

  // Lazily rebuilt O(N) iterative tree layout cache, invalidated on every mutation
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
      this.cachedLayout = buildTreeLayout(this.nodes)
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
    }
  }

  private nextId(): FugueId {
    this.counter += 1
    return { replica: this.replicaId, counter: this.counter }
  }

  /** Visible document character count in Unicode code points (excluding tombstones). */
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

  /** Current visible document text. */
  toString(): string {
    return this.ensureLayout().text
  }

  /** Returns a shallow copy of the canonical ID-sorted Fugue tree. */
  getTree(): FugueNode[] {
    return this.nodes.slice()
  }

  /** Returns the full operation log in causal application order (for sync/inspection). */
  getOpLog(): FugueOp[] {
    return this.opHistory.slice()
  }

  /**
   * Insert `text` at visible code-point offset `index` (`0 <= index <= this.length`).
   * Splits `text` by Unicode code point (never splitting UTF-16 surrogate pairs) and
   * uses the Dafny-proved `PlanInsertAfterFreshNode` rule for O(N + K) batched pastes.
   */
  insert(index: number, text: string, recordUndo = true): FugueOp[] {
    const ops = this.insertInternal(index, text, recordUndo)
    if (ops.length > 0) {
      this.notify()
    }
    return ops
  }

  private insertInternal(index: number, text: string, recordUndo: boolean): FugueOp[] {
    const chars = Array.from(text)
    if (chars.length === 0) return []

    const layout = this.ensureLayout()
    const clamped = Math.max(0, Math.min(index, layout.vis.length))
    const anchor = createAnchorFromVisible(this.nodes, layout.vis, clamped, "right")

    const firstPlan = planInsertWithLayout(this.nodes, layout, clamped)
    const ops: FugueOp[] = []
    const ids: FugueId[] = []
    const newNodes: FugueNode[] = []

    let prevId: FugueId | null = null
    for (let i = 0; i < chars.length; i++) {
      const ch = chars[i]
      const id = this.nextId()
      // By Theorem `PlanInsertAfterFreshNode`, every character after index 0
      // immediately follows a freshly created childless node -> right child of `prevId`.
      const parent = i === 0 ? firstPlan.parent : prevId!
      const side = i === 0 ? firstPlan.side : "right"
      const op: FugueOp = { tag: "insert", id, parent, side, value: ch }
      ops.push(op)
      ids.push(id)
      newNodes.push({ id, parent, side, value: ch, deleted: false })
      this.recordOp(op)
      prevId = id
    }

    // All newly minted sequential IDs from `this.replicaId` sit at one contiguous sorted slot
    const pos = binaryFindInsertPos(this.nodes, newNodes[0].id)
    const lastNewId = newNodes[newNodes.length - 1].id
    if (
      pos <= this.nodes.length &&
      (pos === this.nodes.length || idLess(lastNewId, this.nodes[pos].id))
    ) {
      this.nodes = [...this.nodes.slice(0, pos), ...newNodes, ...this.nodes.slice(pos)]
    } else {
      for (const op of ops) {
        this.nodes = applyOpFast(this.nodes, op)
      }
    }

    this.invalidateCache()
    if (recordUndo) {
      this.undoStack.push({ kind: "insert", ids, values: chars, anchor })
      this.redoStack = []
    }
    return ops
  }

  /** Delete `count` visible characters (code points) starting at `index`. */
  delete(index: number, count = 1, recordUndo = true): FugueOp[] {
    const layout = this.ensureLayout()
    const len = layout.vis.length
    if (index < 0 || index >= len || count <= 0) return []
    const actualCount = Math.min(count, len - index)

    const anchor = createAnchorFromVisible(this.nodes, layout.vis, index, "right")
    const ids: FugueId[] = []
    const values: string[] = []
    const ops: FugueOp[] = []

    const nextNodes = this.nodes.slice()
    for (let i = 0; i < actualCount; i++) {
      const nodeIdx = layout.vis[index + i]
      const node = nextNodes[nodeIdx]
      ids.push(node.id)
      values.push(node.value)
      const op: FugueOp = { tag: "delete", target: node.id }
      nextNodes[nodeIdx] = {
        id: node.id,
        parent: node.parent,
        side: node.side,
        value: node.value,
        deleted: true,
      }
      this.recordOp(op)
      ops.push(op)
    }

    this.nodes = nextNodes
    this.invalidateCache()
    if (recordUndo && ops.length > 0) {
      this.undoStack.push({ kind: "delete", ids, values, anchor })
      this.redoStack = []
    }
    if (ops.length > 0) {
      this.notify()
    }
    return ops
  }

  /**
   * Create a tombstone-safe cursor anchor at visible offset `index`.
   * Delegates directly to the Dafny-verified `createAnchorFromVisible`, honoring
   * `bias` at all offsets including `index === 0` with `bias === "left"`.
   */
  createAnchor(index: number, bias: AnchorBias = "right"): CursorAnchor {
    const layout = this.ensureLayout()
    return createAnchorFromVisible(this.nodes, layout.vis, index, bias)
  }

  /** Resolve a cursor anchor to a guaranteed valid offset in `[0, this.length]`. */
  resolveAnchor(anchor: CursorAnchor): number {
    const layout = this.ensureLayout()
    return resolveAnchorWithOrder(this.nodes, layout.order, anchor.id, anchor.bias)
  }

  /**
   * Apply remote operations in ANY order (including duplicates or out-of-order ops
   * whose causal parents have not yet arrived). Unready ops are buffered and
   * automatically integrated once their parents arrive using verified `canApplyOpFast`
   * and `applyOpFast`.
   *
   * Note: Strong Eventual Consistency assumes unique `(replica, counter)` IDs across
   * peers (`PairwiseCompatible` in `proofs/fugue_laws.dfy`). Never share a `replicaId`
   * across two concurrent writers.
   */
  applyRemoteOps(ops: FugueOp[]): { applied: number; pending: number } {
    for (const op of ops) {
      const key = opKey(op)
      if (!this.pendingKeys.has(key)) {
        this.pendingKeys.add(key)
        this.pending.push(op)
      }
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

  /** Compact Dotted Version Vector sync summary (contiguous `vv` + out-of-order `dots` + `deleted`). */
  getSyncState(): SyncState {
    const byReplica = new Map<number, number[]>()
    const deleted: string[] = []
    for (let i = 1; i < this.nodes.length; i++) {
      const n = this.nodes[i]
      let arr = byReplica.get(n.id.replica)
      if (!arr) {
        arr = []
        byReplica.set(n.id.replica, arr)
      }
      arr.push(n.id.counter)
      if (n.deleted) deleted.push(idKey(n.id))
    }

    const vv: Record<number, number> = {}
    const dots: string[] = []
    for (const [replica, counters] of byReplica) {
      // `this.nodes` is strictly sorted by (replica, counter), so `counters` is already sorted!
      let prefix = 0
      for (const c of counters) {
        if (c === prefix + 1) {
          prefix = c
        } else if (c > prefix + 1) {
          dots.push(`${replica}:${c}`)
        }
      }
      if (prefix > 0) vv[replica] = prefix
    }
    return { vv, dots, deleted }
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
          out.push(op)
        }
      } else {
        if (!remoteDeleted.has(idKey(op.target))) {
          out.push(op)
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

  /**
   * Local-only collaborative Undo:
   *   - Undoing an insert deletes those node IDs (tombstones) via verified `applyOpFast`.
   *   - Undoing a delete re-inserts the characters at their resolved anchor with fresh CRDT IDs
   *     and remaps stale IDs across both `undoStack` and `redoStack` via verified `remapUndoStack`
   *     so multi-step undo/redo across deletes stays exact while preserving tombstone monotonicity!
   */
  undo(): FugueOp[] {
    const entry = this.undoStack.pop()
    if (!entry) return []

    if (entry.kind === "insert") {
      const ops: FugueOp[] = []
      for (const id of entry.ids) {
        if (binaryFindNode(this.nodes, id) >= 0) {
          const op: FugueOp = { tag: "delete", target: id }
          this.nodes = applyOpFast(this.nodes, op)
          this.recordOp(op)
          ops.push(op)
        }
      }
      this.invalidateCache()
      this.redoStack.push(entry)
      if (ops.length > 0) {
        this.notify()
      }
      return ops
    }

    // Undoing a delete -> re-insert values at resolved anchor with fresh IDs,
    // then remap `entry.ids -> newIds` across BOTH stacks via Dafny-verified `remapUndoStack`.
    const pos = this.resolveAnchor(entry.anchor)
    const ops = this.insertInternal(pos, entry.values.join(""), false)
    const newIds = ops
      .filter((o): o is Extract<FugueOp, { tag: "insert" }> => o.tag === "insert")
      .map((o) => o.id)

    if (newIds.length === entry.ids.length) {
      this.undoStack = remapUndoStack(this.undoStack, entry.ids, newIds)
      this.redoStack = remapUndoStack(this.redoStack, entry.ids, newIds)
    }

    const remappedAnchor: CursorAnchor = {
      id:
        newIds.length === entry.ids.length
          ? remapId(entry.anchor.id, entry.ids, newIds)
          : entry.anchor.id,
      bias: entry.anchor.bias,
    }

    this.redoStack.push({
      kind: "delete",
      ids: newIds,
      values: entry.values,
      anchor: remappedAnchor,
    })
    if (ops.length > 0) {
      this.notify()
    }
    return ops
  }

  /** Re-apply the most recently undone local edit as standard Fugue CRDT ops. */
  redo(): FugueOp[] {
    const entry = this.redoStack.pop()
    if (!entry) return []

    if (entry.kind === "insert") {
      const pos = this.resolveAnchor(entry.anchor)
      const ops = this.insertInternal(pos, entry.values.join(""), false)
      const newIds = ops
        .filter((o): o is Extract<FugueOp, { tag: "insert" }> => o.tag === "insert")
        .map((o) => o.id)

      if (newIds.length === entry.ids.length) {
        this.undoStack = remapUndoStack(this.undoStack, entry.ids, newIds)
        this.redoStack = remapUndoStack(this.redoStack, entry.ids, newIds)
      }

      const remappedAnchor: CursorAnchor = {
        id:
          newIds.length === entry.ids.length
            ? remapId(entry.anchor.id, entry.ids, newIds)
            : entry.anchor.id,
        bias: entry.anchor.bias,
      }

      this.undoStack.push({
        kind: "insert",
        ids: newIds,
        values: entry.values,
        anchor: remappedAnchor,
      })
      if (ops.length > 0) {
        this.notify()
      }
      return ops
    }

    // Redoing a delete -> delete the live IDs via verified `applyOpFast`
    const ops: FugueOp[] = []
    for (const id of entry.ids) {
      if (binaryFindNode(this.nodes, id) >= 0) {
        const op: FugueOp = { tag: "delete", target: id }
        this.nodes = applyOpFast(this.nodes, op)
        this.recordOp(op)
        ops.push(op)
      }
    }
    this.invalidateCache()
    this.undoStack.push(entry)
    if (ops.length > 0) {
      this.notify()
    }
    return ops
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
  static load(json: string, overrideReplicaId?: number): FugueDoc {
    const parsed = JSON.parse(json) as {
      replicaId: number
      counter: number
      ops: FugueOp[]
      pending?: FugueOp[]
    }
    const doc = new FugueDoc(overrideReplicaId ?? parsed.replicaId)
    doc.applyRemoteOps(parsed.ops)
    if (parsed.pending && parsed.pending.length > 0) {
      doc.applyRemoteOps(parsed.pending)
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

/** Convert a code-point offset (from `FugueDoc.resolveAnchor`) back to a UTF-16 code-unit offset. */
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
 * Minimal Unicode code-point prefix / suffix diff translating a controlled `<textarea>`
 * or `<input>` value update (`nextText`) into exact Fugue CRDT `delete` / `insert` ops.
 * Never splits UTF-16 surrogate pairs (e.g. concurrent emoji replacements).
 */
export function applyTextDiff(doc: FugueDoc, nextText: string): FugueOp[] {
  const prev = doc.toString()
  if (prev === nextText) return []

  const prevChars = Array.from(prev)
  const nextChars = Array.from(nextText)

  let start = 0
  while (
    start < prevChars.length &&
    start < nextChars.length &&
    prevChars[start] === nextChars[start]
  ) {
    start++
  }
  let prevEnd = prevChars.length
  let nextEnd = nextChars.length
  while (
    prevEnd > start &&
    nextEnd > start &&
    prevChars[prevEnd - 1] === nextChars[nextEnd - 1]
  ) {
    prevEnd--
    nextEnd--
  }

  const ops: FugueOp[] = []
  const delCount = prevEnd - start
  if (delCount > 0) {
    ops.push(...doc.delete(start, delCount))
  }
  const insText = nextChars.slice(start, nextEnd).join("")
  if (insText.length > 0) {
    ops.push(...doc.insert(start, insText))
  }
  return ops
}
