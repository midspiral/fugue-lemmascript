/**
 * `FugueDoc` — Ergonomic Local-First Collaborative Text Document
 * backed by the Dafny-verified Fugue CRDT core (`src/fugue.ts`, 2,206 VCs, 0 axioms).
 *
 * Capabilities:
 *   - `insert(index, text)` / `delete(index, length)` / `toString()` / `length`
 *   - `subscribe(listener)` change notifications for reactive UIs
 *   - `applyTextDiff(doc, nextText)` minimal prefix/suffix diff helper for controlled inputs
 *   - Causal pending buffer (`applyRemoteOps`) handling arbitrary out-of-order & duplicate delivery
 *   - Version-vector + tombstone-set delta sync (`getSyncState`, `exportDelta`, `applyDelta`)
 *   - Tombstone-safe anchored cursors (`createAnchor`, `resolveAnchor`)
 *   - Local-only collaborative Undo / Redo (`undo`, `redo`) emitting pure Fugue CRDT ops
 *   - Compact JSON snapshot persistence (`save`, `FugueDoc.load`)
 */

import {
  applyOp,
  binaryFindNode,
  canApplyOp,
  idEq,
  makeInitialTree,
  nodeAtVisibleIndex,
  planInsert,
  renderText,
  resolveAnchor as coreResolveAnchor,
  visibleCount,
  visibleOrder,
  type AnchorBias,
  type FugueId,
  type FugueNode,
  type FugueOp,
} from "./fugue.js"

export interface SyncState {
  /** Contiguous causal prefix per replica: every counter `1..vv[r]` is integrated. */
  vv: Record<number, number>
  /** Out-of-order integrated dots above `vv[r]` (true Dotted Version Vector). */
  dots: string[]
  /** Set of deleted node IDs encoded as `"replica:counter"`. */
  deleted: string[]
}

export interface CursorAnchor {
  id: FugueId
  bias: AnchorBias
}

interface UndoEntry {
  kind: "insert" | "delete"
  ids: FugueId[]
  values: string[]
  /** Anchor before the first affected character (for re-insertion on delete-undo / insert-redo). */
  anchor: CursorAnchor
}

function idKey(id: FugueId): string {
  return `${id.replica}:${id.counter}`
}

function opKey(op: FugueOp): string {
  return op.tag === "insert"
    ? `I:${op.id.replica}:${op.id.counter}`
    : `D:${op.target.replica}:${op.target.counter}`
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

  // Read caches invalidated on every mutation
  private cachedText: string | null = null
  private cachedVisCount: number | null = null

  constructor(replicaId: number) {
    if (!Number.isInteger(replicaId) || replicaId <= 0) {
      throw new Error(`replicaId must be a positive integer (got ${replicaId})`)
    }
    this.replicaId = replicaId
    this.nodes = makeInitialTree()
  }

  private invalidateCache(): void {
    this.cachedText = null
    this.cachedVisCount = null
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

  /** Visible document character count (excluding tombstones). */
  get length(): number {
    if (this.cachedVisCount === null) {
      this.cachedVisCount = visibleCount(this.nodes)
    }
    return this.cachedVisCount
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
    if (this.cachedText === null) {
      this.cachedText = renderText(this.nodes)
    }
    return this.cachedText
  }

  /** Returns a shallow copy of the canonical ID-sorted Fugue tree. */
  getTree(): FugueNode[] {
    return this.nodes.slice()
  }

  /** Returns the full operation log in causal application order (for sync/inspection). */
  getOpLog(): FugueOp[] {
    return this.opHistory.slice()
  }

  /** Insert `text` at visible offset `index` (`0 <= index <= this.length`). */
  insert(index: number, text: string, recordUndo = true): FugueOp[] {
    const ops = this.insertInternal(index, text, recordUndo)
    if (ops.length > 0) {
      this.notify()
    }
    return ops
  }

  private insertInternal(index: number, text: string, recordUndo: boolean): FugueOp[] {
    const clamped = Math.max(0, Math.min(index, this.length))
    if (text.length === 0) return []

    const anchor = this.createAnchor(clamped, "right")
    const ops: FugueOp[] = []
    const ids: FugueId[] = []
    const values: string[] = []

    let curIndex = clamped
    for (let i = 0; i < text.length; i++) {
      const ch = text[i]
      const plan = planInsert(this.nodes, curIndex)
      const id = this.nextId()
      const op: FugueOp = {
        tag: "insert",
        id,
        parent: plan.parent,
        side: plan.side,
        value: ch,
      }
      this.nodes = applyOp(this.nodes, op)
      this.recordOp(op)
      ops.push(op)
      ids.push(id)
      values.push(ch)
      curIndex += 1
    }

    this.invalidateCache()
    if (recordUndo) {
      this.undoStack.push({ kind: "insert", ids, values, anchor })
      this.redoStack = []
    }
    return ops
  }

  /** Delete `count` visible characters starting at `index`. */
  delete(index: number, count = 1, recordUndo = true): FugueOp[] {
    const len = this.length
    if (index < 0 || index >= len || count <= 0) return []
    const actualCount = Math.min(count, len - index)

    const anchor = this.createAnchor(index, "right")
    const vis = visibleOrder(this.nodes)
    const ids: FugueId[] = []
    const values: string[] = []
    const ops: FugueOp[] = []

    for (let i = 0; i < actualCount; i++) {
      const node = this.nodes[vis[index + i]]
      ids.push(node.id)
      values.push(node.value)
      const op: FugueOp = { tag: "delete", target: node.id }
      this.nodes = applyOp(this.nodes, op)
      this.recordOp(op)
      ops.push(op)
    }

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

  /** Create a tombstone-safe cursor anchor at visible offset `index`. */
  createAnchor(index: number, bias: AnchorBias = "right"): CursorAnchor {
    const len = this.length
    const clamped = Math.max(0, Math.min(index, len))
    if (clamped === 0) {
      return { id: { replica: 0, counter: 0 }, bias: "right" }
    }
    if (bias === "right") {
      // Anchor after the character at `clamped - 1` (stays right after it as text is inserted to the left)
      return { id: nodeAtVisibleIndex(this.nodes, clamped - 1), bias: "right" }
    }
    if (clamped < len) {
      return { id: nodeAtVisibleIndex(this.nodes, clamped), bias: "left" }
    }
    return { id: nodeAtVisibleIndex(this.nodes, len - 1), bias: "right" }
  }

  /** Resolve a cursor anchor to a guaranteed valid offset in `[0, this.length]`. */
  resolveAnchor(anchor: CursorAnchor): number {
    return coreResolveAnchor(this.nodes, anchor.id, anchor.bias)
  }

  /**
   * Apply remote operations in ANY order (including duplicates or out-of-order ops
   * whose causal parents have not yet arrived). Unready ops are buffered and
   * automatically integrated once their parents arrive.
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
        if (canApplyOp(this.nodes, op)) {
          const beforeLen = this.nodes.length
          const isDup =
            (op.tag === "insert" && binaryFindNode(this.nodes, op.id) >= 0) ||
            (op.tag === "delete" &&
              binaryFindNode(this.nodes, op.target) >= 0 &&
              this.nodes[binaryFindNode(this.nodes, op.target)].deleted)

          this.nodes = applyOp(this.nodes, op)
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
   *   - Undoing an insert deletes those node IDs (tombstones).
   *   - Undoing a delete re-inserts the characters at their resolved anchor with fresh CRDT IDs
   *     (preserving tombstone monotonicity & Strong Eventual Consistency across all peers!).
   */
  undo(): FugueOp[] {
    const entry = this.undoStack.pop()
    if (!entry) return []

    if (entry.kind === "insert") {
      const ops: FugueOp[] = []
      for (const id of entry.ids) {
        if (binaryFindNode(this.nodes, id) >= 0) {
          const op: FugueOp = { tag: "delete", target: id }
          this.nodes = applyOp(this.nodes, op)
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

    // Undoing a delete -> re-insert values at the resolved anchor position with fresh IDs
    const pos = this.resolveAnchor(entry.anchor)
    const ops = this.insertInternal(pos, entry.values.join(""), false)
    const newIds = ops
      .filter((o): o is Extract<FugueOp, { tag: "insert" }> => o.tag === "insert")
      .map((o) => o.id)
    this.redoStack.push({
      kind: "delete",
      ids: newIds,
      values: entry.values,
      anchor: entry.anchor,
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
      this.undoStack.push({
        kind: "insert",
        ids: newIds,
        values: entry.values,
        anchor: entry.anchor,
      })
      if (ops.length > 0) {
        this.notify()
      }
      return ops
    }

    // Redoing a delete -> delete the re-inserted IDs
    const ops: FugueOp[] = []
    for (const id of entry.ids) {
      if (binaryFindNode(this.nodes, id) >= 0) {
        const op: FugueOp = { tag: "delete", target: id }
        this.nodes = applyOp(this.nodes, op)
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

/**
 * Minimal common-prefix / common-suffix diff translating a controlled `<textarea>`
 * or `<input>` value update (`nextText`) into exact Fugue CRDT `delete` / `insert` ops.
 */
export function applyTextDiff(doc: FugueDoc, nextText: string): FugueOp[] {
  const prev = doc.toString()
  if (prev === nextText) return []

  let start = 0
  while (start < prev.length && start < nextText.length && prev[start] === nextText[start]) {
    start++
  }
  let prevEnd = prev.length
  let nextEnd = nextText.length
  while (
    prevEnd > start &&
    nextEnd > start &&
    prev[prevEnd - 1] === nextText[nextEnd - 1]
  ) {
    prevEnd--
    nextEnd--
  }

  const ops: FugueOp[] = []
  const delCount = prevEnd - start
  if (delCount > 0) {
    ops.push(...doc.delete(start, delCount))
  }
  const insText = nextText.slice(start, nextEnd)
  if (insText.length > 0) {
    ops.push(...doc.insert(start, insText))
  }
  return ops
}
