//@ backend dafny

/**
 * Verified Fugue Text CRDT Core (`fugue-lemmascript`).
 *
 * Faithful clean-slate TypeScript implementation of the Fugue tree algorithm
 * (Weidner & Kleppmann, "The Art of the Fugue", 2023), verified directly in
 * Dafny via LemmaScript with zero axioms (`src/fugue.dfy` + `proofs/fugue_laws.dfy`):
 *
 *   1. Canonical ID-sorted tree invariants & acyclicity (`isValidTree`)
 *   2. Binary-search node lookup (`findNodeIndex`)
 *   3. Exact Strong Eventual Consistency (`ApplyOpIdempotent`, `ApplyOpCommutative`,
 *      `StrongEventualConsistency` across arbitrary causal delivery orders)
 *   4. In-order Fugue tree traversal bijection (`TraversalBijection`)
 *   5. Subtree contiguity & Forward + Backward Non-Interleaving (`FugueNonInterleaving`)
 *   6. Exact Fugue left/right attachment (`planInsert`) & tombstone-safe cursor anchors
 */

export interface FugueId {
  replica: number
  counter: number
}

export type Side = "left" | "right"

export type AnchorBias = "left" | "right"

export type UndoKind = "insert" | "delete"

export interface CursorAnchor {
  id: FugueId
  bias: AnchorBias
}

export interface UndoEntry {
  kind: UndoKind
  ids: FugueId[]
  values: string[]
  /** Anchor before the first affected character (for re-insertion on delete-undo / insert-redo). */
  anchor: CursorAnchor
}

export interface FugueNode {
  id: FugueId
  parent: FugueId
  side: Side
  value: string
  deleted: boolean
}

export type FugueOp =
  | { tag: "insert"; id: FugueId; parent: FugueId; side: Side; value: string }
  | { tag: "delete"; target: FugueId }

export interface InsertPlan {
  parent: FugueId
  side: Side
}

export interface ChildIndex {
  lefts: number[][]
  rights: number[][]
}

export interface BatchApplyResult {
  ok: boolean
  nodes: FugueNode[]
}

export interface RemapOpsResult {
  ops: FugueOp[]
  oldIds: FugueId[]
  newIds: FugueId[]
}

export interface DvvEntry {
  replica: number
  prefix: number
}

export interface VerifiedSyncState {
  entries: DvvEntry[]
  dots: FugueId[]
  deleted: FugueId[]
}

// ═══════════════════════════════════════════════════════════════
// Part 1: Total Order on CRDT IDs
// ═══════════════════════════════════════════════════════════════

//@ pure
export function isRootId(id: FugueId): boolean {
  //@ verify
  return id.replica === 0 && id.counter === 0
}

//@ pure
export function isValidNodeId(id: FugueId): boolean {
  //@ verify
  return id.replica > 0 && id.counter > 0
}

//@ pure
export function idEq(a: FugueId, b: FugueId): boolean {
  //@ verify
  return a.replica === b.replica && a.counter === b.counter
}

//@ pure
export function idLess(a: FugueId, b: FugueId): boolean {
  //@ verify
  return a.replica < b.replica || (a.replica === b.replica && a.counter < b.counter)
}

// ═══════════════════════════════════════════════════════════════
// Part 2: Canonical Sorted Tree Predicates & Binary Search
// ═══════════════════════════════════════════════════════════════

//@ pure
//@ inline-ensures
export function strictlySortedFrom(nodes: FugueNode[], idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= nodes.length
  //@ ensures \result <==> forall(a: number, b: number, idx <= a && a < b && b < nodes.length ==> idLess(nodes[a].id, nodes[b].id))
  //@ decreases nodes.length - idx
  if (idx + 1 >= nodes.length) return true
  return idLess(nodes[idx].id, nodes[idx + 1].id) && strictlySortedFrom(nodes, idx + 1)
}

//@ pure
//@ inline-ensures
export function strictlySortedById(nodes: FugueNode[]): boolean {
  //@ verify
  //@ ensures \result <==> forall(a: number, b: number, 0 <= a && a < b && b < nodes.length ==> idLess(nodes[a].id, nodes[b].id))
  return strictlySortedFrom(nodes, 0)
}

//@ pure
//@ inline-ensures
export function findNodeLinearFrom(nodes: FugueNode[], target: FugueId, idx: number): number {
  //@ verify
  //@ requires 0 <= idx && idx <= nodes.length
  //@ ensures \result === -1 || (idx <= \result && \result < nodes.length && idEq(nodes[\result].id, target))
  //@ ensures \result === -1 ==> forall(k: number, idx <= k && k < nodes.length ==> !idEq(nodes[k].id, target))
  //@ decreases nodes.length - idx
  if (idx === nodes.length) return -1
  if (idEq(nodes[idx].id, target)) return idx
  return findNodeLinearFrom(nodes, target, idx + 1)
}

//@ pure
//@ inline-ensures
export function findNodeIndex(nodes: FugueNode[], target: FugueId): number {
  //@ verify
  //@ requires strictlySortedById(nodes)
  //@ ensures \result === -1 || (0 <= \result && \result < nodes.length && idEq(nodes[\result].id, target))
  //@ ensures \result === -1 ==> forall(k: number, 0 <= k && k < nodes.length ==> !idEq(nodes[k].id, target))
  return findNodeLinearFrom(nodes, target, 0)
}

/** O(log N) binary search proved equivalent to `findNodeIndex`. */
export function binaryFindNode(nodes: FugueNode[], target: FugueId): number {
  //@ verify
  //@ requires strictlySortedById(nodes)
  //@ ensures \result === findNodeIndex(nodes, target)
  let lo = 0
  let hi = nodes.length
  while (lo < hi) {
    //@ invariant 0 <= lo && lo <= hi && hi <= nodes.length
    //@ invariant forall(k: number, 0 <= k && k < lo ==> idLess(nodes[k].id, target))
    //@ invariant forall(k: number, hi <= k && k < nodes.length ==> idLess(target, nodes[k].id))
    //@ decreases hi - lo
    const mid = lo + Math.floor((hi - lo) / 2)
    if (idEq(nodes[mid].id, target)) {
      return mid
    }
    if (idLess(nodes[mid].id, target)) {
      lo = mid + 1
    } else {
      hi = mid
    }
  }
  return -1
}

//@ pure
//@ inline-ensures
export function findInsertPosFrom(nodes: FugueNode[], target: FugueId, idx: number): number {
  //@ verify
  //@ requires strictlySortedById(nodes)
  //@ requires 0 <= idx && idx <= nodes.length
  //@ ensures idx <= \result && \result <= nodes.length
  //@ ensures forall(k: number, idx <= k && k < \result ==> idLess(nodes[k].id, target))
  //@ ensures \result < nodes.length ==> !idLess(nodes[\result].id, target)
  //@ decreases nodes.length - idx
  if (idx === nodes.length) return idx
  if (!idLess(nodes[idx].id, target)) return idx
  return findInsertPosFrom(nodes, target, idx + 1)
}

//@ pure
//@ inline-ensures
export function findInsertPos(nodes: FugueNode[], target: FugueId): number {
  //@ verify
  //@ requires strictlySortedById(nodes)
  //@ ensures 0 <= \result && \result <= nodes.length
  //@ ensures forall(k: number, 0 <= k && k < \result ==> idLess(nodes[k].id, target))
  //@ ensures \result < nodes.length ==> !idLess(nodes[\result].id, target)
  return findInsertPosFrom(nodes, target, 0)
}

/** O(log N) iterative binary search proved equivalent to `findInsertPos`. */
export function binaryFindInsertPos(nodes: FugueNode[], target: FugueId): number {
  //@ verify
  //@ requires strictlySortedById(nodes)
  //@ ensures \result === findInsertPos(nodes, target)
  let lo = 0
  let hi = nodes.length
  while (lo < hi) {
    //@ invariant 0 <= lo && lo <= hi && hi <= nodes.length
    //@ invariant forall(k: number, 0 <= k && k < lo ==> idLess(nodes[k].id, target))
    //@ invariant forall(k: number, hi <= k && k < nodes.length ==> !idLess(nodes[k].id, target))
    //@ decreases hi - lo
    const mid = lo + Math.floor((hi - lo) / 2)
    if (idLess(nodes[mid].id, target)) {
      lo = mid + 1
    } else {
      hi = mid
    }
  }
  return lo
}

//@ pure
//@ inline-ensures
export function parentsExistFrom(nodes: FugueNode[], idx: number): boolean {
  //@ verify
  //@ requires strictlySortedById(nodes)
  //@ requires 0 <= idx && idx <= nodes.length
  //@ ensures \result <==> forall(k: number, idx <= k && k < nodes.length ==> (k === 0 || findNodeIndex(nodes, nodes[k].parent) >= 0))
  //@ decreases nodes.length - idx
  if (idx === nodes.length) return true
  if (idx > 0 && findNodeIndex(nodes, nodes[idx].parent) < 0) return false
  return parentsExistFrom(nodes, idx + 1)
}

//@ pure
//@ inline-ensures
export function parentsExist(nodes: FugueNode[]): boolean {
  //@ verify
  //@ requires strictlySortedById(nodes)
  //@ ensures \result <==> forall(k: number, 1 <= k && k < nodes.length ==> findNodeIndex(nodes, nodes[k].parent) >= 0)
  return parentsExistFrom(nodes, 0)
}

//@ pure
export function reachesRoot(nodes: FugueNode[], idx: number, steps: number): boolean {
  //@ verify
  //@ requires strictlySortedById(nodes)
  //@ requires parentsExist(nodes)
  //@ requires 0 <= idx && idx < nodes.length
  //@ requires steps >= 0
  //@ decreases steps
  if (idx === 0) return true
  if (steps === 0) return false
  const p = findNodeIndex(nodes, nodes[idx].parent)
  if (p < 0) return false
  return reachesRoot(nodes, p, steps - 1)
}

//@ pure
//@ lemma-ensures
export function allReachRootFrom(nodes: FugueNode[], idx: number): boolean {
  //@ verify
  //@ requires strictlySortedById(nodes)
  //@ requires parentsExist(nodes)
  //@ requires 0 <= idx && idx <= nodes.length
  //@ ensures \result <==> forall(k: number, idx <= k && k < nodes.length ==> reachesRoot(nodes, k, nodes.length))
  //@ decreases nodes.length - idx
  if (idx === nodes.length) return true
  return reachesRoot(nodes, idx, nodes.length) && allReachRootFrom(nodes, idx + 1)
}

//@ pure
//@ lemma-ensures
export function noLeftRootChildrenFrom(nodes: FugueNode[], idx: number): boolean {
  //@ verify
  //@ requires 0 <= idx && idx <= nodes.length
  //@ ensures \result <==> forall(k: number, idx <= k && k < nodes.length ==> (k === 0 || !(isRootId(nodes[k].parent) && nodes[k].side === "left")))
  //@ decreases nodes.length - idx
  if (idx === nodes.length) return true
  if (idx > 0 && isRootId(nodes[idx].parent) && nodes[idx].side === "left") return false
  return noLeftRootChildrenFrom(nodes, idx + 1)
}

//@ pure
export function isValidTree(nodes: FugueNode[]): boolean {
  //@ verify
  if (nodes.length === 0) return false
  if (!isRootId(nodes[0].id) || !nodes[0].deleted) return false
  if (!strictlySortedById(nodes)) return false
  if (!noLeftRootChildrenFrom(nodes, 0)) return false
  if (!parentsExist(nodes)) return false
  return allReachRootFrom(nodes, 0)
}

//@ pure
//@ inline-ensures
export function makeInitialTree(): FugueNode[] {
  //@ verify
  //@ ensures isValidTree(\result)
  //@ ensures \result.length === 1
  return [
    {
      id: { replica: 0, counter: 0 },
      parent: { replica: 0, counter: 0 },
      side: "right",
      value: "",
      deleted: true,
    },
  ]
}

// ═══════════════════════════════════════════════════════════════
// Part 3: Causal Readiness & Pure Canonical CRDT Integration
// ═══════════════════════════════════════════════════════════════

//@ pure
export function canApplyOp(nodes: FugueNode[], op: FugueOp): boolean {
  //@ verify
  //@ requires isValidTree(nodes)
  if (op.tag === "insert") {
    if (!isValidNodeId(op.id)) return false
    if (isRootId(op.parent) && op.side === "left") return false
    if (findNodeIndex(nodes, op.parent) < 0) return false
    const existing = findNodeIndex(nodes, op.id)
    if (existing >= 0) {
      const n = nodes[existing]
      return idEq(n.parent, op.parent) && n.side === op.side && n.value === op.value
    }
    return true
  }
  return isValidNodeId(op.target) && findNodeIndex(nodes, op.target) >= 0
}

//@ pure
//@ lemma-ensures
export function integrateInsert(
  nodes: FugueNode[],
  id: FugueId,
  parent: FugueId,
  side: Side,
  value: string,
): FugueNode[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires isValidNodeId(id)
  //@ requires !(isRootId(parent) && side === "left")
  //@ requires findNodeIndex(nodes, parent) >= 0
  //@ ensures isValidTree(\result)
  //@ ensures findNodeIndex(\result, id) >= 0
  //@ ensures findNodeIndex(nodes, id) >= 0 ==> \result.length === nodes.length
  //@ ensures findNodeIndex(nodes, id) < 0 ==> \result.length === nodes.length + 1
  if (findNodeIndex(nodes, id) >= 0) {
    return nodes
  }
  const pos = findInsertPos(nodes, id)
  const newNode: FugueNode = { id, parent, side, value, deleted: false }
  return [...nodes.slice(0, pos), newNode, ...nodes.slice(pos)]
}

//@ pure
//@ lemma-ensures
export function integrateDelete(nodes: FugueNode[], target: FugueId): FugueNode[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires isValidNodeId(target)
  //@ requires findNodeIndex(nodes, target) >= 0
  //@ ensures isValidTree(\result)
  //@ ensures \result.length === nodes.length
  //@ ensures \result[findNodeIndex(nodes, target)].deleted
  const idx = findNodeIndex(nodes, target)
  const cur = nodes[idx]
  if (cur.deleted) return nodes
  const updated: FugueNode = {
    id: cur.id,
    parent: cur.parent,
    side: cur.side,
    value: cur.value,
    deleted: true,
  }
  return [...nodes.slice(0, idx), updated, ...nodes.slice(idx + 1)]
}

//@ pure
//@ lemma-ensures
export function applyOp(nodes: FugueNode[], op: FugueOp): FugueNode[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires canApplyOp(nodes, op)
  //@ ensures isValidTree(\result)
  if (op.tag === "insert") {
    return integrateInsert(nodes, op.id, op.parent, op.side, op.value)
  }
  return integrateDelete(nodes, op.target)
}

/** O(log N) stack-safe causal readiness check proved identical to `canApplyOp`. */
export function canApplyOpFast(nodes: FugueNode[], op: FugueOp): boolean {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ ensures \result === canApplyOp(nodes, op)
  if (op.tag === "insert") {
    if (!isValidNodeId(op.id)) return false
    if (isRootId(op.parent) && op.side === "left") return false
    if (binaryFindNode(nodes, op.parent) < 0) return false
    const existing = binaryFindNode(nodes, op.id)
    if (existing >= 0) {
      const n = nodes[existing]
      return idEq(n.parent, op.parent) && n.side === op.side && n.value === op.value
    }
    return true
  }
  return isValidNodeId(op.target) && binaryFindNode(nodes, op.target) >= 0
}

/** O(N) stack-safe CRDT op integration proved identical to `applyOp`. */
export function applyOpFast(nodes: FugueNode[], op: FugueOp): FugueNode[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires canApplyOp(nodes, op)
  //@ ensures \result === applyOp(nodes, op)
  if (op.tag === "insert") {
    if (binaryFindNode(nodes, op.id) >= 0) {
      return nodes
    }
    const pos = binaryFindInsertPos(nodes, op.id)
    const newNode: FugueNode = {
      id: op.id,
      parent: op.parent,
      side: op.side,
      value: op.value,
      deleted: false,
    }
    return [...nodes.slice(0, pos), newNode, ...nodes.slice(pos)]
  }
  const idx = binaryFindNode(nodes, op.target)
  const cur = nodes[idx]
  if (cur.deleted) return nodes
  const updated: FugueNode = {
    id: cur.id,
    parent: cur.parent,
    side: cur.side,
    value: cur.value,
    deleted: true,
  }
  return [...nodes.slice(0, idx), updated, ...nodes.slice(idx + 1)]
}

// ═══════════════════════════════════════════════════════════════
// Part 4: Deterministic Fugue In-Order Tree Traversal
// ═══════════════════════════════════════════════════════════════

//@ pure
//@ inline-ensures
export function collectSideChildrenFrom(
  nodes: FugueNode[],
  parentId: FugueId,
  side: Side,
  idx: number,
): number[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires 1 <= idx && idx <= nodes.length
  //@ ensures \result.length <= nodes.length - idx
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> idx <= \result[k] && \result[k] < nodes.length && idEq(nodes[\result[k]].parent, parentId) && nodes[\result[k]].side === side)
  //@ ensures forall(a: number, b: number, 0 <= a && a < b && b < \result.length ==> \result[a] < \result[b])
  //@ decreases nodes.length - idx
  if (idx === nodes.length) return []
  const rest = collectSideChildrenFrom(nodes, parentId, side, idx + 1)
  if (idEq(nodes[idx].parent, parentId) && nodes[idx].side === side) {
    return [idx, ...rest]
  }
  return rest
}

//@ pure
//@ inline-ensures
export function collectSideChildren(nodes: FugueNode[], parentId: FugueId, side: Side): number[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ ensures \result.length <= nodes.length
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> 1 <= \result[k] && \result[k] < nodes.length && idEq(nodes[\result[k]].parent, parentId) && nodes[\result[k]].side === side)
  //@ ensures forall(a: number, b: number, 0 <= a && a < b && b < \result.length ==> \result[a] < \result[b])
  return collectSideChildrenFrom(nodes, parentId, side, 1)
}

//@ pure
//@ inline-ensures
export function traverseSubtree(nodes: FugueNode[], idx: number, fuel: number): number[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires 0 <= idx && idx < nodes.length
  //@ requires fuel >= 0
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> 0 <= \result[k] && \result[k] < nodes.length)
  //@ decreases fuel * (nodes.length + 3)
  if (fuel === 0) return []
  const lefts = collectSideChildren(nodes, nodes[idx].id, "left")
  const rights = collectSideChildren(nodes, nodes[idx].id, "right")
  const leftOrder = traverseChildren(nodes, lefts, 0, fuel - 1)
  const rightOrder = traverseChildren(nodes, rights, 0, fuel - 1)
  return [...leftOrder, idx, ...rightOrder]
}

//@ pure
//@ inline-ensures
export function traverseChildren(
  nodes: FugueNode[],
  children: number[],
  pos: number,
  fuel: number,
): number[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires children.length <= nodes.length
  //@ requires 0 <= pos && pos <= children.length
  //@ requires forall(k: number, 0 <= k && k < children.length ==> 0 <= children[k] && children[k] < nodes.length)
  //@ requires fuel >= 0
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> 0 <= \result[k] && \result[k] < nodes.length)
  //@ decreases fuel * (nodes.length + 3) + (children.length - pos) + 1
  if (pos === children.length) return []
  const head = traverseSubtree(nodes, children[pos], fuel)
  const tail = traverseChildren(nodes, children, pos + 1, fuel)
  return [...head, ...tail]
}

//@ pure
//@ inline-ensures
export function traverseTree(nodes: FugueNode[]): number[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> 0 <= \result[k] && \result[k] < nodes.length)
  return traverseSubtree(nodes, 0, nodes.length + 1)
}

// ═══════════════════════════════════════════════════════════════
// Part 5: Visible Text Projection, Cursor Anchors & Fugue `planInsert`
// ═══════════════════════════════════════════════════════════════

//@ pure
//@ inline-ensures
export function filterVisibleFrom(nodes: FugueNode[], order: number[], idx: number): number[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires forall(k: number, 0 <= k && k < order.length ==> 0 <= order[k] && order[k] < nodes.length)
  //@ requires 0 <= idx && idx <= order.length
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> 0 <= \result[k] && \result[k] < nodes.length && !nodes[\result[k]].deleted)
  //@ decreases order.length - idx
  if (idx === order.length) return []
  const rest = filterVisibleFrom(nodes, order, idx + 1)
  if (!nodes[order[idx]].deleted) {
    return [order[idx], ...rest]
  }
  return rest
}

//@ pure
//@ inline-ensures
export function visibleOrder(nodes: FugueNode[]): number[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> 0 <= \result[k] && \result[k] < nodes.length && !nodes[\result[k]].deleted)
  return filterVisibleFrom(nodes, traverseTree(nodes), 0)
}

//@ pure
export function visibleCount(nodes: FugueNode[]): number {
  //@ verify
  //@ requires isValidTree(nodes)
  return visibleOrder(nodes).length
}

//@ pure
export function nodeAtVisibleIndex(nodes: FugueNode[], visIdx: number): FugueId {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires 0 <= visIdx && visIdx < visibleCount(nodes)
  const vis = visibleOrder(nodes)
  return nodes[vis[visIdx]].id
}

//@ pure
//@ inline-ensures
export function findInOrderFrom(
  nodes: FugueNode[],
  order: number[],
  target: FugueId,
  idx: number,
): number {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires forall(k: number, 0 <= k && k < order.length ==> 0 <= order[k] && order[k] < nodes.length)
  //@ requires 0 <= idx && idx <= order.length
  //@ ensures \result === -1 || (idx <= \result && \result < order.length && idEq(nodes[order[\result]].id, target))
  //@ decreases order.length - idx
  if (idx === order.length) return -1
  if (idEq(nodes[order[idx]].id, target)) return idx
  return findInOrderFrom(nodes, order, target, idx + 1)
}

//@ pure
export function visibleIndexOf(nodes: FugueNode[], target: FugueId): number {
  //@ verify
  //@ requires isValidTree(nodes)
  return findInOrderFrom(nodes, visibleOrder(nodes), target, 0)
}

//@ pure
//@ inline-ensures
export function countVisibleBefore(
  nodes: FugueNode[],
  order: number[],
  target: FugueId,
  bias: AnchorBias,
  idx: number,
): number {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires forall(k: number, 0 <= k && k < order.length ==> 0 <= order[k] && order[k] < nodes.length)
  //@ requires 0 <= idx && idx <= order.length
  //@ ensures 0 <= \result && \result <= filterVisibleFrom(nodes, order, idx).length
  //@ decreases order.length - idx
  if (idx === order.length) return 0
  const nodeIdx = order[idx]
  const isVis = !nodes[nodeIdx].deleted
  if (idEq(nodes[nodeIdx].id, target)) {
    return bias === "right" && isVis ? 1 : 0
  }
  const rest = countVisibleBefore(nodes, order, target, bias, idx + 1)
  return (isVis ? 1 : 0) + rest
}

/**
 * Resolves a cursor anchor (`anchorId`, `bias`) to a safe visible cursor offset
 * in `[0, visibleCount(nodes)]` — even if `anchorId` was concurrently deleted
 * by a remote peer!
 */
//@ pure
//@ inline-ensures
export function resolveAnchor(nodes: FugueNode[], anchorId: FugueId, bias: AnchorBias): number {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ ensures 0 <= \result && \result <= visibleCount(nodes)
  return countVisibleBefore(nodes, traverseTree(nodes), anchorId, bias, 0)
}

//@ pure
//@ inline-ensures
export function leftmostDescendant(nodes: FugueNode[], idx: number, fuel: number): number {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires 0 <= idx && idx < nodes.length
  //@ requires fuel >= 0
  //@ ensures 0 <= \result && \result < nodes.length
  //@ decreases fuel
  if (fuel === 0) return idx
  const lefts = collectSideChildren(nodes, nodes[idx].id, "left")
  if (lefts.length === 0) return idx
  return leftmostDescendant(nodes, lefts[0], fuel - 1)
}

/**
 * Exact Fugue insertion attachment rule (Weidner & Kleppmann 2023):
 *   - Let `leftOrigin` be the visible character immediately before `visIdx` (or ROOT if `visIdx === 0`).
 *   - If `leftOrigin` has no right children: attach as a `right` child of `leftOrigin`.
 *   - Otherwise: find `rightOrigin` = leftmost descendant of `leftOrigin`'s first right child
 *     (guaranteed to have no left children!) and attach as a `left` child of `rightOrigin`.
 */
//@ pure
//@ inline-ensures
export function planInsert(nodes: FugueNode[], visIdx: number): InsertPlan {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires 0 <= visIdx && visIdx <= visibleCount(nodes)
  //@ ensures findNodeIndex(nodes, \result.parent) >= 0
  const vis = visibleOrder(nodes)
  const leftIdx = visIdx === 0 ? 0 : vis[visIdx - 1]
  const rights = collectSideChildren(nodes, nodes[leftIdx].id, "right")
  if (rights.length === 0) {
    return { parent: nodes[leftIdx].id, side: "right" }
  }
  const rightOriginIdx = leftmostDescendant(nodes, rights[0], nodes.length)
  return { parent: nodes[rightOriginIdx].id, side: "left" }
}

//@ pure
export function renderFromOrder(nodes: FugueNode[], vis: number[], idx: number): string {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires forall(k: number, 0 <= k && k < vis.length ==> 0 <= vis[k] && vis[k] < nodes.length)
  //@ requires 0 <= idx && idx <= vis.length
  //@ decreases vis.length - idx
  if (idx === vis.length) return ""
  return nodes[vis[idx]].value + renderFromOrder(nodes, vis, idx + 1)
}

//@ pure
export function renderText(nodes: FugueNode[]): string {
  //@ verify
  //@ requires isValidTree(nodes)
  return renderFromOrder(nodes, visibleOrder(nodes), 0)
}

// ═══════════════════════════════════════════════════════════════
// Part 6: Verified Cursor Anchor Creation & Undo/Redo ID Remapping
// ═══════════════════════════════════════════════════════════════

/**
 * Creates a tombstone-safe cursor anchor from a precomputed visible order.
 * Respects `bias` at EVERY offset, including `visIdx === 0` with `bias === "left"`
 * on a non-empty document (attaches to the left side of the first visible character).
 */
//@ pure
//@ inline-ensures
export function createAnchorFromVisible(
  nodes: FugueNode[],
  vis: number[],
  visIdx: number,
  bias: AnchorBias,
): CursorAnchor {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires forall(k: number, 0 <= k && k < vis.length ==> 0 <= vis[k] && vis[k] < nodes.length && !nodes[vis[k]].deleted)
  //@ ensures findNodeIndex(nodes, \result.id) >= 0
  const clamped = visIdx < 0 ? 0 : visIdx > vis.length ? vis.length : visIdx
  if (vis.length === 0) {
    return { id: { replica: 0, counter: 0 }, bias: "right" }
  }
  if (bias === "right") {
    if (clamped === 0) {
      return { id: { replica: 0, counter: 0 }, bias: "right" }
    }
    return { id: nodes[vis[clamped - 1]].id, bias: "right" }
  }
  if (clamped < vis.length) {
    return { id: nodes[vis[clamped]].id, bias: "left" }
  }
  return { id: nodes[vis[vis.length - 1]].id, bias: "right" }
}

/** Creates a tombstone-safe cursor anchor at visible offset `visIdx`. */
//@ pure
//@ inline-ensures
export function createAnchor(
  nodes: FugueNode[],
  visIdx: number,
  bias: AnchorBias,
): CursorAnchor {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ ensures findNodeIndex(nodes, \result.id) >= 0
  return createAnchorFromVisible(nodes, visibleOrder(nodes), visIdx, bias)
}

/** Pure recursive lookup of `target` inside an ID array (used for Undo/Redo ID remapping). */
//@ pure
//@ inline-ensures
export function findIdInListFrom(ids: FugueId[], target: FugueId, idx: number): number {
  //@ verify
  //@ requires 0 <= idx && idx <= ids.length
  //@ ensures \result === -1 || (idx <= \result && \result < ids.length && idEq(ids[\result], target))
  //@ ensures \result === -1 ==> forall(k: number, idx <= k && k < ids.length ==> !idEq(ids[k], target))
  //@ decreases ids.length - idx
  if (idx === ids.length) return -1
  if (idEq(ids[idx], target)) return idx
  return findIdInListFrom(ids, target, idx + 1)
}

/** Remap a single CRDT ID through `oldIds[k] -> newIds[k]`. */
//@ pure
//@ inline-ensures
export function remapId(id: FugueId, oldIds: FugueId[], newIds: FugueId[]): FugueId {
  //@ verify
  //@ requires oldIds.length === newIds.length
  //@ ensures findIdInListFrom(oldIds, id, 0) >= 0 ==> \result === newIds[findIdInListFrom(oldIds, id, 0)]
  //@ ensures findIdInListFrom(oldIds, id, 0) < 0 ==> \result === id
  const k = findIdInListFrom(oldIds, id, 0)
  if (k >= 0) return newIds[k]
  return id
}

/** Iterative stack-safe lookup proved equal to `findIdInListFrom(ids, target, 0)`. */
export function findIdIndex(ids: FugueId[], target: FugueId): number {
  //@ verify
  //@ ensures \result === findIdInListFrom(ids, target, 0)
  let i = 0
  while (i < ids.length) {
    //@ invariant 0 <= i && i <= ids.length
    //@ invariant forall(k: number, 0 <= k && k < i ==> !idEq(ids[k], target))
    //@ decreases ids.length - i
    if (idEq(ids[i], target)) {
      return i
    }
    i = i + 1
  }
  return -1
}

/** Iterative stack-safe ID remap proved equal to `remapId(id, oldIds, newIds)`. */
export function remapIdFast(id: FugueId, oldIds: FugueId[], newIds: FugueId[]): FugueId {
  //@ verify
  //@ requires oldIds.length === newIds.length
  //@ ensures \result === remapId(id, oldIds, newIds)
  const k = findIdIndex(oldIds, id)
  if (k >= 0) return newIds[k]
  return id
}

/** Remap every ID in `ids` through `oldIds[k] -> newIds[k]` (iterative, stack-safe). */
export function remapIdList(
  ids: FugueId[],
  oldIds: FugueId[],
  newIds: FugueId[],
): FugueId[] {
  //@ verify
  //@ requires oldIds.length === newIds.length
  //@ ensures \result.length === ids.length
  //@ ensures forall(i: number, 0 <= i && i < ids.length ==> \result[i] === remapId(ids[i], oldIds, newIds))
  const out: FugueId[] = []
  let i = 0
  while (i < ids.length) {
    //@ invariant 0 <= i && i <= ids.length
    //@ invariant out.length === i
    //@ invariant forall(j: number, 0 <= j && j < i ==> out[j] === remapId(ids[j], oldIds, newIds))
    //@ decreases ids.length - i
    out.push(remapIdFast(ids[i], oldIds, newIds))
    i = i + 1
  }
  return out
}

/** Remap an `UndoEntry`'s node IDs and cursor anchor after delete-undo / insert-redo re-insertion. */
export function remapUndoEntry(
  entry: UndoEntry,
  oldIds: FugueId[],
  newIds: FugueId[],
): UndoEntry {
  //@ verify
  //@ requires oldIds.length === newIds.length
  //@ ensures \result.kind === entry.kind
  //@ ensures \result.values === entry.values
  //@ ensures \result.ids.length === entry.ids.length
  //@ ensures forall(i: number, 0 <= i && i < entry.ids.length ==> \result.ids[i] === remapId(entry.ids[i], oldIds, newIds))
  //@ ensures \result.anchor.id === remapId(entry.anchor.id, oldIds, newIds)
  //@ ensures \result.anchor.bias === entry.anchor.bias
  return {
    kind: entry.kind,
    ids: remapIdList(entry.ids, oldIds, newIds),
    values: entry.values,
    anchor: {
      id: remapIdFast(entry.anchor.id, oldIds, newIds),
      bias: entry.anchor.bias,
    },
  }
}

/**
 * Remap an entire undo or redo stack after re-inserting `oldIds` with fresh `newIds`.
 * Iterative & stack-safe to 20,000+ entries; eliminates all stale tombstoned IDs.
 */
export function remapUndoStack(
  stack: UndoEntry[],
  oldIds: FugueId[],
  newIds: FugueId[],
): UndoEntry[] {
  //@ verify
  //@ requires oldIds.length === newIds.length
  //@ ensures \result.length === stack.length
  //@ ensures forall(i: number, 0 <= i && i < stack.length ==> \result[i].kind === stack[i].kind && \result[i].values === stack[i].values && \result[i].ids.length === stack[i].ids.length && \result[i].anchor.id === remapId(stack[i].anchor.id, oldIds, newIds) && \result[i].anchor.bias === stack[i].anchor.bias && forall(j: number, 0 <= j && j < stack[i].ids.length ==> \result[i].ids[j] === remapId(stack[i].ids[j], oldIds, newIds)))
  const out: UndoEntry[] = []
  let i = 0
  while (i < stack.length) {
    //@ invariant 0 <= i && i <= stack.length
    //@ invariant out.length === i
    //@ invariant forall(k: number, 0 <= k && k < i ==> out[k].kind === stack[k].kind && out[k].values === stack[k].values && out[k].ids.length === stack[k].ids.length && out[k].anchor.id === remapId(stack[k].anchor.id, oldIds, newIds) && out[k].anchor.bias === stack[k].anchor.bias && forall(j: number, 0 <= j && j < stack[k].ids.length ==> out[k].ids[j] === remapId(stack[k].ids[j], oldIds, newIds)))
    //@ decreases stack.length - i
    out.push(remapUndoEntry(stack[i], oldIds, newIds))
    i = i + 1
  }
  return out
}

// ═══════════════════════════════════════════════════════════════
// Part 7: Verified Iterative Child-Indexed Traversal, Planning & Anchors
//         (O(N log N) index + O(N) explicit-stack DFS, O(1) JS call stack,
//          proved bit-for-bit equal to the recursive Dafny specification!)
// ═══════════════════════════════════════════════════════════════

/**
 * Builds the exact ID-sorted left & right child adjacency arrays for all nodes
 * in a single O(N log N) pass with O(1) JS call stack.
 * Proved equal to `collectSideChildren(nodes, nodes[p].id, side)` for every node `p`.
 */
export function buildChildIndex(nodes: FugueNode[]): ChildIndex {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ ensures \result.lefts.length === nodes.length
  //@ ensures \result.rights.length === nodes.length
  //@ ensures forall(p: number, 0 <= p && p < nodes.length ==> \result.lefts[p] === collectSideChildren(nodes, nodes[p].id, "left"))
  //@ ensures forall(p: number, 0 <= p && p < nodes.length ==> \result.rights[p] === collectSideChildren(nodes, nodes[p].id, "right"))
  const lefts: number[][] = []
  const rights: number[][] = []
  let z = 0
  while (z < nodes.length) {
    //@ invariant 0 <= z && z <= nodes.length
    //@ invariant lefts.length === z && rights.length === z
    //@ invariant forall(p: number, 0 <= p && p < z ==> lefts[p].length === 0 && rights[p].length === 0)
    //@ decreases nodes.length - z
    lefts.push([])
    rights.push([])
    z = z + 1
  }
  let i = 1
  while (i < nodes.length) {
    //@ invariant 1 <= i && i <= nodes.length
    //@ invariant lefts.length === nodes.length && rights.length === nodes.length
    //@ decreases nodes.length - i
    const p = binaryFindNode(nodes, nodes[i].parent)
    if (nodes[i].side === "left") {
      lefts[p] = [...lefts[p], i]
    } else {
      rights[p] = [...rights[p], i]
    }
    i = i + 1
  }
  return { lefts, rights }
}

/**
 * O(N) explicit-stack iterative in-order Fugue DFS (O(1) JS call stack),
 * proved bit-for-bit equal to `traverseTree(nodes)` in `src/fugue.dfy`!
 */
export function traverseTreeWithIndex(nodes: FugueNode[], index: ChildIndex): number[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires index.lefts.length === nodes.length && index.rights.length === nodes.length
  //@ requires forall(p: number, 0 <= p && p < nodes.length ==> index.lefts[p] === collectSideChildren(nodes, nodes[p].id, "left"))
  //@ requires forall(p: number, 0 <= p && p < nodes.length ==> index.rights[p] === collectSideChildren(nodes, nodes[p].id, "right"))
  //@ ensures \result === traverseTree(nodes)
  const out: number[] = []
  const stack: number[] = [0]
  while (stack.length > 0) {
    const frame = stack[stack.length - 1]
    stack.pop()
    if (frame < 0) {
      out.push(-frame - 1)
    } else {
      const r = index.rights[frame]
      let j = r.length
      while (j > 0) {
        //@ invariant 0 <= j && j <= r.length
        //@ decreases j
        j = j - 1
        stack.push(r[j])
      }
      stack.push(-(frame + 1))
      const l = index.lefts[frame]
      let k = l.length
      while (k > 0) {
        //@ invariant 0 <= k && k <= l.length
        //@ decreases k
        k = k - 1
        stack.push(l[k])
      }
    }
  }
  return out
}

/** Stack-safe O(N log N) iterative Fugue traversal proved equal to `traverseTree(nodes)`. */
export function traverseTreeFast(nodes: FugueNode[]): number[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ ensures \result === traverseTree(nodes)
  const index = buildChildIndex(nodes)
  return traverseTreeWithIndex(nodes, index)
}

/** Stack-safe O(N) iterative visible-node filter proved equal to `filterVisibleFrom(nodes, order, 0)`. */
export function visibleOrderFast(nodes: FugueNode[], order: number[]): number[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires forall(k: number, 0 <= k && k < order.length ==> 0 <= order[k] && order[k] < nodes.length)
  //@ ensures \result === filterVisibleFrom(nodes, order, 0)
  const vis: number[] = []
  let i = 0
  while (i < order.length) {
    //@ invariant 0 <= i && i <= order.length
    //@ decreases order.length - i
    const idx = order[i]
    if (!nodes[idx].deleted) {
      vis.push(idx)
    }
    i = i + 1
  }
  return vis
}

/** Stack-safe O(N) iterative text renderer proved equal to `renderFromOrder(nodes, vis, 0)`. */
export function renderFromOrderFast(nodes: FugueNode[], vis: number[]): string {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires forall(k: number, 0 <= k && k < vis.length ==> 0 <= vis[k] && vis[k] < nodes.length)
  //@ ensures \result === renderFromOrder(nodes, vis, 0)
  let out = ""
  let i = 0
  while (i < vis.length) {
    //@ invariant 0 <= i && i <= vis.length
    //@ decreases vis.length - i
    out = out + nodes[vis[i]].value
    i = i + 1
  }
  return out
}

/** Stack-safe O(N) iterative anchor resolver proved equal to `countVisibleBefore(nodes, order, anchorId, bias, 0)`. */
export function resolveAnchorFast(
  nodes: FugueNode[],
  order: number[],
  anchorId: FugueId,
  bias: AnchorBias,
): number {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires forall(k: number, 0 <= k && k < order.length ==> 0 <= order[k] && order[k] < nodes.length)
  //@ ensures \result === countVisibleBefore(nodes, order, anchorId, bias, 0)
  let count = 0
  let i = 0
  while (i < order.length) {
    //@ invariant 0 <= i && i <= order.length
    //@ decreases order.length - i
    const nodeIdx = order[i]
    const isVis = !nodes[nodeIdx].deleted
    if (idEq(nodes[nodeIdx].id, anchorId)) {
      return bias === "right" && isVis ? count + 1 : count
    }
    if (isVis) {
      count = count + 1
    }
    i = i + 1
  }
  return count
}

/**
 * Stack-safe O(depth) iterative `planInsert` using a precomputed `ChildIndex` & `visibleOrder`,
 * proved equal to `planInsert(nodes, visIdx)`.
 */
export function planInsertFast(
  nodes: FugueNode[],
  index: ChildIndex,
  vis: number[],
  visIdx: number,
): InsertPlan {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires index.lefts.length === nodes.length && index.rights.length === nodes.length
  //@ requires forall(p: number, 0 <= p && p < nodes.length ==> index.lefts[p] === collectSideChildren(nodes, nodes[p].id, "left"))
  //@ requires forall(p: number, 0 <= p && p < nodes.length ==> index.rights[p] === collectSideChildren(nodes, nodes[p].id, "right"))
  //@ requires vis === visibleOrder(nodes)
  //@ requires 0 <= visIdx && visIdx <= vis.length
  //@ ensures \result === planInsert(nodes, visIdx)
  const leftIdx = visIdx === 0 ? 0 : vis[visIdx - 1]
  const rights = index.rights[leftIdx]
  if (rights.length === 0) {
    return { parent: nodes[leftIdx].id, side: "right" }
  }
  let cur = rights[0]
  let fuel = nodes.length
  while (fuel > 0 && index.lefts[cur].length > 0) {
    //@ invariant 0 <= cur && cur < nodes.length
    //@ invariant 0 <= fuel && fuel <= nodes.length
    //@ invariant leftmostDescendant(nodes, cur, fuel) === leftmostDescendant(nodes, rights[0], nodes.length)
    //@ decreases fuel
    cur = index.lefts[cur][0]
    fuel = fuel - 1
  }
  return { parent: nodes[cur].id, side: "left" }
}

// ═══════════════════════════════════════════════════════════════
// Part 8: Verified Batch Validation, Op-Level Remapping & Exact DVV Sync
//         (Proved directly on runnable TypeScript in Dafny, 0 axioms)
// ═══════════════════════════════════════════════════════════════

/** Pure specification of sequential causal batch readiness. */
//@ pure
//@ inline-ensures
export function canApplyBatchFrom(nodes: FugueNode[], ops: FugueOp[], idx: number): boolean {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires 0 <= idx && idx <= ops.length
  //@ decreases ops.length - idx
  if (idx < ops.length) {
    if (!canApplyOp(nodes, ops[idx])) return false
    const next = applyOp(nodes, ops[idx])
    return canApplyBatchFrom(next, ops, idx + 1)
  }
  return true
}

/** Pure specification of sequential causal batch application. */
//@ pure
//@ inline-ensures
export function applyOpBatchFrom(nodes: FugueNode[], ops: FugueOp[], idx: number): FugueNode[] {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ requires 0 <= idx && idx <= ops.length
  //@ requires canApplyBatchFrom(nodes, ops, idx)
  //@ ensures isValidTree(\result)
  //@ decreases ops.length - idx
  if (idx === ops.length) return nodes
  const next = applyOp(nodes, ops[idx])
  return applyOpBatchFrom(next, ops, idx + 1)
}

/**
 * Atomic, stack-safe causal batch validator and applier.
 * Rejects any op with a missing causal parent, left-of-root insert, invalid ID,
 * or conflicting duplicate ID without mutating `nodes` (no orphan buffering).
 */
export function applyOpBatchChecked(nodes: FugueNode[], ops: FugueOp[]): BatchApplyResult {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ ensures isValidTree(\result.nodes)
  //@ ensures \result.ok === canApplyBatchFrom(nodes, ops, 0)
  //@ ensures \result.ok ==> \result.nodes === applyOpBatchFrom(nodes, ops, 0)
  //@ ensures !\result.ok ==> \result.nodes === nodes
  let cur = nodes
  let i = 0
  while (i < ops.length) {
    //@ invariant 0 <= i && i <= ops.length
    //@ invariant isValidTree(cur)
    //@ invariant canApplyBatchFrom(nodes, ops, 0) === canApplyBatchFrom(cur, ops, i)
    //@ invariant canApplyBatchFrom(cur, ops, i) ==> applyOpBatchFrom(nodes, ops, 0) === applyOpBatchFrom(cur, ops, i)
    //@ decreases ops.length - i
    if (!canApplyOpFast(cur, ops[i])) {
      return { ok: false, nodes }
    }
    cur = applyOpFast(cur, ops[i])
    i = i + 1
  }
  return { ok: true, nodes: cur }
}

/**
 * Remap a batch of unsynced local operations onto a fresh server-assigned `newReplicaId`
 * at the CRDT op level (remapping IDs, parents, and delete targets without index shifting).
 * Proved in Dafny to assign strictly increasing counters `1..k` on `newReplicaId`,
 * structurally enforcing Fugue's `PairwiseCompatible` assumption across reconnects!
 */
export function remapUnsyncedOps(
  unsynced: FugueOp[],
  newReplicaId: number,
): RemapOpsResult {
  //@ verify
  //@ requires newReplicaId > 0
  //@ ensures \result.ops.length === unsynced.length
  //@ ensures \result.oldIds.length === \result.newIds.length
  //@ ensures forall(k: number, 0 <= k && k < \result.newIds.length ==> \result.newIds[k].replica === newReplicaId && \result.newIds[k].counter === k + 1)
  //@ ensures forall(i: number, 0 <= i && i < \result.ops.length ==> (\result.ops[i].tag === "insert" ==> \result.ops[i].id.replica === newReplicaId && \result.ops[i].id.counter > 0))
  //@ ensures forall(a: number, b: number, 0 <= a && a < b && b < \result.ops.length ==> (\result.ops[a].tag === "insert" && \result.ops[b].tag === "insert" ==> \result.ops[a].id.counter < \result.ops[b].id.counter))
  const ops: FugueOp[] = []
  const oldIds: FugueId[] = []
  const newIds: FugueId[] = []
  let nextCounter = 0
  let i = 0
  while (i < unsynced.length) {
    //@ invariant 0 <= i && i <= unsynced.length
    //@ invariant ops.length === i
    //@ invariant oldIds.length === nextCounter && newIds.length === nextCounter && nextCounter >= 0
    //@ invariant forall(k: number, 0 <= k && k < nextCounter ==> newIds[k].replica === newReplicaId && newIds[k].counter === k + 1)
    //@ invariant forall(j: number, 0 <= j && j < i ==> (ops[j].tag === "insert" ==> ops[j].id.replica === newReplicaId && 1 <= ops[j].id.counter && ops[j].id.counter <= nextCounter))
    //@ invariant forall(a: number, b: number, 0 <= a && a < b && b < i ==> (ops[a].tag === "insert" && ops[b].tag === "insert" ==> ops[a].id.counter < ops[b].id.counter))
    //@ decreases unsynced.length - i
    const op = unsynced[i]
    if (op.tag === "insert") {
      nextCounter = nextCounter + 1
      const newId: FugueId = { replica: newReplicaId, counter: nextCounter }
      const newParent = remapIdFast(op.parent, oldIds, newIds)
      oldIds.push(op.id)
      newIds.push(newId)
      ops.push({
        tag: "insert",
        id: newId,
        parent: newParent,
        side: op.side,
        value: op.value,
      })
    } else {
      const newTarget = remapIdFast(op.target, oldIds, newIds)
      ops.push({
        tag: "delete",
        target: newTarget,
      })
    }
    i = i + 1
  }
  return { ops, oldIds, newIds }
}

/** Pure recursive lookup of a replica's contiguous DVV prefix. */
//@ pure
//@ inline-ensures
export function lookupDvvPrefixFrom(
  entries: DvvEntry[],
  replica: number,
  idx: number,
): number {
  //@ verify
  //@ requires 0 <= idx && idx <= entries.length
  //@ decreases entries.length - idx
  if (idx === entries.length) return 0
  if (entries[idx].replica === replica) return entries[idx].prefix
  return lookupDvvPrefixFrom(entries, replica, idx + 1)
}

/** Iterative stack-safe DVV prefix lookup proved equal to `lookupDvvPrefixFrom(entries, replica, 0)`. */
export function lookupDvvPrefix(entries: DvvEntry[], replica: number): number {
  //@ verify
  //@ ensures \result === lookupDvvPrefixFrom(entries, replica, 0)
  let i = 0
  while (i < entries.length) {
    //@ invariant 0 <= i && i <= entries.length
    //@ invariant lookupDvvPrefixFrom(entries, replica, i) === lookupDvvPrefixFrom(entries, replica, 0)
    //@ decreases entries.length - i
    if (entries[i].replica === replica) {
      return entries[i].prefix
    }
    i = i + 1
  }
  return 0
}

/** Pure specification of Dotted Version Vector membership for a single op. */
//@ pure
export function isOpKnownInDvv(state: VerifiedSyncState, op: FugueOp): boolean {
  //@ verify
  if (op.tag === "insert") {
    const prefix = lookupDvvPrefixFrom(state.entries, op.id.replica, 0)
    if (op.id.counter > 0 && op.id.counter <= prefix) return true
    return findIdInListFrom(state.dots, op.id, 0) >= 0
  }
  return findIdInListFrom(state.deleted, op.target, 0) >= 0
}

/** Stack-safe iterative DVV membership check proved equal to `isOpKnownInDvv`. */
export function isOpKnownInDvvFast(state: VerifiedSyncState, op: FugueOp): boolean {
  //@ verify
  //@ ensures \result === isOpKnownInDvv(state, op)
  if (op.tag === "insert") {
    const prefix = lookupDvvPrefix(state.entries, op.id.replica)
    if (op.id.counter > 0 && op.id.counter <= prefix) return true
    return findIdIndex(state.dots, op.id) >= 0
  }
  return findIdIndex(state.deleted, op.target) >= 0
}

/**
 * Single linear O(N) pass computing the exact Dotted Version Vector (`entries` + `dots` + `deleted`)
 * directly from a canonical `idLess`-sorted valid Fugue tree.
 * Proved in Dafny (`DvvExactMembership`):
 *   - For any insert `op` (`isValidNodeId(op.id)`): `isOpKnownInDvv(res, op) <==> findNodeIndex(nodes, op.id) >= 0`
 *   - For any delete `op` (`!isRootId(op.target)`): `isOpKnownInDvv(res, op) <==> findNodeIndex(nodes, op.target) >= 0 && nodes[idx].deleted`
 */
export function computeVerifiedSyncState(nodes: FugueNode[]): VerifiedSyncState {
  //@ verify
  //@ requires isValidTree(nodes)
  //@ ensures forall(a: number, b: number, 0 <= a && a < b && b < \result.entries.length ==> \result.entries[a].replica < \result.entries[b].replica)
  //@ ensures forall(k: number, 0 <= k && k < \result.entries.length ==> \result.entries[k].replica > 0 && \result.entries[k].prefix > 0)
  //@ ensures forall(k: number, c: number, 0 <= k && k < \result.entries.length && 1 <= c && c <= \result.entries[k].prefix ==> findNodeIndex(nodes, { replica: \result.entries[k].replica, counter: c }) >= 1)
  //@ ensures forall(k: number, 0 <= k && k < \result.dots.length ==> \result.dots[k].replica > 0 && \result.dots[k].counter > 0 && findNodeIndex(nodes, \result.dots[k]) >= 1)
  //@ ensures forall(m: number, 1 <= m && m < nodes.length && nodes[m].id.replica > 0 && nodes[m].id.counter > 0 ==> exists(k: number, 0 <= k && k < \result.entries.length && \result.entries[k].replica === nodes[m].id.replica && nodes[m].id.counter <= \result.entries[k].prefix) || exists(k: number, 0 <= k && k < \result.dots.length && idEq(\result.dots[k], nodes[m].id)))
  //@ ensures forall(k: number, 0 <= k && k < \result.deleted.length ==> findNodeIndex(nodes, \result.deleted[k]) >= 1 && nodes[findNodeIndex(nodes, \result.deleted[k])].deleted)
  //@ ensures forall(m: number, 1 <= m && m < nodes.length && nodes[m].deleted ==> exists(k: number, 0 <= k && k < \result.deleted.length && idEq(\result.deleted[k], nodes[m].id)))
  const entries: DvvEntry[] = []
  const dots: FugueId[] = []
  const deleted: FugueId[] = []
  let i = 1
  let curReplica = 0
  let curPrefix = 0
  while (i < nodes.length) {
    //@ invariant 1 <= i && i <= nodes.length
    //@ invariant curReplica >= 0 && curPrefix >= 0
    //@ decreases nodes.length - i
    const n = nodes[i]
    if (n.deleted) {
      deleted.push(n.id)
    }
    if (n.id.replica > 0 && n.id.counter > 0) {
      if (n.id.replica !== curReplica) {
        if (curReplica > 0 && curPrefix > 0) {
          entries.push({ replica: curReplica, prefix: curPrefix })
        }
        curReplica = n.id.replica
        curPrefix = 0
      }
      if (n.id.counter === curPrefix + 1) {
        curPrefix = curPrefix + 1
      } else if (n.id.counter > curPrefix + 1) {
        dots.push(n.id)
      }
    }
    i = i + 1
  }
  if (curReplica > 0 && curPrefix > 0) {
    entries.push({ replica: curReplica, prefix: curPrefix })
  }
  return { entries, dots, deleted }
}

/** Pure recursive specification of causal delta filtering against a VerifiedSyncState. */
//@ pure
//@ inline-ensures
export function filterDeltaFrom(
  opLog: FugueOp[],
  remoteState: VerifiedSyncState,
  idx: number,
): FugueOp[] {
  //@ verify
  //@ requires 0 <= idx && idx <= opLog.length
  //@ ensures forall(k: number, 0 <= k && k < \result.length ==> !isOpKnownInDvv(remoteState, \result[k]))
  //@ decreases opLog.length - idx
  if (idx === opLog.length) return []
  const rest = filterDeltaFrom(opLog, remoteState, idx + 1)
  if (!isOpKnownInDvv(remoteState, opLog[idx])) {
    return [opLog[idx], ...rest]
  }
  return rest
}

/**
 * Export all operations from `opLog` missing from `remoteState`, in exact causal log order.
 * Proved equal to `filterDeltaFrom(opLog, remoteState, 0)` (sound, complete, order-preserving).
 */
export function exportDeltaVerified(
  opLog: FugueOp[],
  remoteState: VerifiedSyncState,
): FugueOp[] {
  //@ verify
  //@ ensures \result === filterDeltaFrom(opLog, remoteState, 0)
  const out: FugueOp[] = []
  let i = 0
  while (i < opLog.length) {
    //@ invariant 0 <= i && i <= opLog.length
    //@ decreases opLog.length - i
    const op = opLog[i]
    if (!isOpKnownInDvvFast(remoteState, op)) {
      out.push(op)
    }
    i = i + 1
  }
  return out
}
