// Quint Protocol & Public-API Specification for `fugue-lemmascript`:
//
// Models 2 collaborative peers (Alice = 1, Bob = 2) executing the REAL public
// `FugueDoc` API:
//   - `localInsert(peer, pos, ch)` at ANY visible index `0..visLen` (exercises
//     both left-side backward prepending AND right-side forward typing via `planInsert`!)
//   - `localDelete(peer, pos)` at ANY visible index `0..visLen-1`
//   - `localUndo(peer)` for BOTH insert-undo AND delete-undo (with full ID remapping
//     across both `undoStack` and `redoStack`!)
//   - `localRedo(peer)` for BOTH insert-redo AND delete-redo (with ID remapping!)
//   - `deliverOne(toPeer, op)` (arbitrary out-of-order & duplicate delivery + causal buffer)
//   - `deltaSync(fromPeer, toPeer)` (Dotted Version Vector delta sync)
//
// Locked step-by-step to TWO real TypeScript `FugueDoc` instances via
// `quint-connect` MBT (`test/mbt.mjs`), checking exact rendered text, node sets,
// tombstones, `pendingCount`, `canUndo`, `canRedo`, and bit-for-bit tree convergence.

module fugue_sync {
  type PeerId = int
  type NodeId = { replica: int, counter: int }
  type NodeMeta = { parent: NodeId, side: str, ch: str }
  type Anchor = { id: NodeId, bias: str }
  type UndoItem = { kind: str, id: NodeId, ch: str, anchor: Anchor }

  type Op =
    | Ins({ id: NodeId, parent: NodeId, side: str, ch: str })
    | Del({ target: NodeId })

  pure val ROOT_ID: NodeId = { replica: 0, counter: 0 }
  pure val PEERS: Set[PeerId] = Set(1, 2)
  pure val CHARS: Set[str] = Set("a", "b")
  pure val MAX_COUNTERS = 4

  // Per-peer state
  var nodes: PeerId -> Set[NodeId]                 // integrated node IDs (includes ROOT_ID)
  var meta: PeerId -> (NodeId -> NodeMeta)         // parent, side ("left"|"right"), ch
  var deleted: PeerId -> Set[NodeId]               // tombstoned node IDs (excludes ROOT_ID)
  var counter: PeerId -> int
  var undoStack: PeerId -> List[UndoItem]
  var redoStack: PeerId -> List[UndoItem]
  var pending: PeerId -> Set[Op]

  // Unreliable network pool of all emitted ops (allows arbitrary reorder & duplicates)
  var netOps: Set[Op]

  // Non-vacuity witness trackers
  var hadPendingBuffer: bool
  var hadInsertUndo: bool
  var hadDeleteUndo: bool
  var hadRedo: bool
  var hadLeftAttach: bool
  var hadDivergentOffline: bool

  pure def idLess(a: NodeId, b: NodeId): bool =
    a.replica < b.replica or (a.replica == b.replica and a.counter < b.counter)

  pure def insertSortedId(xs: List[NodeId], x: NodeId): List[NodeId] = {
    val smaller = xs.select(y => idLess(y, x))
    val larger = xs.select(y => not(idLess(y, x)))
    smaller.append(x).concat(larger)
  }

  pure def sortedIds(s: Set[NodeId]): List[NodeId] =
    s.fold(List(), (acc, x) => insertSortedId(acc, x))

  pure def sideChildren(
    pNodes: Set[NodeId],
    pMeta: NodeId -> NodeMeta,
    parentId: NodeId,
    side: str
  ): List[NodeId] = {
    val matching = pNodes.exclude(Set(ROOT_ID)).filter(id =>
      pMeta.get(id).parent == parentId and pMeta.get(id).side == side
    )
    sortedIds(matching)
  }

  // Bounded-depth exact in-order Fugue DFS (sufficient for up to 2*MAX_COUNTERS = 8 non-root nodes)
  pure def trav0(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, u: NodeId): List[NodeId] =
    List(u)

  pure def trav1(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, u: NodeId): List[NodeId] = {
    val l = sideChildren(pNodes, pMeta, u, "left").foldl(List(), (acc, c) => acc.concat(trav0(pNodes, pMeta, c)))
    val r = sideChildren(pNodes, pMeta, u, "right").foldl(List(), (acc, c) => acc.concat(trav0(pNodes, pMeta, c)))
    l.append(u).concat(r)
  }

  pure def trav2(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, u: NodeId): List[NodeId] = {
    val l = sideChildren(pNodes, pMeta, u, "left").foldl(List(), (acc, c) => acc.concat(trav1(pNodes, pMeta, c)))
    val r = sideChildren(pNodes, pMeta, u, "right").foldl(List(), (acc, c) => acc.concat(trav1(pNodes, pMeta, c)))
    l.append(u).concat(r)
  }

  pure def trav3(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, u: NodeId): List[NodeId] = {
    val l = sideChildren(pNodes, pMeta, u, "left").foldl(List(), (acc, c) => acc.concat(trav2(pNodes, pMeta, c)))
    val r = sideChildren(pNodes, pMeta, u, "right").foldl(List(), (acc, c) => acc.concat(trav2(pNodes, pMeta, c)))
    l.append(u).concat(r)
  }

  pure def trav4(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, u: NodeId): List[NodeId] = {
    val l = sideChildren(pNodes, pMeta, u, "left").foldl(List(), (acc, c) => acc.concat(trav3(pNodes, pMeta, c)))
    val r = sideChildren(pNodes, pMeta, u, "right").foldl(List(), (acc, c) => acc.concat(trav3(pNodes, pMeta, c)))
    l.append(u).concat(r)
  }

  pure def trav5(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, u: NodeId): List[NodeId] = {
    val l = sideChildren(pNodes, pMeta, u, "left").foldl(List(), (acc, c) => acc.concat(trav4(pNodes, pMeta, c)))
    val r = sideChildren(pNodes, pMeta, u, "right").foldl(List(), (acc, c) => acc.concat(trav4(pNodes, pMeta, c)))
    l.append(u).concat(r)
  }

  pure def trav6(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, u: NodeId): List[NodeId] = {
    val l = sideChildren(pNodes, pMeta, u, "left").foldl(List(), (acc, c) => acc.concat(trav5(pNodes, pMeta, c)))
    val r = sideChildren(pNodes, pMeta, u, "right").foldl(List(), (acc, c) => acc.concat(trav5(pNodes, pMeta, c)))
    l.append(u).concat(r)
  }

  pure def trav7(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, u: NodeId): List[NodeId] = {
    val l = sideChildren(pNodes, pMeta, u, "left").foldl(List(), (acc, c) => acc.concat(trav6(pNodes, pMeta, c)))
    val r = sideChildren(pNodes, pMeta, u, "right").foldl(List(), (acc, c) => acc.concat(trav6(pNodes, pMeta, c)))
    l.append(u).concat(r)
  }

  pure def trav8(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, u: NodeId): List[NodeId] = {
    val l = sideChildren(pNodes, pMeta, u, "left").foldl(List(), (acc, c) => acc.concat(trav7(pNodes, pMeta, c)))
    val r = sideChildren(pNodes, pMeta, u, "right").foldl(List(), (acc, c) => acc.concat(trav7(pNodes, pMeta, c)))
    l.append(u).concat(r)
  }

  pure def traverseTree(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta): List[NodeId] =
    trav8(pNodes, pMeta, ROOT_ID)

  pure def visibleList(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, pDel: Set[NodeId]): List[NodeId] =
    traverseTree(pNodes, pMeta).select(id => id != ROOT_ID and not(pDel.contains(id)))

  pure def leftmostStep(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, u: NodeId): NodeId = {
    val ls = sideChildren(pNodes, pMeta, u, "left")
    if (ls.length() == 0) u else ls[0]
  }

  pure def leftmostDesc(pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, u: NodeId): NodeId = {
    val u1 = leftmostStep(pNodes, pMeta, u)
    val u2 = leftmostStep(pNodes, pMeta, u1)
    val u3 = leftmostStep(pNodes, pMeta, u2)
    val u4 = leftmostStep(pNodes, pMeta, u3)
    val u5 = leftmostStep(pNodes, pMeta, u4)
    val u6 = leftmostStep(pNodes, pMeta, u5)
    val u7 = leftmostStep(pNodes, pMeta, u6)
    leftmostStep(pNodes, pMeta, u7)
  }

  pure def planInsert(
    pNodes: Set[NodeId],
    pMeta: NodeId -> NodeMeta,
    vis: List[NodeId],
    visIdx: int
  ): { parent: NodeId, side: str } = {
    val leftOrigin = if (visIdx == 0) ROOT_ID else vis[visIdx - 1]
    val rights = sideChildren(pNodes, pMeta, leftOrigin, "right")
    if (rights.length() == 0) {
      { parent: leftOrigin, side: "right" }
    } else {
      { parent: leftmostDesc(pNodes, pMeta, rights[0]), side: "left" }
    }
  }

  pure def makeRightAnchor(vis: List[NodeId], visIdx: int): Anchor =
    if (visIdx == 0 or vis.length() == 0)
      { id: ROOT_ID, bias: "right" }
    else
      { id: vis[visIdx - 1], bias: "right" }

  pure def resolveAnchorPos(
    pNodes: Set[NodeId],
    pMeta: NodeId -> NodeMeta,
    pDel: Set[NodeId],
    anchor: Anchor
  ): int = {
    val ord = traverseTree(pNodes, pMeta)
    val res = ord.foldl({ found: false, cnt: 0 }, (acc, id) =>
      if (acc.found) acc
      else {
        val isVis = id != ROOT_ID and not(pDel.contains(id))
        if (id == anchor.id) {
          { found: true, cnt: acc.cnt + (if (anchor.bias == "right" and isVis) 1 else 0) }
        } else {
          { found: false, cnt: acc.cnt + (if (isVis) 1 else 0) }
        }
      }
    )
    res.cnt
  }

  // Capture the gap at deletion time, even if a peer has moved the left boundary.
  pure def inverseAtRemoval(
    pNodes: Set[NodeId], pMeta: NodeId -> NodeMeta, pDel: Set[NodeId], entry: UndoItem
  ): UndoItem = {
    val vis = visibleList(pNodes, pMeta, pDel)
    val pos = resolveAnchorPos(pNodes, pMeta, pDel, { id: entry.id, bias: "left" })
    { kind: entry.kind, id: entry.id, ch: entry.ch, anchor: makeRightAnchor(vis, pos) }
  }

  pure def remapOne(id: NodeId, oldId: NodeId, newId: NodeId): NodeId =
    if (id == oldId) newId else id

  pure def remapStack(stack: List[UndoItem], oldId: NodeId, newId: NodeId): List[UndoItem] =
    stack.foldl(List(), (acc, e) =>
      acc.append({
        kind: e.kind,
        id: remapOne(e.id, oldId, newId),
        ch: e.ch,
        anchor: { id: remapOne(e.anchor.id, oldId, newId), bias: e.anchor.bias },
      })
    )

  pure def opReady(pNodes: Set[NodeId], op: Op): bool = match op {
    | Ins(r) => pNodes.contains(r.parent)
    | Del(r) => pNodes.contains(r.target)
  }

  pure def drainStep(st: { n: Set[NodeId], m: NodeId -> NodeMeta, d: Set[NodeId], p: Set[Op] }):
    { n: Set[NodeId], m: NodeId -> NodeMeta, d: Set[NodeId], p: Set[Op] } = {
    val ready = st.p.filter(op => opReady(st.n, op))
    val rem = st.p.exclude(ready)
    val newN = ready.fold(st.n, (acc, op) => match op {
      | Ins(r) => acc.union(Set(r.id))
      | Del(_) => acc
    })
    val newM = ready.fold(st.m, (acc, op) => match op {
      | Ins(r) => if (st.n.contains(r.id)) acc else acc.put(r.id, { parent: r.parent, side: r.side, ch: r.ch })
      | Del(_) => acc
    })
    val newD = ready.fold(st.d, (acc, op) => match op {
      | Ins(_) => acc
      | Del(r) => acc.union(Set(r.target))
    })
    { n: newN, m: newM, d: newD, p: rem }
  }

  pure def drainAll(n: Set[NodeId], m: NodeId -> NodeMeta, d: Set[NodeId], p: Set[Op]):
    { n: Set[NodeId], m: NodeId -> NodeMeta, d: Set[NodeId], p: Set[Op] } = {
    val s0 = { n: n, m: m, d: d, p: p }
    val s1 = drainStep(s0)
    val s2 = drainStep(s1)
    val s3 = drainStep(s2)
    val s4 = drainStep(s3)
    val s5 = drainStep(s4)
    val s6 = drainStep(s5)
    val s7 = drainStep(s6)
    drainStep(s7)
  }

  action init = all {
    nodes' = Map(1 -> Set(ROOT_ID), 2 -> Set(ROOT_ID)),
    meta' = Map(1 -> Map(), 2 -> Map()),
    deleted' = Map(1 -> Set(), 2 -> Set()),
    counter' = Map(1 -> 0, 2 -> 0),
    undoStack' = Map(1 -> List(), 2 -> List()),
    redoStack' = Map(1 -> List(), 2 -> List()),
    pending' = Map(1 -> Set(), 2 -> Set()),
    netOps' = Set(),
    hadPendingBuffer' = false,
    hadInsertUndo' = false,
    hadDeleteUndo' = false,
    hadRedo' = false,
    hadLeftAttach' = false,
    hadDivergentOffline' = false,
  }

  // Real `FugueDoc.insert(pos, ch)`
  action localInsert(peer: PeerId, pos: int, ch: str): bool = {
    val pNodes = nodes.get(peer)
    val pMeta = meta.get(peer)
    val pDel = deleted.get(peer)
    val vis = visibleList(pNodes, pMeta, pDel)
    all {
      counter.get(peer) < MAX_COUNTERS,
      0 <= pos and pos <= vis.length(),
      val plan = planInsert(pNodes, pMeta, vis, pos)
      val anchor = makeRightAnchor(vis, pos)
      val nextCtr = counter.get(peer) + 1
      val newId = { replica: peer, counter: nextCtr }
      val op = Ins({ id: newId, parent: plan.parent, side: plan.side, ch: ch })
      val nextNodes = nodes.set(peer, pNodes.union(Set(newId)))
      val other = if (peer == 1) 2 else 1
      val diverged = nextNodes.get(peer) != nextNodes.get(other) and
                     nextNodes.get(other).size() > 1 and
                     nextNodes.get(peer).size() > 1
      val uEntry = { kind: "insert", id: newId, ch: ch, anchor: anchor }
      all {
        nodes' = nextNodes,
        meta' = meta.set(peer, pMeta.put(newId, { parent: plan.parent, side: plan.side, ch: ch })),
        deleted' = deleted,
        counter' = counter.set(peer, nextCtr),
        undoStack' = undoStack.set(peer, undoStack.get(peer).append(uEntry)),
        redoStack' = redoStack.set(peer, List()),
        pending' = pending,
        netOps' = netOps.union(Set(op)),
        hadPendingBuffer' = hadPendingBuffer,
        hadInsertUndo' = hadInsertUndo,
        hadDeleteUndo' = hadDeleteUndo,
        hadRedo' = hadRedo,
        hadLeftAttach' = (hadLeftAttach or (plan.side == "left")),
        hadDivergentOffline' = (hadDivergentOffline or diverged),
      }
    }
  }

  // Real `FugueDoc.delete(pos, 1)`
  action localDelete(peer: PeerId, pos: int): bool = {
    val pNodes = nodes.get(peer)
    val pMeta = meta.get(peer)
    val pDel = deleted.get(peer)
    val vis = visibleList(pNodes, pMeta, pDel)
    all {
      0 <= pos and pos < vis.length(),
      val target = vis[pos]
      val anchor = makeRightAnchor(vis, pos)
      val op = Del({ target: target })
      val uEntry = { kind: "delete", id: target, ch: pMeta.get(target).ch, anchor: anchor }
      all {
        nodes' = nodes,
        meta' = meta,
        deleted' = deleted.set(peer, pDel.union(Set(target))),
        counter' = counter,
        undoStack' = undoStack.set(peer, undoStack.get(peer).append(uEntry)),
        redoStack' = redoStack.set(peer, List()),
        pending' = pending,
        netOps' = netOps.union(Set(op)),
        hadPendingBuffer' = hadPendingBuffer,
        hadInsertUndo' = hadInsertUndo,
        hadDeleteUndo' = hadDeleteUndo,
        hadRedo' = hadRedo,
        hadLeftAttach' = hadLeftAttach,
        hadDivergentOffline' = hadDivergentOffline,
      }
    }
  }

  // Real `FugueDoc.undo()` (both insert-undo AND delete-undo with ID remapping!)
  action localUndo(peer: PeerId): bool = {
    val stack = undoStack.get(peer)
    val pNodes = nodes.get(peer)
    val pMeta = meta.get(peer)
    val pDel = deleted.get(peer)
    all {
      stack.length() > 0,
      val entry = stack[stack.length() - 1]
      val restUndo = stack.slice(0, stack.length() - 1)
      if (entry.kind == "insert") {
        // A peer may already have removed the target. Pop this action either way,
        // but only emit a delete and record an inverse for a visible character.
        val removed = not(pDel.contains(entry.id))
        val op = Del({ target: entry.id })
        all {
          nodes' = nodes,
          meta' = meta,
          deleted' = deleted.set(peer, pDel.union(Set(entry.id))),
          counter' = counter,
          undoStack' = undoStack.set(peer, restUndo),
          redoStack' = if (removed)
            redoStack.set(peer, redoStack.get(peer).append(inverseAtRemoval(pNodes, pMeta, pDel, entry)))
          else redoStack,
          pending' = pending,
          netOps' = if (removed) netOps.union(Set(op)) else netOps,
          hadPendingBuffer' = hadPendingBuffer,
          hadInsertUndo' = (hadInsertUndo or removed),
          hadDeleteUndo' = hadDeleteUndo,
          hadRedo' = hadRedo,
          hadLeftAttach' = hadLeftAttach,
          hadDivergentOffline' = hadDivergentOffline,
        }
      } else {
        all {
          counter.get(peer) < MAX_COUNTERS,
          val vis = visibleList(pNodes, pMeta, pDel)
          val pos = resolveAnchorPos(pNodes, pMeta, pDel, entry.anchor)
          val plan = planInsert(pNodes, pMeta, vis, pos)
          val nextCtr = counter.get(peer) + 1
          val newId = { replica: peer, counter: nextCtr }
          val op = Ins({ id: newId, parent: plan.parent, side: plan.side, ch: entry.ch })
          val remappedUndo = remapStack(restUndo, entry.id, newId)
          val remappedRedo = remapStack(redoStack.get(peer), entry.id, newId)
          val newAnchor = { id: remapOne(entry.anchor.id, entry.id, newId), bias: entry.anchor.bias }
          val redoItem = { kind: "delete", id: newId, ch: entry.ch, anchor: newAnchor }
          all {
            nodes' = nodes.set(peer, pNodes.union(Set(newId))),
            meta' = meta.set(peer, pMeta.put(newId, { parent: plan.parent, side: plan.side, ch: entry.ch })),
            deleted' = deleted,
            counter' = counter.set(peer, nextCtr),
            undoStack' = undoStack.set(peer, remappedUndo),
            redoStack' = redoStack.set(peer, remappedRedo.append(redoItem)),
            pending' = pending,
            netOps' = netOps.union(Set(op)),
            hadPendingBuffer' = hadPendingBuffer,
            hadInsertUndo' = hadInsertUndo,
            hadDeleteUndo' = true,
            hadRedo' = hadRedo,
            hadLeftAttach' = (hadLeftAttach or (plan.side == "left")),
            hadDivergentOffline' = hadDivergentOffline,
          }
        }
      }
    }
  }

  // Real `FugueDoc.redo()` (both insert-redo with ID remapping AND delete-redo!)
  action localRedo(peer: PeerId): bool = {
    val rstack = redoStack.get(peer)
    val pNodes = nodes.get(peer)
    val pMeta = meta.get(peer)
    val pDel = deleted.get(peer)
    all {
      rstack.length() > 0,
      val entry = rstack[rstack.length() - 1]
      val restRedo = rstack.slice(0, rstack.length() - 1)
      if (entry.kind == "insert") {
        all {
          counter.get(peer) < MAX_COUNTERS,
          val vis = visibleList(pNodes, pMeta, pDel)
          val pos = resolveAnchorPos(pNodes, pMeta, pDel, entry.anchor)
          val plan = planInsert(pNodes, pMeta, vis, pos)
          val nextCtr = counter.get(peer) + 1
          val newId = { replica: peer, counter: nextCtr }
          val op = Ins({ id: newId, parent: plan.parent, side: plan.side, ch: entry.ch })
          val remappedUndo = remapStack(undoStack.get(peer), entry.id, newId)
          val remappedRedo = remapStack(restRedo, entry.id, newId)
          val newAnchor = { id: remapOne(entry.anchor.id, entry.id, newId), bias: entry.anchor.bias }
          val undoItem = { kind: "insert", id: newId, ch: entry.ch, anchor: newAnchor }
          all {
            nodes' = nodes.set(peer, pNodes.union(Set(newId))),
            meta' = meta.set(peer, pMeta.put(newId, { parent: plan.parent, side: plan.side, ch: entry.ch })),
            deleted' = deleted,
            counter' = counter.set(peer, nextCtr),
            undoStack' = undoStack.set(peer, remappedUndo.append(undoItem)),
            redoStack' = redoStack.set(peer, remappedRedo),
            pending' = pending,
            netOps' = netOps.union(Set(op)),
            hadPendingBuffer' = hadPendingBuffer,
            hadInsertUndo' = hadInsertUndo,
            hadDeleteUndo' = hadDeleteUndo,
            hadRedo' = true,
            hadLeftAttach' = (hadLeftAttach or (plan.side == "left")),
            hadDivergentOffline' = hadDivergentOffline,
          }
        }
      } else {
        // A peer may already have removed the target. Pop this action either way,
        // but only emit a delete and record an inverse for a visible character.
        val removed = not(pDel.contains(entry.id))
        val op = Del({ target: entry.id })
        all {
          nodes' = nodes,
          meta' = meta,
          deleted' = deleted.set(peer, pDel.union(Set(entry.id))),
          counter' = counter,
          undoStack' = if (removed)
            undoStack.set(peer, undoStack.get(peer).append(inverseAtRemoval(pNodes, pMeta, pDel, entry)))
          else undoStack,
          redoStack' = redoStack.set(peer, restRedo),
          pending' = pending,
          netOps' = if (removed) netOps.union(Set(op)) else netOps,
          hadPendingBuffer' = hadPendingBuffer,
          hadInsertUndo' = hadInsertUndo,
          hadDeleteUndo' = hadDeleteUndo,
          hadRedo' = (hadRedo or removed),
          hadLeftAttach' = hadLeftAttach,
          hadDivergentOffline' = hadDivergentOffline,
        }
      }
    }
  }

  // Deliver ANY single op from the network to `toPeer` (arbitrary reorder & duplicates!)
  action deliverOne(toPeer: PeerId, op: Op): bool = {
    val res = drainAll(
      nodes.get(toPeer),
      meta.get(toPeer),
      deleted.get(toPeer),
      pending.get(toPeer).union(Set(op)),
    )
    all {
      netOps.contains(op),
      nodes' = nodes.set(toPeer, res.n),
      meta' = meta.set(toPeer, res.m),
      deleted' = deleted.set(toPeer, res.d),
      counter' = counter,
      undoStack' = undoStack,
      redoStack' = redoStack,
      pending' = pending.set(toPeer, res.p),
      netOps' = netOps,
      hadPendingBuffer' = (hadPendingBuffer or (res.p.size() > 0)),
      hadInsertUndo' = hadInsertUndo,
      hadDeleteUndo' = hadDeleteUndo,
      hadRedo' = hadRedo,
      hadLeftAttach' = hadLeftAttach,
      hadDivergentOffline' = hadDivergentOffline,
    }
  }

  // Full delta sync from `fromPeer` to `toPeer`
  action deltaSync(fromPeer: PeerId, toPeer: PeerId): bool = {
    val fromMeta = meta.get(fromPeer)
    val fromIns: Set[Op] = nodes.get(fromPeer).exclude(Set(ROOT_ID)).map(id =>
      Ins({ id: id, parent: fromMeta.get(id).parent, side: fromMeta.get(id).side, ch: fromMeta.get(id).ch })
    )
    val fromDel: Set[Op] = deleted.get(fromPeer).map(t => Del({ target: t }))
    val delta = fromIns.union(fromDel)
    val res = drainAll(
      nodes.get(toPeer),
      meta.get(toPeer),
      deleted.get(toPeer),
      pending.get(toPeer).union(delta),
    )
    all {
      fromPeer != toPeer,
      nodes' = nodes.set(toPeer, res.n),
      meta' = meta.set(toPeer, res.m),
      deleted' = deleted.set(toPeer, res.d),
      counter' = counter,
      undoStack' = undoStack,
      redoStack' = redoStack,
      pending' = pending.set(toPeer, res.p),
      netOps' = netOps,
      hadPendingBuffer' = hadPendingBuffer,
      hadInsertUndo' = hadInsertUndo,
      hadDeleteUndo' = hadDeleteUndo,
      hadRedo' = hadRedo,
      hadLeftAttach' = hadLeftAttach,
      hadDivergentOffline' = hadDivergentOffline,
    }
  }

  action step = any {
    nondet peer = PEERS.oneOf()
    val vis = visibleList(nodes.get(peer), meta.get(peer), deleted.get(peer))
    nondet pos = 0.to(vis.length()).oneOf()
    nondet ch = CHARS.oneOf()
    localInsert(peer, pos, ch),

    nondet peer = PEERS.oneOf()
    val vis = visibleList(nodes.get(peer), meta.get(peer), deleted.get(peer))
    all {
      vis.length() > 0,
      nondet pos = 0.to(vis.length() - 1).oneOf()
      localDelete(peer, pos),
    },

    nondet peer = PEERS.oneOf()
    localUndo(peer),

    nondet peer = PEERS.oneOf()
    localRedo(peer),

    all {
      netOps.size() > 0,
      nondet toPeer = PEERS.oneOf()
      nondet op = netOps.oneOf()
      deliverOne(toPeer, op),
    },

    nondet fromPeer = PEERS.oneOf()
    nondet toPeer = PEERS.exclude(Set(fromPeer)).oneOf()
    deltaSync(fromPeer, toPeer),
  }

  // ── Safety Invariants ────────────────────────────────────────────────────

  val CausalClosureInv: bool =
    PEERS.forall(p =>
      nodes.get(p).contains(ROOT_ID) and
      nodes.get(p).exclude(Set(ROOT_ID)).forall(id =>
        meta.get(p).keys().contains(id) and
        nodes.get(p).contains(meta.get(p).get(id).parent)
      )
    )

  val TombstoneValidityInv: bool =
    PEERS.forall(p => deleted.get(p).subseteq(nodes.get(p).exclude(Set(ROOT_ID))))

  val PendingFixpointInv: bool =
    PEERS.forall(p => pending.get(p).forall(op => not(opReady(nodes.get(p), op))))

  val MetaAgreementInv: bool =
    val shared = nodes.get(1).intersect(nodes.get(2)).exclude(Set(ROOT_ID))
    shared.forall(id => meta.get(1).get(id) == meta.get(2).get(id))

  val ConvergenceInv: bool =
    (nodes.get(1) == nodes.get(2) and deleted.get(1) == deleted.get(2)) implies
      (meta.get(1) == meta.get(2) and
       visibleList(nodes.get(1), meta.get(1), deleted.get(1)) ==
       visibleList(nodes.get(2), meta.get(2), deleted.get(2)))

  val SyncSafetyInv: bool = all {
    CausalClosureInv,
    TombstoneValidityInv,
    PendingFixpointInv,
    MetaAgreementInv,
    ConvergenceInv,
  }

  // ── Non-Vacuity Witnesses ────────────────────────────────────────────────

  val offlineMergeWitness: bool =
    hadDivergentOffline and
    nodes.get(1) == nodes.get(2) and
    deleted.get(1) == deleted.get(2) and
    nodes.get(1).size() >= 4

  val outOfOrderDeliveryWitness: bool =
    hadPendingBuffer and pending.get(1).size() == 0 and pending.get(2).size() == 0

  val leftAndRightAttachWitness: bool =
    hadLeftAttach and nodes.get(1) == nodes.get(2) and nodes.get(1).size() >= 3

  val deleteUndoAndRedoWitness: bool =
    hadDeleteUndo and hadRedo and
    nodes.get(1) == nodes.get(2) and deleted.get(1) == deleted.get(2)

  // ── Unit Scenarios ───────────────────────────────────────────────────────

  run outOfOrderBufferDrainTest = {
    val id1 = { replica: 1, counter: 1 }
    val id2 = { replica: 1, counter: 2 }
    init
      .then(localInsert(1, 0, "a"))
      .then(localInsert(1, 1, "b"))
      // Deliver child BEFORE parent -> Bob buffers id2!
      .then(deliverOne(2, Ins({ id: id2, parent: id1, side: "right", ch: "b" })))
      .then(all {
        assert(pending.get(2).size() == 1),
        assert(not(nodes.get(2).contains(id2))),
        assert(SyncSafetyInv),
        nodes' = nodes, meta' = meta, deleted' = deleted, counter' = counter,
        undoStack' = undoStack, redoStack' = redoStack, pending' = pending, netOps' = netOps,
        hadPendingBuffer' = hadPendingBuffer, hadInsertUndo' = hadInsertUndo,
        hadDeleteUndo' = hadDeleteUndo, hadRedo' = hadRedo,
        hadLeftAttach' = hadLeftAttach, hadDivergentOffline' = hadDivergentOffline,
      })
      .then(deliverOne(2, Ins({ id: id1, parent: ROOT_ID, side: "right", ch: "a" })))
      .then(all {
        assert(pending.get(2).size() == 0),
        assert(nodes.get(2) == nodes.get(1)),
        assert(SyncSafetyInv),
        nodes' = nodes, meta' = meta, deleted' = deleted, counter' = counter,
        undoStack' = undoStack, redoStack' = redoStack, pending' = pending, netOps' = netOps,
        hadPendingBuffer' = hadPendingBuffer, hadInsertUndo' = hadInsertUndo,
        hadDeleteUndo' = hadDeleteUndo, hadRedo' = hadRedo,
        hadLeftAttach' = hadLeftAttach, hadDivergentOffline' = hadDivergentOffline,
      })
  }

  run deleteUndoTwiceRestoresEmptyTest = {
    // Regression scenario for the review bug: insert "a", delete "a", undo twice -> ""!
    init
      .then(localInsert(1, 0, "a"))
      .then(localDelete(1, 0))
      .then(localUndo(1))
      .then(localUndo(1))
      .then(all {
        assert(visibleList(nodes.get(1), meta.get(1), deleted.get(1)).length() == 0),
        assert(SyncSafetyInv),
        nodes' = nodes, meta' = meta, deleted' = deleted, counter' = counter,
        undoStack' = undoStack, redoStack' = redoStack, pending' = pending, netOps' = netOps,
        hadPendingBuffer' = hadPendingBuffer, hadInsertUndo' = hadInsertUndo,
        hadDeleteUndo' = hadDeleteUndo, hadRedo' = hadRedo,
        hadLeftAttach' = hadLeftAttach, hadDivergentOffline' = hadDivergentOffline,
      })
  }

  run undoAfterPeerDeleteTest = {
    init
      .then(localInsert(1, 0, "a"))
      .then(deltaSync(1, 2))
      .then(localDelete(2, 0))
      .then(deltaSync(2, 1))
      .then(localUndo(1))
      .expect(undoStack.get(1).length() == 0 and redoStack.get(1).length() == 0 and SyncSafetyInv)
  }

  run redoAfterPeerDeleteTest = {
    init
      .then(localInsert(2, 0, "a"))
      .then(deltaSync(2, 1))
      .then(localDelete(1, 0))
      .then(localUndo(1))
      .then(deltaSync(1, 2))
      .then(localDelete(2, 0))
      .then(deltaSync(2, 1))
      .then(localRedo(1))
      .expect(undoStack.get(1).length() == 0 and redoStack.get(1).length() == 0 and SyncSafetyInv)
  }

  run redoKeepsPeerPrefixTest = {
    init
      .then(localInsert(1, 0, "b"))
      .then(deltaSync(1, 2))
      .then(localInsert(2, 0, "a"))
      .then(deltaSync(2, 1))
      .then(localUndo(1))
      .then(localRedo(1))
      .expect(visibleList(nodes.get(1), meta.get(1), deleted.get(1)) ==
        List({ replica: 2, counter: 1 }, { replica: 1, counter: 2 }) and SyncSafetyInv)
  }
}
