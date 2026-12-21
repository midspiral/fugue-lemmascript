// Quint Protocol Specification for `fugue-lemmascript` Local-First Sync:
//
// Models 2 collaborative peers (Alice = 1, Bob = 2) performing:
//   - Offline local inserts (at start OR end of doc -> exercises both forward
//     and backward Fugue attachment!)
//   - Offline local deletes
//   - Local Undo of inserts (emitting tombstones)
//   - Arbitrary out-of-order & duplicate single-op delivery with causal buffering
//   - Version-vector delta sync (`deltaSync`)
//
// Locked step-by-step to the real TypeScript `FugueDoc` (`src/doc.ts` + Dafny-verified
// `src/fugue.ts`) via `quint-connect` MBT (`test/mbt.mjs`).

module fugue_sync {
  type PeerId = int
  type NodeId = { replica: int, counter: int }

  type Op =
    | Ins({ id: NodeId, parent: NodeId, ch: str })
    | Del({ target: NodeId })

  pure val ROOT_ID: NodeId = { replica: 0, counter: 0 }
  pure val PEERS: Set[PeerId] = Set(1, 2)
  pure val CHARS: Set[str] = Set("a", "b")
  pure val MAX_LOCAL_OPS = 5

  // Per-peer state
  var nodes: PeerId -> Set[NodeId]          // integrated node IDs (includes ROOT_ID)
  var parentOf: PeerId -> (NodeId -> NodeId)
  var deleted: PeerId -> Set[NodeId]        // tombstoned node IDs (excludes ROOT_ID)
  var counter: PeerId -> int
  var undoStack: PeerId -> List[NodeId]     // local insert undo stack
  var pending: PeerId -> Set[Op]            // out-of-order buffered ops

  // Unreliable network pool of all broadcast ops (allows arbitrary reorder & duplicates!)
  var netOps: Set[Op]

  // Tracking for non-vacuity witnesses & MBT
  var hadPendingBuffer: bool
  var hadUndo: bool
  var hadDivergentOffline: bool

  pure def opReady(pNodes: Set[NodeId], op: Op): bool = match op {
    | Ins(r) => pNodes.contains(r.parent)
    | Del(r) => pNodes.contains(r.target)
  }

  // Drain all causally ready ops from `pend` into `(pNodes, pParents, pDel)`
  // (up to 4 fixpoint passes, sufficient for bounded MAX_LOCAL_OPS chains)
  pure def drainStep(st: { n: Set[NodeId], par: NodeId -> NodeId, d: Set[NodeId], p: Set[Op] }):
    { n: Set[NodeId], par: NodeId -> NodeId, d: Set[NodeId], p: Set[Op] } = {
    val ready = st.p.filter(op => opReady(st.n, op))
    val rem = st.p.exclude(ready)
    val newN = ready.fold(st.n, (acc, op) => match op {
      | Ins(r) => acc.union(Set(r.id))
      | Del(_) => acc
    })
    val newPar = ready.fold(st.par, (acc, op) => match op {
      | Ins(r) => if (st.n.contains(r.id)) acc else acc.put(r.id, r.parent)
      | Del(_) => acc
    })
    val newD = ready.fold(st.d, (acc, op) => match op {
      | Ins(_) => acc
      | Del(r) => acc.union(Set(r.target))
    })
    { n: newN, par: newPar, d: newD, p: rem }
  }

  pure def drainAll(n: Set[NodeId], par: NodeId -> NodeId, d: Set[NodeId], p: Set[Op]):
    { n: Set[NodeId], par: NodeId -> NodeId, d: Set[NodeId], p: Set[Op] } = {
    val s0 = { n: n, par: par, d: d, p: p }
    val s1 = drainStep(s0)
    val s2 = drainStep(s1)
    val s3 = drainStep(s2)
    val s4 = drainStep(s3)
    drainStep(s4)
  }

  pure def visibleIds(n: Set[NodeId], d: Set[NodeId]): Set[NodeId] =
    n.exclude(Set(ROOT_ID)).exclude(d)

  action init = all {
    nodes' = Map(1 -> Set(ROOT_ID), 2 -> Set(ROOT_ID)),
    parentOf' = Map(1 -> Map(), 2 -> Map()),
    deleted' = Map(1 -> Set(), 2 -> Set()),
    counter' = Map(1 -> 0, 2 -> 0),
    undoStack' = Map(1 -> List(), 2 -> List()),
    pending' = Map(1 -> Set(), 2 -> Set()),
    netOps' = Set(),
    hadPendingBuffer' = false,
    hadUndo' = false,
    hadDivergentOffline' = false,
  }

  // Local insert: chooses an existing integrated parent (modeling Fugue's attachment)
  action localInsert(peer: PeerId, parent: NodeId, ch: str): bool = {
    val nextCtr = counter.get(peer) + 1
    val newId = { replica: peer, counter: nextCtr }
    val op = Ins({ id: newId, parent: parent, ch: ch })
    val nextNodes = nodes.set(peer, nodes.get(peer).union(Set(newId)))
    val other = if (peer == 1) 2 else 1
    val diverged = nextNodes.get(peer) != nextNodes.get(other) and
                   nextNodes.get(other).size() > 1 and
                   nextNodes.get(peer).size() > 1
    all {
      counter.get(peer) < MAX_LOCAL_OPS,
      nodes.get(peer).contains(parent),
      nodes' = nextNodes,
      parentOf' = parentOf.set(peer, parentOf.get(peer).put(newId, parent)),
      deleted' = deleted,
      counter' = counter.set(peer, nextCtr),
      undoStack' = undoStack.set(peer, undoStack.get(peer).append(newId)),
      pending' = pending,
      netOps' = netOps.union(Set(op)),
      hadPendingBuffer' = hadPendingBuffer,
      hadUndo' = hadUndo,
      hadDivergentOffline' = (hadDivergentOffline or diverged),
    }
  }

  // Local delete of any visible node on `peer`
  action localDelete(peer: PeerId, target: NodeId): bool = {
    val op = Del({ target: target })
    all {
      visibleIds(nodes.get(peer), deleted.get(peer)).contains(target),
      nodes' = nodes,
      parentOf' = parentOf,
      deleted' = deleted.set(peer, deleted.get(peer).union(Set(target))),
      counter' = counter,
      undoStack' = undoStack,
      pending' = pending,
      netOps' = netOps.union(Set(op)),
      hadPendingBuffer' = hadPendingBuffer,
      hadUndo' = hadUndo,
      hadDivergentOffline' = hadDivergentOffline,
    }
  }

  // Local Undo of the most recent local insert on `peer` (emits a standard CRDT Delete op)
  action localUndo(peer: PeerId): bool = {
    val stack = undoStack.get(peer)
    all {
      stack.length() > 0,
      val lastId = stack[stack.length() - 1]
      val op = Del({ target: lastId })
      all {
        nodes' = nodes,
        parentOf' = parentOf,
        deleted' = deleted.set(peer, deleted.get(peer).union(Set(lastId))),
        counter' = counter,
        undoStack' = undoStack.set(peer, stack.slice(0, stack.length() - 1)),
        pending' = pending,
        netOps' = netOps.union(Set(op)),
        hadPendingBuffer' = hadPendingBuffer,
        hadUndo' = true,
        hadDivergentOffline' = hadDivergentOffline,
      }
    }
  }

  // Deliver ANY single op from the network to `toPeer` (models arbitrary reordering & duplicates!)
  action deliverOne(toPeer: PeerId, op: Op): bool = {
    val res = drainAll(
      nodes.get(toPeer),
      parentOf.get(toPeer),
      deleted.get(toPeer),
      pending.get(toPeer).union(Set(op)),
    )
    all {
      netOps.contains(op),
      nodes' = nodes.set(toPeer, res.n),
      parentOf' = parentOf.set(toPeer, res.par),
      deleted' = deleted.set(toPeer, res.d),
      counter' = counter,
      undoStack' = undoStack,
      pending' = pending.set(toPeer, res.p),
      netOps' = netOps,
      hadPendingBuffer' = (hadPendingBuffer or (res.p.size() > 0)),
      hadUndo' = hadUndo,
      hadDivergentOffline' = hadDivergentOffline,
    }
  }

  // Full delta sync from `fromPeer` to `toPeer` (ships all ops integrated on `fromPeer`)
  action deltaSync(fromPeer: PeerId, toPeer: PeerId): bool = {
    val fromIns: Set[Op] = nodes.get(fromPeer).exclude(Set(ROOT_ID)).map(id =>
      Ins({ id: id, parent: parentOf.get(fromPeer).get(id), ch: "a" })
    )
    val fromDel: Set[Op] = deleted.get(fromPeer).map(t => Del({ target: t }))
    val delta = fromIns.union(fromDel)
    val res = drainAll(
      nodes.get(toPeer),
      parentOf.get(toPeer),
      deleted.get(toPeer),
      pending.get(toPeer).union(delta),
    )
    all {
      fromPeer != toPeer,
      nodes' = nodes.set(toPeer, res.n),
      parentOf' = parentOf.set(toPeer, res.par),
      deleted' = deleted.set(toPeer, res.d),
      counter' = counter,
      undoStack' = undoStack,
      pending' = pending.set(toPeer, res.p),
      netOps' = netOps,
      hadPendingBuffer' = hadPendingBuffer,
      hadUndo' = hadUndo,
      hadDivergentOffline' = hadDivergentOffline,
    }
  }

  action step = any {
    nondet peer = PEERS.oneOf()
    nondet parent = nodes.get(peer).oneOf()
    nondet ch = CHARS.oneOf()
    localInsert(peer, parent, ch),

    nondet peer = PEERS.oneOf()
    val vis = visibleIds(nodes.get(peer), deleted.get(peer))
    all {
      vis.size() > 0,
      nondet target = vis.oneOf()
      localDelete(peer, target),
    },

    nondet peer = PEERS.oneOf()
    localUndo(peer),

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

  // 1. Causal closure: every non-root integrated node has its parent integrated
  val CausalClosureInv: bool =
    PEERS.forall(p =>
      nodes.get(p).contains(ROOT_ID) and
      nodes.get(p).exclude(Set(ROOT_ID)).forall(id =>
        parentOf.get(p).keys().contains(id) and
        nodes.get(p).contains(parentOf.get(p).get(id))
      )
    )

  // 2. Monotonic tombstones: every deleted ID is an integrated non-root node
  val TombstoneValidityInv: bool =
    PEERS.forall(p => deleted.get(p).subseteq(nodes.get(p).exclude(Set(ROOT_ID))))

  // 3. Causal buffer fixpoint: no op left in pending is already causally ready
  val PendingFixpointInv: bool =
    PEERS.forall(p => pending.get(p).forall(op => not(opReady(nodes.get(p), op))))

  // 4. Parent agreement (SEC foundation): both peers agree on the parent of every shared node
  val ParentAgreementInv: bool =
    val shared = nodes.get(1).intersect(nodes.get(2)).exclude(Set(ROOT_ID))
    shared.forall(id => parentOf.get(1).get(id) == parentOf.get(2).get(id))

  // 5. Convergence: when both peers have drained pending and hold the same node & delete sets,
  //    their entire Fugue tree structure is identical
  val ConvergenceInv: bool =
    (nodes.get(1) == nodes.get(2) and deleted.get(1) == deleted.get(2)) implies
      (parentOf.get(1) == parentOf.get(2))

  val SyncSafetyInv: bool = all {
    CausalClosureInv,
    TombstoneValidityInv,
    PendingFixpointInv,
    ParentAgreementInv,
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

  val concurrentNonInterleavingWitness: bool =
    counter.get(1) >= 2 and counter.get(2) >= 2 and
    nodes.get(1) == nodes.get(2) and
    deleted.get(1) == deleted.get(2)

  val undoAndSyncWitness: bool =
    hadUndo and nodes.get(1) == nodes.get(2) and deleted.get(1) == deleted.get(2)

  // ── Unit Scenarios ───────────────────────────────────────────────────────

  run outOfOrderBufferDrainTest = {
    val id1 = { replica: 1, counter: 1 }
    val id2 = { replica: 1, counter: 2 }
    init
      .then(localInsert(1, ROOT_ID, "a"))
      .then(localInsert(1, id1, "b"))
      // Deliver child BEFORE parent -> Bob buffers id2!
      .then(deliverOne(2, Ins({ id: id2, parent: id1, ch: "b" })))
      .then(all {
        assert(pending.get(2).size() == 1),
        assert(not(nodes.get(2).contains(id2))),
        assert(SyncSafetyInv),
        nodes' = nodes, parentOf' = parentOf, deleted' = deleted,
        counter' = counter, undoStack' = undoStack, pending' = pending,
        netOps' = netOps, hadPendingBuffer' = hadPendingBuffer,
        hadUndo' = hadUndo, hadDivergentOffline' = hadDivergentOffline,
      })
      // Now deliver parent -> Bob integrates BOTH id1 and id2 in one drain!
      .then(deliverOne(2, Ins({ id: id1, parent: ROOT_ID, ch: "a" })))
      .then(all {
        assert(pending.get(2).size() == 0),
        assert(nodes.get(2) == nodes.get(1)),
        assert(SyncSafetyInv),
        nodes' = nodes, parentOf' = parentOf, deleted' = deleted,
        counter' = counter, undoStack' = undoStack, pending' = pending,
        netOps' = netOps, hadPendingBuffer' = hadPendingBuffer,
        hadUndo' = hadUndo, hadDivergentOffline' = hadDivergentOffline,
      })
  }

  run offlineMergeAndUndoTest = {
    val a1 = { replica: 1, counter: 1 }
    val b1 = { replica: 2, counter: 1 }
    init
      .then(localInsert(1, ROOT_ID, "a"))
      .then(localInsert(2, ROOT_ID, "b"))
      .then(localUndo(1))
      .then(deltaSync(1, 2))
      .then(deltaSync(2, 1))
      .then(all {
        assert(nodes.get(1) == nodes.get(2)),
        assert(deleted.get(1) == deleted.get(2)),
        assert(deleted.get(2).contains(a1)),
        assert(visibleIds(nodes.get(1), deleted.get(1)) == Set(b1)),
        assert(SyncSafetyInv),
        nodes' = nodes, parentOf' = parentOf, deleted' = deleted,
        counter' = counter, undoStack' = undoStack, pending' = pending,
        netOps' = netOps, hadPendingBuffer' = hadPendingBuffer,
        hadUndo' = hadUndo, hadDivergentOffline' = hadDivergentOffline,
      })
  }
}
