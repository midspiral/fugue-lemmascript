// ═══════════════════════════════════════════════════════════════════════════
// Formal CRDT Correctness Proofs for `fugue-lemmascript` (Zero Axioms)
// Verified directly alongside `src/fugue.dfy`
//
// Proves the complete Strong List Specification (Attiya et al., PODC 2016),
// Standard Fugue forward & backward non-interleaving (Weidner & Kleppmann 2023),
// and fast-runtime/anchor/undo theorems for ALL replica counts, ALL document
// lengths, and ALL causally valid delivery permutations:
//   1. ApplyOpIdempotent          — duplicate delivery is a literal no-op
//   2. ApplyOpCommutative         — any two causally ready ops commute exactly
//   3. StrongEventualConsistency  — any two causal permutations of the same
//                                   multiset of ops converge to the EXACT same
//                                   Fugue tree AND rendered document text
//   4. TraversalBijection         — `traverseTree(nodes)` visits every node in
//                                   the Fugue tree exactly once
//   5. SubtreeContiguity &        — every subtree occupies a contiguous interval,
//      FugueNonInterleaving         proving BOTH forward AND backward concurrent
//                                   typing runs never interleave
//   6. VisibleIndexBijection      — exact bijection between visible editor
//                                   offsets and non-deleted CRDT node IDs
//   7. CreateResolveAnchorRoundTrip — unconditional `resolveAnchor(createAnchor(i, bias)) == i`
//   8. RemapStackEliminatesStaleIds — undo/redo ID-remapping hygiene
//   9. PlanInsertAfterFreshNode   — forward typing attaches as right child
//  10. RenderAfterDelete          — exact delete semantics on visibleOrder & renderText
//  11. TraverseAfterInsert &      — relative order stability across all future inserts
//      InsertPreservesRelativeOrder
//  12. PlanInsertExactPlacement   — `planInsert(nodes, visIdx)` places new node at exact `visIdx`
//  13. PlanInsertBeforeFreshNode  — backward prepending attaches as left child inside one subtree
//  14. BatchEqualsCausalTrace &   — `applyOpBatchChecked` & `remapUnsyncedOps` directly
//      RemapOpsPairwiseCompatible   discharge `CausalTrace` & `PairwiseCompatible`
//  15. DvvExactMembership &       — `computeVerifiedSyncState` & `exportDeltaVerified`
//      ExportDeltaSoundAndComplete  are exact (sound, complete, order-preserving)
//  16. UndoSingleInsertRestoresText, — single-insert, single-delete, and consecutive
//      UndoSingleDeleteRestoresText,   two-delete undo exact text restoration
//      UndoTwoConsecutiveDeletesRestoresExactOrder
//  17. ReplicasAgreeOnListOrder & — cross-replica Strong List Specification: global order
//      TraceContents                agreement across arbitrary traces & exact visible contents
//  18. ExportDeltaConverges       — end-to-end DVV delta sync convergence (exact tree & text)
// ═══════════════════════════════════════════════════════════════════════════

// ── 1. Canonical Sequence & Sorted-Lookup Helpers ───────────────────────────

lemma FindNodeUnique(nodes: seq<FugueNode>, i: int, target: FugueId)
  requires strictlySortedById(nodes)
  requires 0 <= i < |nodes| && idEq(nodes[i].id, target)
  ensures findNodeIndex(nodes, target) == i
{
  var k := findNodeIndex(nodes, target);
  assert k >= 0 && idEq(nodes[k].id, target);
  if k < i {
    assert idLess(nodes[k].id, nodes[i].id);
  } else if i < k {
    assert idLess(nodes[i].id, nodes[k].id);
  }
}

lemma CanonicalSortedSeqEq(a: seq<FugueNode>, b: seq<FugueNode>)
  requires strictlySortedById(a) && strictlySortedById(b)
  requires forall x :: x in a <==> x in b
  ensures a == b
  decreases |a|
{
  if |a| == 0 {
    if |b| > 0 {
      assert b[0] in b;
      assert b[0] in a;
    }
  } else {
    assert a[0] in b;
    var j :| 0 <= j < |b| && b[j] == a[0];
    if j > 0 {
      assert b[0] in a;
      var i :| 0 <= i < |a| && a[i] == b[0];
      assert idLess(b[0].id, b[j].id);
      if i == 0 {
        assert false;
      } else {
        assert idLess(a[0].id, a[i].id);
      }
    }
    assert a[0] == b[0];
    forall x
      ensures x in a[1..] <==> x in b[1..]
    {
      if x in a[1..] {
        var i :| 0 <= i < |a[1..]| && a[1..][i] == x;
        assert idLess(a[0].id, a[i + 1].id);
        assert x != a[0] && x in b;
      }
      if x in b[1..] {
        var k :| 0 <= k < |b[1..]| && b[1..][k] == x;
        assert idLess(b[0].id, b[k + 1].id);
        assert x != b[0] && x in a;
      }
    }
    CanonicalSortedSeqEq(a[1..], b[1..]);
  }
}

lemma InsertMembership(nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string, x: FugueNode)
  requires isValidTree(nodes) && isValidNodeId(id) && !(isRootId(parent) && side.left?) && findNodeIndex(nodes, parent) >= 0
  ensures findNodeIndex(nodes, id) < 0 ==>
    (x in integrateInsert(nodes, id, parent, side, value) <==> (x in nodes || x == FugueNode(id, parent, side, value, false)))
  ensures findNodeIndex(nodes, id) >= 0 ==>
    integrateInsert(nodes, id, parent, side, value) == nodes
{
  if findNodeIndex(nodes, id) < 0 {
    var pos := findInsertPos(nodes, id);
    var n := FugueNode(id, parent, side, value, false);
    var res := (nodes[0..pos] + [n]) + nodes[pos..];
    assert res == integrateInsert(nodes, id, parent, side, value);
    assert nodes == nodes[0..pos] + nodes[pos..];
  }
}

lemma {:isolate_assertions} DeleteMembership(nodes: seq<FugueNode>, target: FugueId, x: FugueNode)
  requires isValidTree(nodes) && isValidNodeId(target) && findNodeIndex(nodes, target) >= 0
  ensures var idx := findNodeIndex(nodes, target);
          var cur := nodes[idx];
          var upd := FugueNode(cur.id, cur.parent, cur.side, cur.value, true);
          x in integrateDelete(nodes, target) <==>
            ((x in nodes && x != cur) || x == upd)
{
  var idx := findNodeIndex(nodes, target);
  var cur := nodes[idx];
  var upd := FugueNode(cur.id, cur.parent, cur.side, cur.value, true);
  if cur.deleted {
    assert upd == cur;
    assert integrateDelete(nodes, target) == nodes;
  } else {
    var res := (nodes[0..idx] + [upd]) + nodes[(idx + 1)..];
    assert res == integrateDelete(nodes, target);
    assert nodes == (nodes[0..idx] + [cur]) + nodes[(idx + 1)..];
    if x in nodes && x != cur {
      var k :| 0 <= k < |nodes| && nodes[k] == x;
      assert k != idx;
      if k < idx {
        assert res[k] == nodes[k];
      } else {
        assert res[k] == nodes[k];
      }
    }
    if x in res && x != upd {
      var k :| 0 <= k < |res| && res[k] == x;
      assert k != idx;
      assert nodes[k] == res[k];
      if x == cur {
        assert idEq(nodes[k].id, nodes[idx].id);
        assert false;
      }
    }
  }
}

// ── 2. Theorem 1: Exact Idempotence ─────────────────────────────────────────

lemma ApplyOpIdempotent(nodes: seq<FugueNode>, op: FugueOp)
  requires isValidTree(nodes)
  requires canApplyOp(nodes, op)
  ensures isValidTree(applyOp(nodes, op))
  ensures canApplyOp(applyOp(nodes, op), op)
  ensures applyOp(applyOp(nodes, op), op) == applyOp(nodes, op)
{
  applyOp_ensures(nodes, op);
  var s1 := applyOp(nodes, op);
  match op {
    case insert(id, parent, side, value) =>
      integrateInsert_ensures(nodes, id, parent, side, value);
      var pIdx := findNodeIndex(nodes, parent);
      InsertMembership(nodes, id, parent, side, value, nodes[pIdx]);
      assert nodes[pIdx] in s1;
      var k :| 0 <= k < |s1| && s1[k] == nodes[pIdx];
      FindNodeUnique(s1, k, parent);
      assert findNodeIndex(s1, parent) >= 0;
      var iIdx := findNodeIndex(s1, id);
      assert iIdx >= 0;
      InsertMembership(nodes, id, parent, side, value, s1[iIdx]);
      if findNodeIndex(nodes, id) < 0 {
        assert s1[iIdx] == FugueNode(id, parent, side, value, false);
      } else {
        assert s1 == nodes;
      }
      assert canApplyOp(s1, op);
      assert applyOp(s1, op) == s1;
    case delete(target) =>
      integrateDelete_ensures(nodes, target);
      var idx := findNodeIndex(nodes, target);
      assert s1[idx].id == nodes[idx].id;
      FindNodeUnique(s1, idx, target);
      assert findNodeIndex(s1, target) == idx;
      assert s1[idx].deleted;
      assert canApplyOp(s1, op);
      assert applyOp(s1, op) == s1;
  }
}

// ── 3. Theorem 2: Exact Commutativity ───────────────────────────────────────

ghost predicate OpsCompatible(op1: FugueOp, op2: FugueOp)
{
  match (op1, op2) {
    case (insert(id1, p1, s1, v1), insert(id2, p2, s2, v2)) =>
      idEq(id1, id2) ==> (idEq(p1, p2) && s1 == s2 && v1 == v2)
    case _ => true
  }
}

lemma ApplyOpPreservesCanApply(nodes: seq<FugueNode>, op1: FugueOp, op2: FugueOp)
  requires isValidTree(nodes)
  requires canApplyOp(nodes, op1) && canApplyOp(nodes, op2)
  requires OpsCompatible(op1, op2)
  ensures isValidTree(applyOp(nodes, op1))
  ensures canApplyOp(applyOp(nodes, op1), op2)
{
  applyOp_ensures(nodes, op1);
  var s1 := applyOp(nodes, op1);
  match op1 {
    case insert(id1, p1, side1, v1) =>
      integrateInsert_ensures(nodes, id1, p1, side1, v1);
      match op2 {
        case insert(id2, p2, side2, v2) =>
          var p2Idx := findNodeIndex(nodes, p2);
          InsertMembership(nodes, id1, p1, side1, v1, nodes[p2Idx]);
          assert nodes[p2Idx] in s1;
          var pk :| 0 <= pk < |s1| && s1[pk] == nodes[p2Idx];
          FindNodeUnique(s1, pk, p2);
          var e2 := findNodeIndex(s1, id2);
          if e2 >= 0 {
            InsertMembership(nodes, id1, p1, side1, v1, s1[e2]);
            if s1[e2] in nodes {
              var ok :| 0 <= ok < |nodes| && nodes[ok] == s1[e2];
              FindNodeUnique(nodes, ok, id2);
              assert canApplyOp(s1, op2);
            } else {
              assert idEq(id1, id2);
              assert canApplyOp(s1, op2);
            }
          }
        case delete(t2) =>
          var t2Idx := findNodeIndex(nodes, t2);
          InsertMembership(nodes, id1, p1, side1, v1, nodes[t2Idx]);
          assert nodes[t2Idx] in s1;
          var tk :| 0 <= tk < |s1| && s1[tk] == nodes[t2Idx];
          FindNodeUnique(s1, tk, t2);
      }
    case delete(t1) =>
      integrateDelete_ensures(nodes, t1);
      var idx1 := findNodeIndex(nodes, t1);
      match op2 {
        case insert(id2, p2, side2, v2) =>
          var p2Idx := findNodeIndex(nodes, p2);
          assert s1[p2Idx].id == nodes[p2Idx].id;
          FindNodeUnique(s1, p2Idx, p2);
          var e2 := findNodeIndex(s1, id2);
          if e2 >= 0 {
            assert s1[e2].id == nodes[e2].id;
            FindNodeUnique(nodes, e2, id2);
            assert s1[e2].parent == nodes[e2].parent && s1[e2].side == nodes[e2].side && s1[e2].value == nodes[e2].value;
          }
        case delete(t2) =>
          var t2Idx := findNodeIndex(nodes, t2);
          assert s1[t2Idx].id == nodes[t2Idx].id;
          FindNodeUnique(s1, t2Idx, t2);
      }
  }
}

lemma CommInsertInsert(
  nodes: seq<FugueNode>,
  id1: FugueId, p1: FugueId, side1: Side, v1: string,
  id2: FugueId, p2: FugueId, side2: Side, v2: string
)
  requires isValidTree(nodes)
  requires canApplyOp(nodes, FugueOp.insert(id1, p1, side1, v1))
  requires canApplyOp(nodes, FugueOp.insert(id2, p2, side2, v2))
  requires OpsCompatible(FugueOp.insert(id1, p1, side1, v1), FugueOp.insert(id2, p2, side2, v2))
  ensures isValidTree(integrateInsert(nodes, id1, p1, side1, v1))
  ensures isValidTree(integrateInsert(nodes, id2, p2, side2, v2))
  ensures findNodeIndex(integrateInsert(nodes, id1, p1, side1, v1), p2) >= 0
  ensures findNodeIndex(integrateInsert(nodes, id2, p2, side2, v2), p1) >= 0
  ensures integrateInsert(integrateInsert(nodes, id1, p1, side1, v1), id2, p2, side2, v2) ==
          integrateInsert(integrateInsert(nodes, id2, p2, side2, v2), id1, p1, side1, v1)
{
  var op1 := FugueOp.insert(id1, p1, side1, v1);
  var op2 := FugueOp.insert(id2, p2, side2, v2);
  ApplyOpPreservesCanApply(nodes, op1, op2);
  ApplyOpPreservesCanApply(nodes, op2, op1);
  if idEq(id1, id2) {
    assert op1 == op2;
    return;
  }
  var s1 := integrateInsert(nodes, id1, p1, side1, v1);
  var s2 := integrateInsert(nodes, id2, p2, side2, v2);
  var s12 := integrateInsert(s1, id2, p2, side2, v2);
  var s21 := integrateInsert(s2, id1, p1, side1, v1);
  integrateInsert_ensures(s1, id2, p2, side2, v2);
  integrateInsert_ensures(s2, id1, p1, side1, v1);

  if findNodeIndex(nodes, id2) >= 0 {
    var k := findNodeIndex(nodes, id2);
    InsertMembership(nodes, id1, p1, side1, v1, nodes[k]);
    var k1 :| 0 <= k1 < |s1| && s1[k1] == nodes[k];
    FindNodeUnique(s1, k1, id2);
  } else if findNodeIndex(s1, id2) >= 0 {
    var k1 := findNodeIndex(s1, id2);
    InsertMembership(nodes, id1, p1, side1, v1, s1[k1]);
    var k :| 0 <= k < |nodes| && nodes[k] == s1[k1];
    FindNodeUnique(nodes, k, id2);
  }
  if findNodeIndex(nodes, id1) >= 0 {
    var k := findNodeIndex(nodes, id1);
    InsertMembership(nodes, id2, p2, side2, v2, nodes[k]);
    var k2 :| 0 <= k2 < |s2| && s2[k2] == nodes[k];
    FindNodeUnique(s2, k2, id1);
  } else if findNodeIndex(s2, id1) >= 0 {
    var k2 := findNodeIndex(s2, id1);
    InsertMembership(nodes, id2, p2, side2, v2, s2[k2]);
    var k :| 0 <= k < |nodes| && nodes[k] == s2[k2];
    FindNodeUnique(nodes, k, id1);
  }
  forall x: FugueNode
    ensures x in s12 <==> x in s21
  {
    InsertMembership(nodes, id1, p1, side1, v1, x);
    InsertMembership(nodes, id2, p2, side2, v2, x);
    InsertMembership(s1, id2, p2, side2, v2, x);
    InsertMembership(s2, id1, p1, side1, v1, x);
  }
  CanonicalSortedSeqEq(s12, s21);
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} CommInsertDelete(
  nodes: seq<FugueNode>,
  id1: FugueId, p1: FugueId, side1: Side, v1: string,
  t2: FugueId
)
  requires isValidTree(nodes)
  requires canApplyOp(nodes, FugueOp.insert(id1, p1, side1, v1))
  requires canApplyOp(nodes, FugueOp.delete(t2))
  ensures isValidTree(integrateInsert(nodes, id1, p1, side1, v1))
  ensures isValidTree(integrateDelete(nodes, t2))
  ensures findNodeIndex(integrateInsert(nodes, id1, p1, side1, v1), t2) >= 0
  ensures findNodeIndex(integrateDelete(nodes, t2), p1) >= 0
  ensures integrateDelete(integrateInsert(nodes, id1, p1, side1, v1), t2) ==
          integrateInsert(integrateDelete(nodes, t2), id1, p1, side1, v1)
{
  var op1 := FugueOp.insert(id1, p1, side1, v1);
  var op2 := FugueOp.delete(t2);
  ApplyOpPreservesCanApply(nodes, op1, op2);
  ApplyOpPreservesCanApply(nodes, op2, op1);
  var s1 := integrateInsert(nodes, id1, p1, side1, v1);
  var s2 := integrateDelete(nodes, t2);
  var s12 := integrateDelete(s1, t2);
  var s21 := integrateInsert(s2, id1, p1, side1, v1);
  integrateDelete_ensures(s1, t2);
  integrateInsert_ensures(s2, id1, p1, side1, v1);

  var t2Idx := findNodeIndex(nodes, t2);
  var cur2 := nodes[t2Idx];
  if findNodeIndex(nodes, id1) >= 0 {
    assert s1 == nodes && s12 == s2;
    var k := findNodeIndex(nodes, id1);
    assert s2[k].id == nodes[k].id;
    FindNodeUnique(s2, k, id1);
    assert s21 == s2;
  } else {
    assert !idEq(id1, t2);
    InsertMembership(nodes, id1, p1, side1, v1, cur2);
    var k1 :| 0 <= k1 < |s1| && s1[k1] == cur2;
    FindNodeUnique(s1, k1, t2);
    if findNodeIndex(s2, id1) >= 0 {
      var k2 := findNodeIndex(s2, id1);
      assert nodes[k2].id == s2[k2].id;
      FindNodeUnique(nodes, k2, id1);
    }
    forall x: FugueNode
      ensures x in s12 <==> x in s21
    {
      InsertMembership(nodes, id1, p1, side1, v1, x);
      DeleteMembership(s1, t2, x);
      DeleteMembership(nodes, t2, x);
      InsertMembership(s2, id1, p1, side1, v1, x);
    }
    CanonicalSortedSeqEq(s12, s21);
  }
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} CommDeleteDelete(nodes: seq<FugueNode>, t1: FugueId, t2: FugueId)
  requires isValidTree(nodes)
  requires canApplyOp(nodes, FugueOp.delete(t1)) && canApplyOp(nodes, FugueOp.delete(t2))
  ensures isValidTree(integrateDelete(nodes, t1)) && isValidTree(integrateDelete(nodes, t2))
  ensures findNodeIndex(integrateDelete(nodes, t1), t2) >= 0
  ensures findNodeIndex(integrateDelete(nodes, t2), t1) >= 0
  ensures integrateDelete(integrateDelete(nodes, t1), t2) ==
          integrateDelete(integrateDelete(nodes, t2), t1)
{
  ApplyOpPreservesCanApply(nodes, FugueOp.delete(t1), FugueOp.delete(t2));
  ApplyOpPreservesCanApply(nodes, FugueOp.delete(t2), FugueOp.delete(t1));
  var s1 := integrateDelete(nodes, t1);
  var s2 := integrateDelete(nodes, t2);
  var s12 := integrateDelete(s1, t2);
  var s21 := integrateDelete(s2, t1);
  integrateDelete_ensures(nodes, t1);
  integrateDelete_ensures(nodes, t2);
  integrateDelete_ensures(s1, t2);
  integrateDelete_ensures(s2, t1);
  var i1 := findNodeIndex(nodes, t1);
  var i2 := findNodeIndex(nodes, t2);
  assert s1[i2].id == nodes[i2].id;
  FindNodeUnique(s1, i2, t2);
  assert s2[i1].id == nodes[i1].id;
  FindNodeUnique(s2, i1, t1);
  forall k: int | 0 <= k < |nodes|
    ensures s12[k] == s21[k]
  {
    if k == i1 && k == i2 {
      assert s12[k] == nodes[k].(deleted := true);
      assert s21[k] == nodes[k].(deleted := true);
    } else if k == i1 {
      assert s1[k] == nodes[k].(deleted := true);
      assert s12[k] == s1[k];
      assert s2[k] == nodes[k];
      assert s21[k] == s2[k].(deleted := true);
    } else if k == i2 {
      assert s1[k] == nodes[k];
      assert s12[k] == s1[k].(deleted := true);
      assert s2[k] == nodes[k].(deleted := true);
      assert s21[k] == s2[k];
    } else {
      assert s1[k] == nodes[k] && s12[k] == s1[k];
      assert s2[k] == nodes[k] && s21[k] == s2[k];
    }
  }
  assert s12 == s21;
}

lemma ApplyOpCommutative(nodes: seq<FugueNode>, op1: FugueOp, op2: FugueOp)
  requires isValidTree(nodes)
  requires canApplyOp(nodes, op1) && canApplyOp(nodes, op2)
  requires OpsCompatible(op1, op2)
  ensures isValidTree(applyOp(nodes, op1)) && isValidTree(applyOp(nodes, op2))
  ensures canApplyOp(applyOp(nodes, op1), op2) && canApplyOp(applyOp(nodes, op2), op1)
  ensures applyOp(applyOp(nodes, op1), op2) == applyOp(applyOp(nodes, op2), op1)
{
  ApplyOpPreservesCanApply(nodes, op1, op2);
  ApplyOpPreservesCanApply(nodes, op2, op1);
  match (op1, op2) {
    case (insert(id1, p1, side1, v1), insert(id2, p2, side2, v2)) =>
      CommInsertInsert(nodes, id1, p1, side1, v1, id2, p2, side2, v2);
    case (insert(id1, p1, side1, v1), delete(t2)) =>
      CommInsertDelete(nodes, id1, p1, side1, v1, t2);
    case (delete(t1), insert(id2, p2, side2, v2)) =>
      CommInsertDelete(nodes, id2, p2, side2, v2, t1);
    case (delete(t1), delete(t2)) =>
      CommDeleteDelete(nodes, t1, t2);
  }
}

// ── 4. Theorem 3: Strong Eventual Consistency (Arbitrary Causal Orders) ─────

ghost predicate PairwiseCompatible(ops: seq<FugueOp>)
{
  forall i, j :: 0 <= i < |ops| && 0 <= j < |ops| ==> OpsCompatible(ops[i], ops[j])
}

ghost predicate CausalTrace(nodes: seq<FugueNode>, ops: seq<FugueOp>)
  requires isValidTree(nodes)
  decreases |ops|
{
  if |ops| == 0 then true
  else
    canApplyOp(nodes, ops[0]) &&
    (applyOp_ensures(nodes, ops[0]);
     CausalTrace(applyOp(nodes, ops[0]), ops[1..]))
}

ghost function ApplyTrace(nodes: seq<FugueNode>, ops: seq<FugueOp>): seq<FugueNode>
  requires isValidTree(nodes)
  requires CausalTrace(nodes, ops)
  ensures isValidTree(ApplyTrace(nodes, ops))
  decreases |ops|
{
  if |ops| == 0 then nodes
  else
    applyOp_ensures(nodes, ops[0]);
    ApplyTrace(applyOp(nodes, ops[0]), ops[1..])
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} BubbleOpToFront(nodes: seq<FugueNode>, prefix: seq<FugueOp>, op: FugueOp, suffix: seq<FugueOp>)
  requires isValidTree(nodes)
  requires canApplyOp(nodes, op)
  requires CausalTrace(nodes, prefix + [op] + suffix)
  requires PairwiseCompatible(prefix + [op] + suffix)
  ensures isValidTree(applyOp(nodes, op))
  ensures CausalTrace(applyOp(nodes, op), prefix + suffix)
  ensures ApplyTrace(nodes, prefix + [op] + suffix) == ApplyTrace(applyOp(nodes, op), prefix + suffix)
  decreases |prefix|
{
  applyOp_ensures(nodes, op);
  if |prefix| == 0 {
    assert prefix + [op] + suffix == [op] + suffix;
    assert prefix + suffix == suffix;
  } else {
    var first := prefix[0];
    var rest := prefix[1..];
    assert (prefix + [op] + suffix)[0] == first;
    assert (prefix + [op] + suffix)[1..] == rest + [op] + suffix;
    assert OpsCompatible(first, op) by {
      assert (prefix + [op] + suffix)[0] == first;
      assert (prefix + [op] + suffix)[|prefix|] == op;
    }
    ApplyOpCommutative(nodes, first, op);
    var sFirst := applyOp(nodes, first);
    var sOp := applyOp(nodes, op);
    assert CausalTrace(sFirst, rest + [op] + suffix);
    assert PairwiseCompatible(rest + [op] + suffix) by {
      forall i, j | 0 <= i < |rest + [op] + suffix| && 0 <= j < |rest + [op] + suffix|
        ensures OpsCompatible((rest + [op] + suffix)[i], (rest + [op] + suffix)[j])
      {
        assert (rest + [op] + suffix)[i] == (prefix + [op] + suffix)[i + 1];
        assert (rest + [op] + suffix)[j] == (prefix + [op] + suffix)[j + 1];
      }
    }
    BubbleOpToFront(sFirst, rest, op, suffix);
    assert applyOp(sFirst, op) == applyOp(sOp, first);
    assert (prefix + suffix)[0] == first;
    assert (prefix + suffix)[1..] == rest + suffix;
  }
}

lemma PairwiseCompatibleTail(ops: seq<FugueOp>)
  requires |ops| > 0 && PairwiseCompatible(ops)
  ensures PairwiseCompatible(ops[1..])
{
  forall i, j | 0 <= i < |ops[1..]| && 0 <= j < |ops[1..]|
    ensures OpsCompatible(ops[1..][i], ops[1..][j])
  {
    assert ops[1..][i] == ops[i + 1] && ops[1..][j] == ops[j + 1];
  }
}

lemma {:isolate_assertions} StrongEventualConsistency(nodes: seq<FugueNode>, ops1: seq<FugueOp>, ops2: seq<FugueOp>)
  requires isValidTree(nodes)
  requires CausalTrace(nodes, ops1) && CausalTrace(nodes, ops2)
  requires multiset(ops1) == multiset(ops2)
  requires PairwiseCompatible(ops1)
  ensures ApplyTrace(nodes, ops1) == ApplyTrace(nodes, ops2)
  ensures renderText(ApplyTrace(nodes, ops1)) == renderText(ApplyTrace(nodes, ops2))
  decreases |ops1|
{
  if |ops1| == 0 {
    assert |ops2| == 0;
  } else {
    var op := ops1[0];
    assert op in multiset(ops1);
    assert op in multiset(ops2);
    var k :| 0 <= k < |ops2| && ops2[k] == op;
    var prefix := ops2[..k];
    var suffix := ops2[k + 1..];
    assert ops2 == prefix + [op] + suffix;
    assert PairwiseCompatible(ops2) by {
      forall i, j | 0 <= i < |ops2| && 0 <= j < |ops2|
        ensures OpsCompatible(ops2[i], ops2[j])
      {
        assert ops2[i] in multiset(ops2) && ops2[j] in multiset(ops2);
        assert ops2[i] in ops1 && ops2[j] in ops1;
      }
    }
    BubbleOpToFront(nodes, prefix, op, suffix);
    var sNext := applyOp(nodes, op);
    assert ops1 == [op] + ops1[1..];
    assert multiset(ops1[1..]) == multiset(ops1) - multiset{op};
    assert multiset(prefix + suffix) == multiset(ops2) - multiset{op};
    PairwiseCompatibleTail(ops1);
    StrongEventualConsistency(sNext, ops1[1..], prefix + suffix);
  }
}

// ── 5. Theorem 4 & 5: Traversal Bijection, Subtree Contiguity, Non-Interleaving

ghost predicate IsAncestorIn(nodes: seq<FugueNode>, anc: int, desc: int, steps: nat)
  requires isValidTree(nodes)
  requires 0 <= anc < |nodes| && 0 <= desc < |nodes|
  decreases steps
{
  desc == anc ||
  (desc != 0 && steps > 0 &&
   var p := findNodeIndex(nodes, nodes[desc].parent);
   0 <= p < |nodes| && IsAncestorIn(nodes, anc, p, steps - 1))
}

ghost predicate InSubtree(nodes: seq<FugueNode>, root: int, x: int)
  requires isValidTree(nodes)
  requires 0 <= root < |nodes| && 0 <= x < |nodes|
{
  IsAncestorIn(nodes, root, x, |nodes|)
}

lemma IsAncestorMono(nodes: seq<FugueNode>, anc: int, desc: int, s1: nat, s2: nat)
  requires isValidTree(nodes) && 0 <= anc < |nodes| && 0 <= desc < |nodes| && s1 <= s2
  requires IsAncestorIn(nodes, anc, desc, s1)
  ensures IsAncestorIn(nodes, anc, desc, s2)
  decreases s1
{
  if desc != anc {
    var p := findNodeIndex(nodes, nodes[desc].parent);
    IsAncestorMono(nodes, anc, p, s1 - 1, s2 - 1);
  }
}

lemma RootDepthBound(nodes: seq<FugueNode>, x: int, steps: nat) returns (d: nat)
  requires isValidTree(nodes) && 0 <= x < |nodes|
  requires reachesRoot(nodes, x, steps)
  ensures d <= steps && IsAncestorIn(nodes, 0, x, d)
  ensures forall k: nat :: k < d ==> !IsAncestorIn(nodes, 0, x, k)
  decreases steps
{
  if x == 0 {
    d := 0;
  } else {
    var p := findNodeIndex(nodes, nodes[x].parent);
    var dp := RootDepthBound(nodes, p, steps - 1);
    d := dp + 1;
  }
}

// Exact depth from root (0 for root, depth(parent) + 1 for non-root)
ghost function Depth(nodes: seq<FugueNode>, x: int): nat
  requires isValidTree(nodes) && 0 <= x < |nodes|
{
  DepthWithFuel(nodes, x, |nodes|)
}

ghost function DepthWithFuel(nodes: seq<FugueNode>, x: int, fuel: nat): nat
  requires isValidTree(nodes) && 0 <= x < |nodes|
  decreases fuel
{
  if x == 0 || fuel == 0 then 0
  else
    var p := findNodeIndex(nodes, nodes[x].parent);
    1 + DepthWithFuel(nodes, p, fuel - 1)
}

lemma DepthWithFuelExact(nodes: seq<FugueNode>, x: int, s: nat, f1: nat, f2: nat)
  requires isValidTree(nodes) && 0 <= x < |nodes|
  requires reachesRoot(nodes, x, s) && s <= f1 && s <= f2
  ensures DepthWithFuel(nodes, x, f1) == DepthWithFuel(nodes, x, f2)
  ensures DepthWithFuel(nodes, x, f1) <= s
  decreases s
{
  if x != 0 {
    var p := findNodeIndex(nodes, nodes[x].parent);
    DepthWithFuelExact(nodes, p, s - 1, f1 - 1, f2 - 1);
  }
}

lemma DepthParentStrict(nodes: seq<FugueNode>, x: int)
  requires isValidTree(nodes) && 1 <= x < |nodes|
  ensures var p := findNodeIndex(nodes, nodes[x].parent);
          0 <= p < |nodes| && Depth(nodes, x) == 1 + Depth(nodes, p) && Depth(nodes, x) <= |nodes|
{
  ValidTreeReachesRoot(nodes, x);
  var p := findNodeIndex(nodes, nodes[x].parent);
  assert reachesRoot(nodes, p, |nodes| - 1);
  DepthWithFuelExact(nodes, p, |nodes| - 1, |nodes| - 1, |nodes|);
  DepthWithFuelExact(nodes, x, |nodes|, |nodes|, |nodes|);
}

lemma AncestorDepthStrict(nodes: seq<FugueNode>, anc: int, desc: int, steps: nat)
  requires isValidTree(nodes) && 0 <= anc < |nodes| && 0 <= desc < |nodes|
  requires IsAncestorIn(nodes, anc, desc, steps)
  ensures Depth(nodes, anc) <= Depth(nodes, desc)
  ensures desc != anc ==> Depth(nodes, anc) < Depth(nodes, desc)
  ensures IsAncestorIn(nodes, anc, desc, Depth(nodes, desc) - Depth(nodes, anc))
  decreases steps
{
  if desc != anc {
    var p := findNodeIndex(nodes, nodes[desc].parent);
    DepthParentStrict(nodes, desc);
    AncestorDepthStrict(nodes, anc, p, steps - 1);
  }
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} AncestorTransitive(nodes: seq<FugueNode>, a: int, b: int, c: int)
  requires isValidTree(nodes) && 0 <= a < |nodes| && 0 <= b < |nodes| && 0 <= c < |nodes|
  requires InSubtree(nodes, a, b) && InSubtree(nodes, b, c)
  ensures InSubtree(nodes, a, c)
{
  ValidTreeReachesRoot(nodes, c);
  DepthWithFuelExact(nodes, c, |nodes|, |nodes|, |nodes|);
  AncestorDepthStrict(nodes, a, b, |nodes|);
  AncestorDepthStrict(nodes, b, c, |nodes|);
  AncestorTransitiveFuel(nodes, a, b, c, Depth(nodes, b) - Depth(nodes, a), Depth(nodes, c) - Depth(nodes, b));
  IsAncestorMono(nodes, a, c, Depth(nodes, c) - Depth(nodes, a), |nodes|);
}

lemma AncestorTransitiveFuel(nodes: seq<FugueNode>, a: int, b: int, c: int, d1: nat, d2: nat)
  requires isValidTree(nodes) && 0 <= a < |nodes| && 0 <= b < |nodes| && 0 <= c < |nodes|
  requires IsAncestorIn(nodes, a, b, d1) && IsAncestorIn(nodes, b, c, d2)
  ensures IsAncestorIn(nodes, a, c, d1 + d2)
  decreases d2
{
  if c == b {
    IsAncestorMono(nodes, a, b, d1, d1 + d2);
  } else {
    var p := findNodeIndex(nodes, nodes[c].parent);
    AncestorTransitiveFuel(nodes, a, b, p, d1, d2 - 1);
  }
}

// Disjointness of distinct sibling subtrees!
lemma DistinctChildrenDisjointSubtrees(nodes: seq<FugueNode>, u: int, v: int, x: int)
  requires isValidTree(nodes)
  requires 1 <= u < |nodes| && 1 <= v < |nodes| && u != v
  requires idEq(nodes[u].parent, nodes[v].parent)
  requires 0 <= x < |nodes|
  requires InSubtree(nodes, u, x) && InSubtree(nodes, v, x)
  ensures false
{
  DepthParentStrict(nodes, u);
  DepthParentStrict(nodes, v);
  assert Depth(nodes, u) == Depth(nodes, v);
  AncestorDepthStrict(nodes, u, x, |nodes|);
  AncestorDepthStrict(nodes, v, x, |nodes|);
  SameDepthAncestorUnique(nodes, u, v, x, Depth(nodes, x) - Depth(nodes, u));
}

lemma SameDepthAncestorUnique(nodes: seq<FugueNode>, u: int, v: int, x: int, d: nat)
  requires isValidTree(nodes) && 0 <= u < |nodes| && 0 <= v < |nodes| && 0 <= x < |nodes|
  requires Depth(nodes, u) == Depth(nodes, v)
  requires Depth(nodes, x) == Depth(nodes, u) + d
  requires IsAncestorIn(nodes, u, x, d) && IsAncestorIn(nodes, v, x, d)
  ensures u == v
  decreases d
{
  if d == 0 {
    assert x == u && x == v;
  } else {
    assert x != u && x != v;
    var p := findNodeIndex(nodes, nodes[x].parent);
    DepthParentStrict(nodes, x);
    SameDepthAncestorUnique(nodes, u, v, p, d - 1);
  }
}

lemma CollectSideChildrenComplete(nodes: seq<FugueNode>, parentId: FugueId, side: Side, idx: int, k: int)
  requires isValidTree(nodes) && 1 <= idx <= k < |nodes|
  requires idEq(nodes[k].parent, parentId) && nodes[k].side == side
  ensures k in collectSideChildrenFrom(nodes, parentId, side, idx)
  decreases k - idx
{
  if idx < k {
    CollectSideChildrenComplete(nodes, parentId, side, idx + 1, k);
  }
}

// Every node visited by `traverseSubtree(nodes, u, fuel)` is in `Subtree(u)`,
// AND when `fuel >= |nodes| + 1 - Depth(nodes, u)`, `traverseSubtree` visits
// EVERY node in `Subtree(u)` EXACTLY ONCE!
ghost predicate SeqAllDistinct(s: seq<int>)
{
  forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
}

lemma SeqConcat3Index<T>(a: seq<T>, mid: T, b: seq<T>, k: int)
  requires 0 <= k < |(a + [mid]) + b|
  ensures k < |a| ==> ((a + [mid]) + b)[k] == a[k]
  ensures k == |a| ==> ((a + [mid]) + b)[k] == mid
  ensures k > |a| ==> 0 <= k - (|a| + 1) < |b| && ((a + [mid]) + b)[k] == b[k - (|a| + 1)]
{
  var pref := a + [mid];
  assert |pref| == |a| + 1;
  assert (pref + b)[k] == (if k < |pref| then pref[k] else b[k - |pref|]);
}

lemma {:isolate_assertions} TraverseSubtreeDisjoint(
  nodes: seq<FugueNode>, u: int, lefts: seq<int>, rights: seq<int>, lo: seq<int>, ro: seq<int>
)
  requires isValidTree(nodes) && 0 <= u < |nodes|
  requires lefts == collectSideChildren(nodes, nodes[u].id, Side.left)
  requires rights == collectSideChildren(nodes, nodes[u].id, Side.right)
  requires SeqAllDistinct(lo) && SeqAllDistinct(ro)
  requires forall x :: x in lo ==> 0 <= x < |nodes| && exists k :: 0 <= k < |lefts| && InSubtree(nodes, lefts[k], x)
  requires forall x :: x in ro ==> 0 <= x < |nodes| && exists k :: 0 <= k < |rights| && InSubtree(nodes, rights[k], x)
  ensures SeqAllDistinct((lo + [u]) + ro)
{
  var tr := (lo + [u]) + ro;
  forall i, j | 0 <= i < j < |tr|
    ensures tr[i] != tr[j]
  {
    SeqConcat3Index(lo, u, ro, i);
    SeqConcat3Index(lo, u, ro, j);
    if i < |lo| && j < |lo| {
      assert tr[i] == lo[i] && tr[j] == lo[j];
    } else if i > |lo| && j > |lo| {
      var ri := i - (|lo| + 1);
      var rj := j - (|lo| + 1);
      assert tr[i] == ro[ri] && tr[j] == ro[rj];
    } else if i < |lo| && j == |lo| {
      assert tr[i] == lo[i] && tr[i] in lo;
      var k1 :| 0 <= k1 < |lefts| && InSubtree(nodes, lefts[k1], tr[i]);
      DepthParentStrict(nodes, lefts[k1]);
      FindNodeUnique(nodes, u, nodes[u].id);
      AncestorDepthStrict(nodes, lefts[k1], tr[i], |nodes|);
    } else if i == |lo| && j > |lo| {
      assert tr[j] == ro[j - (|lo| + 1)] && tr[j] in ro;
      var k2 :| 0 <= k2 < |rights| && InSubtree(nodes, rights[k2], tr[j]);
      DepthParentStrict(nodes, rights[k2]);
      FindNodeUnique(nodes, u, nodes[u].id);
      AncestorDepthStrict(nodes, rights[k2], tr[j], |nodes|);
    } else {
      assert tr[i] == lo[i] && tr[i] in lo;
      assert tr[j] == ro[j - (|lo| + 1)] && tr[j] in ro;
      var k1 :| 0 <= k1 < |lefts| && InSubtree(nodes, lefts[k1], tr[i]);
      var k2 :| 0 <= k2 < |rights| && InSubtree(nodes, rights[k2], tr[j]);
      assert nodes[lefts[k1]].side == Side.left && nodes[rights[k2]].side == Side.right;
      if tr[i] == tr[j] {
        DistinctChildrenDisjointSubtrees(nodes, lefts[k1], rights[k2], tr[i]);
      }
    }
  }
}

lemma {:isolate_assertions} TraverseSubtreeExact(nodes: seq<FugueNode>, u: int, fuel: nat)
  requires isValidTree(nodes) && 0 <= u < |nodes|
  requires Depth(nodes, u) + fuel >= |nodes| + 1
  ensures var tr := traverseSubtree(nodes, u, fuel);
          SeqAllDistinct(tr) &&
          (forall x :: 0 <= x < |nodes| ==> (x in tr <==> InSubtree(nodes, u, x)))
  decreases fuel, 0
{
  assert fuel >= 1 by {
    ValidTreeReachesRoot(nodes, u);
    DepthWithFuelExact(nodes, u, |nodes|, |nodes|, |nodes|);
  }
  var lefts := collectSideChildren(nodes, nodes[u].id, Side.left);
  var rights := collectSideChildren(nodes, nodes[u].id, Side.right);
  TraverseChildrenExact(nodes, u, lefts, 0, fuel - 1);
  TraverseChildrenExact(nodes, u, rights, 0, fuel - 1);
  var lo := traverseChildren(nodes, lefts, 0, fuel - 1);
  var ro := traverseChildren(nodes, rights, 0, fuel - 1);
  var tr := (lo + [u]) + ro;
  assert tr == traverseSubtree(nodes, u, fuel);
  TraverseSubtreeDisjoint(nodes, u, lefts, rights, lo, ro);

  // Exact subtree membership
  forall x | 0 <= x < |nodes|
    ensures x in tr <==> InSubtree(nodes, u, x)
  {
    if x in tr {
      if x == u {
        assert InSubtree(nodes, u, u);
      } else if x in lo {
        var c :| c in lefts && InSubtree(nodes, c, x);
        FindNodeUnique(nodes, u, nodes[c].parent);
        assert IsAncestorIn(nodes, u, c, 1);
        IsAncestorMono(nodes, u, c, 1, |nodes|);
        AncestorTransitive(nodes, u, c, x);
      } else {
        assert x in ro;
        var c :| c in rights && InSubtree(nodes, c, x);
        FindNodeUnique(nodes, u, nodes[c].parent);
        assert IsAncestorIn(nodes, u, c, 1);
        IsAncestorMono(nodes, u, c, 1, |nodes|);
        AncestorTransitive(nodes, u, c, x);
      }
    }
    if InSubtree(nodes, u, x) {
      if x == u {
        assert tr[|lo|] == u;
      } else {
        AncestorDepthStrict(nodes, u, x, |nodes|);
        var c := ChildOnPath(nodes, u, x, Depth(nodes, x) - Depth(nodes, u));
        if nodes[c].side == Side.left {
          CollectSideChildrenComplete(nodes, nodes[u].id, Side.left, 1, c);
          assert c in lefts;
          assert x in lo;
        } else {
          CollectSideChildrenComplete(nodes, nodes[u].id, Side.right, 1, c);
          assert c in rights;
          assert x in ro;
        }
      }
    }
  }
}

lemma ChildOnPath(nodes: seq<FugueNode>, u: int, x: int, d: nat) returns (c: int)
  requires isValidTree(nodes) && 0 <= u < |nodes| && 0 <= x < |nodes|
  requires d >= 1 && IsAncestorIn(nodes, u, x, d) && x != u
  ensures 1 <= c < |nodes| && idEq(nodes[c].parent, nodes[u].id) && InSubtree(nodes, c, x)
  decreases d
{
  var p := findNodeIndex(nodes, nodes[x].parent);
  if p == u {
    c := x;
    assert InSubtree(nodes, x, x);
  } else {
    c := ChildOnPath(nodes, u, p, d - 1);
    IsAncestorMono(nodes, c, p, |nodes|, |nodes|);
    assert IsAncestorIn(nodes, p, x, 1);
    IsAncestorMono(nodes, p, x, 1, |nodes|);
    AncestorTransitive(nodes, c, p, x);
  }
}

lemma TraverseChildrenExact(nodes: seq<FugueNode>, parentIdx: int, children: seq<int>, pos: int, fuel: nat)
  requires isValidTree(nodes) && 0 <= parentIdx < |nodes|
  requires |children| <= |nodes| && 0 <= pos <= |children|
  requires forall k :: 0 <= k < |children| ==> 1 <= children[k] < |nodes| && idEq(nodes[children[k]].parent, nodes[parentIdx].id)
  requires forall a, b :: 0 <= a < b < |children| ==> children[a] < children[b]
  requires Depth(nodes, parentIdx) + fuel + 1 >= |nodes| + 1
  ensures var tr := traverseChildren(nodes, children, pos, fuel);
          SeqAllDistinct(tr) &&
          (forall x :: 0 <= x < |nodes| ==> (x in tr <==> exists k :: pos <= k < |children| && InSubtree(nodes, children[k], x)))
  decreases fuel, 1, |children| - pos
{
  if pos < |children| {
    var c := children[pos];
    FindNodeUnique(nodes, parentIdx, nodes[c].parent);
    DepthParentStrict(nodes, c);
    assert Depth(nodes, c) == 1 + Depth(nodes, parentIdx);
    TraverseSubtreeExact(nodes, c, fuel);
    TraverseChildrenExact(nodes, parentIdx, children, pos + 1, fuel);
    var head := traverseSubtree(nodes, c, fuel);
    var tail := traverseChildren(nodes, children, pos + 1, fuel);
    var tr := head + tail;
    forall i, j | 0 <= i < j < |tr|
      ensures tr[i] != tr[j]
    {
      if i < |head| && j >= |head| {
        assert tr[i] in head && tr[j] in tail;
        var k :| pos + 1 <= k < |children| && InSubtree(nodes, children[k], tr[j]);
        assert c < children[k];
        if tr[i] == tr[j] {
          DistinctChildrenDisjointSubtrees(nodes, c, children[k], tr[i]);
        }
      }
    }
  }
}

ghost function RangeSet(n: nat): set<int>
  ensures |RangeSet(n)| == n
  ensures forall x :: x in RangeSet(n) <==> 0 <= x < n
  decreases n
{
  if n == 0 then {} else RangeSet(n - 1) + {n - 1}
}

ghost function SeqToSet(s: seq<int>): set<int>
  ensures forall x :: x in SeqToSet(s) <==> x in s
  decreases |s|
{
  if |s| == 0 then {} else SeqToSet(s[..|s| - 1]) + {s[|s| - 1]}
}

lemma DistinctSeqCard(s: seq<int>)
  requires SeqAllDistinct(s)
  ensures |SeqToSet(s)| == |s|
  decreases |s|
{
  if |s| > 0 {
    DistinctSeqCard(s[..|s| - 1]);
    assert s[|s| - 1] !in s[..|s| - 1];
    assert s[|s| - 1] !in SeqToSet(s[..|s| - 1]);
  }
}

lemma DistinctSeqBoundedLen(s: seq<int>, bound: nat)
  requires SeqAllDistinct(s)
  requires forall i :: 0 <= i < |s| ==> 0 <= s[i] < bound
  requires forall x :: 0 <= x < bound ==> x in s
  ensures |s| == bound
{
  assert SeqToSet(s) == RangeSet(bound);
  DistinctSeqCard(s);
}

// Theorem 4: `traverseTree(nodes)` is an exact bijection on `0..|nodes|`!
lemma TraversalBijection(nodes: seq<FugueNode>)
  requires isValidTree(nodes)
  ensures var tr := traverseTree(nodes);
          |tr| == |nodes| &&
          SeqAllDistinct(tr) &&
          (forall x :: 0 <= x < |nodes| ==> x in tr)
{
  assert Depth(nodes, 0) == 0;
  TraverseSubtreeExact(nodes, 0, |nodes| + 1);
  var tr := traverseTree(nodes);
  forall x | 0 <= x < |nodes|
    ensures x in tr
  {
    ValidTreeReachesRoot(nodes, x);
    var d := RootDepthBound(nodes, x, |nodes|);
    IsAncestorMono(nodes, 0, x, d, |nodes|);
    assert InSubtree(nodes, 0, x);
  }
  DistinctSeqBoundedLen(tr, |nodes|);
}

// ── Theorem 5: Subtree Contiguity & Forward + Backward Non-Interleaving ─────

lemma {:isolate_assertions} SubtreeIsSubsliceLeftBranch(
  nodes: seq<FugueNode>, root: int, target: int, c: int,
  lefts: seq<int>, rights: seq<int>,
  loSeq: seq<int>, roSeq: seq<int>, tr: seq<int>,
  lo: int, hi: int, fuel: nat
)
  requires isValidTree(nodes) && 0 <= root < |nodes| && 0 <= target < |nodes| && 1 <= c < |nodes|
  requires fuel >= 1 && Depth(nodes, root) + fuel >= |nodes| + 1
  requires InSubtree(nodes, root, target) && target != root && InSubtree(nodes, c, target)
  requires idEq(nodes[c].parent, nodes[root].id) && nodes[c].side == Side.left
  requires lefts == collectSideChildren(nodes, nodes[root].id, Side.left)
  requires rights == collectSideChildren(nodes, nodes[root].id, Side.right)
  requires loSeq == traverseChildren(nodes, lefts, 0, fuel - 1)
  requires roSeq == traverseChildren(nodes, rights, 0, fuel - 1)
  requires tr == (loSeq + [root]) + roSeq
  requires 0 <= lo < hi <= |loSeq|
  requires forall k :: 0 <= k < |loSeq| ==> (lo <= k < hi <==> InSubtree(nodes, target, loSeq[k]))
  ensures 0 <= lo < hi <= |tr|
  ensures forall k :: 0 <= k < |tr| ==> (lo <= k < hi <==> InSubtree(nodes, target, tr[k]))
{
  AncestorDepthStrict(nodes, root, target, |nodes|);
  TraverseChildrenExact(nodes, root, rights, 0, fuel - 1);
  forall k | 0 <= k < |tr|
    ensures lo <= k < hi <==> InSubtree(nodes, target, tr[k])
  {
    SeqConcat3Index(loSeq, root, roSeq, k);
    if k < |loSeq| {
      assert tr[k] == loSeq[k];
    } else if k == |loSeq| {
      assert tr[k] == root;
      if InSubtree(nodes, target, root) {
        AncestorDepthStrict(nodes, target, root, |nodes|);
      }
      assert !InSubtree(nodes, target, tr[k]);
    } else {
      var j := k - (|loSeq| + 1);
      assert tr[k] == roSeq[j];
      assert tr[k] in roSeq;
      var rIdx :| 0 <= rIdx < |rights| && InSubtree(nodes, rights[rIdx], tr[k]);
      var rc := rights[rIdx];
      if InSubtree(nodes, target, tr[k]) {
        AncestorTransitive(nodes, c, target, tr[k]);
        DistinctChildrenDisjointSubtrees(nodes, c, rc, tr[k]);
      }
      assert !InSubtree(nodes, target, tr[k]);
    }
  }
}

lemma {:isolate_assertions} SubtreeIsSubsliceRightBranch(
  nodes: seq<FugueNode>, root: int, target: int, c: int,
  lefts: seq<int>, rights: seq<int>,
  loSeq: seq<int>, roSeq: seq<int>, tr: seq<int>,
  rLo: int, rHi: int, fuel: nat
)
  requires isValidTree(nodes) && 0 <= root < |nodes| && 0 <= target < |nodes| && 1 <= c < |nodes|
  requires fuel >= 1 && Depth(nodes, root) + fuel >= |nodes| + 1
  requires InSubtree(nodes, root, target) && target != root && InSubtree(nodes, c, target)
  requires idEq(nodes[c].parent, nodes[root].id) && nodes[c].side == Side.right
  requires lefts == collectSideChildren(nodes, nodes[root].id, Side.left)
  requires rights == collectSideChildren(nodes, nodes[root].id, Side.right)
  requires loSeq == traverseChildren(nodes, lefts, 0, fuel - 1)
  requires roSeq == traverseChildren(nodes, rights, 0, fuel - 1)
  requires tr == (loSeq + [root]) + roSeq
  requires 0 <= rLo < rHi <= |roSeq|
  requires forall j :: 0 <= j < |roSeq| ==> (rLo <= j < rHi <==> InSubtree(nodes, target, roSeq[j]))
  ensures var lo := |loSeq| + 1 + rLo;
          var hi := |loSeq| + 1 + rHi;
          0 <= lo < hi <= |tr| &&
          (forall k :: 0 <= k < |tr| ==> (lo <= k < hi <==> InSubtree(nodes, target, tr[k])))
{
  var lo := |loSeq| + 1 + rLo;
  var hi := |loSeq| + 1 + rHi;
  AncestorDepthStrict(nodes, root, target, |nodes|);
  TraverseChildrenExact(nodes, root, lefts, 0, fuel - 1);
  forall k | 0 <= k < |tr|
    ensures lo <= k < hi <==> InSubtree(nodes, target, tr[k])
  {
    SeqConcat3Index(loSeq, root, roSeq, k);
    if k < |loSeq| {
      assert tr[k] == loSeq[k];
      assert tr[k] in loSeq;
      var lIdx :| 0 <= lIdx < |lefts| && InSubtree(nodes, lefts[lIdx], tr[k]);
      var lc := lefts[lIdx];
      if InSubtree(nodes, target, tr[k]) {
        AncestorTransitive(nodes, c, target, tr[k]);
        DistinctChildrenDisjointSubtrees(nodes, c, lc, tr[k]);
      }
      assert !InSubtree(nodes, target, tr[k]);
    } else if k == |loSeq| {
      assert tr[k] == root;
      if InSubtree(nodes, target, root) {
        AncestorDepthStrict(nodes, target, root, |nodes|);
      }
      assert !InSubtree(nodes, target, tr[k]);
    } else {
      var j := k - (|loSeq| + 1);
      assert tr[k] == roSeq[j];
      assert (lo <= k < hi) <==> (rLo <= j < rHi);
    }
  }
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} {:fuel traverseSubtree, 0, 0} {:fuel traverseChildren, 0, 0} SubtreeIsSubslice(nodes: seq<FugueNode>, root: int, target: int, fuel: nat)
  returns (lo: int, hi: int)
  requires isValidTree(nodes) && 0 <= root < |nodes| && 0 <= target < |nodes|
  requires Depth(nodes, root) + fuel >= |nodes| + 1
  requires InSubtree(nodes, root, target)
  ensures var tr := traverseSubtree(nodes, root, fuel);
          0 <= lo < hi <= |tr| &&
          (forall k :: 0 <= k < |tr| ==> (lo <= k < hi <==> InSubtree(nodes, target, tr[k])))
  decreases fuel, 0
{
  TraverseSubtreeExact(nodes, root, fuel);
  var tr := traverseSubtree(nodes, root, fuel);
  if target == root {
    lo := 0;
    hi := |tr|;
    assert root in tr;
    return;
  }
  assert fuel >= 1 by {
    ValidTreeReachesRoot(nodes, root);
    DepthWithFuelExact(nodes, root, |nodes|, |nodes|, |nodes|);
  }
  var lefts := collectSideChildren(nodes, nodes[root].id, Side.left);
  var rights := collectSideChildren(nodes, nodes[root].id, Side.right);
  var loSeq := traverseChildren(nodes, lefts, 0, fuel - 1);
  var roSeq := traverseChildren(nodes, rights, 0, fuel - 1);
  TraverseSubtreeUnfoldStep(nodes, root, fuel);
  assert tr == (loSeq + [root]) + roSeq;

  AncestorDepthStrict(nodes, root, target, |nodes|);
  var c := ChildOnPath(nodes, root, target, Depth(nodes, target) - Depth(nodes, root));
  if nodes[c].side == Side.left {
    CollectSideChildrenComplete(nodes, nodes[root].id, Side.left, 1, c);
    var cPos :| 0 <= cPos < |lefts| && lefts[cPos] == c;
    lo, hi := SubtreeIsSubsliceInChildren(nodes, root, lefts, 0, cPos, target, fuel - 1);
    SubtreeIsSubsliceLeftBranch(nodes, root, target, c, lefts, rights, loSeq, roSeq, tr, lo, hi, fuel);
  } else {
    CollectSideChildrenComplete(nodes, nodes[root].id, Side.right, 1, c);
    var cPos :| 0 <= cPos < |rights| && rights[cPos] == c;
    var rLo, rHi := SubtreeIsSubsliceInChildren(nodes, root, rights, 0, cPos, target, fuel - 1);
    lo := |loSeq| + 1 + rLo;
    hi := |loSeq| + 1 + rHi;
    SubtreeIsSubsliceRightBranch(nodes, root, target, c, lefts, rights, loSeq, roSeq, tr, rLo, rHi, fuel);
  }
}

lemma {:isolate_assertions} SubtreeIsSubsliceInChildren(
  nodes: seq<FugueNode>, parentIdx: int, children: seq<int>,
  pos: int, cPos: int, target: int, fuel: nat
) returns (lo: int, hi: int)
  requires isValidTree(nodes) && 0 <= parentIdx < |nodes| && 0 <= target < |nodes|
  requires |children| <= |nodes| && 0 <= pos <= cPos < |children|
  requires forall k :: 0 <= k < |children| ==> 1 <= children[k] < |nodes| && idEq(nodes[children[k]].parent, nodes[parentIdx].id)
  requires forall a, b :: 0 <= a < b < |children| ==> children[a] < children[b]
  requires Depth(nodes, parentIdx) + fuel + 1 >= |nodes| + 1
  requires InSubtree(nodes, children[cPos], target)
  ensures var tr := traverseChildren(nodes, children, pos, fuel);
          0 <= lo < hi <= |tr| &&
          (forall k :: 0 <= k < |tr| ==> (lo <= k < hi <==> InSubtree(nodes, target, tr[k])))
  decreases fuel, 1, |children| - pos
{
  var c := children[pos];
  FindNodeUnique(nodes, parentIdx, nodes[c].parent);
  DepthParentStrict(nodes, c);
  TraverseSubtreeExact(nodes, c, fuel);
  TraverseChildrenExact(nodes, parentIdx, children, pos + 1, fuel);
  var head := traverseSubtree(nodes, c, fuel);
  var tail := traverseChildren(nodes, children, pos + 1, fuel);
  var tr := head + tail;
  if pos == cPos {
    lo, hi := SubtreeIsSubslice(nodes, c, target, fuel);
    forall k | 0 <= k < |tr|
      ensures lo <= k < hi <==> InSubtree(nodes, target, tr[k])
    {
      if k < |head| {
        assert tr[k] == head[k];
      } else {
        assert tr[k] in tail;
        var j :| pos + 1 <= j < |children| && InSubtree(nodes, children[j], tr[k]);
        if InSubtree(nodes, target, tr[k]) {
          AncestorTransitive(nodes, c, target, tr[k]);
          DistinctChildrenDisjointSubtrees(nodes, c, children[j], tr[k]);
        }
      }
    }
  } else {
    var tLo, tHi := SubtreeIsSubsliceInChildren(nodes, parentIdx, children, pos + 1, cPos, target, fuel);
    lo := |head| + tLo;
    hi := |head| + tHi;
    forall k | 0 <= k < |tr|
      ensures lo <= k < hi <==> InSubtree(nodes, target, tr[k])
    {
      if k < |head| {
        assert tr[k] in head;
        assert InSubtree(nodes, c, tr[k]);
        if InSubtree(nodes, target, tr[k]) {
          AncestorTransitive(nodes, children[cPos], target, tr[k]);
          DistinctChildrenDisjointSubtrees(nodes, c, children[cPos], tr[k]);
        }
      } else {
        assert tr[k] == tail[k - |head|];
      }
    }
  }
}

// Theorem 5a: Every subtree occupies ONE single contiguous interval in `traverseTree(nodes)`!
lemma SubtreeContiguity(nodes: seq<FugueNode>, u: int) returns (lo: int, hi: int)
  requires isValidTree(nodes) && 0 <= u < |nodes|
  ensures var tr := traverseTree(nodes);
          0 <= lo < hi <= |tr| &&
          (forall k :: 0 <= k < |tr| ==> (lo <= k < hi <==> InSubtree(nodes, u, tr[k])))
{
  ValidTreeReachesRoot(nodes, u);
  var d := RootDepthBound(nodes, u, |nodes|);
  IsAncestorMono(nodes, 0, u, d, |nodes|);
  assert InSubtree(nodes, 0, u);
  lo, hi := SubtreeIsSubslice(nodes, 0, u, |nodes| + 1);
}

// Theorem 5b: Fugue Forward AND Backward Non-Interleaving!
// Any two concurrent edits rooted at distinct sibling nodes `u != v` of ANY origin
// (whether typed forward as right-spine chains OR backward as left-spine chains!)
// NEVER interleave in `traverseTree(nodes)`!
lemma FugueNonInterleaving(
  nodes: seq<FugueNode>, u: int, v: int,
  iA1: int, iB: int, iA2: int
)
  requires isValidTree(nodes)
  requires 1 <= u < |nodes| && 1 <= v < |nodes| && u != v
  requires idEq(nodes[u].parent, nodes[v].parent)
  requires var tr := traverseTree(nodes);
           0 <= iA1 < iB < iA2 < |tr| &&
           InSubtree(nodes, u, tr[iA1]) &&
           InSubtree(nodes, u, tr[iA2]) &&
           InSubtree(nodes, v, tr[iB])
  ensures false
{
  var lo, hi := SubtreeContiguity(nodes, u);
  var tr := traverseTree(nodes);
  assert lo <= iA1 < hi && lo <= iA2 < hi;
  assert lo <= iB < hi;
  assert InSubtree(nodes, u, tr[iB]);
  DistinctChildrenDisjointSubtrees(nodes, u, v, tr[iB]);
}

// ── 6. Theorem 6: Visible-Index <-> CRDT-ID Bijection ───────────────────────

lemma {:isolate_assertions} FilterVisibleDistinct(nodes: seq<FugueNode>, order: seq<int>, idx: int)
  requires isValidTree(nodes)
  requires forall k :: 0 <= k < |order| ==> 0 <= order[k] < |nodes|
  requires 0 <= idx <= |order|
  requires SeqAllDistinct(order)
  ensures var vis := filterVisibleFrom(nodes, order, idx);
          SeqAllDistinct(vis) &&
          (forall x :: x in vis <==> (exists k :: idx <= k < |order| && order[k] == x && !nodes[x].deleted))
  decreases |order| - idx
{
  if idx < |order| {
    FilterVisibleDistinct(nodes, order, idx + 1);
    var rest := filterVisibleFrom(nodes, order, idx + 1);
    var vis := filterVisibleFrom(nodes, order, idx);
    var o := order[idx];
    if !nodes[o].deleted {
      assert o !in rest;
      assert vis == [o] + rest;
    } else {
      assert vis == rest;
    }
    forall x
      ensures x in vis <==> (exists k :: idx <= k < |order| && order[k] == x && !nodes[x].deleted)
    {
      if x in vis {
        if x == o && !nodes[o].deleted {
          assert order[idx] == x;
        } else {
          assert x in rest;
          var k :| idx + 1 <= k < |order| && order[k] == x && !nodes[x].deleted;
          assert idx <= k < |order| && order[k] == x;
        }
      }
      if exists k :: idx <= k < |order| && order[k] == x && !nodes[x].deleted {
        var k :| idx <= k < |order| && order[k] == x && !nodes[x].deleted;
        if k > idx { assert x in rest; }
      }
    }
  }
}

lemma FindInOrderExact(nodes: seq<FugueNode>, order: seq<int>, target: FugueId, idx: int, hit: int)
  requires isValidTree(nodes)
  requires forall k :: 0 <= k < |order| ==> 0 <= order[k] < |nodes|
  requires SeqAllDistinct(order)
  requires 0 <= idx <= hit < |order|
  requires idEq(nodes[order[hit]].id, target)
  ensures findInOrderFrom(nodes, order, target, idx) == hit
  decreases hit - idx
{
  if idx < hit {
    assert order[idx] != order[hit];
    if idEq(nodes[order[idx]].id, target) {
      FindNodeUnique(nodes, order[idx], target);
      FindNodeUnique(nodes, order[hit], target);
      assert false;
    }
    FindInOrderExact(nodes, order, target, idx + 1, hit);
  }
}

lemma VisibleIndexBijection(nodes: seq<FugueNode>)
  requires isValidTree(nodes)
  ensures forall k: int :: 0 <= k < visibleCount(nodes) ==>
            visibleIndexOf(nodes, nodeAtVisibleIndex(nodes, k)) == k
  ensures forall idx: int :: 0 <= idx < |nodes| && !nodes[idx].deleted ==>
            var k := visibleIndexOf(nodes, nodes[idx].id);
            0 <= k < visibleCount(nodes) && idEq(nodeAtVisibleIndex(nodes, k), nodes[idx].id)
{
  TraversalBijection(nodes);
  var tr := traverseTree(nodes);
  FilterVisibleDistinct(nodes, tr, 0);
  var vis := visibleOrder(nodes);
  forall k: int | 0 <= k < visibleCount(nodes)
    ensures visibleIndexOf(nodes, nodeAtVisibleIndex(nodes, k)) == k
  {
    FindInOrderExact(nodes, vis, nodes[vis[k]].id, 0, k);
  }
  forall idx: int | 0 <= idx < |nodes| && !nodes[idx].deleted
    ensures var k := visibleIndexOf(nodes, nodes[idx].id);
            0 <= k < visibleCount(nodes) && idEq(nodeAtVisibleIndex(nodes, k), nodes[idx].id)
  {
    assert idx in tr;
    var p :| 0 <= p < |tr| && tr[p] == idx;
    assert idx in vis;
    var k :| 0 <= k < |vis| && vis[k] == idx;
    FindInOrderExact(nodes, vis, nodes[idx].id, 0, k);
  }
}

// ── 7. Theorem 7: Anchor Round-Trip (`createAnchor` <-> `resolveAnchor`) ────

lemma CountVisibleBeforeAtHit(
  nodes: seq<FugueNode>, order: seq<int>, target: FugueId,
  bias: AnchorBias, idx: int, hit: int
)
  requires isValidTree(nodes)
  requires forall k :: 0 <= k < |order| ==> 0 <= order[k] < |nodes|
  requires SeqAllDistinct(order)
  requires 0 <= idx <= hit < |order|
  requires idEq(nodes[order[hit]].id, target)
  ensures var visBefore := |filterVisibleFrom(nodes, order[..hit], idx)|;
          countVisibleBefore(nodes, order, target, bias, idx) ==
            visBefore + (if bias.right? && !nodes[order[hit]].deleted then 1 else 0)
  decreases hit - idx
{
  if idx == hit {
    assert order[..hit] == order[..idx];
  } else {
    assert order[idx] != order[hit];
    if idEq(nodes[order[idx]].id, target) {
      FindNodeUnique(nodes, order[idx], target);
      FindNodeUnique(nodes, order[hit], target);
      assert false;
    }
    CountVisibleBeforeAtHit(nodes, order, target, bias, idx + 1, hit);
    assert order[..hit][idx] == order[idx];
  }
}

lemma FilterVisiblePrefixIndex(
  nodes: seq<FugueNode>, order: seq<int>, idx: int, k: int
) returns (hit: int)
  requires isValidTree(nodes)
  requires forall p :: 0 <= p < |order| ==> 0 <= order[p] < |nodes|
  requires 0 <= idx <= |order|
  requires 0 <= k < |filterVisibleFrom(nodes, order, idx)|
  ensures idx <= hit < |order|
  ensures order[hit] == filterVisibleFrom(nodes, order, idx)[k]
  ensures !nodes[order[hit]].deleted
  ensures |filterVisibleFrom(nodes, order[..hit], idx)| == k
  decreases |order| - idx
{
  if !nodes[order[idx]].deleted {
    if k == 0 {
      hit := idx;
    } else {
      hit := FilterVisiblePrefixIndex(nodes, order, idx + 1, k - 1);
      assert order[..hit][idx] == order[idx];
    }
  } else {
    hit := FilterVisiblePrefixIndex(nodes, order, idx + 1, k);
    assert order[..hit][idx] == order[idx];
  }
}

lemma CreateResolveAnchorRoundTrip(nodes: seq<FugueNode>, visIdx: int, bias: AnchorBias)
  requires isValidTree(nodes)
  requires 0 <= visIdx <= visibleCount(nodes)
  ensures var a := createAnchor(nodes, visIdx, bias);
          resolveAnchor(nodes, a.id, a.bias) == visIdx
{
  TraversalBijection(nodes);
  var tr := traverseTree(nodes);
  var vis := visibleOrder(nodes);
  var a := createAnchor(nodes, visIdx, bias);

  var lefts := collectSideChildren(nodes, nodes[0].id, Side.left);
  assert lefts == [] by {
    if |lefts| > 0 {
      var k := lefts[0];
      NoLeftRootChildrenElim(nodes, 0, k);
      assert 1 <= k < |nodes| && isRootId(nodes[k].parent) && nodes[k].side.left?;
    }
  }
  assert traverseChildren(nodes, lefts, 0, |nodes|) == [];
  assert tr[0] == 0;

  if |vis| == 0 {
    assert visIdx == 0;
    assert a == CursorAnchor(FugueId(0, 0), AnchorBias.right);
    CountVisibleBeforeAtHit(nodes, tr, a.id, a.bias, 0, 0);
  } else if bias.right? {
    if visIdx == 0 {
      assert a == CursorAnchor(FugueId(0, 0), AnchorBias.right);
      CountVisibleBeforeAtHit(nodes, tr, a.id, a.bias, 0, 0);
    } else {
      var hit := FilterVisiblePrefixIndex(nodes, tr, 0, visIdx - 1);
      assert a == CursorAnchor(nodes[vis[visIdx - 1]].id, AnchorBias.right);
      CountVisibleBeforeAtHit(nodes, tr, a.id, a.bias, 0, hit);
    }
  } else {
    if visIdx < |vis| {
      var hit := FilterVisiblePrefixIndex(nodes, tr, 0, visIdx);
      assert a == CursorAnchor(nodes[vis[visIdx]].id, AnchorBias.left);
      CountVisibleBeforeAtHit(nodes, tr, a.id, a.bias, 0, hit);
    } else {
      var hit := FilterVisiblePrefixIndex(nodes, tr, 0, |vis| - 1);
      assert a == CursorAnchor(nodes[vis[|vis| - 1]].id, AnchorBias.right);
      CountVisibleBeforeAtHit(nodes, tr, a.id, a.bias, 0, hit);
    }
  }
}

// ── 8. Theorem 8: Undo / Redo Stack ID-Remapping Soundness ──────────────────

lemma RemapStackEliminatesStaleIds(
  stack: seq<UndoEntry>, oldIds: seq<FugueId>, newIds: seq<FugueId>
)
  requires |oldIds| == |newIds|
  requires forall a, b :: 0 <= a < |oldIds| && 0 <= b < |newIds| ==> !idEq(oldIds[a], newIds[b])
  ensures forall i :: 0 <= i < |stack| ==>
            (forall m :: 0 <= m < |oldIds| ==> !idEq(remapId(stack[i].anchor.id, oldIds, newIds), oldIds[m])) &&
            (forall j, m :: 0 <= j < |stack[i].ids| && 0 <= m < |oldIds| ==>
              !idEq(remapId(stack[i].ids[j], oldIds, newIds), oldIds[m]))
{
  forall i | 0 <= i < |stack|
    ensures (forall m :: 0 <= m < |oldIds| ==> !idEq(remapId(stack[i].anchor.id, oldIds, newIds), oldIds[m])) &&
            (forall j, m :: 0 <= j < |stack[i].ids| && 0 <= m < |oldIds| ==>
              !idEq(remapId(stack[i].ids[j], oldIds, newIds), oldIds[m]))
  {
    forall m | 0 <= m < |oldIds|
      ensures !idEq(remapId(stack[i].anchor.id, oldIds, newIds), oldIds[m])
    {
      var k := findIdInListFrom(oldIds, stack[i].anchor.id, 0);
      if k >= 0 {
        assert remapId(stack[i].anchor.id, oldIds, newIds) == newIds[k];
      } else {
        assert !idEq(oldIds[m], stack[i].anchor.id);
      }
    }
    forall j, m | 0 <= j < |stack[i].ids| && 0 <= m < |oldIds|
      ensures !idEq(remapId(stack[i].ids[j], oldIds, newIds), oldIds[m])
    {
      var k := findIdInListFrom(oldIds, stack[i].ids[j], 0);
      if k >= 0 {
        assert remapId(stack[i].ids[j], oldIds, newIds) == newIds[k];
      } else {
        assert !idEq(oldIds[m], stack[i].ids[j]);
      }
    }
  }
}

// ── 9. Theorem 9: `planInsert` Keeps Sequential Forward & Backward Runs in One Subtree ──

lemma CollectSideChildrenEmptyIfNoParent(
  nodes: seq<FugueNode>, parentId: FugueId, side: Side, idx: int
)
  requires isValidTree(nodes)
  requires 1 <= idx <= |nodes|
  requires forall k :: idx <= k < |nodes| ==> !idEq(nodes[k].parent, parentId)
  ensures collectSideChildrenFrom(nodes, parentId, side, idx) == []
  decreases |nodes| - idx
{
  if idx < |nodes| {
    CollectSideChildrenEmptyIfNoParent(nodes, parentId, side, idx + 1);
  }
}

lemma NewNodeHasNoChildren(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0
  requires findNodeIndex(nodes, id) < 0
  ensures var res := integrateInsert(nodes, id, parent, side, value);
          isValidTree(res) &&
          collectSideChildren(res, id, Side.left) == [] &&
          collectSideChildren(res, id, Side.right) == []
{
  integrateInsert_ensures(nodes, id, parent, side, value);
  var res := integrateInsert(nodes, id, parent, side, value);
  var pos := findInsertPos(nodes, id);
  assert res == (nodes[0..pos] + [FugueNode(id, parent, side, value, false)]) + nodes[pos..];
  forall k | 1 <= k < |res|
    ensures !idEq(res[k].parent, id)
  {
    if k == pos {
      assert idEq(res[k].parent, parent);
      if idEq(parent, id) {
        assert findNodeIndex(nodes, id) >= 0;
      }
    } else {
      var orig := if k < pos then k else k - 1;
      assert res[k] == nodes[orig];
      if idEq(nodes[orig].parent, id) {
        assert findNodeIndex(nodes, nodes[orig].parent) >= 0;
        var hit := findNodeIndex(nodes, nodes[orig].parent);
        FindNodeUnique(nodes, hit, id);
      }
    }
  }
  CollectSideChildrenEmptyIfNoParent(res, id, Side.left, 1);
  CollectSideChildrenEmptyIfNoParent(res, id, Side.right, 1);
}

/**
 * Forward run contiguity: immediately after inserting a fresh character `id1`,
 * typing the next character immediately after it (`visPos + 1`) ALWAYS attaches
 * as a `right` child of `id1` — keeping the entire typed word inside `id1`'s
 * single subtree (which `FugueNonInterleaving` proves cannot interleave with
 * any concurrent sibling run).
 */
lemma PlanInsertAfterFreshNode(
  nodes: seq<FugueNode>, id1: FugueId, parent1: FugueId, side1: Side, v1: string,
  visPos: int
)
  requires isValidTree(nodes) && isValidNodeId(id1)
  requires !(isRootId(parent1) && side1.left?)
  requires findNodeIndex(nodes, parent1) >= 0 && findNodeIndex(nodes, id1) < 0
  requires var nodes1 := integrateInsert(nodes, id1, parent1, side1, v1);
           isValidTree(nodes1) &&
           0 <= visPos < visibleCount(nodes1) &&
           idEq(nodeAtVisibleIndex(nodes1, visPos), id1)
  ensures var nodes1 := integrateInsert(nodes, id1, parent1, side1, v1);
          planInsert(nodes1, visPos + 1) == InsertPlan(id1, Side.right)
{
  NewNodeHasNoChildren(nodes, id1, parent1, side1, v1);
  var nodes1 := integrateInsert(nodes, id1, parent1, side1, v1);
  var vis := visibleOrder(nodes1);
  assert nodes1[vis[visPos]].id == id1;
  assert collectSideChildren(nodes1, id1, Side.right) == [];
}

// ═══════════════════════════════════════════════════════════════════════════
// ── 10. Strong List Specification & Backward-Prepending Non-Interleaving ──
//
// Proves the remaining standard list-CRDT & Fugue theorems (Attiya et al.
// PODC 2016; Weidner & Kleppmann 2023) unconditionally in Dafny (0 axioms):
//   - Theorem 10: TraverseAfterDelete & RenderAfterDelete
//   - Theorem 11: TraverseAfterInsert & InsertPreservesRelativeOrder
//   - Theorem 12: PlanInsertExactPlacement
//   - Theorem 13: PlanInsertBeforeFreshNode (backward-prepending contiguity)
// ═══════════════════════════════════════════════════════════════════════════

// ── 10a. Exact Delete Semantics ─────────────────────────────────────────────

lemma CollectSideChildrenAfterDeleteFrom(
  nodes: seq<FugueNode>, target: FugueId, parentId: FugueId, side: Side, idx: int
)
  requires isValidTree(nodes) && isValidNodeId(target) && findNodeIndex(nodes, target) >= 0
  requires 1 <= idx <= |nodes|
  ensures var nodes' := integrateDelete(nodes, target);
          isValidTree(nodes') &&
          collectSideChildrenFrom(nodes', parentId, side, idx) ==
            collectSideChildrenFrom(nodes, parentId, side, idx)
  decreases |nodes| - idx
{
  integrateDelete_ensures(nodes, target);
  if idx < |nodes| {
    CollectSideChildrenAfterDeleteFrom(nodes, target, parentId, side, idx + 1);
  }
}

lemma TraverseSubtreeZero(nodes: seq<FugueNode>, u: int)
  requires isValidTree(nodes) && 0 <= u < |nodes|
  ensures traverseSubtree(nodes, u, 0) == []
{}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} {:fuel traverseSubtree, 0, 0} {:fuel traverseChildren, 0, 0} {:fuel collectSideChildrenFrom, 0, 0} TraverseSubtreeAfterDelete(
  nodes: seq<FugueNode>, target: FugueId, u: int, fuel: nat
)
  requires isValidTree(nodes) && isValidNodeId(target) && findNodeIndex(nodes, target) >= 0
  requires 0 <= u < |nodes|
  ensures var nodes' := integrateDelete(nodes, target);
          isValidTree(nodes') &&
          traverseSubtree(nodes', u, fuel) == traverseSubtree(nodes, u, fuel)
  decreases fuel, 0
{
  IntegrateDeletePreservesFields(nodes, target);
  var nodes' := integrateDelete(nodes, target);
  if fuel == 0 {
    TraverseSubtreeZero(nodes, u);
    TraverseSubtreeZero(nodes', u);
  } else {
    TraverseSubtreeUnfoldStep(nodes, u, fuel);
    TraverseSubtreeUnfoldStep(nodes', u, fuel);
    CollectSideChildrenAfterDeleteFrom(nodes, target, nodes[u].id, Side.left, 1);
    CollectSideChildrenAfterDeleteFrom(nodes, target, nodes[u].id, Side.right, 1);
    var lefts := collectSideChildren(nodes, nodes[u].id, Side.left);
    var rights := collectSideChildren(nodes, nodes[u].id, Side.right);
    TraverseChildrenAfterDelete(nodes, target, lefts, 0, fuel - 1);
    TraverseChildrenAfterDelete(nodes, target, rights, 0, fuel - 1);
  }
}

lemma TraverseChildrenAfterDelete(
  nodes: seq<FugueNode>, target: FugueId, children: seq<int>, pos: int, fuel: nat
)
  requires isValidTree(nodes) && isValidNodeId(target) && findNodeIndex(nodes, target) >= 0
  requires |children| <= |nodes| && 0 <= pos <= |children|
  requires forall k :: 0 <= k < |children| ==> 0 <= children[k] < |nodes|
  ensures var nodes' := integrateDelete(nodes, target);
          isValidTree(nodes') &&
          traverseChildren(nodes', children, pos, fuel) ==
            traverseChildren(nodes, children, pos, fuel)
  decreases fuel, 1, |children| - pos
{
  integrateDelete_ensures(nodes, target);
  if pos < |children| {
    TraverseSubtreeAfterDelete(nodes, target, children[pos], fuel);
    TraverseChildrenAfterDelete(nodes, target, children, pos + 1, fuel);
  }
}

lemma TraverseAfterDelete(nodes: seq<FugueNode>, target: FugueId)
  requires isValidTree(nodes) && isValidNodeId(target) && findNodeIndex(nodes, target) >= 0
  ensures var nodes' := integrateDelete(nodes, target);
          isValidTree(nodes') &&
          traverseTree(nodes') == traverseTree(nodes)
{
  TraverseSubtreeAfterDelete(nodes, target, 0, |nodes| + 1);
}

lemma FilterVisibleConcat(nodes: seq<FugueNode>, a: seq<int>, b: seq<int>, idx: int)
  requires isValidTree(nodes)
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |nodes|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |nodes|
  requires 0 <= idx <= |a|
  ensures filterVisibleFrom(nodes, a + b, idx) ==
            filterVisibleFrom(nodes, a, idx) + filterVisibleFrom(nodes, b, 0)
  decreases |a| - idx
{
  if idx == |a| {
    assert (a + b)[idx..] == b;
    FilterVisibleSliceShift(nodes, a + b, b, idx, 0);
  } else {
    FilterVisibleConcat(nodes, a, b, idx + 1);
  }
}

lemma FilterVisibleSliceShift(
  nodes: seq<FugueNode>, s1: seq<int>, s2: seq<int>, i1: int, i2: int
)
  requires isValidTree(nodes)
  requires forall k :: 0 <= k < |s1| ==> 0 <= s1[k] < |nodes|
  requires forall k :: 0 <= k < |s2| ==> 0 <= s2[k] < |nodes|
  requires 0 <= i1 <= |s1| && 0 <= i2 <= |s2|
  requires s1[i1..] == s2[i2..]
  ensures filterVisibleFrom(nodes, s1, i1) == filterVisibleFrom(nodes, s2, i2)
  decreases |s1| - i1
{
  if i1 < |s1| {
    assert s1[i1] == s2[i2];
    assert s1[i1 + 1..] == s2[i2 + 1..];
    FilterVisibleSliceShift(nodes, s1, s2, i1 + 1, i2 + 1);
  }
}

lemma RenderFromOrderSliceShift(
  nodes: seq<FugueNode>, s1: seq<int>, s2: seq<int>, i1: int, i2: int
)
  requires isValidTree(nodes)
  requires forall k :: 0 <= k < |s1| ==> 0 <= s1[k] < |nodes|
  requires forall k :: 0 <= k < |s2| ==> 0 <= s2[k] < |nodes|
  requires 0 <= i1 <= |s1| && 0 <= i2 <= |s2|
  requires s1[i1..] == s2[i2..]
  ensures renderFromOrder(nodes, s1, i1) == renderFromOrder(nodes, s2, i2)
  decreases |s1| - i1
{
  if i1 < |s1| {
    assert s1[i1] == s2[i2];
    assert s1[i1 + 1..] == s2[i2 + 1..];
    RenderFromOrderSliceShift(nodes, s1, s2, i1 + 1, i2 + 1);
  }
}

lemma RenderFromOrderConcat(nodes: seq<FugueNode>, a: seq<int>, b: seq<int>, idx: int)
  requires isValidTree(nodes)
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |nodes|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |nodes|
  requires 0 <= idx <= |a|
  ensures renderFromOrder(nodes, a + b, idx) ==
            renderFromOrder(nodes, a, idx) + renderFromOrder(nodes, b, 0)
  decreases |a| - idx
{
  if idx == |a| {
    assert (a + b)[idx..] == b;
    RenderFromOrderSliceShift(nodes, a + b, b, idx, 0);
  } else {
    RenderFromOrderConcat(nodes, a, b, idx + 1);
  }
}

lemma RenderFromOrderSameValues(
  n1: seq<FugueNode>, n2: seq<FugueNode>, s: seq<int>, idx: int
)
  requires isValidTree(n1) && isValidTree(n2) && |n1| == |n2|
  requires forall k :: 0 <= k < |n1| ==> n1[k].value == n2[k].value
  requires forall k :: 0 <= k < |s| ==> 0 <= s[k] < |n1|
  requires 0 <= idx <= |s|
  ensures renderFromOrder(n1, s, idx) == renderFromOrder(n2, s, idx)
  decreases |s| - idx
{
  if idx < |s| {
    RenderFromOrderSameValues(n1, n2, s, idx + 1);
  }
}

lemma FilterVisibleAfterDeletePrefix(
  nodes: seq<FugueNode>, target: FugueId, order: seq<int>, idx: int
)
  requires isValidTree(nodes) && isValidNodeId(target) && findNodeIndex(nodes, target) >= 0
  requires forall k :: 0 <= k < |order| ==> 0 <= order[k] < |nodes|
  requires 0 <= idx <= |order|
  requires forall k :: idx <= k < |order| ==> order[k] != findNodeIndex(nodes, target)
  ensures var nodes' := integrateDelete(nodes, target);
          isValidTree(nodes') &&
          filterVisibleFrom(nodes', order, idx) == filterVisibleFrom(nodes, order, idx)
  decreases |order| - idx
{
  integrateDelete_ensures(nodes, target);
  if idx < |order| {
    FilterVisibleAfterDeletePrefix(nodes, target, order, idx + 1);
  }
}

/**
 * Theorem 10 (Strong List Specification — Exact Delete Semantics):
 * Deleting the character at visible index `visIdx` leaves `traverseTree` unchanged,
 * removes ONLY that element from `visibleOrder`, and splices its value out of `renderText`.
 */
lemma {:isolate_assertions} RenderAfterDelete(nodes: seq<FugueNode>, visIdx: int)
  requires isValidTree(nodes)
  requires 0 <= visIdx < visibleCount(nodes)
  requires isValidNodeId(nodeAtVisibleIndex(nodes, visIdx))
  ensures var vis := visibleOrder(nodes);
          var target := nodeAtVisibleIndex(nodes, visIdx);
          var nodes' := integrateDelete(nodes, target);
          isValidTree(nodes') &&
          traverseTree(nodes') == traverseTree(nodes) &&
          visibleOrder(nodes') == vis[..visIdx] + vis[visIdx + 1..] &&
          visibleCount(nodes') == visibleCount(nodes) - 1 &&
          renderText(nodes') ==
            renderFromOrder(nodes, vis[..visIdx], 0) + renderFromOrder(nodes, vis[visIdx + 1..], 0)
{
  TraversalBijection(nodes);
  var tr := traverseTree(nodes);
  var vis := visibleOrder(nodes);
  var target := nodeAtVisibleIndex(nodes, visIdx);
  var targetIdx := vis[visIdx];
  assert 0 <= targetIdx < |nodes| && !nodes[targetIdx].deleted;
  FindNodeUnique(nodes, targetIdx, target);
  assert findNodeIndex(nodes, target) == targetIdx;

  TraverseAfterDelete(nodes, target);
  integrateDelete_ensures(nodes, target);
  var nodes' := integrateDelete(nodes, target);
  assert nodes'[targetIdx].deleted;
  var hit := FilterVisiblePrefixIndex(nodes, tr, 0, visIdx);
  assert tr[hit] == targetIdx;

  // Split tr == tr[..hit] + [targetIdx] + tr[hit + 1..]
  var pre := tr[..hit];
  var suf := tr[hit + 1..];
  assert tr == pre + ([targetIdx] + suf);
  FilterVisibleConcat(nodes, pre, [targetIdx] + suf, 0);
  FilterVisibleConcat(nodes', pre, [targetIdx] + suf, 0);

  forall k | 0 <= k < |pre| ensures pre[k] != targetIdx {
    assert pre[k] == tr[k] && k != hit;
  }
  forall k | 0 <= k < |suf| ensures suf[k] != targetIdx {
    assert suf[k] == tr[hit + 1 + k] && hit + 1 + k != hit;
  }
  FilterVisibleAfterDeletePrefix(nodes, target, pre, 0);
  FilterVisibleAfterDeletePrefix(nodes, target, suf, 0);

  FilterVisibleConcat(nodes, [targetIdx], suf, 0);
  FilterVisibleConcat(nodes', [targetIdx], suf, 0);
  assert filterVisibleFrom(nodes, [targetIdx], 0) == [targetIdx];
  assert filterVisibleFrom(nodes', [targetIdx], 0) == [];

  var visPre := filterVisibleFrom(nodes, pre, 0);
  var visSuf := filterVisibleFrom(nodes, suf, 0);
  assert vis == visPre + ([targetIdx] + visSuf);
  assert |visPre| == visIdx;
  assert vis[..visIdx] == visPre;
  assert vis[visIdx + 1..] == visSuf;
  assert visibleOrder(nodes') == visPre + visSuf;

  RenderFromOrderSameValues(nodes', nodes, visPre + visSuf, 0);
  RenderFromOrderConcat(nodes, visPre, visSuf, 0);
}

// ── 10b. Master Insert-Splice Lemma & Relative Order Preservation ───────────

ghost function ShiftIdx(i: int, pos: int): int {
  if i < pos then i else i + 1
}

ghost function ShiftSeq(s: seq<int>, pos: int): seq<int> {
  seq(|s|, k requires 0 <= k < |s| => ShiftIdx(s[k], pos))
}

lemma ShiftSeqConcat(a: seq<int>, b: seq<int>, pos: int)
  ensures ShiftSeq(a + b, pos) == ShiftSeq(a, pos) + ShiftSeq(b, pos)
{
}

lemma SeqSplicePair<T>(a: seq<T>, b: seq<T>, x: T)
  ensures var full := a + b;
          (a + [x]) + b == full[..|a|] + [x] + full[|a|..]
{
  var full := a + b;
  assert full[..|a|] == a;
  assert full[|a|..] == b;
}

lemma SeqSpliceConcat<T>(a: seq<T>, b: seq<T>, c: seq<T>, x: T, k: int)
  requires 0 <= k <= |b|
  ensures var full := (a + b) + c;
          (a + ((b[..k] + [x]) + b[k..])) + c ==
            (full[..|a| + k] + [x]) + full[|a| + k..]
{
  var full := (a + b) + c;
  assert full[..|a| + k] == a + b[..k];
  assert full[|a| + k..] == b[k..] + c;
}

lemma InsertPosPositive(nodes: seq<FugueNode>, id: FugueId)
  requires isValidTree(nodes) && isValidNodeId(id) && findNodeIndex(nodes, id) < 0
  ensures 1 <= findInsertPos(nodes, id) <= |nodes|
{
  assert isRootId(nodes[0].id);
  assert idLess(nodes[0].id, id);
}

lemma InsertIndexMap(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string, x: int
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= x < |nodes|
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          1 <= pos <= |nodes| &&
          0 <= ShiftIdx(x, pos) < |nodes'| &&
          ShiftIdx(x, pos) != pos &&
          nodes'[ShiftIdx(x, pos)] == nodes[x] &&
          findNodeIndex(nodes', nodes[x].id) == ShiftIdx(x, pos)
{
  integrateInsert_ensures(nodes, id, parent, side, value);
  InsertPosPositive(nodes, id);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  assert nodes'[ShiftIdx(x, pos)] == nodes[x];
  FindNodeUnique(nodes', ShiftIdx(x, pos), nodes[x].id);
}

lemma InsertDepthPreserved(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string, x: int, s: nat
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= x < |nodes| && reachesRoot(nodes, x, s)
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          Depth(nodes', ShiftIdx(x, pos)) == Depth(nodes, x)
  decreases s
{
  integrateInsert_ensures(nodes, id, parent, side, value);
  InsertIndexMap(nodes, id, parent, side, value, x);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  if x == 0 {
    assert ShiftIdx(0, pos) == 0;
  } else {
    var p := findNodeIndex(nodes, nodes[x].parent);
    InsertIndexMap(nodes, id, parent, side, value, p);
    assert findNodeIndex(nodes', nodes'[ShiftIdx(x, pos)].parent) == ShiftIdx(p, pos);
    InsertDepthPreserved(nodes, id, parent, side, value, p, s - 1);
    DepthParentStrict(nodes, x);
    DepthParentStrict(nodes', ShiftIdx(x, pos));
  }
}

lemma IntegrateInsertSlice(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          1 <= pos <= |nodes| &&
          |nodes'| == |nodes| + 1 &&
          nodes'[pos] == FugueNode(id, parent, side, value, false) &&
          (forall k :: 0 <= k < pos ==> nodes'[k] == nodes[k]) &&
          (forall k :: pos <= k < |nodes| ==> nodes'[k + 1] == nodes[k])
{
  InsertPosPositive(nodes, id);
}

lemma CollectSideChildrenStep(nodes: seq<FugueNode>, qParent: FugueId, qSide: Side, idx: int)
  requires isValidTree(nodes) && 1 <= idx <= |nodes|
  ensures idx == |nodes| ==> collectSideChildrenFrom(nodes, qParent, qSide, idx) == []
  ensures idx < |nodes| ==>
    collectSideChildrenFrom(nodes, qParent, qSide, idx) ==
      (if idEq(nodes[idx].parent, qParent) && nodes[idx].side == qSide then [idx] else []) +
      collectSideChildrenFrom(nodes, qParent, qSide, idx + 1)
{}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} {:fuel collectSideChildrenFrom, 0, 0} CollectSideChildrenAfterInsertAbove(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  qParent: FugueId, qSide: Side, idx: int
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires findInsertPos(nodes, id) <= idx <= |nodes|
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          |nodes'| == |nodes| + 1 &&
          collectSideChildrenFrom(nodes', qParent, qSide, idx + 1) ==
            ShiftSeq(collectSideChildrenFrom(nodes, qParent, qSide, idx), pos)
  decreases |nodes| - idx
{
  integrateInsert_ensures(nodes, id, parent, side, value);
  IntegrateInsertSlice(nodes, id, parent, side, value);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  CollectSideChildrenStep(nodes, qParent, qSide, idx);
  CollectSideChildrenStep(nodes', qParent, qSide, idx + 1);
  if idx < |nodes| {
    assert nodes'[idx + 1] == nodes[idx];
    CollectSideChildrenAfterInsertAbove(nodes, id, parent, side, value, qParent, qSide, idx + 1);
    var restOld := collectSideChildrenFrom(nodes, qParent, qSide, idx + 1);
    var restNew := collectSideChildrenFrom(nodes', qParent, qSide, idx + 2);
    assert restNew == ShiftSeq(restOld, pos);
    if idEq(nodes[idx].parent, qParent) && nodes[idx].side == qSide {
      assert ShiftSeq([idx], pos) == [idx + 1];
      ShiftSeqConcat([idx], restOld, pos);
    }
  }
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} {:fuel collectSideChildrenFrom, 0, 0} CollectSideChildrenAfterInsertOtherFrom(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  qParent: FugueId, qSide: Side, idx: int
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires !idEq(qParent, parent) || qSide != side
  requires 1 <= idx <= findInsertPos(nodes, id)
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          |nodes'| == |nodes| + 1 &&
          collectSideChildrenFrom(nodes', qParent, qSide, idx) ==
            ShiftSeq(collectSideChildrenFrom(nodes, qParent, qSide, idx), pos)
  decreases findInsertPos(nodes, id) - idx
{
  integrateInsert_ensures(nodes, id, parent, side, value);
  IntegrateInsertSlice(nodes, id, parent, side, value);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  CollectSideChildrenStep(nodes', qParent, qSide, idx);
  if idx == pos {
    assert nodes'[pos].parent == parent && nodes'[pos].side == side;
    assert !(idEq(nodes'[pos].parent, qParent) && nodes'[pos].side == qSide);
    CollectSideChildrenAfterInsertAbove(nodes, id, parent, side, value, qParent, qSide, pos);
  } else {
    CollectSideChildrenStep(nodes, qParent, qSide, idx);
    assert nodes'[idx] == nodes[idx];
    CollectSideChildrenAfterInsertOtherFrom(nodes, id, parent, side, value, qParent, qSide, idx + 1);
    var restOld := collectSideChildrenFrom(nodes, qParent, qSide, idx + 1);
    var restNew := collectSideChildrenFrom(nodes', qParent, qSide, idx + 1);
    assert restNew == ShiftSeq(restOld, pos);
    if idEq(nodes[idx].parent, qParent) && nodes[idx].side == qSide {
      assert ShiftSeq([idx], pos) == [idx];
      ShiftSeqConcat([idx], restOld, pos);
    }
  }
}

lemma {:fuel 0, 0} IntegrateInsertAtPos(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          1 <= pos <= |nodes| && |nodes'| == |nodes| + 1 &&
          nodes'[pos] == FugueNode(id, parent, side, value, false)
{
  InsertPosPositive(nodes, id);
}

lemma {:fuel 0, 0} CollectSideChildrenSameStep(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  idx: int, bRest: seq<int>, aRest: seq<int>
) returns (before: seq<int>, after: seq<int>)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 1 <= idx < findInsertPos(nodes, id)
  requires var pos := findInsertPos(nodes, id);
           var nodes' := integrateInsert(nodes, id, parent, side, value);
           isValidTree(nodes') &&
           bRest + aRest == collectSideChildrenFrom(nodes, parent, side, idx + 1) &&
           collectSideChildrenFrom(nodes', parent, side, idx + 1) ==
             ShiftSeq(bRest, pos) + [pos] + ShiftSeq(aRest, pos)
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          before + after == collectSideChildrenFrom(nodes, parent, side, idx) &&
          collectSideChildrenFrom(nodes', parent, side, idx) ==
            ShiftSeq(before, pos) + [pos] + ShiftSeq(after, pos)
{
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  InsertIndexMap(nodes, id, parent, side, value, idx);
  assert ShiftIdx(idx, pos) == idx && nodes'[idx] == nodes[idx];
  CollectSideChildrenStep(nodes, parent, side, idx);
  CollectSideChildrenStep(nodes', parent, side, idx);
  if idEq(nodes[idx].parent, parent) && nodes[idx].side == side {
    before := [idx] + bRest;
    after := aRest;
    assert ShiftSeq([idx], pos) == [idx];
    ShiftSeqConcat([idx], bRest, pos);
    assert ([idx] + ShiftSeq(bRest, pos)) + [pos] + ShiftSeq(aRest, pos) ==
           [idx] + (ShiftSeq(bRest, pos) + [pos] + ShiftSeq(aRest, pos));
    assert ([idx] + bRest) + aRest == [idx] + (bRest + aRest);
  } else {
    before := bRest;
    after := aRest;
  }
}

lemma {:fuel 0, 0} CollectSideChildrenAfterInsertSameFrom(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string, idx: int
) returns (before: seq<int>, after: seq<int>)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 1 <= idx <= findInsertPos(nodes, id)
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          |nodes'| == |nodes| + 1 &&
          before + after == collectSideChildrenFrom(nodes, parent, side, idx) &&
          collectSideChildrenFrom(nodes', parent, side, idx) ==
            ShiftSeq(before, pos) + [pos] + ShiftSeq(after, pos)
  decreases findInsertPos(nodes, id) - idx
{
  integrateInsert_ensures(nodes, id, parent, side, value);
  IntegrateInsertAtPos(nodes, id, parent, side, value);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  if idx == pos {
    CollectSideChildrenStep(nodes', parent, side, pos);
    CollectSideChildrenAfterInsertAbove(nodes, id, parent, side, value, parent, side, pos);
    before := [];
    after := collectSideChildrenFrom(nodes, parent, side, pos);
    assert ShiftSeq([], pos) == [];
  } else {
    var bRest, aRest := CollectSideChildrenAfterInsertSameFrom(nodes, id, parent, side, value, idx + 1);
    before, after := CollectSideChildrenSameStep(nodes, id, parent, side, value, idx, bRest, aRest);
  }
}

lemma TraverseSubtreeFuelExact(nodes: seq<FugueNode>, u: int, f1: nat, f2: nat)
  requires isValidTree(nodes) && 0 <= u < |nodes|
  requires Depth(nodes, u) + f1 >= |nodes| + 1 && f1 <= f2
  ensures traverseSubtree(nodes, u, f1) == traverseSubtree(nodes, u, f2)
  decreases f1, 0
{
  DepthParentStrictIfNonRoot(nodes, u);
  assert Depth(nodes, u) <= |nodes|;
  assert f1 >= 1;
  var lefts := collectSideChildren(nodes, nodes[u].id, Side.left);
  var rights := collectSideChildren(nodes, nodes[u].id, Side.right);
  TraverseChildrenFuelExact(nodes, u, lefts, 0, f1 - 1, f2 - 1);
  TraverseChildrenFuelExact(nodes, u, rights, 0, f1 - 1, f2 - 1);
}

lemma DepthParentStrictIfNonRoot(nodes: seq<FugueNode>, u: int)
  requires isValidTree(nodes) && 0 <= u < |nodes|
  ensures Depth(nodes, u) <= |nodes|
{
  if u > 0 {
    DepthParentStrict(nodes, u);
  }
}

lemma TraverseChildrenFuelExact(
  nodes: seq<FugueNode>, parentIdx: int, children: seq<int>, pos: int, f1: nat, f2: nat
)
  requires isValidTree(nodes) && 0 <= parentIdx < |nodes|
  requires |children| <= |nodes| && 0 <= pos <= |children|
  requires forall k :: 0 <= k < |children| ==>
             1 <= children[k] < |nodes| && idEq(nodes[children[k]].parent, nodes[parentIdx].id)
  requires Depth(nodes, parentIdx) + f1 >= |nodes| && f1 <= f2
  ensures traverseChildren(nodes, children, pos, f1) == traverseChildren(nodes, children, pos, f2)
  decreases f1, 1, |children| - pos
{
  if pos < |children| {
    var c := children[pos];
    DepthParentStrict(nodes, c);
    FindNodeUnique(nodes, parentIdx, nodes[parentIdx].id);
    assert Depth(nodes, c) == Depth(nodes, parentIdx) + 1;
    TraverseSubtreeFuelExact(nodes, c, f1, f2);
    TraverseChildrenFuelExact(nodes, parentIdx, children, pos + 1, f1, f2);
  }
}

lemma TraverseChildrenConcat(
  nodes: seq<FugueNode>, a: seq<int>, b: seq<int>, fuel: nat
)
  requires isValidTree(nodes)
  requires |a| + |b| <= |nodes|
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |nodes|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |nodes|
  ensures traverseChildren(nodes, a + b, 0, fuel) ==
            traverseChildren(nodes, a, 0, fuel) + traverseChildren(nodes, b, 0, fuel)
{
  TraverseChildrenConcatFrom(nodes, a, b, 0, fuel);
}

lemma TraverseChildrenConcatFrom(
  nodes: seq<FugueNode>, a: seq<int>, b: seq<int>, idx: int, fuel: nat
)
  requires isValidTree(nodes)
  requires |a| + |b| <= |nodes| && 0 <= idx <= |a|
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |nodes|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |nodes|
  ensures traverseChildren(nodes, a + b, idx, fuel) ==
            traverseChildren(nodes, a, idx, fuel) + traverseChildren(nodes, b, 0, fuel)
  decreases |a| - idx
{
  if idx == |a| {
    assert (a + b)[idx..] == b;
    TraverseChildrenSliceShift(nodes, a + b, b, idx, 0, fuel);
  } else {
    TraverseChildrenConcatFrom(nodes, a, b, idx + 1, fuel);
  }
}

lemma TraverseChildrenSliceShift(
  nodes: seq<FugueNode>, s1: seq<int>, s2: seq<int>, i1: int, i2: int, fuel: nat
)
  requires isValidTree(nodes)
  requires |s1| <= |nodes| && |s2| <= |nodes|
  requires forall k :: 0 <= k < |s1| ==> 0 <= s1[k] < |nodes|
  requires forall k :: 0 <= k < |s2| ==> 0 <= s2[k] < |nodes|
  requires 0 <= i1 <= |s1| && 0 <= i2 <= |s2|
  requires s1[i1..] == s2[i2..]
  ensures traverseChildren(nodes, s1, i1, fuel) == traverseChildren(nodes, s2, i2, fuel)
  decreases |s1| - i1
{
  if i1 < |s1| {
    assert s1[i1] == s2[i2];
    assert s1[i1 + 1..] == s2[i2 + 1..];
    TraverseChildrenSliceShift(nodes, s1, s2, i1 + 1, i2 + 1, fuel);
  }
}

lemma {:isolate_assertions} TraverseSubtreeAfterInsertUnchanged(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  u: int, fuel: nat
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= u < |nodes|
  requires !InSubtree(nodes, u, findNodeIndex(nodes, parent))
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          traverseSubtree(nodes', ShiftIdx(u, pos), fuel) ==
            ShiftSeq(traverseSubtree(nodes, u, fuel), pos)
  decreases fuel, 0
{
  integrateInsert_ensures(nodes, id, parent, side, value);
  InsertIndexMap(nodes, id, parent, side, value, u);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  var pIdx := findNodeIndex(nodes, parent);
  if fuel > 0 {
    if idEq(nodes[u].id, parent) {
      FindNodeUnique(nodes, u, parent);
      assert u == pIdx && InSubtree(nodes, u, pIdx);
    }
    assert !idEq(nodes[u].id, parent);
    CollectSideChildrenAfterInsertOtherFrom(nodes, id, parent, side, value, nodes[u].id, Side.left, 1);
    CollectSideChildrenAfterInsertOtherFrom(nodes, id, parent, side, value, nodes[u].id, Side.right, 1);
    var lefts := collectSideChildren(nodes, nodes[u].id, Side.left);
    var rights := collectSideChildren(nodes, nodes[u].id, Side.right);
    forall k | 0 <= k < |lefts| ensures !InSubtree(nodes, lefts[k], pIdx) {
      if InSubtree(nodes, lefts[k], pIdx) {
        DepthParentStrict(nodes, lefts[k]);
        FindNodeUnique(nodes, u, nodes[u].id);
        assert IsAncestorIn(nodes, u, lefts[k], 1);
        AncestorTransitive(nodes, u, lefts[k], pIdx);
      }
    }
    forall k | 0 <= k < |rights| ensures !InSubtree(nodes, rights[k], pIdx) {
      if InSubtree(nodes, rights[k], pIdx) {
        DepthParentStrict(nodes, rights[k]);
        FindNodeUnique(nodes, u, nodes[u].id);
        assert IsAncestorIn(nodes, u, rights[k], 1);
        AncestorTransitive(nodes, u, rights[k], pIdx);
      }
    }
    TraverseChildrenAfterInsertUnchanged(nodes, id, parent, side, value, lefts, 0, fuel - 1);
    TraverseChildrenAfterInsertUnchanged(nodes, id, parent, side, value, rights, 0, fuel - 1);
    var lo := traverseChildren(nodes, lefts, 0, fuel - 1);
    var ro := traverseChildren(nodes, rights, 0, fuel - 1);
    ShiftSeqConcat(lo, [u], pos);
    ShiftSeqConcat(lo + [u], ro, pos);
  }
}

lemma {:isolate_assertions} TraverseChildrenAfterInsertUnchanged(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  children: seq<int>, idx: int, fuel: nat
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires |children| <= |nodes| && 0 <= idx <= |children|
  requires forall k :: 0 <= k < |children| ==>
             0 <= children[k] < |nodes| && !InSubtree(nodes, children[k], findNodeIndex(nodes, parent))
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          traverseChildren(nodes', ShiftSeq(children, pos), idx, fuel) ==
            ShiftSeq(traverseChildren(nodes, children, idx, fuel), pos)
  decreases fuel, 1, |children| - idx
{
  integrateInsert_ensures(nodes, id, parent, side, value);
  InsertPosPositive(nodes, id);
  var pos := findInsertPos(nodes, id);
  if idx < |children| {
    TraverseSubtreeAfterInsertUnchanged(nodes, id, parent, side, value, children[idx], fuel);
    TraverseChildrenAfterInsertUnchanged(nodes, id, parent, side, value, children, idx + 1, fuel);
    var head := traverseSubtree(nodes, children[idx], fuel);
    var tail := traverseChildren(nodes, children, idx + 1, fuel);
    ShiftSeqConcat(head, tail, pos);
  }
}

lemma TraverseSubtreeUnfoldStep(nodes: seq<FugueNode>, u: int, fuel: nat)
  requires isValidTree(nodes) && 0 <= u < |nodes| && fuel >= 1
  ensures traverseSubtree(nodes, u, fuel) ==
            (traverseChildren(nodes, collectSideChildren(nodes, nodes[u].id, Side.left), 0, fuel - 1) + [u]) +
            traverseChildren(nodes, collectSideChildren(nodes, nodes[u].id, Side.right), 0, fuel - 1)
{}

lemma SeqSpliceLeftAssemble(
  sL: seq<int>, u': int, sR: seq<int>, sB: seq<int>, sA: seq<int>, pos: int
)
  requires sL == sB + sA
  ensures var sTr := (sL + [u']) + sR;
          var newTr := (((sB + [pos]) + sA) + [u']) + sR;
          0 <= |sB| <= |sTr| &&
          newTr == sTr[..|sB|] + [pos] + sTr[|sB|..]
{
  var sTr := (sL + [u']) + sR;
  assert sTr == sB + (sA + ([u'] + sR));
  assert sTr[..|sB|] == sB;
  assert sTr[|sB|..] == sA + ([u'] + sR);
  assert (((sB + [pos]) + sA) + [u']) + sR == (sB + [pos]) + (sA + ([u'] + sR));
}

lemma SeqSpliceRightAssemble(
  sL: seq<int>, u': int, sR: seq<int>, sB: seq<int>, sA: seq<int>, pos: int
)
  requires sR == sB + sA
  ensures var sTr := (sL + [u']) + sR;
          var newTr := (sL + [u']) + ((sB + [pos]) + sA);
          var k := |sL| + 1 + |sB|;
          0 <= k <= |sTr| &&
          newTr == sTr[..k] + [pos] + sTr[k..]
{
  var sTr := (sL + [u']) + sR;
  var pref := (sL + [u']) + sB;
  assert sTr == pref + sA;
  assert |pref| == |sL| + 1 + |sB|;
  assert sTr[..|pref|] == pref;
  assert sTr[|pref|..] == sA;
  assert (sL + [u']) + ((sB + [pos]) + sA) == (pref + [pos]) + sA;
}

lemma SeqSpliceInLeftChild(
  sL: seq<int>, u': int, sR: seq<int>, newL: seq<int>, pos: int, iL: int
)
  requires 0 <= iL <= |sL| && newL == sL[..iL] + [pos] + sL[iL..]
  ensures var sTr := (sL + [u']) + sR;
          0 <= iL <= |sTr| &&
          (newL + [u']) + sR == sTr[..iL] + [pos] + sTr[iL..]
{
  var sTr := (sL + [u']) + sR;
  assert sTr == sL[..iL] + (sL[iL..] + ([u'] + sR));
  assert sTr[..iL] == sL[..iL];
  assert sTr[iL..] == sL[iL..] + ([u'] + sR);
  assert (newL + [u']) + sR == (sL[..iL] + [pos]) + (sL[iL..] + ([u'] + sR));
}

lemma SeqSpliceInRightChild(
  sL: seq<int>, u': int, sR: seq<int>, newR: seq<int>, pos: int, iR: int
)
  requires 0 <= iR <= |sR| && newR == sR[..iR] + [pos] + sR[iR..]
  ensures var sTr := (sL + [u']) + sR;
          var k := |sL| + 1 + iR;
          0 <= k <= |sTr| &&
          (sL + [u']) + newR == sTr[..k] + [pos] + sTr[k..]
{
  var sTr := (sL + [u']) + sR;
  var pref := (sL + [u']) + sR[..iR];
  assert sTr == pref + sR[iR..];
  assert |pref| == |sL| + 1 + iR;
  assert sTr[..|pref|] == pref;
  assert sTr[|pref|..] == sR[iR..];
  assert (sL + [u']) + newR == (pref + [pos]) + sR[iR..];
}

lemma {:isolate_assertions} ParentStepChild(nodes: seq<FugueNode>, u: int, target: int) returns (c: int)
  requires isValidTree(nodes) && 0 <= u < |nodes| && 0 <= target < |nodes|
  requires u != target && InSubtree(nodes, u, target)
  ensures 1 <= c < |nodes|
  ensures idEq(nodes[c].parent, nodes[u].id)
  ensures InSubtree(nodes, c, target)
  ensures Depth(nodes, c) == Depth(nodes, u) + 1
{
  AncestorDepthStrict(nodes, u, target, |nodes|);
  var dDiff := Depth(nodes, target) - Depth(nodes, u);
  c := ChildOnPath(nodes, u, target, dDiff);
  DepthParentStrict(nodes, c);
  FindNodeUnique(nodes, u, nodes[u].id);
}

lemma TraverseLeafSingleton(nodes: seq<FugueNode>, x: int, fuel: nat)
  requires isValidTree(nodes) && 0 <= x < |nodes| && fuel >= 1
  requires collectSideChildren(nodes, nodes[x].id, Side.left) == []
  requires collectSideChildren(nodes, nodes[x].id, Side.right) == []
  ensures traverseSubtree(nodes, x, fuel) == [x]
{}

lemma TraverseChildrenSingleton(nodes: seq<FugueNode>, x: int, fuel: nat)
  requires isValidTree(nodes) && 0 <= x < |nodes|
  ensures traverseChildren(nodes, [x], 0, fuel) == traverseSubtree(nodes, x, fuel)
{}

lemma TraverseChildrenEmpty(nodes: seq<FugueNode>, fuel: nat)
  requires isValidTree(nodes)
  ensures traverseChildren(nodes, [], 0, fuel) == []
{}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} {:fuel traverseSubtree, 0, 0} {:fuel traverseChildren, 0, 0} {:fuel collectSideChildrenFrom, 0, 0} TraverseSubtreeAfterInsertAtParentLeft(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, value: string,
  u: int, fuel: nat
) returns (insPos: int, pPos: int)
  requires isValidTree(nodes) && isValidNodeId(id) && !isRootId(parent)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= u < |nodes| && u == findNodeIndex(nodes, parent)
  requires Depth(nodes, u) + fuel >= |nodes| + 2
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, Side.left, value);
          isValidTree(nodes') &&
          1 <= pos <= |nodes| &&
          (var oldTr := traverseSubtree(nodes, u, fuel);
           var newTr := traverseSubtree(nodes', ShiftIdx(u, pos), fuel);
           0 <= pPos < |oldTr| && oldTr[pPos] == u &&
           0 <= insPos <= |oldTr| &&
           newTr == ShiftSeq(oldTr, pos)[..insPos] + [pos] + ShiftSeq(oldTr, pos)[insPos..] &&
           (collectSideChildren(nodes, parent, Side.left) == [] ==> insPos == pPos))
{
  integrateInsert_ensures(nodes, id, parent, Side.left, value);
  InsertIndexMap(nodes, id, parent, Side.left, value, u);
  NewNodeHasNoChildren(nodes, id, parent, Side.left, value);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, Side.left, value);
  var pIdx := u;
  DepthParentStrictIfNonRoot(nodes, u);
  assert fuel >= 2;

  var lefts := collectSideChildren(nodes, nodes[u].id, Side.left);
  var rights := collectSideChildren(nodes, nodes[u].id, Side.right);
  var oldL := traverseChildren(nodes, lefts, 0, fuel - 1);
  var oldR := traverseChildren(nodes, rights, 0, fuel - 1);
  TraverseSubtreeUnfoldStep(nodes, u, fuel);
  var oldTr := (oldL + [u]) + oldR;
  var u' := ShiftIdx(u, pos);
  ShiftSeqConcat(oldL, [u], pos);
  ShiftSeqConcat(oldL + [u], oldR, pos);
  assert ShiftSeq(oldTr, pos) == (ShiftSeq(oldL, pos) + [u']) + ShiftSeq(oldR, pos);
  pPos := |oldL|;
  SeqConcat3Index(oldL, u, oldR, pPos);
  TraverseLeafSingleton(nodes', pos, fuel - 1);
  TraverseChildrenSingleton(nodes', pos, fuel - 1);

  CollectSideChildrenAfterInsertOtherFrom(nodes, id, parent, Side.left, value, nodes[u].id, Side.right, 1);
  forall k | 0 <= k < |rights| ensures !InSubtree(nodes, rights[k], pIdx) {
    DepthParentStrict(nodes, rights[k]);
    if InSubtree(nodes, rights[k], pIdx) { AncestorDepthStrict(nodes, rights[k], pIdx, |nodes|); }
  }
  TraverseChildrenAfterInsertUnchanged(nodes, id, parent, Side.left, value, rights, 0, fuel - 1);

  var bL, aL := CollectSideChildrenAfterInsertSameFrom(nodes, id, parent, Side.left, value, 1);
  forall k | 0 <= k < |bL| ensures 0 <= bL[k] < |nodes| && !InSubtree(nodes, bL[k], pIdx) {
    assert bL[k] in lefts;
    DepthParentStrict(nodes, bL[k]);
    if InSubtree(nodes, bL[k], pIdx) { AncestorDepthStrict(nodes, bL[k], pIdx, |nodes|); }
  }
  forall k | 0 <= k < |aL| ensures 0 <= aL[k] < |nodes| && !InSubtree(nodes, aL[k], pIdx) {
    assert aL[k] in lefts;
    DepthParentStrict(nodes, aL[k]);
    if InSubtree(nodes, aL[k], pIdx) { AncestorDepthStrict(nodes, aL[k], pIdx, |nodes|); }
  }
  TraverseChildrenConcat(nodes, bL, aL, fuel - 1);
  TraverseChildrenAfterInsertUnchanged(nodes, id, parent, Side.left, value, bL, 0, fuel - 1);
  TraverseChildrenAfterInsertUnchanged(nodes, id, parent, Side.left, value, aL, 0, fuel - 1);
  var sBL := ShiftSeq(bL, pos);
  var sAL := ShiftSeq(aL, pos);
  TraverseChildrenConcat(nodes', sBL, [pos] + sAL, fuel - 1);
  TraverseChildrenConcat(nodes', [pos], sAL, fuel - 1);
  var tB := traverseChildren(nodes, bL, 0, fuel - 1);
  var tA := traverseChildren(nodes, aL, 0, fuel - 1);
  ShiftSeqConcat(tB, tA, pos);
  var sB := ShiftSeq(tB, pos);
  var sA := ShiftSeq(tA, pos);
  var lefts' := collectSideChildren(nodes', nodes'[u'].id, Side.left);
  var rights' := collectSideChildren(nodes', nodes'[u'].id, Side.right);
  assert lefts' == sBL + ([pos] + sAL);
  assert rights' == ShiftSeq(rights, pos);
  var newL := (sB + [pos]) + sA;
  assert traverseChildren(nodes', lefts', 0, fuel - 1) == newL;
  assert traverseChildren(nodes', rights', 0, fuel - 1) == ShiftSeq(oldR, pos);
  TraverseSubtreeUnfoldStep(nodes', u', fuel);
  assert traverseSubtree(nodes', u', fuel) == (newL + [u']) + ShiftSeq(oldR, pos);
  SeqSpliceLeftAssemble(ShiftSeq(oldL, pos), u', ShiftSeq(oldR, pos), sB, sA, pos);
  insPos := |tB|;
  if lefts == [] {
    TraverseChildrenEmpty(nodes, fuel - 1);
    assert bL == [] && tB == [] && oldL == [];
  }
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} {:fuel traverseSubtree, 0, 0} {:fuel traverseChildren, 0, 0} {:fuel collectSideChildrenFrom, 0, 0} TraverseSubtreeAfterInsertAtParentRight(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, value: string,
  u: int, fuel: nat
) returns (insPos: int, pPos: int)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= u < |nodes| && u == findNodeIndex(nodes, parent)
  requires Depth(nodes, u) + fuel >= |nodes| + 2
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, Side.right, value);
          isValidTree(nodes') &&
          1 <= pos <= |nodes| &&
          (var oldTr := traverseSubtree(nodes, u, fuel);
           var newTr := traverseSubtree(nodes', ShiftIdx(u, pos), fuel);
           0 <= pPos < |oldTr| && oldTr[pPos] == u &&
           0 <= insPos <= |oldTr| &&
           newTr == ShiftSeq(oldTr, pos)[..insPos] + [pos] + ShiftSeq(oldTr, pos)[insPos..] &&
           (collectSideChildren(nodes, parent, Side.right) == [] ==> insPos == pPos + 1))
{
  integrateInsert_ensures(nodes, id, parent, Side.right, value);
  InsertIndexMap(nodes, id, parent, Side.right, value, u);
  NewNodeHasNoChildren(nodes, id, parent, Side.right, value);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, Side.right, value);
  var pIdx := u;
  DepthParentStrictIfNonRoot(nodes, u);
  assert fuel >= 2;

  var lefts := collectSideChildren(nodes, nodes[u].id, Side.left);
  var rights := collectSideChildren(nodes, nodes[u].id, Side.right);
  var oldL := traverseChildren(nodes, lefts, 0, fuel - 1);
  var oldR := traverseChildren(nodes, rights, 0, fuel - 1);
  TraverseSubtreeUnfoldStep(nodes, u, fuel);
  var oldTr := (oldL + [u]) + oldR;
  var u' := ShiftIdx(u, pos);
  ShiftSeqConcat(oldL, [u], pos);
  ShiftSeqConcat(oldL + [u], oldR, pos);
  assert ShiftSeq(oldTr, pos) == (ShiftSeq(oldL, pos) + [u']) + ShiftSeq(oldR, pos);
  pPos := |oldL|;
  SeqConcat3Index(oldL, u, oldR, pPos);
  TraverseLeafSingleton(nodes', pos, fuel - 1);
  TraverseChildrenSingleton(nodes', pos, fuel - 1);

  CollectSideChildrenAfterInsertOtherFrom(nodes, id, parent, Side.right, value, nodes[u].id, Side.left, 1);
  forall k | 0 <= k < |lefts| ensures !InSubtree(nodes, lefts[k], pIdx) {
    DepthParentStrict(nodes, lefts[k]);
    if InSubtree(nodes, lefts[k], pIdx) { AncestorDepthStrict(nodes, lefts[k], pIdx, |nodes|); }
  }
  TraverseChildrenAfterInsertUnchanged(nodes, id, parent, Side.right, value, lefts, 0, fuel - 1);

  var bR, aR := CollectSideChildrenAfterInsertSameFrom(nodes, id, parent, Side.right, value, 1);
  forall k | 0 <= k < |bR| ensures 0 <= bR[k] < |nodes| && !InSubtree(nodes, bR[k], pIdx) {
    assert bR[k] in rights;
    DepthParentStrict(nodes, bR[k]);
    if InSubtree(nodes, bR[k], pIdx) { AncestorDepthStrict(nodes, bR[k], pIdx, |nodes|); }
  }
  forall k | 0 <= k < |aR| ensures 0 <= aR[k] < |nodes| && !InSubtree(nodes, aR[k], pIdx) {
    assert aR[k] in rights;
    DepthParentStrict(nodes, aR[k]);
    if InSubtree(nodes, aR[k], pIdx) { AncestorDepthStrict(nodes, aR[k], pIdx, |nodes|); }
  }
  TraverseChildrenConcat(nodes, bR, aR, fuel - 1);
  TraverseChildrenAfterInsertUnchanged(nodes, id, parent, Side.right, value, bR, 0, fuel - 1);
  TraverseChildrenAfterInsertUnchanged(nodes, id, parent, Side.right, value, aR, 0, fuel - 1);
  var sBR := ShiftSeq(bR, pos);
  var sAR := ShiftSeq(aR, pos);
  TraverseChildrenConcat(nodes', sBR, [pos] + sAR, fuel - 1);
  TraverseChildrenConcat(nodes', [pos], sAR, fuel - 1);
  var tB := traverseChildren(nodes, bR, 0, fuel - 1);
  var tA := traverseChildren(nodes, aR, 0, fuel - 1);
  ShiftSeqConcat(tB, tA, pos);
  var sB := ShiftSeq(tB, pos);
  var sA := ShiftSeq(tA, pos);
  var lefts' := collectSideChildren(nodes', nodes'[u'].id, Side.left);
  var rights' := collectSideChildren(nodes', nodes'[u'].id, Side.right);
  assert lefts' == ShiftSeq(lefts, pos);
  assert rights' == sBR + ([pos] + sAR);
  var newR := (sB + [pos]) + sA;
  assert traverseChildren(nodes', lefts', 0, fuel - 1) == ShiftSeq(oldL, pos);
  assert traverseChildren(nodes', rights', 0, fuel - 1) == newR;
  TraverseSubtreeUnfoldStep(nodes', u', fuel);
  assert traverseSubtree(nodes', u', fuel) == (ShiftSeq(oldL, pos) + [u']) + newR;
  SeqSpliceRightAssemble(ShiftSeq(oldL, pos), u', ShiftSeq(oldR, pos), sB, sA, pos);
  insPos := |oldL| + 1 + |tB|;
  if rights == [] {
    TraverseChildrenEmpty(nodes, fuel - 1);
    assert bR == [] && tB == [];
  }
}

lemma TraverseSubtreeAfterInsertAtParent(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  u: int, fuel: nat
) returns (insPos: int, pPos: int)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= u < |nodes| && u == findNodeIndex(nodes, parent)
  requires Depth(nodes, u) + fuel >= |nodes| + 2
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          1 <= pos <= |nodes| &&
          (var oldTr := traverseSubtree(nodes, u, fuel);
           var newTr := traverseSubtree(nodes', ShiftIdx(u, pos), fuel);
           0 <= pPos < |oldTr| && oldTr[pPos] == u &&
           0 <= insPos <= |oldTr| &&
           newTr == ShiftSeq(oldTr, pos)[..insPos] + [pos] + ShiftSeq(oldTr, pos)[insPos..] &&
           (collectSideChildren(nodes, parent, side) == [] ==>
             insPos == (if side.right? then pPos + 1 else pPos)))
{
  if side.left? {
    insPos, pPos := TraverseSubtreeAfterInsertAtParentLeft(nodes, id, parent, value, u, fuel);
  } else {
    insPos, pPos := TraverseSubtreeAfterInsertAtParentRight(nodes, id, parent, value, u, fuel);
  }
}

lemma {:isolate_assertions} TraverseSubtreeAfterInsertSplice(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  u: int, fuel: nat
) returns (insPos: int, pPos: int)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= u < |nodes| && InSubtree(nodes, u, findNodeIndex(nodes, parent))
  requires Depth(nodes, u) + fuel >= |nodes| + 2
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          1 <= pos <= |nodes| &&
          (var oldTr := traverseSubtree(nodes, u, fuel);
           var newTr := traverseSubtree(nodes', ShiftIdx(u, pos), fuel);
           0 <= pPos < |oldTr| && oldTr[pPos] == findNodeIndex(nodes, parent) &&
           0 <= insPos <= |oldTr| &&
           newTr == ShiftSeq(oldTr, pos)[..insPos] + [pos] + ShiftSeq(oldTr, pos)[insPos..] &&
           (collectSideChildren(nodes, parent, side) == [] ==>
             insPos == (if side.right? then pPos + 1 else pPos)))
  decreases fuel, 0, 1
{
  var pIdx := findNodeIndex(nodes, parent);
  if u == pIdx {
    insPos, pPos := TraverseSubtreeAfterInsertAtParent(nodes, id, parent, side, value, u, fuel);
    return;
  }
  var c := ParentStepChild(nodes, u, pIdx);
  if nodes[c].side.left? {
    insPos, pPos := TraverseSubtreeAfterInsertSpliceLeft(nodes, id, parent, side, value, u, c, fuel);
  } else {
    insPos, pPos := TraverseSubtreeAfterInsertSpliceRight(nodes, id, parent, side, value, u, c, fuel);
  }
}

lemma {:fuel 0, 0} TraverseChildrenEqArgs(
  nodes: seq<FugueNode>, c1: seq<int>, c2: seq<int>, fuel: nat
)
  requires isValidTree(nodes) && |c1| <= |nodes| && c1 == c2
  requires forall k :: 0 <= k < |c1| ==> 0 <= c1[k] < |nodes|
  ensures traverseChildren(nodes, c1, 0, fuel) == traverseChildren(nodes, c2, 0, fuel)
{}

lemma {:fuel 0, 0} OtherSideChildrenUnchanged(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  u: int, c: int, otherSide: Side, fuel: nat
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= u < |nodes| && u != findNodeIndex(nodes, parent)
  requires 1 <= c < |nodes| && idEq(nodes[c].parent, nodes[u].id) && nodes[c].side != otherSide
  requires InSubtree(nodes, c, findNodeIndex(nodes, parent))
  requires Depth(nodes, u) + fuel >= |nodes| + 1
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') && 1 <= pos <= |nodes| &&
          var ch := collectSideChildren(nodes, nodes[u].id, otherSide);
          var ch' := collectSideChildren(nodes', nodes'[ShiftIdx(u, pos)].id, otherSide);
          ch' == ShiftSeq(ch, pos) &&
          traverseChildren(nodes', ch', 0, fuel) == ShiftSeq(traverseChildren(nodes, ch, 0, fuel), pos)
{
  var pIdx := findNodeIndex(nodes, parent);
  integrateInsert_ensures(nodes, id, parent, side, value);
  InsertIndexMap(nodes, id, parent, side, value, u);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  if idEq(nodes[u].id, parent) {
    FindNodeUnique(nodes, u, parent);
    assert false;
  }
  CollectSideChildrenAfterInsertOtherFrom(nodes, id, parent, side, value, nodes[u].id, otherSide, 1);
  var ch := collectSideChildren(nodes, nodes[u].id, otherSide);
  var ch' := collectSideChildren(nodes', nodes'[ShiftIdx(u, pos)].id, otherSide);
  assert ch' == ShiftSeq(ch, pos);
  forall k | 0 <= k < |ch| ensures !InSubtree(nodes, ch[k], pIdx) {
    if InSubtree(nodes, ch[k], pIdx) {
      DistinctChildrenDisjointSubtrees(nodes, c, ch[k], pIdx);
    }
  }
  TraverseChildrenAfterInsertUnchanged(nodes, id, parent, side, value, ch, 0, fuel);
  TraverseChildrenEqArgs(nodes', ch', ShiftSeq(ch, pos), fuel);
}

lemma {:fuel 0, 0} SpliceLeftSeqHelper(
  oldL: seq<int>, u: int, oldR: seq<int>, newL: seq<int>, newR: seq<int>,
  pos: int, iL: int, pL: int, pIdx: int
)
  requires 0 <= pL < |oldL| && oldL[pL] == pIdx
  requires 0 <= iL <= |oldL|
  requires newL == ShiftSeq(oldL, pos)[..iL] + [pos] + ShiftSeq(oldL, pos)[iL..]
  requires newR == ShiftSeq(oldR, pos)
  ensures var oldTr := (oldL + [u]) + oldR;
          var newTr := (newL + [ShiftIdx(u, pos)]) + newR;
          0 <= pL < |oldTr| && oldTr[pL] == pIdx &&
          0 <= iL <= |oldTr| &&
          newTr == ShiftSeq(oldTr, pos)[..iL] + [pos] + ShiftSeq(oldTr, pos)[iL..]
{
  var oldTr := (oldL + [u]) + oldR;
  var u' := ShiftIdx(u, pos);
  var sL := ShiftSeq(oldL, pos);
  var sR := ShiftSeq(oldR, pos);
  ShiftSeqConcat(oldL, [u], pos);
  ShiftSeqConcat(oldL + [u], oldR, pos);
  assert ShiftSeq([u], pos) == [u'];
  assert ShiftSeq(oldTr, pos) == (sL + [u']) + sR;
  SeqSpliceInLeftChild(sL, u', sR, newL, pos, iL);
  SeqConcat3Index(oldL, u, oldR, pL);
}

lemma {:fuel 0, 0} SpliceRightSeqHelper(
  oldL: seq<int>, u: int, oldR: seq<int>, newL: seq<int>, newR: seq<int>,
  pos: int, iR: int, pR: int, pIdx: int
)
  requires 0 <= pR < |oldR| && oldR[pR] == pIdx
  requires 0 <= iR <= |oldR|
  requires newL == ShiftSeq(oldL, pos)
  requires newR == ShiftSeq(oldR, pos)[..iR] + [pos] + ShiftSeq(oldR, pos)[iR..]
  ensures var oldTr := (oldL + [u]) + oldR;
          var newTr := (newL + [ShiftIdx(u, pos)]) + newR;
          var insPos := |oldL| + 1 + iR;
          var pPos := |oldL| + 1 + pR;
          0 <= pPos < |oldTr| && oldTr[pPos] == pIdx &&
          0 <= insPos <= |oldTr| &&
          newTr == ShiftSeq(oldTr, pos)[..insPos] + [pos] + ShiftSeq(oldTr, pos)[insPos..]
{
  var oldTr := (oldL + [u]) + oldR;
  var u' := ShiftIdx(u, pos);
  var sL := ShiftSeq(oldL, pos);
  var sR := ShiftSeq(oldR, pos);
  ShiftSeqConcat(oldL, [u], pos);
  ShiftSeqConcat(oldL + [u], oldR, pos);
  assert ShiftSeq([u], pos) == [u'];
  assert ShiftSeq(oldTr, pos) == (sL + [u']) + sR;
  SeqSpliceInRightChild(sL, u', sR, newR, pos, iR);
  SeqConcat3Index(oldL, u, oldR, |oldL| + 1 + pR);
}

lemma {:fuel 0, 0} SpliceChildrenSeqHelper(
  tPre: seq<int>, tC: seq<int>, tSuf: seq<int>,
  newPre: seq<int>, newTC: seq<int>, newSuf: seq<int>,
  pos: int, iC: int, pC: int, pIdx: int
)
  requires 0 <= pC < |tC| && tC[pC] == pIdx
  requires 0 <= iC <= |tC|
  requires newPre == ShiftSeq(tPre, pos) && newSuf == ShiftSeq(tSuf, pos)
  requires newTC == ShiftSeq(tC, pos)[..iC] + [pos] + ShiftSeq(tC, pos)[iC..]
  ensures var oldC := (tPre + tC) + tSuf;
          var newC := (newPre + newTC) + newSuf;
          var insPos := |tPre| + iC;
          var pPos := |tPre| + pC;
          0 <= pPos < |oldC| && oldC[pPos] == pIdx &&
          0 <= insPos <= |oldC| &&
          newC == ShiftSeq(oldC, pos)[..insPos] + [pos] + ShiftSeq(oldC, pos)[insPos..]
{
  var oldC := (tPre + tC) + tSuf;
  ShiftSeqConcat(tPre, tC, pos);
  ShiftSeqConcat(tPre + tC, tSuf, pos);
  SeqSpliceConcat(ShiftSeq(tPre, pos), ShiftSeq(tC, pos), ShiftSeq(tSuf, pos), pos, iC);
}

lemma {:fuel 0, 0} ChildrenSliceAfterInsertUnchanged(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  parentIdx: int, c: int, slice: seq<int>, fuel: nat
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= parentIdx < |nodes| && 1 <= c < |nodes| && idEq(nodes[c].parent, nodes[parentIdx].id)
  requires |slice| <= |nodes|
  requires forall k :: 0 <= k < |slice| ==>
             1 <= slice[k] < |nodes| && idEq(nodes[slice[k]].parent, nodes[parentIdx].id) && slice[k] != c
  requires InSubtree(nodes, c, findNodeIndex(nodes, parent))
  requires Depth(nodes, parentIdx) + fuel >= |nodes| + 1
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') && 1 <= pos <= |nodes| &&
          traverseChildren(nodes', ShiftSeq(slice, pos), 0, fuel) ==
            ShiftSeq(traverseChildren(nodes, slice, 0, fuel), pos)
{
  var pIdx := findNodeIndex(nodes, parent);
  forall k | 0 <= k < |slice| ensures !InSubtree(nodes, slice[k], pIdx) {
    if InSubtree(nodes, slice[k], pIdx) {
      DistinctChildrenDisjointSubtrees(nodes, c, slice[k], pIdx);
    }
  }
  TraverseChildrenAfterInsertUnchanged(nodes, id, parent, side, value, slice, 0, fuel);
}

lemma {:fuel 0, 0} ShiftSeqSplitAt(s: seq<int>, cIdx: int, pos: int)
  requires 0 <= cIdx < |s|
  ensures var ss := ShiftSeq(s, pos);
          |ss| == |s| &&
          ss[..cIdx] == ShiftSeq(s[..cIdx], pos) &&
          ss[cIdx] == ShiftIdx(s[cIdx], pos) &&
          ss[cIdx + 1..] == ShiftSeq(s[cIdx + 1..], pos)
{
}

lemma {:fuel 0, 0} TraverseChildrenSplitAt(
  nodes: seq<FugueNode>, children: seq<int>, cIdx: int, fuel: nat
)
  requires isValidTree(nodes) && |children| <= |nodes| && 0 <= cIdx < |children|
  requires forall k :: 0 <= k < |children| ==> 1 <= children[k] < |nodes|
  ensures traverseChildren(nodes, children, 0, fuel) ==
            (traverseChildren(nodes, children[..cIdx], 0, fuel) +
             traverseSubtree(nodes, children[cIdx], fuel)) +
            traverseChildren(nodes, children[cIdx + 1..], 0, fuel)
{
  var pre := children[..cIdx];
  var c := children[cIdx];
  var suf := children[cIdx + 1..];
  assert children == pre + ([c] + suf);
  TraverseChildrenConcat(nodes, pre, [c] + suf, fuel);
  TraverseChildrenConcat(nodes, [c], suf, fuel);
  TraverseChildrenSingleton(nodes, c, fuel);
}

lemma {:fuel 0, 0} SideChildIndex(nodes: seq<FugueNode>, u: int, c: int, s: Side) returns (cIdx: int)
  requires isValidTree(nodes) && 0 <= u < |nodes|
  requires 1 <= c < |nodes| && idEq(nodes[c].parent, nodes[u].id) && nodes[c].side == s
  ensures var ch := collectSideChildren(nodes, nodes[u].id, s);
          0 <= cIdx < |ch| && ch[cIdx] == c
{
  CollectSideChildrenComplete(nodes, nodes[u].id, s, 1, c);
  var ch := collectSideChildren(nodes, nodes[u].id, s);
  cIdx :| 0 <= cIdx < |ch| && ch[cIdx] == c;
}

lemma {:fuel 0, 0} TraverseSubtreeAfterInsertSpliceLeft(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  u: int, c: int, fuel: nat
) returns (insPos: int, pPos: int)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= u < |nodes| && u != findNodeIndex(nodes, parent)
  requires 1 <= c < |nodes| && idEq(nodes[c].parent, nodes[u].id) && nodes[c].side.left?
  requires InSubtree(nodes, c, findNodeIndex(nodes, parent))
  requires Depth(nodes, c) == Depth(nodes, u) + 1
  requires Depth(nodes, u) + fuel >= |nodes| + 2
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          1 <= pos <= |nodes| &&
          (var oldTr := traverseSubtree(nodes, u, fuel);
           var newTr := traverseSubtree(nodes', ShiftIdx(u, pos), fuel);
           0 <= pPos < |oldTr| && oldTr[pPos] == findNodeIndex(nodes, parent) &&
           0 <= insPos <= |oldTr| &&
           newTr == ShiftSeq(oldTr, pos)[..insPos] + [pos] + ShiftSeq(oldTr, pos)[insPos..] &&
           (collectSideChildren(nodes, parent, side) == [] ==>
             insPos == (if side.right? then pPos + 1 else pPos)))
  decreases fuel, 0, 0
{
  DepthParentStrictIfNonRoot(nodes, u);
  integrateInsert_ensures(nodes, id, parent, side, value);
  InsertIndexMap(nodes, id, parent, side, value, u);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  var u' := ShiftIdx(u, pos);
  var lefts := collectSideChildren(nodes, nodes[u].id, Side.left);
  var rights := collectSideChildren(nodes, nodes[u].id, Side.right);
  var cIdx := SideChildIndex(nodes, u, c, Side.left);
  var iL, pL := TraverseChildrenAfterInsertSplice(
    nodes, id, parent, side, value, u, lefts, cIdx, fuel - 1
  );
  if idEq(nodes[u].id, parent) { FindNodeUnique(nodes, u, parent); assert false; }
  CollectSideChildrenAfterInsertOtherFrom(nodes, id, parent, side, value, nodes[u].id, Side.left, 1);
  OtherSideChildrenUnchanged(nodes, id, parent, side, value, u, c, Side.right, fuel - 1);
  var lefts' := collectSideChildren(nodes', nodes'[u'].id, Side.left);
  var rights' := collectSideChildren(nodes', nodes'[u'].id, Side.right);
  TraverseChildrenEqArgs(nodes', lefts', ShiftSeq(lefts, pos), fuel - 1);
  TraverseSubtreeUnfoldStep(nodes, u, fuel);
  TraverseSubtreeUnfoldStep(nodes', u', fuel);
  var oldL := traverseChildren(nodes, lefts, 0, fuel - 1);
  var oldR := traverseChildren(nodes, rights, 0, fuel - 1);
  var newL := traverseChildren(nodes', lefts', 0, fuel - 1);
  var newR := traverseChildren(nodes', rights', 0, fuel - 1);
  SpliceLeftSeqHelper(oldL, u, oldR, newL, newR, pos, iL, pL, findNodeIndex(nodes, parent));
  insPos := iL;
  pPos := pL;
}

lemma {:fuel 0, 0} TraverseSubtreeAfterInsertSpliceRight(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  u: int, c: int, fuel: nat
) returns (insPos: int, pPos: int)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= u < |nodes| && u != findNodeIndex(nodes, parent)
  requires 1 <= c < |nodes| && idEq(nodes[c].parent, nodes[u].id) && nodes[c].side.right?
  requires InSubtree(nodes, c, findNodeIndex(nodes, parent))
  requires Depth(nodes, c) == Depth(nodes, u) + 1
  requires Depth(nodes, u) + fuel >= |nodes| + 2
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          1 <= pos <= |nodes| &&
          (var oldTr := traverseSubtree(nodes, u, fuel);
           var newTr := traverseSubtree(nodes', ShiftIdx(u, pos), fuel);
           0 <= pPos < |oldTr| && oldTr[pPos] == findNodeIndex(nodes, parent) &&
           0 <= insPos <= |oldTr| &&
           newTr == ShiftSeq(oldTr, pos)[..insPos] + [pos] + ShiftSeq(oldTr, pos)[insPos..] &&
           (collectSideChildren(nodes, parent, side) == [] ==>
             insPos == (if side.right? then pPos + 1 else pPos)))
  decreases fuel, 0, 0
{
  DepthParentStrictIfNonRoot(nodes, u);
  integrateInsert_ensures(nodes, id, parent, side, value);
  InsertIndexMap(nodes, id, parent, side, value, u);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  var u' := ShiftIdx(u, pos);
  var lefts := collectSideChildren(nodes, nodes[u].id, Side.left);
  var rights := collectSideChildren(nodes, nodes[u].id, Side.right);
  var cIdx := SideChildIndex(nodes, u, c, Side.right);
  var iR, pR := TraverseChildrenAfterInsertSplice(
    nodes, id, parent, side, value, u, rights, cIdx, fuel - 1
  );
  if idEq(nodes[u].id, parent) { FindNodeUnique(nodes, u, parent); assert false; }
  CollectSideChildrenAfterInsertOtherFrom(nodes, id, parent, side, value, nodes[u].id, Side.right, 1);
  OtherSideChildrenUnchanged(nodes, id, parent, side, value, u, c, Side.left, fuel - 1);
  var lefts' := collectSideChildren(nodes', nodes'[u'].id, Side.left);
  var rights' := collectSideChildren(nodes', nodes'[u'].id, Side.right);
  TraverseChildrenEqArgs(nodes', rights', ShiftSeq(rights, pos), fuel - 1);
  TraverseSubtreeUnfoldStep(nodes, u, fuel);
  TraverseSubtreeUnfoldStep(nodes', u', fuel);
  var oldL := traverseChildren(nodes, lefts, 0, fuel - 1);
  var oldR := traverseChildren(nodes, rights, 0, fuel - 1);
  var newL := traverseChildren(nodes', lefts', 0, fuel - 1);
  var newR := traverseChildren(nodes', rights', 0, fuel - 1);
  SpliceRightSeqHelper(oldL, u, oldR, newL, newR, pos, iR, pR, findNodeIndex(nodes, parent));
  insPos := |oldL| + 1 + iR;
  pPos := |oldL| + 1 + pR;
}

lemma {:isolate_assertions} {:fuel 0, 0} TraverseChildrenAfterInsertSplice(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  parentIdx: int, children: seq<int>, cIdx: int, fuel: nat
) returns (insPos: int, pPos: int)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= parentIdx < |nodes| && |children| <= |nodes| && 0 <= cIdx < |children|
  requires forall k :: 0 <= k < |children| ==>
             1 <= children[k] < |nodes| && idEq(nodes[children[k]].parent, nodes[parentIdx].id)
  requires forall a, b :: 0 <= a < b < |children| ==> children[a] < children[b]
  requires InSubtree(nodes, children[cIdx], findNodeIndex(nodes, parent))
  requires Depth(nodes, parentIdx) + fuel >= |nodes| + 1
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          1 <= pos <= |nodes| &&
          (var oldC := traverseChildren(nodes, children, 0, fuel);
           var newC := traverseChildren(nodes', ShiftSeq(children, pos), 0, fuel);
           0 <= pPos < |oldC| && oldC[pPos] == findNodeIndex(nodes, parent) &&
           0 <= insPos <= |oldC| &&
           newC == ShiftSeq(oldC, pos)[..insPos] + [pos] + ShiftSeq(oldC, pos)[insPos..] &&
           (collectSideChildren(nodes, parent, side) == [] ==>
             insPos == (if side.right? then pPos + 1 else pPos)))
  decreases fuel, 1
{
  integrateInsert_ensures(nodes, id, parent, side, value);
  InsertPosPositive(nodes, id);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  var pIdx := findNodeIndex(nodes, parent);
  var c := children[cIdx];
  var pre := children[..cIdx];
  var suf := children[cIdx + 1..];
  DepthParentStrict(nodes, c);
  FindNodeUnique(nodes, parentIdx, nodes[parentIdx].id);
  assert Depth(nodes, c) == Depth(nodes, parentIdx) + 1;

  TraverseChildrenSplitAt(nodes, children, cIdx, fuel);
  ShiftSeqSplitAt(children, cIdx, pos);
  var sCh := ShiftSeq(children, pos);
  TraverseChildrenSplitAt(nodes', sCh, cIdx, fuel);
  ChildrenSliceAfterInsertUnchanged(nodes, id, parent, side, value, parentIdx, c, pre, fuel);
  ChildrenSliceAfterInsertUnchanged(nodes, id, parent, side, value, parentIdx, c, suf, fuel);
  var iC, pC := TraverseSubtreeAfterInsertSplice(nodes, id, parent, side, value, c, fuel);

  var tPre := traverseChildren(nodes, pre, 0, fuel);
  var tC := traverseSubtree(nodes, c, fuel);
  var tSuf := traverseChildren(nodes, suf, 0, fuel);
  var newPre := traverseChildren(nodes', sCh[..cIdx], 0, fuel);
  var newTC := traverseSubtree(nodes', sCh[cIdx], fuel);
  var newSuf := traverseChildren(nodes', sCh[cIdx + 1..], 0, fuel);
  TraverseChildrenEqArgs(nodes', sCh[..cIdx], ShiftSeq(pre, pos), fuel);
  TraverseChildrenEqArgs(nodes', sCh[cIdx + 1..], ShiftSeq(suf, pos), fuel);
  SpliceChildrenSeqHelper(tPre, tC, tSuf, newPre, newTC, newSuf, pos, iC, pC, pIdx);
  insPos := |tPre| + iC;
  pPos := |tPre| + pC;
}

/**
 * Master Insert-Splice Lemma + Theorem 11 (Strong List Specification — Relative Order Stability):
 * Integrating ANY fresh insert preserves the relative order of ALL existing elements in `traverseTree`
 * (splicing the new node at one exact index `insPos`).
 */
lemma TraverseAfterInsert(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string
) returns (insPos: int, pPos: int)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          1 <= pos <= |nodes| &&
          (var oldTr := traverseTree(nodes);
           var newTr := traverseTree(nodes');
           0 <= pPos < |oldTr| && oldTr[pPos] == findNodeIndex(nodes, parent) &&
           0 <= insPos <= |oldTr| &&
           newTr == ShiftSeq(oldTr, pos)[..insPos] + [pos] + ShiftSeq(oldTr, pos)[insPos..] &&
           (collectSideChildren(nodes, parent, side) == [] ==>
             insPos == (if side.right? then pPos + 1 else pPos)))
{
  var pIdx := findNodeIndex(nodes, parent);
  ValidTreeReachesRoot(nodes, pIdx);
  var d := RootDepthBound(nodes, pIdx, |nodes|);
  IsAncestorMono(nodes, 0, pIdx, d, |nodes|);
  assert InSubtree(nodes, 0, pIdx);
  assert Depth(nodes, 0) == 0;
  TraverseSubtreeFuelExact(nodes, 0, |nodes| + 1, |nodes| + 2);
  InsertPosPositive(nodes, id);
  var pos := findInsertPos(nodes, id);
  assert ShiftIdx(0, pos) == 0;
  insPos, pPos := TraverseSubtreeAfterInsertSplice(nodes, id, parent, side, value, 0, |nodes| + 2);
}

lemma InsertPreservesRelativeOrder(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  i: int, j: int
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= i < j < |traverseTree(nodes)|
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          (var oldTr := traverseTree(nodes);
           var newTr := traverseTree(nodes');
           exists i', j' ::
             0 <= i' < j' < |newTr| &&
             newTr[i'] == ShiftIdx(oldTr[i], pos) &&
             newTr[j'] == ShiftIdx(oldTr[j], pos))
{
  var pos := findInsertPos(nodes, id);
  var oldTr := traverseTree(nodes);
  var insPos, _ := TraverseAfterInsert(nodes, id, parent, side, value);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  var newTr := traverseTree(nodes');
  var sOld := ShiftSeq(oldTr, pos);
  assert newTr == (sOld[..insPos] + [pos]) + sOld[insPos..];
  var i' := if i < insPos then i else i + 1;
  var j' := if j < insPos then j else j + 1;
  assert 0 <= i' < j' < |newTr|;
  if i < insPos {
    assert newTr[i'] == sOld[..insPos][i] == sOld[i] == ShiftIdx(oldTr[i], pos);
  } else {
    assert newTr[i'] == sOld[insPos..][i - insPos] == sOld[i] == ShiftIdx(oldTr[i], pos);
  }
  if j < insPos {
    assert newTr[j'] == sOld[..insPos][j] == sOld[j] == ShiftIdx(oldTr[j], pos);
  } else {
    assert newTr[j'] == sOld[insPos..][j - insPos] == sOld[j] == ShiftIdx(oldTr[j], pos);
  }
}

// ── 10c. Exact Local Insert Placement (`planInsert`) & Backward Prepending ──

lemma LeftmostDescendantFirst(nodes: seq<FugueNode>, u: int, fuel: nat)
  requires isValidTree(nodes) && 0 <= u < |nodes|
  requires Depth(nodes, u) + fuel >= |nodes| + 1
  ensures var lm := leftmostDescendant(nodes, u, fuel);
          var tr := traverseSubtree(nodes, u, fuel);
          0 <= lm < |nodes| &&
          collectSideChildren(nodes, nodes[lm].id, Side.left) == [] &&
          |tr| >= 1 && tr[0] == lm &&
          InSubtree(nodes, u, lm)
  decreases fuel
{
  DepthParentStrictIfNonRoot(nodes, u);
  assert fuel >= 1;
  var lefts := collectSideChildren(nodes, nodes[u].id, Side.left);
  if lefts == [] {
    assert leftmostDescendant(nodes, u, fuel) == u;
    assert traverseChildren(nodes, lefts, 0, fuel - 1) == [];
  } else {
    var c := lefts[0];
    DepthParentStrict(nodes, c);
    FindNodeUnique(nodes, u, nodes[u].id);
    assert Depth(nodes, c) == Depth(nodes, u) + 1;
    LeftmostDescendantFirst(nodes, c, fuel - 1);
    var lm := leftmostDescendant(nodes, c, fuel - 1);
    assert IsAncestorIn(nodes, u, c, 1);
    AncestorTransitive(nodes, u, c, lm);
  }
}

lemma LeftmostDescendantFuelExact(nodes: seq<FugueNode>, u: int, f1: nat, f2: nat)
  requires isValidTree(nodes) && 0 <= u < |nodes|
  requires Depth(nodes, u) + f1 >= |nodes| && f1 <= f2
  ensures leftmostDescendant(nodes, u, f1) == leftmostDescendant(nodes, u, f2)
  decreases f1
{
  DepthParentStrictIfNonRoot(nodes, u);
  var lefts := collectSideChildren(nodes, nodes[u].id, Side.left);
  if lefts != [] {
    var c := lefts[0];
    DepthParentStrict(nodes, c);
    FindNodeUnique(nodes, u, nodes[u].id);
    assert Depth(nodes, c) == Depth(nodes, u) + 1 <= |nodes|;
    assert f1 >= 1;
    LeftmostDescendantFuelExact(nodes, c, f1 - 1, f2 - 1);
  }
}

lemma SeqAdjacentInConcat<T>(pre: seq<T>, mid: seq<T>, suf: seq<T>, k: int, a: T, b: T)
  requires 0 <= k && k + 1 < |mid| && mid[k] == a && mid[k + 1] == b
  ensures var full := pre + (mid + suf);
          0 <= |pre| + k && |pre| + k + 1 < |full| &&
          full[|pre| + k] == a && full[|pre| + k + 1] == b
{
  var full := pre + (mid + suf);
  var idx := |pre| + k;
  assert full[idx] == (mid + suf)[k] == mid[k];
  assert full[idx + 1] == (mid + suf)[k + 1] == mid[k + 1];
}

lemma {:isolate_assertions} AdjacentInChildrenStep(
  nodes: seq<FugueNode>, children: seq<int>, cIdx: int, a: int, b: int, kC: int, fuel: nat
) returns (posInC: int)
  requires isValidTree(nodes) && |children| <= |nodes| && 0 <= cIdx < |children|
  requires forall m :: 0 <= m < |children| ==> 0 <= children[m] < |nodes|
  requires var tC := traverseSubtree(nodes, children[cIdx], fuel);
           0 <= kC && kC + 1 < |tC| && tC[kC] == a && tC[kC + 1] == b
  ensures var all := traverseChildren(nodes, children, 0, fuel);
          0 <= posInC && posInC + 1 < |all| && all[posInC] == a && all[posInC + 1] == b
{
  var c := children[cIdx];
  var pre := children[..cIdx];
  var suf := children[cIdx + 1..];
  assert children == pre + ([c] + suf);
  assert |pre| + (1 + |suf|) == |children| <= |nodes|;
  assert 1 + |suf| <= |nodes|;
  TraverseChildrenConcat(nodes, pre, [c] + suf, fuel);
  TraverseChildrenConcat(nodes, [c], suf, fuel);
  var tPre := traverseChildren(nodes, pre, 0, fuel);
  var tC := traverseSubtree(nodes, c, fuel);
  var tSuf := traverseChildren(nodes, suf, 0, fuel);
  assert traverseChildren(nodes, [c], 0, fuel) == tC;
  assert traverseChildren(nodes, children, 0, fuel) == tPre + (tC + tSuf);
  SeqAdjacentInConcat(tPre, tC, tSuf, kC, a, b);
  posInC := |tPre| + kC;
}

lemma SeqAdjInLeft(lo: seq<int>, root: int, ro: seq<int>, posL: int, a: int, b: int)
  requires 0 <= posL && posL + 1 < |lo| && lo[posL] == a && lo[posL + 1] == b
  ensures var full := (lo + [root]) + ro;
          0 <= posL && posL + 1 < |full| && full[posL] == a && full[posL + 1] == b
{}

lemma SeqAdjInRight(lo: seq<int>, root: int, ro: seq<int>, posR: int, a: int, b: int)
  requires 0 <= posR && posR + 1 < |ro| && ro[posR] == a && ro[posR + 1] == b
  ensures var full := (lo + [root]) + ro;
          var idx := |lo| + 1 + posR;
          0 <= idx && idx + 1 < |full| && full[idx] == a && full[idx + 1] == b
{}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} {:fuel traverseSubtree, 0, 0} {:fuel traverseChildren, 0, 0} {:fuel collectSideChildrenFrom, 0, 0} AdjacentInSubtreePreservedUp(
  nodes: seq<FugueNode>, root: int, target: int, a: int, b: int, k: int, fuel: nat
) returns (tPos: int)
  requires isValidTree(nodes) && 0 <= root < |nodes| && 0 <= target < |nodes|
  requires Depth(nodes, root) + fuel >= |nodes| + 1
  requires InSubtree(nodes, root, target)
  requires var sub := traverseSubtree(nodes, target, fuel);
           0 <= k && k + 1 < |sub| && sub[k] == a && sub[k + 1] == b
  ensures var tr := traverseSubtree(nodes, root, fuel);
          0 <= tPos && tPos + 1 < |tr| && tr[tPos] == a && tr[tPos + 1] == b
  decreases fuel
{
  if root == target {
    tPos := k;
  } else {
    var c := ParentStepChild(nodes, root, target);
    DepthParentStrictIfNonRoot(nodes, target);
    AncestorDepthStrict(nodes, c, target, |nodes|);
    TraverseSubtreeFuelExact(nodes, target, fuel - 1, fuel);
    var kC := AdjacentInSubtreePreservedUp(nodes, c, target, a, b, k, fuel - 1);
    var lefts := collectSideChildren(nodes, nodes[root].id, Side.left);
    var rights := collectSideChildren(nodes, nodes[root].id, Side.right);
    var lo := traverseChildren(nodes, lefts, 0, fuel - 1);
    var ro := traverseChildren(nodes, rights, 0, fuel - 1);
    TraverseSubtreeUnfoldStep(nodes, root, fuel);
    if nodes[c].side.left? {
      CollectSideChildrenComplete(nodes, nodes[root].id, Side.left, 1, c);
      var cIdx :| 0 <= cIdx < |lefts| && lefts[cIdx] == c;
      assert |lefts| <= |nodes| && lefts[cIdx] == c;
      var posL := AdjacentInChildrenStep(nodes, lefts, cIdx, a, b, kC, fuel - 1);
      SeqAdjInLeft(lo, root, ro, posL, a, b);
      tPos := posL;
    } else {
      CollectSideChildrenComplete(nodes, nodes[root].id, Side.right, 1, c);
      var cIdx :| 0 <= cIdx < |rights| && rights[cIdx] == c;
      assert |rights| <= |nodes| && rights[cIdx] == c;
      var posR := AdjacentInChildrenStep(nodes, rights, cIdx, a, b, kC, fuel - 1);
      SeqAdjInRight(lo, root, ro, posR, a, b);
      tPos := |lo| + 1 + posR;
    }
  }
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} FilterVisibleShifted(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  s: seq<int>, idx: int
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires forall k :: 0 <= k < |s| ==> 0 <= s[k] < |nodes|
  requires 0 <= idx <= |s|
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          filterVisibleFrom(nodes', ShiftSeq(s, pos), idx) ==
            ShiftSeq(filterVisibleFrom(nodes, s, idx), pos)
  decreases |s| - idx
{
  integrateInsert_ensures(nodes, id, parent, side, value);
  InsertPosPositive(nodes, id);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);
  if idx < |s| {
    InsertIndexMap(nodes, id, parent, side, value, s[idx]);
    FilterVisibleShifted(nodes, id, parent, side, value, s, idx + 1);
    if !nodes[s[idx]].deleted {
      ShiftSeqConcat([s[idx]], filterVisibleFrom(nodes, s, idx + 1), pos);
    }
  }
}

lemma RenderFromOrderShifted(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  s: seq<int>, idx: int
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires forall k :: 0 <= k < |s| ==> 0 <= s[k] < |nodes|
  requires 0 <= idx <= |s|
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          isValidTree(nodes') &&
          renderFromOrder(nodes', ShiftSeq(s, pos), idx) == renderFromOrder(nodes, s, idx)
  decreases |s| - idx
{
  integrateInsert_ensures(nodes, id, parent, side, value);
  InsertPosPositive(nodes, id);
  var pos := findInsertPos(nodes, id);
  if idx < |s| {
    InsertIndexMap(nodes, id, parent, side, value, s[idx]);
    RenderFromOrderShifted(nodes, id, parent, side, value, s, idx + 1);
  }
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} PlanInsertValidParent(nodes: seq<FugueNode>, visIdx: int)
  requires isValidTree(nodes) && 0 <= visIdx <= visibleCount(nodes)
  ensures var plan := planInsert(nodes, visIdx);
          !(isRootId(plan.parent) && plan.side.left?)
{
  var vis := visibleOrder(nodes);
  var leftIdx := if visIdx == 0 then 0 else vis[visIdx - 1];
  var rights := collectSideChildren(nodes, nodes[leftIdx].id, Side.right);
  if rights != [] {
    var r0 := rights[0];
    DepthParentStrict(nodes, r0);
    assert Depth(nodes, r0) >= 1;
    LeftmostDescendantFirst(nodes, r0, |nodes| + 1);
    LeftmostDescendantFuelExact(nodes, r0, |nodes|, |nodes| + 1);
    var lm := leftmostDescendant(nodes, r0, |nodes|);
    AncestorDepthStrict(nodes, r0, lm, |nodes|);
    assert Depth(nodes, lm) >= 1;
    assert lm != 0;
  }
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} {:fuel traverseSubtree, 0, 0} {:fuel traverseChildren, 0, 0} {:fuel collectSideChildrenFrom, 0, 0} LeftAndRightOriginAdjacent(
  nodes: seq<FugueNode>, leftIdx: int
) returns (tAdj: int, lm: int)
  requires isValidTree(nodes) && 0 <= leftIdx < |nodes|
  requires |collectSideChildren(nodes, nodes[leftIdx].id, Side.right)| > 0
  ensures var rights := collectSideChildren(nodes, nodes[leftIdx].id, Side.right);
          var tr := traverseTree(nodes);
          lm == leftmostDescendant(nodes, rights[0], |nodes|) &&
          0 <= lm < |nodes| &&
          collectSideChildren(nodes, nodes[lm].id, Side.left) == [] &&
          0 <= tAdj && tAdj + 1 < |tr| &&
          tr[tAdj] == leftIdx && tr[tAdj + 1] == lm
{
  var rights := collectSideChildren(nodes, nodes[leftIdx].id, Side.right);
  var r0 := rights[0];
  DepthParentStrict(nodes, r0);
  LeftmostDescendantFirst(nodes, r0, |nodes| + 1);
  LeftmostDescendantFuelExact(nodes, r0, |nodes|, |nodes| + 1);
  lm := leftmostDescendant(nodes, r0, |nodes|);

  var subL := traverseSubtree(nodes, leftIdx, |nodes| + 1);
  var leftL := collectSideChildren(nodes, nodes[leftIdx].id, Side.left);
  var loL := traverseChildren(nodes, leftL, 0, |nodes|);
  var roL := traverseChildren(nodes, rights, 0, |nodes|);
  TraverseSubtreeUnfoldStep(nodes, leftIdx, |nodes| + 1);
  assert subL == (loL + [leftIdx]) + roL;
  assert rights == [r0] + rights[1..];
  TraverseChildrenConcat(nodes, [r0], rights[1..], |nodes|);
  TraverseChildrenSingleton(nodes, r0, |nodes|);
  LeftmostDescendantFirst(nodes, r0, |nodes|);
  var trR0 := traverseSubtree(nodes, r0, |nodes|);
  assert traverseChildren(nodes, [r0], 0, |nodes|) == trR0;
  assert |trR0| >= 1 && trR0[0] == lm;
  assert |roL| >= 1 && roL[0] == lm;
  assert |loL| + 1 < |subL| && subL[|loL|] == leftIdx && subL[|loL| + 1] == lm;

  ValidTreeReachesRoot(nodes, leftIdx);
  var dL := RootDepthBound(nodes, leftIdx, |nodes|);
  IsAncestorMono(nodes, 0, leftIdx, dL, |nodes|);
  assert Depth(nodes, 0) == 0 && InSubtree(nodes, 0, leftIdx);
  tAdj := AdjacentInSubtreePreservedUp(nodes, 0, leftIdx, leftIdx, lm, |loL|, |nodes| + 1);
}

lemma {:isolate_assertions} ProjectInsertSpliceToVisible(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string,
  tLeft: int, visIdx: int
)
  requires isValidTree(nodes) && isValidNodeId(id)
  requires !(isRootId(parent) && side.left?)
  requires findNodeIndex(nodes, parent) >= 0 && findNodeIndex(nodes, id) < 0
  requires 0 <= visIdx <= visibleCount(nodes)
  requires var tr := traverseTree(nodes);
           0 <= tLeft < |tr| &&
           |filterVisibleFrom(nodes, tr[..tLeft + 1], 0)| == visIdx
  requires var pos := findInsertPos(nodes, id);
           var nodes' := integrateInsert(nodes, id, parent, side, value);
           var tr := traverseTree(nodes);
           isValidTree(nodes') &&
           1 <= pos <= |nodes| &&
           traverseTree(nodes') ==
             ShiftSeq(tr, pos)[..tLeft + 1] + [pos] + ShiftSeq(tr, pos)[tLeft + 1..]
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, parent, side, value);
          var vis := visibleOrder(nodes);
          isValidTree(nodes') &&
          visibleOrder(nodes') == ShiftSeq(vis[..visIdx], pos) + [pos] + ShiftSeq(vis[visIdx..], pos) &&
          visibleCount(nodes') == visibleCount(nodes) + 1 &&
          idEq(nodeAtVisibleIndex(nodes', visIdx), id) &&
          visibleIndexOf(nodes', id) == visIdx &&
          renderText(nodes') ==
            renderFromOrder(nodes, vis[..visIdx], 0) + value + renderFromOrder(nodes, vis[visIdx..], 0)
{
  var tr := traverseTree(nodes);
  var vis := visibleOrder(nodes);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, side, value);

  var pre := tr[..tLeft + 1];
  var suf := tr[tLeft + 1..];
  assert tr == pre + suf;
  ShiftSeqConcat(pre, suf, pos);
  var sPre := ShiftSeq(pre, pos);
  var sSuf := ShiftSeq(suf, pos);
  assert ShiftSeq(tr, pos) == sPre + sSuf;
  assert ShiftSeq(tr, pos)[..tLeft + 1] == sPre;
  assert ShiftSeq(tr, pos)[tLeft + 1..] == sSuf;
  assert traverseTree(nodes') == sPre + ([pos] + sSuf);

  forall k | 0 <= k < |sPre| ensures 0 <= sPre[k] < |nodes'| {
    InsertIndexMap(nodes, id, parent, side, value, pre[k]);
  }
  forall k | 0 <= k < |sSuf| ensures 0 <= sSuf[k] < |nodes'| {
    InsertIndexMap(nodes, id, parent, side, value, suf[k]);
  }

  FilterVisibleConcat(nodes, pre, suf, 0);
  var visPre := filterVisibleFrom(nodes, pre, 0);
  var visSuf := filterVisibleFrom(nodes, suf, 0);
  assert vis == visPre + visSuf && |visPre| == visIdx;
  assert vis[..visIdx] == visPre && vis[visIdx..] == visSuf;

  FilterVisibleConcat(nodes', sPre, [pos] + sSuf, 0);
  FilterVisibleConcat(nodes', [pos], sSuf, 0);
  FilterVisibleShifted(nodes, id, parent, side, value, pre, 0);
  FilterVisibleShifted(nodes, id, parent, side, value, suf, 0);
  assert !nodes'[pos].deleted;
  assert filterVisibleFrom(nodes', [pos], 0) == [pos];
  assert visibleOrder(nodes') == ShiftSeq(visPre, pos) + [pos] + ShiftSeq(visSuf, pos);

  VisibleIndexBijection(nodes');
  assert nodes'[pos].id == id;
  assert idEq(nodeAtVisibleIndex(nodes', visIdx), id);
  assert visibleIndexOf(nodes', id) == visIdx;

  RenderFromOrderConcat(nodes', ShiftSeq(visPre, pos), [pos] + ShiftSeq(visSuf, pos), 0);
  RenderFromOrderConcat(nodes', [pos], ShiftSeq(visSuf, pos), 0);
  RenderFromOrderShifted(nodes, id, parent, side, value, visPre, 0);
  RenderFromOrderShifted(nodes, id, parent, side, value, visSuf, 0);
  assert renderFromOrder(nodes', [pos], 0) == value;
}

/**
 * Theorem 12 (Strong List Specification — Exact Local Insert Placement):
 * For ANY valid Fugue tree `nodes`, ANY cursor offset `0 <= visIdx <= visibleCount(nodes)`,
 * and ANY fresh `id` & `value`: integrating `planInsert(nodes, visIdx)` places `id` at
 * EXACT visible index `visIdx` and splices `value` into `renderText` at `visIdx`!
 */
lemma {:isolate_assertions} PlanInsertExactPlacement(
  nodes: seq<FugueNode>, visIdx: int, id: FugueId, value: string
)
  requires isValidTree(nodes) && isValidNodeId(id) && findNodeIndex(nodes, id) < 0
  requires 0 <= visIdx <= visibleCount(nodes)
  ensures var plan := planInsert(nodes, visIdx);
          !(isRootId(plan.parent) && plan.side.left?) &&
          var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, plan.parent, plan.side, value);
          var vis := visibleOrder(nodes);
          isValidTree(nodes') &&
          visibleOrder(nodes') == ShiftSeq(vis[..visIdx], pos) + [pos] + ShiftSeq(vis[visIdx..], pos) &&
          visibleCount(nodes') == visibleCount(nodes) + 1 &&
          idEq(nodeAtVisibleIndex(nodes', visIdx), id) &&
          visibleIndexOf(nodes', id) == visIdx &&
          renderText(nodes') ==
            renderFromOrder(nodes, vis[..visIdx], 0) + value + renderFromOrder(nodes, vis[visIdx..], 0)
{
  PlanInsertValidParent(nodes, visIdx);
  TraversalBijection(nodes);
  var tr := traverseTree(nodes);
  var vis := visibleOrder(nodes);
  var plan := planInsert(nodes, visIdx);
  var leftIdx := if visIdx == 0 then 0 else vis[visIdx - 1];
  var rights := collectSideChildren(nodes, nodes[leftIdx].id, Side.right);

  var tLeft: int;
  if visIdx == 0 {
    var rootLefts := collectSideChildren(nodes, nodes[0].id, Side.left);
    assert rootLefts == [] by {
      if |rootLefts| > 0 {
        NoLeftRootChildrenElim(nodes, 0, rootLefts[0]);
      }
    }
    assert traverseChildren(nodes, rootLefts, 0, |nodes|) == [];
    assert tr[0] == 0;
    tLeft := 0;
    assert |filterVisibleFrom(nodes, tr[..1], 0)| == 0;
  } else {
    tLeft := FilterVisiblePrefixIndex(nodes, tr, 0, visIdx - 1);
    assert tr[tLeft] == leftIdx && !nodes[leftIdx].deleted;
    assert tr[..tLeft + 1] == tr[..tLeft] + [leftIdx];
    FilterVisibleConcat(nodes, tr[..tLeft], [leftIdx], 0);
    assert |filterVisibleFrom(nodes, tr[..tLeft + 1], 0)| == visIdx;
  }

  var insPos, pPos := TraverseAfterInsert(nodes, id, plan.parent, plan.side, value);
  assert insPos == tLeft + 1 by {
    if rights == [] {
      assert plan == InsertPlan(nodes[leftIdx].id, Side.right);
      FindNodeUnique(nodes, leftIdx, nodes[leftIdx].id);
      assert tr[pPos] == leftIdx && tr[tLeft] == leftIdx;
      assert pPos == tLeft;
      assert insPos == pPos + 1;
    } else {
      var tAdj, lm := LeftAndRightOriginAdjacent(nodes, leftIdx);
      assert plan == InsertPlan(nodes[lm].id, Side.left);
      FindNodeUnique(nodes, lm, nodes[lm].id);
      assert tr[pPos] == lm;
      assert insPos == pPos;
      assert tAdj == tLeft;
      assert pPos == tAdj + 1;
    }
  }

  ProjectInsertSpliceToVisible(nodes, id, plan.parent, plan.side, value, tLeft, visIdx);
}

lemma {:isolate_assertions} LeftmostDescendantAfterAttachLeft(
  nodes: seq<FugueNode>, id: FugueId, targetIdx: int, value: string, u: int, fuel: nat
)
  requires isValidTree(nodes) && isValidNodeId(id) && findNodeIndex(nodes, id) < 0
  requires 1 <= targetIdx < |nodes| && 0 <= u < |nodes|
  requires collectSideChildren(nodes, nodes[targetIdx].id, Side.left) == []
  requires Depth(nodes, u) + fuel >= |nodes| + 1
  requires leftmostDescendant(nodes, u, fuel) == targetIdx
  ensures var pos := findInsertPos(nodes, id);
          var nodes' := integrateInsert(nodes, id, nodes[targetIdx].id, Side.left, value);
          isValidTree(nodes') &&
          1 <= pos <= |nodes| &&
          leftmostDescendant(nodes', ShiftIdx(u, pos), fuel + 1) == pos
  decreases fuel
{
  var parent := nodes[targetIdx].id;
  FindNodeUnique(nodes, targetIdx, parent);
  integrateInsert_ensures(nodes, id, parent, Side.left, value);
  InsertIndexMap(nodes, id, parent, Side.left, value, u);
  NewNodeHasNoChildren(nodes, id, parent, Side.left, value);
  var pos := findInsertPos(nodes, id);
  var nodes' := integrateInsert(nodes, id, parent, Side.left, value);
  DepthParentStrictIfNonRoot(nodes, u);
  assert fuel >= 1;

  var lefts := collectSideChildren(nodes, nodes[u].id, Side.left);
  if lefts == [] {
    assert u == targetIdx;
    var bL, aL := CollectSideChildrenAfterInsertSameFrom(nodes, id, parent, Side.left, value, 1);
    assert bL == [] && aL == [];
    assert collectSideChildren(nodes', nodes'[ShiftIdx(u, pos)].id, Side.left) == [pos];
    assert collectSideChildren(nodes', nodes'[pos].id, Side.left) == [];
    assert leftmostDescendant(nodes', pos, fuel) == pos;
    assert leftmostDescendant(nodes', ShiftIdx(u, pos), fuel + 1) == pos;
  } else {
    assert u != targetIdx;
    if idEq(nodes[u].id, parent) {
      FindNodeUnique(nodes, u, parent);
      assert false;
    }
    CollectSideChildrenAfterInsertOtherFrom(nodes, id, parent, Side.left, value, nodes[u].id, Side.left, 1);
    var lefts' := collectSideChildren(nodes', nodes'[ShiftIdx(u, pos)].id, Side.left);
    var c := lefts[0];
    assert lefts' == ShiftSeq(lefts, pos) && |lefts'| > 0 && lefts'[0] == ShiftIdx(c, pos);
    DepthParentStrict(nodes, c);
    FindNodeUnique(nodes, u, nodes[u].id);
    assert Depth(nodes, c) == Depth(nodes, u) + 1;
    LeftmostDescendantAfterAttachLeft(nodes, id, targetIdx, value, c, fuel - 1);
    assert leftmostDescendant(nodes', ShiftIdx(c, pos), fuel) == pos;
    assert leftmostDescendant(nodes', ShiftIdx(u, pos), fuel + 1) == pos;
  }
}

lemma {:fuel 0, 0} PlanInsertFromRightBranchResult(
  nodes1: seq<FugueNode>, visPos: int, leftIdx1: int, r0': int, pos: int, id1: FugueId, f: int
)
  requires isValidTree(nodes1) && 0 <= visPos <= visibleCount(nodes1)
  requires 0 <= leftIdx1 < |nodes1| && 0 <= pos < |nodes1| && 0 <= r0' < |nodes1|
  requires (visPos == 0 ==> leftIdx1 == 0) && (visPos > 0 ==> visibleOrder(nodes1)[visPos - 1] == leftIdx1)
  requires var rights1 := collectSideChildren(nodes1, nodes1[leftIdx1].id, Side.right);
           |rights1| > 0 && rights1[0] == r0'
  requires f == |nodes1| && leftmostDescendant(nodes1, r0', f) == pos && nodes1[pos].id == id1
  ensures planInsert(nodes1, visPos) == InsertPlan(id1, Side.left)
{
}

lemma {:fuel 0, 0} PlanInsertBeforeFreshNodeRightBranch(
  nodes: seq<FugueNode>, leftIdx: int, id1: FugueId, v1: string
)
  requires isValidTree(nodes) && isValidNodeId(id1) && findNodeIndex(nodes, id1) < 0
  requires 0 <= leftIdx < |nodes|
  requires |collectSideChildren(nodes, nodes[leftIdx].id, Side.right)| > 0
  ensures var rights := collectSideChildren(nodes, nodes[leftIdx].id, Side.right);
          var lm := leftmostDescendant(nodes, rights[0], |nodes|);
          1 <= lm < |nodes| &&
          var pos := findInsertPos(nodes, id1);
          var nodes1 := integrateInsert(nodes, id1, nodes[lm].id, Side.left, v1);
          isValidTree(nodes1) &&
          |nodes1| == |nodes| + 1 &&
          1 <= pos <= |nodes| &&
          var leftIdx1 := ShiftIdx(leftIdx, pos);
          var rights1 := collectSideChildren(nodes1, nodes1[leftIdx1].id, Side.right);
          |rights1| > 0 &&
          rights1[0] == ShiftIdx(rights[0], pos) &&
          leftmostDescendant(nodes1, ShiftIdx(rights[0], pos), |nodes| + 1) == pos &&
          nodes1[pos].id == id1
{
  var rights := collectSideChildren(nodes, nodes[leftIdx].id, Side.right);
  var r0 := rights[0];
  DepthParentStrict(nodes, r0);
  assert Depth(nodes, r0) >= 1;
  LeftmostDescendantFirst(nodes, r0, |nodes|);
  var lm := leftmostDescendant(nodes, r0, |nodes|);
  AncestorDepthStrict(nodes, r0, lm, |nodes|);
  assert Depth(nodes, lm) >= 1 && 1 <= lm < |nodes|;
  LeftmostDescendantAfterAttachLeft(nodes, id1, lm, v1, r0, |nodes|);
  var parent := nodes[lm].id;
  FindNodeUnique(nodes, lm, parent);
  integrateInsert_ensures(nodes, id1, parent, Side.left, v1);
  InsertIndexMap(nodes, id1, parent, Side.left, v1, leftIdx);
  var pos := findInsertPos(nodes, id1);
  var nodes1 := integrateInsert(nodes, id1, parent, Side.left, v1);
  CollectSideChildrenAfterInsertOtherFrom(
    nodes, id1, parent, Side.left, v1, nodes[leftIdx].id, Side.right, 1
  );
  var leftIdx1 := ShiftIdx(leftIdx, pos);
  var rights1 := collectSideChildren(nodes1, nodes1[leftIdx1].id, Side.right);
  assert rights1 == ShiftSeq(rights, pos);
  assert rights1[0] == ShiftIdx(r0, pos);
}

/**
 * Theorem 13 (Fugue Backward-Prepending Non-Interleaving):
 * Immediately after inserting a fresh character `id1` at `visPos` via `planInsert`,
 * prepending another character at the SAME `visPos` ALWAYS attaches as a `left` child
 * of `id1` — keeping the entire backward-prepended run inside `id1`'s single subtree
 * (which `FugueNonInterleaving` proves cannot interleave with any concurrent sibling run!).
 */
lemma {:fuel 0, 0} PlanInsertBeforeFreshNode(
  nodes: seq<FugueNode>, visPos: int, id1: FugueId, v1: string
)
  requires isValidTree(nodes) && isValidNodeId(id1) && findNodeIndex(nodes, id1) < 0
  requires 0 <= visPos <= visibleCount(nodes)
  ensures var plan1 := planInsert(nodes, visPos);
          !(isRootId(plan1.parent) && plan1.side.left?) &&
          (var nodes1 := integrateInsert(nodes, id1, plan1.parent, plan1.side, v1);
           isValidTree(nodes1) &&
           visPos <= visibleCount(nodes1) &&
           planInsert(nodes1, visPos) == InsertPlan(id1, Side.left))
{
  PlanInsertExactPlacement(nodes, visPos, id1, v1);
  var plan1 := planInsert(nodes, visPos);
  var pos := findInsertPos(nodes, id1);
  var nodes1 := integrateInsert(nodes, id1, plan1.parent, plan1.side, v1);
  NewNodeHasNoChildren(nodes, id1, plan1.parent, plan1.side, v1);

  var vis := visibleOrder(nodes);
  var leftIdx := if visPos == 0 then 0 else vis[visPos - 1];
  var leftIdx1 := ShiftIdx(leftIdx, pos);
  InsertIndexMap(nodes, id1, plan1.parent, plan1.side, v1, leftIdx);
  if visPos == 0 {
    assert leftIdx1 == 0;
  } else {
    assert visibleOrder(nodes1)[visPos - 1] == leftIdx1;
  }

  var rights := collectSideChildren(nodes, nodes[leftIdx].id, Side.right);
  if rights == [] {
    var bR, aR := CollectSideChildrenAfterInsertSameFrom(nodes, id1, plan1.parent, Side.right, v1, 1);
    assert bR == [] && aR == [];
    assert collectSideChildren(nodes1, nodes1[leftIdx1].id, Side.right) == [pos];
    assert collectSideChildren(nodes1, nodes1[pos].id, Side.left) == [];
    assert leftmostDescendant(nodes1, pos, |nodes1|) == pos;
    assert nodes1[pos].id == id1;
  } else {
    PlanInsertBeforeFreshNodeRightBranch(nodes, leftIdx, id1, v1);
    PlanInsertFromRightBranchResult(nodes1, visPos, leftIdx1, ShiftIdx(rights[0], pos), pos, id1, |nodes| + 1);
  }
}

// ═══════════════════════════════════════════════════════════════════════════
// ── 11. Verified Batch Validation, Op-Level Remapping, Exact DVV Sync &
//        Undo / Redo Exact Text Restoration (0 Axioms)
// ═══════════════════════════════════════════════════════════════════════════

// ── 11a. Theorem 14: Causal Batch Validator & Pairwise-Compatible Remapping ─

lemma BatchEqualsCausalTrace(nodes: seq<FugueNode>, ops: seq<FugueOp>, idx: int)
  requires isValidTree(nodes) && 0 <= idx <= |ops|
  ensures canApplyBatchFrom(nodes, ops, idx) <==> CausalTrace(nodes, ops[idx..])
  ensures canApplyBatchFrom(nodes, ops, idx) ==>
            applyOpBatchFrom(nodes, ops, idx) == ApplyTrace(nodes, ops[idx..])
  decreases |ops| - idx
{
  if idx == |ops| {
    assert ops[idx..] == [];
  } else {
    assert ops[idx..][0] == ops[idx];
    assert ops[idx..][1..] == ops[idx + 1..];
    if canApplyOp(nodes, ops[idx]) {
      applyOp_ensures(nodes, ops[idx]);
      BatchEqualsCausalTrace(applyOp(nodes, ops[idx]), ops, idx + 1);
    }
  }
}

method {:isolate_assertions} ApplyOpBatchCheckedExact(
  nodes: seq<FugueNode>, ops: seq<FugueOp>
) returns (res: BatchApplyResult)
  requires isValidTree(nodes)
  ensures isValidTree(res.nodes)
  ensures res.ok <==> CausalTrace(nodes, ops)
  ensures res.ok ==> res.nodes == ApplyTrace(nodes, ops)
  ensures !res.ok ==> res.nodes == nodes
{
  res := applyOpBatchChecked(nodes, ops);
  BatchEqualsCausalTrace(nodes, ops, 0);
  assert ops[0..] == ops;
}

/**
 * Theorem 14 (Structural Enforcement of PairwiseCompatible):
 * Remapping any two unsynced op batches onto distinct server-assigned replica IDs
 * (`rep1 != rep2`) produces batches whose combined sequence satisfies `PairwiseCompatible`
 * — structurally discharging the key assumption of `StrongEventualConsistency`!
 */
method {:isolate_assertions} RemapOpsPairwiseCompatible(
  u1: seq<FugueOp>, rep1: int, u2: seq<FugueOp>, rep2: int
) returns (r1: RemapOpsResult, r2: RemapOpsResult)
  requires rep1 > 0 && rep2 > 0 && rep1 != rep2
  ensures PairwiseCompatible(r1.ops)
  ensures PairwiseCompatible(r2.ops)
  ensures PairwiseCompatible(r1.ops + r2.ops)
{
  r1 := remapUnsyncedOps(u1, rep1);
  r2 := remapUnsyncedOps(u2, rep2);
  var combined := r1.ops + r2.ops;
  forall i, j | 0 <= i < |combined| && 0 <= j < |combined|
    ensures OpsCompatible(combined[i], combined[j])
  {
    if combined[i].insert? && combined[j].insert? && idEq(combined[i].id, combined[j].id) {
      if i < |r1.ops| && j < |r1.ops| {
        if i < j {
          assert r1.ops[i].id.counter < r1.ops[j].id.counter;
        } else if j < i {
          assert r1.ops[j].id.counter < r1.ops[i].id.counter;
        }
      } else if i >= |r1.ops| && j >= |r1.ops| {
        var ii := i - |r1.ops|;
        var jj := j - |r1.ops|;
        if ii < jj {
          assert r2.ops[ii].id.counter < r2.ops[jj].id.counter;
        } else if jj < ii {
          assert r2.ops[jj].id.counter < r2.ops[ii].id.counter;
        }
      } else if i < |r1.ops| && j >= |r1.ops| {
        assert combined[i].id.replica == rep1 && combined[j].id.replica == rep2;
      } else {
        assert combined[i].id.replica == rep2 && combined[j].id.replica == rep1;
      }
    }
  }
}

// ── 11b. Theorem 15: Exact DVV Membership & Complete Delta Sync ─────────────

lemma LookupDvvPrefixExact(entries: seq<DvvEntry>, replica: int, idx: int)
  requires 0 <= idx <= |entries|
  requires forall a, b :: 0 <= a < b < |entries| ==> entries[a].replica < entries[b].replica
  ensures (exists k :: idx <= k < |entries| && entries[k].replica == replica) ==>
            exists k :: idx <= k < |entries| && entries[k].replica == replica &&
              lookupDvvPrefixFrom(entries, replica, idx) == entries[k].prefix
  ensures (forall k :: idx <= k < |entries| ==> entries[k].replica != replica) ==>
            lookupDvvPrefixFrom(entries, replica, idx) == 0
  ensures forall k :: idx <= k < |entries| && entries[k].replica == replica ==>
            lookupDvvPrefixFrom(entries, replica, idx) == entries[k].prefix
  decreases |entries| - idx
{
  if idx < |entries| {
    if entries[idx].replica == replica {
      forall k | idx <= k < |entries| && entries[k].replica == replica
        ensures k == idx
      {
        if k > idx {
          assert entries[idx].replica < entries[k].replica;
        }
      }
    } else {
      LookupDvvPrefixExact(entries, replica, idx + 1);
    }
  }
}

lemma FindIdInListEquiv(ids: seq<FugueId>, target: FugueId, idx: int)
  requires 0 <= idx <= |ids|
  ensures (findIdInListFrom(ids, target, idx) >= 0) <==>
            (exists k :: idx <= k < |ids| && idEq(ids[k], target))
  decreases |ids| - idx
{
  if idx < |ids| {
    if idEq(ids[idx], target) {
      assert idx <= idx < |ids| && idEq(ids[idx], target);
    } else {
      FindIdInListEquiv(ids, target, idx + 1);
    }
  }
}

/**
 * Theorem 15a (Exact Dotted Version Vector Membership):
 * `computeVerifiedSyncState(nodes)` summarizes ANY valid Fugue tree with zero false
 * positives AND zero false negatives for both inserts and deletes.
 */
method {:isolate_assertions} DvvExactMembership(
  nodes: seq<FugueNode>
) returns (state: VerifiedSyncState)
  requires isValidTree(nodes)
  ensures forall op: FugueOp ::
    (op.insert? && isValidNodeId(op.id)) ==>
      (isOpKnownInDvv(state, op) <==> findNodeIndex(nodes, op.id) >= 1)
  ensures forall op: FugueOp ::
    (op.insert? && isValidNodeId(op.id)) ==>
      (isOpKnownInDvv(state, op) <==> findNodeIndex(nodes, op.id) >= 0)
  ensures forall op: FugueOp ::
    (op.delete? && !isRootId(op.target)) ==>
      (isOpKnownInDvv(state, op) <==>
        (findNodeIndex(nodes, op.target) >= 0 && nodes[findNodeIndex(nodes, op.target)].deleted))
{
  state := computeVerifiedSyncState(nodes);
  forall op: FugueOp
    ensures (op.insert? && isValidNodeId(op.id)) ==>
              (isOpKnownInDvv(state, op) <==> findNodeIndex(nodes, op.id) >= 1) &&
              (isOpKnownInDvv(state, op) <==> findNodeIndex(nodes, op.id) >= 0)
    ensures (op.delete? && !isRootId(op.target)) ==>
              (isOpKnownInDvv(state, op) <==>
                (findNodeIndex(nodes, op.target) >= 0 && nodes[findNodeIndex(nodes, op.target)].deleted))
  {
    match op {
      case insert(id, parent, side, value) =>
        if isValidNodeId(id) {
          LookupDvvPrefixExact(state.entries, id.replica, 0);
          FindIdInListEquiv(state.dots, id, 0);
          var prefix := lookupDvvPrefixFrom(state.entries, id.replica, 0);
          if isOpKnownInDvv(state, op) {
            if id.counter > 0 && id.counter <= prefix {
              assert exists k :: 0 <= k < |state.entries| && state.entries[k].replica == id.replica && prefix == state.entries[k].prefix;
              var k :| 0 <= k < |state.entries| && state.entries[k].replica == id.replica && prefix == state.entries[k].prefix;
              assert FugueId(state.entries[k].replica, id.counter) == id;
              assert findNodeIndex(nodes, id) >= 1;
            } else {
              var k :| 0 <= k < |state.dots| && idEq(state.dots[k], id);
              assert state.dots[k] == id;
              assert findNodeIndex(nodes, id) >= 1;
            }
          }
          if findNodeIndex(nodes, id) >= 0 {
            var m := findNodeIndex(nodes, id);
            assert idEq(nodes[m].id, id);
            if m == 0 {
              assert isRootId(nodes[0].id);
              assert false;
            }
            assert 1 <= m < |nodes| && nodes[m].id == id;
            if exists k :: 0 <= k < |state.entries| && state.entries[k].replica == id.replica && id.counter <= state.entries[k].prefix {
              var k :| 0 <= k < |state.entries| && state.entries[k].replica == id.replica && id.counter <= state.entries[k].prefix;
              assert prefix == state.entries[k].prefix;
              assert id.counter <= prefix;
            } else {
              var k :| 0 <= k < |state.dots| && idEq(state.dots[k], id);
              assert findIdInListFrom(state.dots, id, 0) >= 0;
            }
            assert isOpKnownInDvv(state, op);
          }
        }
      case delete(target) =>
        if !isRootId(target) {
          FindIdInListEquiv(state.deleted, target, 0);
          if isOpKnownInDvv(state, op) {
            var k :| 0 <= k < |state.deleted| && idEq(state.deleted[k], target);
            assert state.deleted[k] == target;
            assert findNodeIndex(nodes, target) >= 1 && nodes[findNodeIndex(nodes, target)].deleted;
          }
          if findNodeIndex(nodes, target) >= 0 && nodes[findNodeIndex(nodes, target)].deleted {
            var m := findNodeIndex(nodes, target);
            assert idEq(nodes[m].id, target);
            if m == 0 {
              assert isRootId(nodes[0].id);
              assert false;
            }
            assert 1 <= m < |nodes| && nodes[m].deleted;
            var k :| 0 <= k < |state.deleted| && idEq(state.deleted[k], nodes[m].id);
            assert idEq(state.deleted[k], target);
            assert isOpKnownInDvv(state, op);
          }
        }
    }
  }
}

lemma FilterDeltaMembership(
  opLog: seq<FugueOp>, remoteState: VerifiedSyncState, idx: int, op: FugueOp
)
  requires 0 <= idx <= |opLog|
  ensures (op in filterDeltaFrom(opLog, remoteState, idx)) <==>
            ((op in opLog[idx..]) && !isOpKnownInDvv(remoteState, op))
  decreases |opLog| - idx
{
  if idx == |opLog| {
    assert opLog[idx..] == [];
  } else {
    FilterDeltaMembership(opLog, remoteState, idx + 1, op);
    assert opLog[idx..] == [opLog[idx]] + opLog[idx + 1..];
  }
}

/**
 * Theorem 15b (Delta Sync Soundness, Completeness & Causal Order Preservation):
 * `exportDeltaVerified(opLog, computeVerifiedSyncState(remoteNodes))` exports an op
 * from `opLog` IF AND ONLY IF that op is missing from `remoteNodes`, preserving exact
 * causal log order.
 */
method {:isolate_assertions} ExportDeltaSoundAndComplete(
  opLog: seq<FugueOp>, remoteNodes: seq<FugueNode>
) returns (delta: seq<FugueOp>)
  requires isValidTree(remoteNodes)
  requires forall i :: 0 <= i < |opLog| ==>
    (opLog[i].insert? ==> isValidNodeId(opLog[i].id)) &&
    (opLog[i].delete? ==> !isRootId(opLog[i].target))
  ensures forall op :: op in delta ==> op in opLog
  ensures forall op :: op in opLog && op.insert? ==>
    (op in delta <==> findNodeIndex(remoteNodes, op.id) < 0)
  ensures forall op :: op in opLog && op.delete? ==>
    (op in delta <==> (findNodeIndex(remoteNodes, op.target) < 0 ||
                       !remoteNodes[findNodeIndex(remoteNodes, op.target)].deleted))
{
  var remoteState := DvvExactMembership(remoteNodes);
  delta := exportDeltaVerified(opLog, remoteState);
  assert opLog[0..] == opLog;
  forall op
    ensures op in delta <==> (op in opLog && !isOpKnownInDvv(remoteState, op))
  {
    FilterDeltaMembership(opLog, remoteState, 0, op);
  }
}

// ── 11c. Theorem 16: Undo / Redo Exact Text Restoration & Multi-Delete Order ─

/**
 * Theorem 16a (Undo Single Insert Restores Exact Text):
 * Inserting a fresh character at any `visPos` and immediately undoing it (deleting its ID)
 * restores `renderText(nodes)` identically.
 */
lemma {:isolate_assertions} UndoSingleInsertRestoresText(
  nodes: seq<FugueNode>, visPos: int, id: FugueId, value: string
)
  requires isValidTree(nodes) && isValidNodeId(id) && findNodeIndex(nodes, id) < 0
  requires 0 <= visPos <= visibleCount(nodes)
  ensures var plan := planInsert(nodes, visPos);
          !(isRootId(plan.parent) && plan.side.left?) &&
          var nodes1 := integrateInsert(nodes, id, plan.parent, plan.side, value);
          isValidTree(nodes1) &&
          findNodeIndex(nodes1, id) >= 0 &&
          var nodes2 := integrateDelete(nodes1, id);
          isValidTree(nodes2) &&
          renderText(nodes2) == renderText(nodes)
{
  PlanInsertExactPlacement(nodes, visPos, id, value);
  var plan := planInsert(nodes, visPos);
  var pos := findInsertPos(nodes, id);
  var nodes1 := integrateInsert(nodes, id, plan.parent, plan.side, value);
  var vis := visibleOrder(nodes);
  assert nodes1[pos].id == id;
  FindNodeUnique(nodes1, pos, id);
  assert nodeAtVisibleIndex(nodes1, visPos) == id;
  RenderAfterDelete(nodes1, visPos);
  var vis1 := visibleOrder(nodes1);
  assert vis1 == ShiftSeq(vis[..visPos], pos) + [pos] + ShiftSeq(vis[visPos..], pos);
  assert vis1[..visPos] == ShiftSeq(vis[..visPos], pos);
  assert vis1[visPos + 1..] == ShiftSeq(vis[visPos..], pos);
  RenderFromOrderShifted(nodes, id, plan.parent, plan.side, value, vis[..visPos], 0);
  RenderFromOrderShifted(nodes, id, plan.parent, plan.side, value, vis[visPos..], 0);
  assert vis == vis[..visPos] + vis[visPos..];
  RenderFromOrderConcat(nodes, vis[..visPos], vis[visPos..], 0);
}

lemma SeqSplitAt<T>(s: seq<T>, k: int)
  requires 0 <= k < |s|
  ensures s == s[..k] + ([s[k]] + s[k + 1..])
  ensures s[k..] == [s[k]] + s[k + 1..]
{}

/**
 * Theorem 16b (Undo Single Delete Restores Exact Text):
 * Anchoring to the left neighbor (`createAnchor(nodes, visIdx, AnchorBias.right)`),
 * deleting the character at `visIdx`, resolving the anchor, and re-inserting its value
 * with a fresh ID restores `renderText(nodes)` identically!
 */
lemma {:isolate_assertions} UndoSingleDeleteRestoresText(
  nodes: seq<FugueNode>, visIdx: int, restoreId: FugueId
)
  requires isValidTree(nodes)
  requires 0 <= visIdx < visibleCount(nodes)
  requires isValidNodeId(nodeAtVisibleIndex(nodes, visIdx))
  requires isValidNodeId(restoreId) && findNodeIndex(nodes, restoreId) < 0
  ensures var vis := visibleOrder(nodes);
          var targetId := nodeAtVisibleIndex(nodes, visIdx);
          var val := nodes[vis[visIdx]].value;
          var anchor := createAnchor(nodes, visIdx, AnchorBias.right);
          findNodeIndex(nodes, targetId) >= 0 &&
          var nodes1 := integrateDelete(nodes, targetId);
          isValidTree(nodes1) &&
          var restorePos := resolveAnchor(nodes1, anchor.id, anchor.bias);
          restorePos == visIdx &&
          0 <= restorePos <= visibleCount(nodes1) &&
          findNodeIndex(nodes1, restoreId) < 0 &&
          var plan := planInsert(nodes1, restorePos);
          !(isRootId(plan.parent) && plan.side.left?) &&
          var nodes2 := integrateInsert(nodes1, restoreId, plan.parent, plan.side, val);
          isValidTree(nodes2) &&
          renderText(nodes2) == renderText(nodes)
{
  var vis := visibleOrder(nodes);
  var targetId := nodeAtVisibleIndex(nodes, visIdx);
  var val := nodes[vis[visIdx]].value;
  var anchor := createAnchor(nodes, visIdx, AnchorBias.right);
  FindNodeUnique(nodes, vis[visIdx], targetId);
  RenderAfterDelete(nodes, visIdx);
  var nodes1 := integrateDelete(nodes, targetId);
  var vis1 := visibleOrder(nodes1);
  assert vis1 == vis[..visIdx] + vis[visIdx + 1..];
  assert vis1[..visIdx] == vis[..visIdx] && vis1[visIdx..] == vis[visIdx + 1..];

  // Key insight: left-neighbor "right" anchor is invariant across deleting `visIdx`!
  assert anchor == createAnchor(nodes1, visIdx, AnchorBias.right) by {
    if visIdx == 0 {
      assert anchor == CursorAnchor(FugueId(0, 0), AnchorBias.right);
    } else {
      assert |vis1| >= visIdx >= 1;
      assert vis1[visIdx - 1] == vis[visIdx - 1];
      assert nodes1[vis1[visIdx - 1]].id == nodes[vis[visIdx - 1]].id;
    }
  }
  CreateResolveAnchorRoundTrip(nodes1, visIdx, AnchorBias.right);
  assert resolveAnchor(nodes1, anchor.id, anchor.bias) == visIdx;

  // Fresh `restoreId` is also absent from `nodes1` (delete never changes IDs).
  assert findNodeIndex(nodes1, restoreId) < 0 by {
    if findNodeIndex(nodes1, restoreId) >= 0 {
      var k := findNodeIndex(nodes1, restoreId);
      assert idEq(nodes[k].id, restoreId);
      FindNodeUnique(nodes, k, restoreId);
    }
  }

  PlanInsertExactPlacement(nodes1, visIdx, restoreId, val);
  RenderFromOrderSameValues(nodes, nodes1, vis[..visIdx], 0);
  RenderFromOrderSameValues(nodes, nodes1, vis[visIdx + 1..], 0);
  SeqSplitAt(vis, visIdx);
  RenderFromOrderConcat(nodes, vis[..visIdx], [vis[visIdx]] + vis[visIdx + 1..], 0);
  RenderFromOrderConcat(nodes, [vis[visIdx]], vis[visIdx + 1..], 0);
  assert renderFromOrder(nodes, [vis[visIdx]], 0) == val;
}

lemma RenderFromOrderSingleton(nodes: seq<FugueNode>, idx: int)
  requires isValidTree(nodes) && 0 <= idx < |nodes|
  ensures renderFromOrder(nodes, [idx], 0) == nodes[idx].value
{}

lemma {:fuel 0, 0} DeleteAndInsertPreservesFreshId(
  nodes: seq<FugueNode>, targetId: FugueId, restoreId: FugueId,
  parent: FugueId, side: Side, val: string, otherFreshId: FugueId
)
  requires isValidTree(nodes) && isValidNodeId(targetId) && findNodeIndex(nodes, targetId) >= 0
  requires isValidNodeId(restoreId) && findNodeIndex(nodes, restoreId) < 0
  requires isValidNodeId(otherFreshId) && findNodeIndex(nodes, otherFreshId) < 0
  requires !idEq(otherFreshId, restoreId)
  requires !(isRootId(parent) && side.left?)
  requires var nodes1 := integrateDelete(nodes, targetId);
           isValidTree(nodes1) && findNodeIndex(nodes1, parent) >= 0 && findNodeIndex(nodes1, restoreId) < 0
  ensures var nodes1 := integrateDelete(nodes, targetId);
          var nodes2 := integrateInsert(nodes1, restoreId, parent, side, val);
          isValidTree(nodes2) && findNodeIndex(nodes2, otherFreshId) < 0
{
  integrateDelete_ensures(nodes, targetId);
  var nodes1 := integrateDelete(nodes, targetId);
  if findNodeIndex(nodes1, otherFreshId) >= 0 {
    var k := findNodeIndex(nodes1, otherFreshId);
    FindNodeUnique(nodes, k, otherFreshId);
  }
  integrateInsert_ensures(nodes1, restoreId, parent, side, val);
  var nodes2 := integrateInsert(nodes1, restoreId, parent, side, val);
  if findNodeIndex(nodes2, otherFreshId) >= 0 {
    var k := findNodeIndex(nodes2, otherFreshId);
    InsertMembership(nodes1, restoreId, parent, side, val, nodes2[k]);
    if nodes2[k] in nodes1 {
      var m :| 0 <= m < |nodes1| && nodes1[m] == nodes2[k];
      FindNodeUnique(nodes1, m, otherFreshId);
    }
  }
}

lemma {:fuel 0, 0} AnchorEqualAtPrefix(
  nodes: seq<FugueNode>, nodes2: seq<FugueNode>, visIdx: int
)
  requires isValidTree(nodes) && isValidTree(nodes2)
  requires 0 <= visIdx <= visibleCount(nodes) && visIdx <= visibleCount(nodes2)
  requires visIdx > 0 ==>
             nodes2[visibleOrder(nodes2)[visIdx - 1]].id == nodes[visibleOrder(nodes)[visIdx - 1]].id
  ensures createAnchor(nodes2, visIdx, AnchorBias.right) == createAnchor(nodes, visIdx, AnchorBias.right)
{
}

lemma {:isolate_assertions} {:fuel 0, 0} DeleteAndUndoPreservesLeftAnchor(
  nodes: seq<FugueNode>, visIdx: int, restoreId: FugueId, otherFreshId: FugueId
)
  requires isValidTree(nodes)
  requires 0 <= visIdx < visibleCount(nodes)
  requires isValidNodeId(nodeAtVisibleIndex(nodes, visIdx))
  requires isValidNodeId(restoreId) && findNodeIndex(nodes, restoreId) < 0
  requires isValidNodeId(otherFreshId) && findNodeIndex(nodes, otherFreshId) < 0
  requires !idEq(otherFreshId, restoreId)
  ensures var vis := visibleOrder(nodes);
          var targetId := nodeAtVisibleIndex(nodes, visIdx);
          var val := nodes[vis[visIdx]].value;
          var anchor := createAnchor(nodes, visIdx, AnchorBias.right);
          findNodeIndex(nodes, targetId) >= 0 &&
          var nodes1 := integrateDelete(nodes, targetId);
          isValidTree(nodes1) &&
          var restorePos := resolveAnchor(nodes1, anchor.id, anchor.bias);
          restorePos == visIdx &&
          0 <= restorePos <= visibleCount(nodes1) &&
          findNodeIndex(nodes1, restoreId) < 0 &&
          var plan := planInsert(nodes1, restorePos);
          !(isRootId(plan.parent) && plan.side.left?) &&
          var nodes2 := integrateInsert(nodes1, restoreId, plan.parent, plan.side, val);
          isValidTree(nodes2) &&
          visIdx <= visibleCount(nodes2) &&
          renderText(nodes2) == renderText(nodes) &&
          createAnchor(nodes2, visIdx, AnchorBias.right) == anchor &&
          findNodeIndex(nodes2, otherFreshId) < 0 &&
          renderFromOrder(nodes2, visibleOrder(nodes2)[..visIdx], 0) ==
            renderFromOrder(nodes, vis[..visIdx], 0) &&
          renderFromOrder(nodes2, visibleOrder(nodes2)[visIdx..], 0) ==
            renderFromOrder(nodes, vis[visIdx..], 0)
{
  var vis := visibleOrder(nodes);
  var targetId := nodeAtVisibleIndex(nodes, visIdx);
  var val := nodes[vis[visIdx]].value;
  var anchor := createAnchor(nodes, visIdx, AnchorBias.right);
  UndoSingleDeleteRestoresText(nodes, visIdx, restoreId);
  FindNodeUnique(nodes, vis[visIdx], targetId);
  RenderAfterDelete(nodes, visIdx);
  var nodes1 := integrateDelete(nodes, targetId);
  var vis1 := visibleOrder(nodes1);
  assert vis1 == vis[..visIdx] + vis[visIdx + 1..];
  assert vis1[..visIdx] == vis[..visIdx] && vis1[visIdx..] == vis[visIdx + 1..];

  var plan := planInsert(nodes1, visIdx);
  var insPos := findInsertPos(nodes1, restoreId);
  PlanInsertExactPlacement(nodes1, visIdx, restoreId, val);
  var nodes2 := integrateInsert(nodes1, restoreId, plan.parent, plan.side, val);
  var vis2 := visibleOrder(nodes2);
  assert vis2 == ShiftSeq(vis1[..visIdx], insPos) + [insPos] + ShiftSeq(vis1[visIdx..], insPos);
  assert vis2[..visIdx] == ShiftSeq(vis1[..visIdx], insPos);
  assert vis2[visIdx..] == [insPos] + ShiftSeq(vis1[visIdx..], insPos);

  if visIdx > 0 {
    IntegrateDeletePreservesFields(nodes, targetId);
    assert vis2[visIdx - 1] == ShiftIdx(vis1[visIdx - 1], insPos);
    InsertIndexMap(nodes1, restoreId, plan.parent, plan.side, val, vis1[visIdx - 1]);
    assert vis1[visIdx - 1] == vis[visIdx - 1];
    assert nodes2[vis2[visIdx - 1]].id == nodes1[vis1[visIdx - 1]].id;
    assert nodes1[vis[visIdx - 1]].id == nodes[vis[visIdx - 1]].id;
  }
  AnchorEqualAtPrefix(nodes, nodes2, visIdx);
  DeleteAndInsertPreservesFreshId(nodes, targetId, restoreId, plan.parent, plan.side, val, otherFreshId);

  RenderFromOrderShifted(nodes1, restoreId, plan.parent, plan.side, val, vis1[..visIdx], 0);
  RenderFromOrderSameValues(nodes, nodes1, vis[..visIdx], 0);
  var tail2 := ShiftSeq(vis1[visIdx..], insPos);
  RenderFromOrderConcat(nodes2, [insPos], tail2, 0);
  RenderFromOrderShifted(nodes1, restoreId, plan.parent, plan.side, val, vis1[visIdx..], 0);
  RenderFromOrderSameValues(nodes, nodes1, vis[visIdx + 1..], 0);
  RenderFromOrderSingleton(nodes2, insPos);
  SeqSplitAt(vis, visIdx);
  RenderFromOrderConcat(nodes, [vis[visIdx]], vis[visIdx + 1..], 0);
  RenderFromOrderSingleton(nodes, vis[visIdx]);
}

lemma {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} IntegrateDeletePreservesFields(nodes: seq<FugueNode>, target: FugueId)
  requires isValidTree(nodes) && isValidNodeId(target) && findNodeIndex(nodes, target) >= 0
  ensures var nodes1 := integrateDelete(nodes, target);
          isValidTree(nodes1) &&
          |nodes1| == |nodes| &&
          (forall k :: 0 <= k < |nodes| ==>
            nodes1[k].id == nodes[k].id && nodes1[k].value == nodes[k].value)
{
  integrateDelete_ensures(nodes, target);
}

/**
 * Theorem 16c (Multi-Step Consecutive Delete + Double Undo Preserves Exact Order):
 * Deleting two consecutive characters at `visIdx` (e.g., pressing Delete twice on
 * `"hi there"` -> `"i there"` -> `" there"`), then undoing both in LIFO order using
 * left-neighbor `"right"` anchors restores `"i there"` after Undo #1 and `"hi there"`
 * (NEVER `"ih there"`) after Undo #2!
 */
lemma {:isolate_assertions} {:fuel 0, 0} UndoTwoConsecutiveDeletesRestoresExactOrder(
  nodes: seq<FugueNode>, visIdx: int, restoreId2: FugueId, restoreId1: FugueId
)
  requires isValidTree(nodes)
  requires 0 <= visIdx && visIdx + 1 < visibleCount(nodes)
  requires isValidNodeId(nodeAtVisibleIndex(nodes, visIdx))
  requires isValidNodeId(nodeAtVisibleIndex(nodes, visIdx + 1))
  requires isValidNodeId(restoreId2) && findNodeIndex(nodes, restoreId2) < 0
  requires isValidNodeId(restoreId1) && findNodeIndex(nodes, restoreId1) < 0
  requires !idEq(restoreId1, restoreId2)
  ensures var vis := visibleOrder(nodes);
          var id1 := nodeAtVisibleIndex(nodes, visIdx);
          var id2 := nodeAtVisibleIndex(nodes, visIdx + 1);
          var v1 := nodes[vis[visIdx]].value;
          var v2 := nodes[vis[visIdx + 1]].value;
          var anchor1 := createAnchor(nodes, visIdx, AnchorBias.right);
          findNodeIndex(nodes, id1) >= 0 &&
          var nodes1 := integrateDelete(nodes, id1);
          isValidTree(nodes1) &&
          visIdx < visibleCount(nodes1) &&
          var anchor2 := createAnchor(nodes1, visIdx, AnchorBias.right);
          findNodeIndex(nodes1, id2) >= 0 &&
          var nodes2 := integrateDelete(nodes1, id2);
          isValidTree(nodes2) &&
          var pos2 := resolveAnchor(nodes2, anchor2.id, anchor2.bias);
          pos2 == visIdx &&
          findNodeIndex(nodes2, restoreId2) < 0 &&
          var plan2 := planInsert(nodes2, pos2);
          !(isRootId(plan2.parent) && plan2.side.left?) &&
          var nodes3 := integrateInsert(nodes2, restoreId2, plan2.parent, plan2.side, v2);
          isValidTree(nodes3) &&
          renderText(nodes3) == renderText(nodes1) &&
          var pos1 := resolveAnchor(nodes3, anchor1.id, anchor1.bias);
          pos1 == visIdx &&
          findNodeIndex(nodes3, restoreId1) < 0 &&
          var plan1 := planInsert(nodes3, pos1);
          !(isRootId(plan1.parent) && plan1.side.left?) &&
          var nodes4 := integrateInsert(nodes3, restoreId1, plan1.parent, plan1.side, v1);
          isValidTree(nodes4) &&
          renderText(nodes4) == renderText(nodes)
{
  var vis := visibleOrder(nodes);
  var id1 := nodeAtVisibleIndex(nodes, visIdx);
  var id2 := nodeAtVisibleIndex(nodes, visIdx + 1);
  var v1 := nodes[vis[visIdx]].value;
  var v2 := nodes[vis[visIdx + 1]].value;
  var anchor1 := createAnchor(nodes, visIdx, AnchorBias.right);

  // Step 1: Delete `id1` at `visIdx`
  FindNodeUnique(nodes, vis[visIdx], id1);
  RenderAfterDelete(nodes, visIdx);
  var nodes1 := integrateDelete(nodes, id1);
  var vis1 := visibleOrder(nodes1);
  assert vis1 == vis[..visIdx] + vis[visIdx + 1..];
  assert vis1[..visIdx] == vis[..visIdx] && vis1[visIdx..] == vis[visIdx + 1..];
  assert vis1[visIdx] == vis[visIdx + 1];
  assert nodes1[vis[visIdx + 1]].id == nodes[vis[visIdx + 1]].id;
  assert nodes1[vis[visIdx + 1]].value == nodes[vis[visIdx + 1]].value;
  assert nodeAtVisibleIndex(nodes1, visIdx) == id2;

  // Compute `renderText(nodes)` split BEFORE introducing `nodes2`, `nodes3`, `nodes4`!
  IntegrateDeletePreservesFields(nodes, id1);
  RenderFromOrderSameValues(nodes, nodes1, vis[..visIdx], 0);
  RenderFromOrderSameValues(nodes, nodes1, vis[visIdx + 1..], 0);
  SeqSplitAt(vis, visIdx);
  RenderFromOrderConcat(nodes, vis[..visIdx], [vis[visIdx]] + vis[visIdx + 1..], 0);
  RenderFromOrderConcat(nodes, [vis[visIdx]], vis[visIdx + 1..], 0);
  RenderFromOrderSingleton(nodes, vis[visIdx]);
  assert renderText(nodes) ==
    renderFromOrder(nodes1, vis1[..visIdx], 0) + v1 + renderFromOrder(nodes1, vis1[visIdx..], 0);

  var anchor2 := createAnchor(nodes1, visIdx, AnchorBias.right);
  assert anchor1 == anchor2 by {
    if visIdx == 0 {
      assert anchor1 == CursorAnchor(FugueId(0, 0), AnchorBias.right);
    } else {
      assert vis1[visIdx - 1] == vis[visIdx - 1];
      assert nodes1[vis1[visIdx - 1]].id == nodes[vis[visIdx - 1]].id;
    }
  }
  assert findNodeIndex(nodes1, restoreId2) < 0 by {
    if findNodeIndex(nodes1, restoreId2) >= 0 {
      FindNodeUnique(nodes, findNodeIndex(nodes1, restoreId2), restoreId2);
    }
  }
  assert findNodeIndex(nodes1, restoreId1) < 0 by {
    if findNodeIndex(nodes1, restoreId1) >= 0 {
      FindNodeUnique(nodes, findNodeIndex(nodes1, restoreId1), restoreId1);
    }
  }

  // Step 2 & 3: Delete `id2` and Undo #1 -> `nodes3` preserves `anchor1` and prefix/suffix renders!
  DeleteAndUndoPreservesLeftAnchor(nodes1, visIdx, restoreId2, restoreId1);
  var nodes2 := integrateDelete(nodes1, id2);
  var pos2 := resolveAnchor(nodes2, anchor2.id, anchor2.bias);
  var plan2 := planInsert(nodes2, pos2);
  var nodes3 := integrateInsert(nodes2, restoreId2, plan2.parent, plan2.side, v2);

  // Step 4: `anchor1` STILL resolves to `visIdx` (strictly BEFORE restored `v2`!)
  assert createAnchor(nodes3, visIdx, AnchorBias.right) == anchor1;
  CreateResolveAnchorRoundTrip(nodes3, visIdx, AnchorBias.right);
  PlanInsertExactPlacement(nodes3, visIdx, restoreId1, v1);
}

// ═══════════════════════════════════════════════════════════════════════════
// ── 12. Complete Strong List Specification (Cross-Replica Order & Contents)
//        and End-to-End DVV Delta Sync Convergence (0 Axioms)
// ═══════════════════════════════════════════════════════════════════════════

// ── 12a. Theorem 17: Cross-Replica Global List Order & Exact Visible Contents

ghost predicate HasId(nodes: seq<FugueNode>, a: FugueId)
{
  exists x :: 0 <= x < |nodes| && nodes[x].id == a
}

ghost predicate Before(nodes: seq<FugueNode>, a: FugueId, b: FugueId)
  requires isValidTree(nodes)
{
  var tr := traverseTree(nodes);
  exists i, j :: 0 <= i < j < |tr| && nodes[tr[i]].id == a && nodes[tr[j]].id == b
}

lemma {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} BeforeAsymmetric(nodes: seq<FugueNode>, a: FugueId, b: FugueId)
  requires isValidTree(nodes) && Before(nodes, a, b)
  ensures a != b && !Before(nodes, b, a)
{
  TraversalBijection(nodes);
  var tr := traverseTree(nodes);
  var i, j :| 0 <= i < j < |tr| && nodes[tr[i]].id == a && nodes[tr[j]].id == b;
  FindNodeUnique(nodes, tr[i], a);
  FindNodeUnique(nodes, tr[j], b);
  if Before(nodes, b, a) {
    var i2, j2 :| 0 <= i2 < j2 < |tr| && nodes[tr[i2]].id == b && nodes[tr[j2]].id == a;
    FindNodeUnique(nodes, tr[i2], b);
    FindNodeUnique(nodes, tr[j2], a);
    assert tr[i2] == tr[j] && tr[j2] == tr[i];
  }
}

lemma {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} BeforeTotal(nodes: seq<FugueNode>, a: FugueId, b: FugueId)
  requires isValidTree(nodes) && HasId(nodes, a) && HasId(nodes, b) && a != b
  ensures Before(nodes, a, b) || Before(nodes, b, a)
{
  TraversalBijection(nodes);
  var tr := traverseTree(nodes);
  var x :| 0 <= x < |nodes| && nodes[x].id == a;
  var y :| 0 <= y < |nodes| && nodes[y].id == b;
  assert x in tr && y in tr;
  var i :| 0 <= i < |tr| && tr[i] == x;
  var j :| 0 <= j < |tr| && tr[j] == y;
  assert i != j;
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} ApplyOpPreservesBefore(nodes: seq<FugueNode>, op: FugueOp, a: FugueId, b: FugueId)
  requires isValidTree(nodes) && canApplyOp(nodes, op) && Before(nodes, a, b)
  ensures isValidTree(applyOp(nodes, op)) && Before(applyOp(nodes, op), a, b)
{
  applyOp_ensures(nodes, op);
  var tr := traverseTree(nodes);
  var i, j :| 0 <= i < j < |tr| && nodes[tr[i]].id == a && nodes[tr[j]].id == b;
  match op {
    case insert(id, parent, side, value) =>
      if findNodeIndex(nodes, id) < 0 {
        InsertPreservesRelativeOrder(nodes, id, parent, side, value, i, j);
        var pos := findInsertPos(nodes, id);
        var nodes' := integrateInsert(nodes, id, parent, side, value);
        var tr' := traverseTree(nodes');
        InsertIndexMap(nodes, id, parent, side, value, tr[i]);
        InsertIndexMap(nodes, id, parent, side, value, tr[j]);
        var i', j' :| 0 <= i' < j' < |tr'| &&
          tr'[i'] == ShiftIdx(tr[i], pos) && tr'[j'] == ShiftIdx(tr[j], pos);
        assert nodes'[tr'[i']].id == a && nodes'[tr'[j']].id == b;
      } else {
        assert applyOp(nodes, op) == nodes;
      }
    case delete(target) =>
      TraverseAfterDelete(nodes, target);
      IntegrateDeletePreservesFields(nodes, target);
      var nodes' := integrateDelete(nodes, target);
      var tr' := traverseTree(nodes');
      assert tr' == tr && nodes'[tr'[i]].id == a && nodes'[tr'[j]].id == b;
  }
}

lemma {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} TracePreservesBefore(nodes: seq<FugueNode>, ops: seq<FugueOp>, a: FugueId, b: FugueId)
  requires isValidTree(nodes) && CausalTrace(nodes, ops) && Before(nodes, a, b)
  ensures Before(ApplyTrace(nodes, ops), a, b)
  decreases |ops|
{
  if |ops| > 0 {
    ApplyOpPreservesBefore(nodes, ops[0], a, b);
    TracePreservesBefore(applyOp(nodes, ops[0]), ops[1..], a, b);
  }
}

lemma {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} TraceAfterOp(nodes: seq<FugueNode>, op: FugueOp, ops: seq<FugueOp>)
  requires isValidTree(nodes) && canApplyOp(nodes, op) && CausalTrace(nodes, ops)
  requires forall k :: 0 <= k < |ops| ==> OpsCompatible(op, ops[k]) && OpsCompatible(ops[k], op)
  ensures isValidTree(applyOp(nodes, op)) && CausalTrace(applyOp(nodes, op), ops)
  decreases |ops|
{
  applyOp_ensures(nodes, op);
  if |ops| > 0 {
    var o := ops[0];
    ApplyOpPreservesCanApply(nodes, op, o);
    ApplyOpPreservesCanApply(nodes, o, op);
    TraceAfterOp(applyOp(nodes, o), op, ops[1..]);
    ApplyOpCommutative(nodes, op, o);
  }
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} TraceConcat(nodes: seq<FugueNode>, a: seq<FugueOp>, b: seq<FugueOp>)
  requires isValidTree(nodes) && CausalTrace(nodes, a) && CausalTrace(nodes, b)
  requires PairwiseCompatible(a + b)
  ensures CausalTrace(ApplyTrace(nodes, a), b)
  ensures CausalTrace(nodes, a + b)
  ensures ApplyTrace(nodes, a + b) == ApplyTrace(ApplyTrace(nodes, a), b)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    var op := a[0];
    assert (a + b)[0] == op && (a + b)[1..] == a[1..] + b;
    forall k | 0 <= k < |b| ensures OpsCompatible(op, b[k]) && OpsCompatible(b[k], op) {
      assert (a + b)[|a| + k] == b[k];
    }
    TraceAfterOp(nodes, op, b);
    PairwiseCompatibleTail(a + b);
    TraceConcat(applyOp(nodes, op), a[1..], b);
  }
}

lemma PairwiseCompatibleSwap(a: seq<FugueOp>, b: seq<FugueOp>)
  requires PairwiseCompatible(a + b)
  ensures PairwiseCompatible(b + a)
{
  forall i, j | 0 <= i < |b + a| && 0 <= j < |b + a|
    ensures OpsCompatible((b + a)[i], (b + a)[j])
  {
    var i' := if i < |b| then |a| + i else i - |b|;
    var j' := if j < |b| then |a| + j else j - |b|;
    assert (b + a)[i] == (a + b)[i'] && (b + a)[j] == (a + b)[j'];
  }
}

/**
 * Theorem 17a (Strong List Specification — Cross-Replica Global List Order):
 * Any two replicas applying ANY two (different) causally valid, compatible op traces
 * agree on the relative order of every pair of elements that both contain (tombstones included).
 */
lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} ReplicasAgreeOnListOrder(
  nodes: seq<FugueNode>, ops1: seq<FugueOp>, ops2: seq<FugueOp>, a: FugueId, b: FugueId
)
  requires isValidTree(nodes) && CausalTrace(nodes, ops1) && CausalTrace(nodes, ops2)
  requires PairwiseCompatible(ops1 + ops2)
  requires var s2 := ApplyTrace(nodes, ops2); HasId(s2, a) && HasId(s2, b)
  requires Before(ApplyTrace(nodes, ops1), a, b)
  ensures Before(ApplyTrace(nodes, ops2), a, b)
{
  var s1, s2 := ApplyTrace(nodes, ops1), ApplyTrace(nodes, ops2);
  PairwiseCompatibleSwap(ops1, ops2);
  TraceConcat(nodes, ops1, ops2);
  TraceConcat(nodes, ops2, ops1);
  assert multiset(ops1 + ops2) == multiset(ops2 + ops1);
  StrongEventualConsistency(nodes, ops1 + ops2, ops2 + ops1);
  var u := ApplyTrace(nodes, ops1 + ops2);
  TracePreservesBefore(s1, ops2, a, b);
  assert Before(u, a, b);
  BeforeAsymmetric(s1, a, b);
  BeforeTotal(s2, a, b);
  if Before(s2, b, a) {
    TracePreservesBefore(s2, ops1, b, a);
    BeforeAsymmetric(u, a, b);
  }
}

ghost predicate Live(nodes: seq<FugueNode>, x: FugueId)
{
  exists k :: 0 <= k < |nodes| && nodes[k].id == x && !nodes[k].deleted
}

ghost predicate Known(nodes: seq<FugueNode>, x: FugueId)
{
  exists k :: 0 <= k < |nodes| && nodes[k].id == x
}

ghost predicate Inserts(ops: seq<FugueOp>, x: FugueId)
{
  exists k :: 0 <= k < |ops| && ops[k].insert? && ops[k].id == x
}

ghost predicate Deletes(ops: seq<FugueOp>, x: FugueId)
{
  exists k :: 0 <= k < |ops| && ops[k].delete? && ops[k].target == x
}

lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} OpContents(nodes: seq<FugueNode>, op: FugueOp, x: FugueId)
  requires isValidTree(nodes) && canApplyOp(nodes, op)
  ensures isValidTree(applyOp(nodes, op))
  ensures Known(applyOp(nodes, op), x) <==> (Known(nodes, x) || (op.insert? && op.id == x))
  ensures Live(applyOp(nodes, op), x) <==>
            (!(op.delete? && op.target == x) &&
             (Live(nodes, x) || (!Known(nodes, x) && op.insert? && op.id == x)))
{
  applyOp_ensures(nodes, op);
  var s1 := applyOp(nodes, op);
  match op {
    case insert(id, parent, side, value) =>
      if findNodeIndex(nodes, id) >= 0 {
        assert s1 == nodes;
      } else {
        IntegrateInsertSlice(nodes, id, parent, side, value);
        var pos := findInsertPos(nodes, id);
        assert s1[pos] == FugueNode(id, parent, side, value, false);
        forall k | 0 <= k < |nodes| ensures s1[ShiftIdx(k, pos)] == nodes[k] {}
        forall k | 0 <= k < |s1| && k != pos
          ensures s1[k] == nodes[if k < pos then k else k - 1]
        {
          if k < pos {
            assert s1[k] == nodes[k];
          } else {
            assert s1[(k - 1) + 1] == nodes[k - 1];
          }
        }
      }
    case delete(target) =>
      var idx := findNodeIndex(nodes, target);
      assert |s1| == |nodes|;
      forall k | 0 <= k < |nodes| && k != idx ensures s1[k] == nodes[k] {}
      assert s1[idx].id == target && s1[idx].deleted;
      forall k | 0 <= k < |nodes| && nodes[k].id == target ensures k == idx { FindNodeUnique(nodes, k, target); }
      forall k | 0 <= k < |s1| && s1[k].id == target ensures k == idx { FindNodeUnique(s1, k, target); FindNodeUnique(s1, idx, target); }
  }
}

/**
 * Theorem 17b (Strong List Specification — Exact Visible Contents & Tombstone Permanence):
 * After any causal trace, an element is visible iff it was present or inserted and no op
 * in the trace deleted it.
 */
lemma {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} TraceContents(nodes: seq<FugueNode>, ops: seq<FugueOp>, x: FugueId)
  requires isValidTree(nodes) && CausalTrace(nodes, ops)
  ensures Known(ApplyTrace(nodes, ops), x) <==> (Known(nodes, x) || Inserts(ops, x))
  ensures Live(ApplyTrace(nodes, ops), x) <==>
            (!Deletes(ops, x) && (Live(nodes, x) || (!Known(nodes, x) && Inserts(ops, x))))
  decreases |ops|
{
  if |ops| > 0 {
    OpContents(nodes, ops[0], x);
    var s1 := applyOp(nodes, ops[0]);
    TraceContents(s1, ops[1..], x);
    assert ops == [ops[0]] + ops[1..];
    assert Inserts(ops, x) <==> ((ops[0].insert? && ops[0].id == x) || Inserts(ops[1..], x));
    assert Deletes(ops, x) <==> ((ops[0].delete? && ops[0].target == x) || Deletes(ops[1..], x));
    if ops[0].delete? && ops[0].target == x { assert Known(nodes, x) && !Live(s1, x); }
  }
}

// ── 12b. Theorem 18: End-to-End DVV Delta Sync Convergence ──────────────────

ghost predicate DvvSubsetOfTree(state: VerifiedSyncState, nodes: seq<FugueNode>)
  requires isValidTree(nodes)
{
  (forall op: FugueOp :: (op.insert? && isValidNodeId(op.id) && isOpKnownInDvv(state, op)) ==>
    findNodeIndex(nodes, op.id) >= 0) &&
  (forall op: FugueOp :: (op.delete? && !isRootId(op.target) && isOpKnownInDvv(state, op)) ==>
    (findNodeIndex(nodes, op.target) >= 0 && nodes[findNodeIndex(nodes, op.target)].deleted))
}

lemma {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} DvvSubsetPreservedByApplyOp(state: VerifiedSyncState, nodes: seq<FugueNode>, op: FugueOp)
  requires isValidTree(nodes) && canApplyOp(nodes, op)
  requires DvvSubsetOfTree(state, nodes)
  ensures isValidTree(applyOp(nodes, op))
  ensures DvvSubsetOfTree(state, applyOp(nodes, op))
{
  applyOp_ensures(nodes, op);
  var s1 := applyOp(nodes, op);
  forall q: FugueOp | q.insert? && isValidNodeId(q.id) && isOpKnownInDvv(state, q)
    ensures findNodeIndex(s1, q.id) >= 0
  {
    var k := findNodeIndex(nodes, q.id);
    assert Known(nodes, q.id);
    OpContents(nodes, op, q.id);
    var k1 :| 0 <= k1 < |s1| && s1[k1].id == q.id;
    FindNodeUnique(s1, k1, q.id);
  }
  forall q: FugueOp | q.delete? && !isRootId(q.target) && isOpKnownInDvv(state, q)
    ensures findNodeIndex(s1, q.target) >= 0 && s1[findNodeIndex(s1, q.target)].deleted
  {
    var k := findNodeIndex(nodes, q.target);
    assert Known(nodes, q.target) && !Live(nodes, q.target);
    OpContents(nodes, op, q.target);
    var k1 :| 0 <= k1 < |s1| && s1[k1].id == q.target;
    FindNodeUnique(s1, k1, q.target);
    assert !Live(s1, q.target);
  }
}

lemma {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} ApplyFilterDeltaEqualsApplyTrace(
  nodes: seq<FugueNode>, ops: seq<FugueOp>, idx: int, state: VerifiedSyncState
)
  requires isValidTree(nodes) && 0 <= idx <= |ops|
  requires CausalTrace(nodes, ops[idx..])
  requires DvvSubsetOfTree(state, nodes)
  requires forall k :: idx <= k < |ops| ==>
    (ops[k].insert? ==> isValidNodeId(ops[k].id)) &&
    (ops[k].delete? ==> !isRootId(ops[k].target))
  ensures CausalTrace(nodes, filterDeltaFrom(ops, state, idx))
  ensures ApplyTrace(nodes, filterDeltaFrom(ops, state, idx)) == ApplyTrace(nodes, ops[idx..])
  decreases |ops| - idx
{
  if idx == |ops| {
    assert ops[idx..] == [];
  } else {
    var op := ops[idx];
    assert ops[idx..][0] == op && ops[idx..][1..] == ops[idx + 1..];
    applyOp_ensures(nodes, op);
    if isOpKnownInDvv(state, op) {
      assert applyOp(nodes, op) == nodes;
      ApplyFilterDeltaEqualsApplyTrace(nodes, ops, idx + 1, state);
    } else {
      var s1 := applyOp(nodes, op);
      DvvSubsetPreservedByApplyOp(state, nodes, op);
      ApplyFilterDeltaEqualsApplyTrace(s1, ops, idx + 1, state);
      var rest := filterDeltaFrom(ops, state, idx + 1);
      assert ([op] + rest)[0] == op && ([op] + rest)[1..] == rest;
    }
  }
}

/**
 * Theorem 18 (End-to-End DVV Delta Sync Convergence):
 * For ANY two peers whose causal logs `logA` and `logB` (from `base`) are pairwise
 * compatible: computing `computeVerifiedSyncState`, exporting minimal deltas with
 * `exportDeltaVerified`, and applying each delta to the other peer produces the
 * EXACT SAME canonical Fugue tree AND rendered document text!
 */
method {:isolate_assertions} {:fuel reachesRoot, 0, 0} {:fuel allReachRootFrom, 0, 0} {:fuel strictlySortedFrom, 0, 0} ExportDeltaConverges(
  base: seq<FugueNode>, logA: seq<FugueOp>, logB: seq<FugueOp>
) returns (deltaAB: seq<FugueOp>, deltaBA: seq<FugueOp>)
  requires isValidTree(base)
  requires CausalTrace(base, logA) && CausalTrace(base, logB)
  requires PairwiseCompatible(logA + logB)
  requires forall i :: 0 <= i < |logA| ==>
    (logA[i].insert? ==> isValidNodeId(logA[i].id)) &&
    (logA[i].delete? ==> !isRootId(logA[i].target))
  requires forall i :: 0 <= i < |logB| ==>
    (logB[i].insert? ==> isValidNodeId(logB[i].id)) &&
    (logB[i].delete? ==> !isRootId(logB[i].target))
  ensures var nodesA := ApplyTrace(base, logA);
          var nodesB := ApplyTrace(base, logB);
          CausalTrace(nodesB, deltaAB) &&
          CausalTrace(nodesA, deltaBA) &&
          ApplyTrace(nodesB, deltaAB) == ApplyTrace(nodesA, deltaBA) &&
          renderText(ApplyTrace(nodesB, deltaAB)) == renderText(ApplyTrace(nodesA, deltaBA))
{
  var resA := ApplyOpBatchCheckedExact(base, logA);
  var resB := ApplyOpBatchCheckedExact(base, logB);
  var nodesA := resA.nodes;
  var nodesB := resB.nodes;
  PairwiseCompatibleSwap(logA, logB);
  TraceConcat(base, logA, logB);
  TraceConcat(base, logB, logA);

  var stateB := DvvExactMembership(nodesB);
  deltaAB := exportDeltaVerified(logA, stateB);
  assert logA[0..] == logA;
  ApplyFilterDeltaEqualsApplyTrace(nodesB, logA, 0, stateB);

  var stateA := DvvExactMembership(nodesA);
  deltaBA := exportDeltaVerified(logB, stateA);
  assert logB[0..] == logB;
  ApplyFilterDeltaEqualsApplyTrace(nodesA, logB, 0, stateA);

  assert multiset(logA + logB) == multiset(logB + logA);
  StrongEventualConsistency(base, logA + logB, logB + logA);
}
