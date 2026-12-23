// ═══════════════════════════════════════════════════════════════════════════
// Formal CRDT Correctness Proofs for `fugue-lemmascript` (Zero Axioms)
// Verified directly alongside `src/fugue.dfy`
//
// Proves six headline theorems for ALL replica counts, ALL document lengths,
// and ALL causally valid delivery permutations:
//   1. ApplyOpIdempotent        — duplicate delivery is a literal no-op
//   2. ApplyOpCommutative       — any two causally ready ops commute exactly
//   3. StrongEventualConsistency — any two causal permutations of the same
//                                 multiset of ops converge to the EXACT same
//                                 Fugue tree AND rendered document text
//   4. TraversalBijection       — `traverseTree(nodes)` visits every node in
//                                 the Fugue tree exactly once
//   5. SubtreeContiguity &      — every subtree occupies a contiguous interval,
//      FugueNonInterleaving       proving BOTH forward AND backward concurrent
//                                 typing runs never interleave
//   6. VisibleIndexBijection    — exact bijection between visible editor
//                                 offsets and non-deleted CRDT node IDs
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
  requires isValidTree(nodes) && isValidNodeId(id) && findNodeIndex(nodes, parent) >= 0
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

lemma DeleteMembership(nodes: seq<FugueNode>, target: FugueId, x: FugueNode)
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

lemma CommInsertDelete(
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

lemma CommDeleteDelete(nodes: seq<FugueNode>, t1: FugueId, t2: FugueId)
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

lemma {:isolate_assertions} BubbleOpToFront(nodes: seq<FugueNode>, prefix: seq<FugueOp>, op: FugueOp, suffix: seq<FugueOp>)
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
    assert PairwiseCompatible(ops1[1..]) by {
      forall i, j | 0 <= i < |ops1[1..]| && 0 <= j < |ops1[1..]|
        ensures OpsCompatible(ops1[1..][i], ops1[1..][j])
      {
        assert ops1[1..][i] == ops1[i + 1] && ops1[1..][j] == ops1[j + 1];
      }
    }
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

lemma AncestorTransitive(nodes: seq<FugueNode>, a: int, b: int, c: int)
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

  // Disjointness between lo, [u], and ro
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
      assert tr[j] == u;
      var k1 :| 0 <= k1 < |lefts| && InSubtree(nodes, lefts[k1], tr[i]);
      var c := lefts[k1];
      DepthParentStrict(nodes, c);
      AncestorDepthStrict(nodes, c, tr[i], |nodes|);
      assert Depth(nodes, tr[i]) > Depth(nodes, u);
    } else if i == |lo| && j > |lo| {
      assert tr[i] == u;
      assert tr[j] == ro[j - (|lo| + 1)] && tr[j] in ro;
      var k2 :| 0 <= k2 < |rights| && InSubtree(nodes, rights[k2], tr[j]);
      var c := rights[k2];
      DepthParentStrict(nodes, c);
      AncestorDepthStrict(nodes, c, tr[j], |nodes|);
      assert Depth(nodes, tr[j]) > Depth(nodes, u);
    } else {
      assert i < |lo| && j > |lo|;
      assert tr[i] == lo[i] && tr[i] in lo;
      assert tr[j] == ro[j - (|lo| + 1)] && tr[j] in ro;
      var k1 :| 0 <= k1 < |lefts| && InSubtree(nodes, lefts[k1], tr[i]);
      var k2 :| 0 <= k2 < |rights| && InSubtree(nodes, rights[k2], tr[j]);
      var c1 := lefts[k1];
      var c2 := rights[k2];
      assert nodes[c1].side == Side.left && nodes[c2].side == Side.right;
      assert c1 != c2;
      if tr[i] == tr[j] {
        DistinctChildrenDisjointSubtrees(nodes, c1, c2, tr[i]);
      }
    }
  }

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

lemma {:isolate_assertions} SubtreeIsSubslice(nodes: seq<FugueNode>, root: int, target: int, fuel: nat)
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

lemma FilterVisibleDistinct(nodes: seq<FugueNode>, order: seq<int>, idx: int)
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
    if !nodes[order[idx]].deleted {
      assert order[idx] !in rest;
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

ghost predicate NoLeftChildrenOfRoot(nodes: seq<FugueNode>)
  requires isValidTree(nodes)
{
  collectSideChildren(nodes, nodes[0].id, Side.left) == []
}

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
  requires NoLeftChildrenOfRoot(nodes)
  requires 0 <= visIdx <= visibleCount(nodes)
  ensures var a := createAnchor(nodes, visIdx, bias);
          resolveAnchor(nodes, a.id, a.bias) == visIdx
{
  TraversalBijection(nodes);
  var tr := traverseTree(nodes);
  var vis := visibleOrder(nodes);
  var a := createAnchor(nodes, visIdx, bias);

  var lefts := collectSideChildren(nodes, nodes[0].id, Side.left);
  assert lefts == [];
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

/**
 * Backward prepending contiguity: whenever `id1` is the leftmost descendant of
 * `leftOrigin`'s first right child (for instance, right after prepending at a gap),
 * prepending the next character at the same visible position `visPos` ALWAYS
 * attaches as a `left` child of `id1` — keeping the entire backward-prepended
 * run inside `id1`'s single subtree.
 */
lemma PlanInsertBeforeLeftmostChild(
  nodes: seq<FugueNode>, visPos: int, idx1: int
)
  requires isValidTree(nodes)
  requires 0 <= visPos <= visibleCount(nodes)
  requires 1 <= idx1 < |nodes|
  requires var vis := visibleOrder(nodes);
           var leftIdx := if visPos == 0 then 0 else vis[visPos - 1];
           var rights := collectSideChildren(nodes, nodes[leftIdx].id, Side.right);
           |rights| > 0 && leftmostDescendant(nodes, rights[0], |nodes|) == idx1
  ensures planInsert(nodes, visPos) == InsertPlan(nodes[idx1].id, Side.left)
{
}
