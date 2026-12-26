// ═══════════════════════════════════════════════════════════════════════════
// Formal In-Memory Span-Tree Refinement Proofs (v0.3 R3, Zero Axioms)
// Verified directly alongside `src/fugue_rle.dfy`.
//
// Proves:
//   Part 1:
//     - `ValidSpanTreeExpandsValid`     — every valid `SpanNode[]` expands to `RefIsValidTree`
//     - `SplitPreservesSemantics`       — `splitSpanAt` preserves validity & literal `expandSpans`
//     - `CoalescePreservesSemantics`    — bounded `coalesceSpanAt` preserves validity & `expandSpans`
//     - `CompactSpansPreservesSemantics` — `compactSpans` preserves validity & `expandSpans`
//     - `IsSpanTreeValidExact`          — iterative O(S log S) validator equals `isSpanTreeValidSpec`
// ═══════════════════════════════════════════════════════════════════════════

// ── Reference Fugue Core Predicates (exact mirror of `src/fugue.ts`) ────────

ghost function RefStrictlySortedFrom(nodes: seq<FugueNode>, idx: int): bool
  requires 0 <= idx <= |nodes|
  decreases |nodes| - idx
{
  if idx + 1 >= |nodes| then true
  else rleIdLess(nodes[idx].id, nodes[idx + 1].id) && RefStrictlySortedFrom(nodes, idx + 1)
}

ghost function RefStrictlySortedById(nodes: seq<FugueNode>): bool
{
  RefStrictlySortedFrom(nodes, 0)
}

lemma RefStrictlySortedChar(nodes: seq<FugueNode>, idx: int)
  requires 0 <= idx <= |nodes|
  ensures RefStrictlySortedFrom(nodes, idx) <==>
    (forall a, b :: idx <= a < b < |nodes| ==> rleIdLess(nodes[a].id, nodes[b].id))
  decreases |nodes| - idx
{
  if idx + 1 < |nodes| {
    RefStrictlySortedChar(nodes, idx + 1);
  }
}

ghost function RefFindNodeLinearFrom(nodes: seq<FugueNode>, target: FugueId, idx: int): (res: int)
  requires 0 <= idx <= |nodes|
  ensures res == -1 || (idx <= res < |nodes| && rleIdEq(nodes[res].id, target))
  ensures res == -1 ==> forall k :: idx <= k < |nodes| ==> !rleIdEq(nodes[k].id, target)
  decreases |nodes| - idx
{
  if idx == |nodes| then -1
  else if rleIdEq(nodes[idx].id, target) then idx
  else RefFindNodeLinearFrom(nodes, target, idx + 1)
}

ghost function RefFindNodeIndex(nodes: seq<FugueNode>, target: FugueId): int
  requires RefStrictlySortedById(nodes)
{
  RefFindNodeLinearFrom(nodes, target, 0)
}

lemma RefFindNodeUnique(nodes: seq<FugueNode>, target: FugueId, k: int)
  requires RefStrictlySortedById(nodes)
  requires 0 <= k < |nodes|
  requires rleIdEq(nodes[k].id, target)
  ensures RefFindNodeIndex(nodes, target) == k
{
  RefStrictlySortedChar(nodes, 0);
  var r := RefFindNodeIndex(nodes, target);
  assert r != -1;
  if r != k {
    if r < k {
      assert rleIdLess(nodes[r].id, nodes[k].id);
    } else {
      assert rleIdLess(nodes[k].id, nodes[r].id);
    }
  }
}

ghost function RefParentsExistFrom(nodes: seq<FugueNode>, idx: int): bool
  requires RefStrictlySortedById(nodes)
  requires 0 <= idx <= |nodes|
  decreases |nodes| - idx
{
  if idx == |nodes| then true
  else if idx > 0 && RefFindNodeIndex(nodes, nodes[idx].parent) < 0 then false
  else RefParentsExistFrom(nodes, idx + 1)
}

ghost function RefParentsExist(nodes: seq<FugueNode>): bool
  requires RefStrictlySortedById(nodes)
{
  RefParentsExistFrom(nodes, 0)
}

lemma RefParentsExistChar(nodes: seq<FugueNode>, idx: int)
  requires RefStrictlySortedById(nodes)
  requires 0 <= idx <= |nodes|
  ensures RefParentsExistFrom(nodes, idx) <==>
    (forall k :: idx <= k < |nodes| ==> (k == 0 || RefFindNodeIndex(nodes, nodes[k].parent) >= 0))
  decreases |nodes| - idx
{
  if idx < |nodes| {
    RefParentsExistChar(nodes, idx + 1);
  }
}

ghost function RefReachesRoot(nodes: seq<FugueNode>, idx: int, steps: int): bool
  requires RefStrictlySortedById(nodes)
  requires RefParentsExist(nodes)
  requires 0 <= idx < |nodes|
  requires steps >= 0
  decreases steps
{
  if idx == 0 then true
  else if steps == 0 then false
  else
    var p := RefFindNodeIndex(nodes, nodes[idx].parent);
    if p < 0 then false
    else RefReachesRoot(nodes, p, steps - 1)
}

ghost function RefAllReachRootFrom(nodes: seq<FugueNode>, idx: int): bool
  requires RefStrictlySortedById(nodes)
  requires RefParentsExist(nodes)
  requires 0 <= idx <= |nodes|
  decreases |nodes| - idx
{
  if idx == |nodes| then true
  else RefReachesRoot(nodes, idx, |nodes|) && RefAllReachRootFrom(nodes, idx + 1)
}

lemma RefAllReachRootElim(nodes: seq<FugueNode>, idx: int, k: int)
  requires RefStrictlySortedById(nodes)
  requires RefParentsExist(nodes)
  requires 0 <= idx <= k < |nodes|
  requires RefAllReachRootFrom(nodes, idx)
  ensures RefReachesRoot(nodes, k, |nodes|)
  decreases k - idx
{
  if idx < k {
    RefAllReachRootElim(nodes, idx + 1, k);
  }
}

lemma RefAllReachRootCounterexample(nodes: seq<FugueNode>, idx: int) returns (bad: int)
  requires RefStrictlySortedById(nodes)
  requires RefParentsExist(nodes)
  requires 0 <= idx <= |nodes|
  requires !RefAllReachRootFrom(nodes, idx)
  ensures idx <= bad < |nodes| && !RefReachesRoot(nodes, bad, |nodes|)
  decreases |nodes| - idx
{
  if !RefReachesRoot(nodes, idx, |nodes|) {
    return idx;
  }
  bad := RefAllReachRootCounterexample(nodes, idx + 1);
}

lemma RefAllReachRootChar(nodes: seq<FugueNode>, idx: int)
  requires RefStrictlySortedById(nodes)
  requires RefParentsExist(nodes)
  requires 0 <= idx <= |nodes|
  ensures RefAllReachRootFrom(nodes, idx) <==>
    (forall k :: idx <= k < |nodes| ==> RefReachesRoot(nodes, k, |nodes|))
{
  if RefAllReachRootFrom(nodes, idx) {
    forall k | idx <= k < |nodes|
      ensures RefReachesRoot(nodes, k, |nodes|)
    {
      RefAllReachRootElim(nodes, idx, k);
    }
  } else {
    var bad := RefAllReachRootCounterexample(nodes, idx);
    assert idx <= bad < |nodes| && !RefReachesRoot(nodes, bad, |nodes|);
  }
}

ghost function RefNoLeftRootChildrenFrom(nodes: seq<FugueNode>, idx: int): bool
  requires 0 <= idx <= |nodes|
  decreases |nodes| - idx
{
  if idx == |nodes| then true
  else if idx > 0 && rleIsRootId(nodes[idx].parent) && nodes[idx].side.left? then false
  else RefNoLeftRootChildrenFrom(nodes, idx + 1)
}

lemma RefNoLeftRootChildrenChar(nodes: seq<FugueNode>, idx: int)
  requires 0 <= idx <= |nodes|
  ensures RefNoLeftRootChildrenFrom(nodes, idx) <==>
    (forall k :: idx <= k < |nodes| ==> (k == 0 || !(rleIsRootId(nodes[k].parent) && nodes[k].side.left?)))
  decreases |nodes| - idx
{
  if idx < |nodes| {
    RefNoLeftRootChildrenChar(nodes, idx + 1);
  }
}

ghost function RefIsValidTree(nodes: seq<FugueNode>): bool
{
  |nodes| > 0 &&
  rleIsRootId(nodes[0].id) &&
  nodes[0].deleted &&
  RefStrictlySortedById(nodes) &&
  RefNoLeftRootChildrenFrom(nodes, 0) &&
  RefParentsExist(nodes) &&
  RefAllReachRootFrom(nodes, 0)
}

// ── Part 1: Span Shape, Binary Search, Attachment & Acyclicity Lemmas ───────

lemma ValidSpanNodesChar(spans: seq<SpanNode>, idx: int)
  requires 0 <= idx <= |spans|
  ensures validSpanNodesAndOrderFrom(spans, idx) <==>
    (forall k :: idx <= k < |spans| ==>
      (if k == 0 then isRootSpanNode(spans[0]) else isValidNonRootSpanNode(spans[k]))) &&
    (forall a, b :: idx <= a < b < |spans| ==> spanNodesOrdered(spans[a], spans[b]))
  decreases |spans| - idx
{
  if idx < |spans| {
    ValidSpanNodesChar(spans, idx + 1);
    if validSpanNodesAndOrderFrom(spans, idx) {
      forall a, b | idx <= a < b < |spans|
        ensures spanNodesOrdered(spans[a], spans[b])
      {
        if a == idx && b > idx + 1 {
          assert spanNodesOrdered(spans[idx], spans[idx + 1]);
          assert spanNodesOrdered(spans[idx + 1], spans[b]);
          assert spans[idx + 1].len >= 1;
        }
      }
    }
  }
}

lemma FindSpanContainingChar(spans: seq<SpanNode>, target: FugueId, idx: int)
  requires validSpanShapeAndOrder(spans)
  requires 0 <= idx <= |spans|
  ensures forall k :: idx <= k < |spans| && idInSpanNode(spans[k], target) ==>
    findSpanContainingSpec(spans, target, idx) == k
  decreases |spans| - idx
{
  ValidSpanNodesChar(spans, 0);
  if idx < |spans| {
    FindSpanContainingChar(spans, target, idx + 1);
    forall k | idx <= k < |spans| && idInSpanNode(spans[k], target)
      ensures findSpanContainingSpec(spans, target, idx) == k
    {
      if k > idx {
        assert spanNodesOrdered(spans[idx], spans[k]);
        assert !idInSpanNode(spans[idx], target);
      }
    }
  }
}

lemma CanonicalAttachmentsChar(spans: seq<SpanNode>, idx: int)
  requires validSpanShapeAndOrder(spans)
  requires 1 <= idx <= |spans|
  ensures canonicalAttachmentsFrom(spans, idx) <==>
    (forall j :: idx <= j < |spans| ==> isCanonicalAttachment(spans, j))
  decreases |spans| - idx
{
  if idx < |spans| {
    CanonicalAttachmentsChar(spans, idx + 1);
  }
}

lemma AllSpansReachRootElim(spans: seq<SpanNode>, idx: int, k: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires 0 <= idx <= k < |spans|
  requires allSpansReachRootFrom(spans, idx)
  ensures reachesRootSpan(spans, k, |spans|)
  decreases k - idx
{
  if idx < k {
    AllSpansReachRootElim(spans, idx + 1, k);
  }
}

lemma AllSpansReachRootCounterexample(spans: seq<SpanNode>, idx: int) returns (bad: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires 0 <= idx <= |spans|
  requires !allSpansReachRootFrom(spans, idx)
  ensures idx <= bad < |spans| && !reachesRootSpan(spans, bad, |spans|)
  decreases |spans| - idx
{
  if !reachesRootSpan(spans, idx, |spans|) {
    return idx;
  }
  bad := AllSpansReachRootCounterexample(spans, idx + 1);
}

lemma AllSpansReachRootChar(spans: seq<SpanNode>, idx: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires 0 <= idx <= |spans|
  ensures allSpansReachRootFrom(spans, idx) <==>
    (forall k :: idx <= k < |spans| ==> reachesRootSpan(spans, k, |spans|))
{
  if allSpansReachRootFrom(spans, idx) {
    forall k | idx <= k < |spans|
      ensures reachesRootSpan(spans, k, |spans|)
    {
      AllSpansReachRootElim(spans, idx, k);
    }
  } else {
    var bad := AllSpansReachRootCounterexample(spans, idx);
    assert idx <= bad < |spans| && !reachesRootSpan(spans, bad, |spans|);
  }
}

ghost predicate {:opaque} VerifiedReachesRoot(spans: seq<SpanNode>, verified: seq<bool>)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
{
  |verified| == |spans| &&
  (forall m :: 0 <= m < |spans| && verified[m] ==> reachesRootSpan(spans, m, |spans|))
}

lemma VerifiedReachesRootInit(spans: seq<SpanNode>, verified: seq<bool>)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires |verified| == |spans|
  requires forall m :: 0 <= m < |spans| ==> (verified[m] <==> m == 0)
  ensures VerifiedReachesRoot(spans, verified)
{
  reveal VerifiedReachesRoot();
}

lemma VerifiedReachesRootRead(spans: seq<SpanNode>, verified: seq<bool>, m: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires |verified| == |spans|
  requires VerifiedReachesRoot(spans, verified)
  requires 0 <= m < |spans| && verified[m]
  ensures reachesRootSpan(spans, m, |spans|)
{
  reveal VerifiedReachesRoot();
}

lemma VerifiedReachesRootSet(spans: seq<SpanNode>, verified: seq<bool>, idx: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires |verified| == |spans|
  requires VerifiedReachesRoot(spans, verified)
  requires 0 <= idx < |spans|
  requires reachesRootSpan(spans, idx, |spans|)
  ensures VerifiedReachesRoot(spans, verified[idx := true])
{
  reveal VerifiedReachesRoot();
}

lemma VerifiedReachesRootFinish(spans: seq<SpanNode>, verified: seq<bool>)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires |verified| == |spans|
  requires VerifiedReachesRoot(spans, verified)
  requires forall m :: 0 <= m < |spans| ==> verified[m]
  ensures allSpansReachRootFrom(spans, 0)
{
  reveal VerifiedReachesRoot();
  AllSpansReachRootChar(spans, 0);
}

lemma PathReachesRootStep(spans: seq<SpanNode>, k: int, path: seq<int>, cur: int, steps: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires 0 <= k < |spans| && 0 <= cur < |spans| && steps == |path|
  requires cur == SpanHop(spans, k, steps)
  requires forall m :: 0 <= m < |path| ==> 0 <= path[m] < |spans| && path[m] == SpanHop(spans, k, m)
  requires reachesRootSpan(spans, cur, |spans|)
  ensures forall m :: 0 <= m < |path| ==> reachesRootSpan(spans, path[m], |spans|)
{
  SpanHopReachesRootEquiv(spans, cur, |spans|);
  forall m | 0 <= m < |path|
    ensures reachesRootSpan(spans, path[m], |spans|)
  {
    SpanHopAdd(spans, k, m, steps - m);
    assert SpanHop(spans, path[m], steps - m) == cur;
    SpanHopAdd(spans, path[m], steps - m, |spans|);
    assert SpanHop(spans, path[m], (steps - m) + |spans|) == 0;
    SpanHopReachesRootEquiv(spans, path[m], (steps - m) + |spans|);
    ReachesRootSpanBounded(spans, path[m], (steps - m) + |spans|);
    ReachesRootSpanMono(spans, path[m], |spans| - 1, |spans|);
  }
}

lemma FindSpanInsertPosUnique(spans: seq<SpanNode>, target: FugueId, lo: int)
  requires validSpanShapeAndOrder(spans)
  requires 0 <= lo <= |spans|
  requires forall k :: 0 <= k < lo ==> rleIdLess(spans[k].id, target)
  requires forall k :: lo <= k < |spans| ==> !rleIdLess(spans[k].id, target)
  ensures lo == findSpanInsertPosSpec(spans, target, 0)
{
  var spec := findSpanInsertPosSpec(spans, target, 0);
  if spec < lo {
    assert rleIdLess(spans[spec].id, target);
  } else if lo < spec {
    assert !rleIdLess(spans[lo].id, target);
  }
}

lemma ReachesRootSpanMono(spans: seq<SpanNode>, idx: int, s1: int, s2: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires 0 <= idx < |spans|
  requires 0 <= s1 <= s2
  requires reachesRootSpan(spans, idx, s1)
  ensures reachesRootSpan(spans, idx, s2)
  decreases s1
{
  if idx != 0 && s1 > 0 {
    var p := findSpanContainingSpec(spans, spans[idx].parent, 0);
    ReachesRootSpanMono(spans, p, s1 - 1, s2 - 1);
  }
}

ghost function SpanParentIdx(spans: seq<SpanNode>, idx: int): (res: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires 0 <= idx < |spans|
  ensures 0 <= res < |spans|
{
  if idx == 0 then 0
  else
    assert isCanonicalAttachment(spans, idx);
    findSpanContainingSpec(spans, spans[idx].parent, 0)
}

ghost function SpanHop(spans: seq<SpanNode>, idx: int, n: int): (res: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires 0 <= idx < |spans|
  requires n >= 0
  ensures 0 <= res < |spans|
  decreases n
{
  if n == 0 then idx
  else
    var prev := SpanHop(spans, idx, n - 1);
    SpanParentIdx(spans, prev)
}

lemma SpanHopAdd(spans: seq<SpanNode>, idx: int, a: int, b: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires 0 <= idx < |spans|
  requires a >= 0 && b >= 0
  ensures SpanHop(spans, idx, a + b) == SpanHop(spans, SpanHop(spans, idx, a), b)
  decreases b
{
  if b > 0 {
    SpanHopAdd(spans, idx, a, b - 1);
  }
}

lemma SpanHopReachesRootEquiv(spans: seq<SpanNode>, idx: int, steps: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires 0 <= idx < |spans|
  requires steps >= 0
  ensures reachesRootSpan(spans, idx, steps) <==> SpanHop(spans, idx, steps) == 0
  decreases steps
{
  CanonicalAttachmentsChar(spans, 1);
  if idx == 0 {
    if steps > 0 {
      SpanHopReachesRootEquiv(spans, 0, steps - 1);
    }
  } else if steps > 0 {
    var p := findSpanContainingSpec(spans, spans[idx].parent, 0);
    assert SpanHop(spans, idx, 1) == p;
    SpanHopAdd(spans, idx, 1, steps - 1);
    SpanHopReachesRootEquiv(spans, p, steps - 1);
  }
}

ghost function RangeSet(n: int): (s: set<int>)
  requires n >= 0
  ensures |s| == n
  ensures forall x :: x in s <==> 0 <= x < n
  decreases n
{
  if n == 0 then {}
  else RangeSet(n - 1) + {n - 1}
}

lemma PigeonholeSeq(f: seq<int>, bound: int) returns (a: int, b: int)
  requires bound >= 0
  requires |f| > bound
  requires forall i :: 0 <= i < |f| ==> 0 <= f[i] < bound
  ensures 0 <= a < b < |f| && f[a] == f[b]
{
  var universe := RangeSet(bound);
  var seen: set<int> := {};
  var k := 0;
  while k < |f|
    invariant 0 <= k <= |f|
    invariant seen <= universe
    invariant |seen| == k
    invariant forall i :: 0 <= i < k ==> f[i] in seen
    invariant forall x :: x in seen ==> exists i :: 0 <= i < k && f[i] == x
    invariant forall i, j :: 0 <= i < j < k ==> f[i] != f[j]
  {
    if f[k] in seen {
      var i :| 0 <= i < k && f[i] == f[k];
      return i, k;
    }
    seen := seen + {f[k]};
    SubsetCard(seen, universe);
    k := k + 1;
  }
  SubsetCard(seen, universe);
  assert false;
}

lemma SubsetCard<T>(a: set<T>, b: set<T>)
  requires a <= b
  ensures |a| <= |b|
{
  if a != {} {
    var x :| x in a;
    SubsetCard(a - {x}, b - {x});
  }
}

lemma ReachesRootSpanBounded(spans: seq<SpanNode>, idx: int, steps: int)
  requires validSpanShapeAndOrder(spans)
  requires canonicalAttachmentsFrom(spans, 1)
  requires 0 <= idx < |spans|
  requires steps >= 0
  requires reachesRootSpan(spans, idx, steps)
  ensures reachesRootSpan(spans, idx, |spans| - 1)
  decreases steps
{
  if steps <= |spans| - 1 {
    ReachesRootSpanMono(spans, idx, steps, |spans| - 1);
  } else {
    var f := seq(|spans| + 1, t requires 0 <= t <= |spans| => SpanHop(spans, idx, t));
    var a, b := PigeonholeSeq(f, |spans|);
    assert SpanHop(spans, idx, a) == SpanHop(spans, idx, b);
    SpanHopReachesRootEquiv(spans, idx, steps);
    assert SpanHop(spans, idx, steps) == 0;
    SpanHopAdd(spans, idx, b, steps - b);
    SpanHopAdd(spans, idx, a, steps - b);
    assert SpanHop(spans, idx, a + (steps - b)) == 0;
    SpanHopReachesRootEquiv(spans, idx, a + (steps - b));
    ReachesRootSpanBounded(spans, idx, a + (steps - b));
  }
}

lemma NoInteriorAttachChar(spans: seq<SpanNode>, idx: int, k: int)
  requires validSpanShapeAndOrder(spans)
  requires 1 <= idx && idx + 1 < |spans|
  requires 1 <= k <= |spans|
  ensures noInteriorAttachFrom(spans, idx, k) <==>
    (forall m :: k <= m < |spans| ==>
      !(spans[m].side.left? && rleIdEq(spans[m].parent, spans[idx + 1].id)) &&
      !(m != idx + 1 && spans[m].side.right? &&
        spans[m].parent.replica == spans[idx].id.replica &&
        spans[m].parent.counter == spans[idx].id.counter + (spans[idx].len - 1)))
  decreases |spans| - k
{
  if k < |spans| {
    NoInteriorAttachChar(spans, idx, k + 1);
  }
}

// ── Expansion Coordinate Map & `ValidSpanTreeExpandsValid` ──────────────────

ghost function SpanPrefixLen(spans: seq<SpanNode>, i: int): int
  requires validSpanShapeAndOrder(spans)
  requires 0 <= i <= |spans|
  ensures SpanPrefixLen(spans, i) >= i
  decreases i
{
  ValidSpanNodesChar(spans, 0);
  if i == 0 then 0
  else SpanPrefixLen(spans, i - 1) + spans[i - 1].len
}

lemma ExpandSpanFromIndex(s: SpanNode, start: int, off: int)
  requires 0 <= start <= s.len && |s.values| == s.len
  requires 0 <= off < s.len - start
  ensures expandSpanFrom(s, start)[off] == expandSpanAt(s, start + off)
  decreases off
{
  if off > 0 {
    ExpandSpanFromIndex(s, start + 1, off - 1);
  }
}

lemma ExpandSpanFromPrefixStep(s: SpanNode, k: int)
  requires 0 <= k < s.len && |s.values| == s.len
  ensures expandSpanFrom(s, 0)[..k + 1] == expandSpanFrom(s, 0)[..k] + [expandSpanAt(s, k)]
{
  ExpandSpanFromIndex(s, 0, k);
}

lemma ExpandSpansFromLen(spans: seq<SpanNode>, idx: int)
  requires validSpanShapeAndOrder(spans)
  requires 0 <= idx <= |spans|
  ensures |expandSpansFrom(spans, idx)| == SpanPrefixLen(spans, |spans|) - SpanPrefixLen(spans, idx)
  decreases |spans| - idx
{
  ValidSpanNodesChar(spans, 0);
  if idx < |spans| {
    ExpandSpansFromLen(spans, idx + 1);
  }
}

ghost function ExpandSpansPrefix(spans: seq<SpanNode>, i: int): seq<FugueNode>
  requires validSpanShapeAndOrder(spans)
  requires 0 <= i <= |spans|
  ensures |ExpandSpansPrefix(spans, i)| == SpanPrefixLen(spans, i)
  decreases i
{
  ValidSpanNodesChar(spans, 0);
  if i == 0 then []
  else ExpandSpansPrefix(spans, i - 1) + expandSpanFrom(spans[i - 1], 0)
}

lemma ExpandSpansSplitAtIdx(spans: seq<SpanNode>, i: int)
  requires validSpanShapeAndOrder(spans)
  requires 0 <= i <= |spans|
  ensures expandSpansFrom(spans, 0) == ExpandSpansPrefix(spans, i) + expandSpansFrom(spans, i)
  decreases i
{
  ValidSpanNodesChar(spans, 0);
  if i > 0 {
    ExpandSpansSplitAtIdx(spans, i - 1);
  }
}

lemma ExpandSpansLookup(spans: seq<SpanNode>, i: int, k: int)
  requires validSpanShapeAndOrder(spans)
  requires 0 <= i < |spans|
  requires 0 <= k < spans[i].len
  ensures SpanPrefixLen(spans, i) + k < |expandSpansFrom(spans, 0)|
  ensures expandSpansFrom(spans, 0)[SpanPrefixLen(spans, i) + k] == expandSpanAt(spans[i], k)
{
  ValidSpanNodesChar(spans, 0);
  ExpandSpansFromLen(spans, 0);
  ExpandSpansSplitAtIdx(spans, i);
  ExpandSpanFromIndex(spans[i], 0, k);
  assert expandSpansFrom(spans, i)[k] == expandSpanFrom(spans[i], 0)[k];
}

lemma ExpandSpansInverse(spans: seq<SpanNode>, pos: int) returns (i: int, k: int)
  requires validSpanShapeAndOrder(spans)
  requires 0 <= pos < |expandSpansFrom(spans, 0)|
  ensures 0 <= i < |spans|
  ensures 0 <= k < spans[i].len
  ensures pos == SpanPrefixLen(spans, i) + k
  ensures expandSpansFrom(spans, 0)[pos] == expandSpanAt(spans[i], k)
{
  ValidSpanNodesChar(spans, 0);
  ExpandSpansFromLen(spans, 0);
  var cur := 0;
  while cur + 1 < |spans| && pos >= SpanPrefixLen(spans, cur + 1)
    invariant 0 <= cur < |spans|
    invariant pos >= SpanPrefixLen(spans, cur)
    decreases |spans| - cur
  {
    cur := cur + 1;
  }
  assert pos < SpanPrefixLen(spans, cur + 1);
  var off := pos - SpanPrefixLen(spans, cur);
  ExpandSpansLookup(spans, cur, off);
  return cur, off;
}

lemma ExpandSpansStrictlySorted(spans: seq<SpanNode>)
  requires validSpanShapeAndOrder(spans)
  ensures RefStrictlySortedById(expandSpansFrom(spans, 0))
{
  ValidSpanNodesChar(spans, 0);
  var nodes := expandSpansFrom(spans, 0);
  forall a, b | 0 <= a < b < |nodes|
    ensures rleIdLess(nodes[a].id, nodes[b].id)
  {
    var ia, ka := ExpandSpansInverse(spans, a);
    var ib, kb := ExpandSpansInverse(spans, b);
    if ia == ib {
      assert ka < kb;
    } else {
      assert ia < ib by {
        if ia > ib {
          SpanPrefixLenMono(spans, ib + 1, ia);
          assert b < SpanPrefixLen(spans, ib + 1) <= SpanPrefixLen(spans, ia) <= a;
        }
      }
      assert spanNodesOrdered(spans[ia], spans[ib]);
    }
  }
  RefStrictlySortedChar(nodes, 0);
}

lemma SpanPrefixLenMono(spans: seq<SpanNode>, i: int, j: int)
  requires validSpanShapeAndOrder(spans)
  requires 0 <= i <= j <= |spans|
  ensures SpanPrefixLen(spans, i) <= SpanPrefixLen(spans, j)
  decreases j - i
{
  ValidSpanNodesChar(spans, 0);
  if i < j {
    SpanPrefixLenMono(spans, i, j - 1);
  }
}

lemma ExpandSpansFindNode(spans: seq<SpanNode>, target: FugueId)
  requires validSpanShapeAndOrder(spans)
  ensures RefStrictlySortedById(expandSpansFrom(spans, 0))
  ensures findSpanContainingSpec(spans, target, 0) < 0 ==>
    RefFindNodeIndex(expandSpansFrom(spans, 0), target) == -1
  ensures findSpanContainingSpec(spans, target, 0) >= 0 ==>
    RefFindNodeIndex(expandSpansFrom(spans, 0), target) ==
      SpanPrefixLen(spans, findSpanContainingSpec(spans, target, 0)) +
        (target.counter - spans[findSpanContainingSpec(spans, target, 0)].id.counter)
{
  ValidSpanNodesChar(spans, 0);
  ExpandSpansStrictlySorted(spans);
  var nodes := expandSpansFrom(spans, 0);
  var p := findSpanContainingSpec(spans, target, 0);
  if p >= 0 {
    var off := target.counter - spans[p].id.counter;
    ExpandSpansLookup(spans, p, off);
    assert rleIdEq(nodes[SpanPrefixLen(spans, p) + off].id, target);
    RefFindNodeUnique(nodes, target, SpanPrefixLen(spans, p) + off);
  } else {
    var r := RefFindNodeIndex(nodes, target);
    if r >= 0 {
      var ir, kr := ExpandSpansInverse(spans, r);
      assert idInSpanNode(spans[ir], target);
      FindSpanContainingChar(spans, target, 0);
      assert false;
    }
  }
}

lemma RefReachesRootMono(nodes: seq<FugueNode>, idx: int, s1: int, s2: int)
  requires RefStrictlySortedById(nodes)
  requires RefParentsExist(nodes)
  requires 0 <= idx < |nodes|
  requires 0 <= s1 <= s2
  requires RefReachesRoot(nodes, idx, s1)
  ensures RefReachesRoot(nodes, idx, s2)
  decreases s1
{
  if idx != 0 && s1 > 0 {
    var p := RefFindNodeIndex(nodes, nodes[idx].parent);
    RefReachesRootMono(nodes, p, s1 - 1, s2 - 1);
  }
}

lemma ExpandSpansNodeReachesRoot(spans: seq<SpanNode>, i: int, k: int, spanSteps: int) returns (steps: int)
  requires isSpanTreeValidSpec(spans)
  requires 0 <= i < |spans|
  requires 0 <= k < spans[i].len
  requires spanSteps >= 0
  requires reachesRootSpan(spans, i, spanSteps)
  requires RefStrictlySortedById(expandSpansFrom(spans, 0))
  requires RefParentsExist(expandSpansFrom(spans, 0))
  ensures SpanPrefixLen(spans, i) + k < |expandSpansFrom(spans, 0)|
  ensures steps >= 0 && RefReachesRoot(expandSpansFrom(spans, 0), SpanPrefixLen(spans, i) + k, steps)
  decreases spanSteps, k
{
  var nodes := expandSpansFrom(spans, 0);
  var pos := SpanPrefixLen(spans, i) + k;
  ExpandSpansLookup(spans, i, k);
  if i == 0 {
    assert k == 0 && pos == 0;
    return 0;
  } else if k > 0 {
    var prevId := FugueId(spans[i].id.replica, spans[i].id.counter + k - 1);
    assert nodes[pos].parent == prevId;
    ExpandSpansLookup(spans, i, k - 1);
    RefFindNodeUnique(nodes, prevId, pos - 1);
    var sPrev := ExpandSpansNodeReachesRoot(spans, i, k - 1, spanSteps);
    return sPrev + 1;
  } else {
    var p := findSpanContainingSpec(spans, spans[i].parent, 0);
    assert p >= 0 && spanSteps > 0 && reachesRootSpan(spans, p, spanSteps - 1);
    var pOff := spans[i].parent.counter - spans[p].id.counter;
    ExpandSpansFindNode(spans, spans[i].parent);
    assert RefFindNodeIndex(nodes, nodes[pos].parent) == SpanPrefixLen(spans, p) + pOff;
    var sPar := ExpandSpansNodeReachesRoot(spans, p, pOff, spanSteps - 1);
    return sPar + 1;
  }
}

ghost function RefNodeHop(nodes: seq<FugueNode>, idx: int, n: int): int
  requires RefStrictlySortedById(nodes)
  requires RefParentsExist(nodes)
  requires 0 <= idx < |nodes|
  requires n >= 0
  ensures 0 <= RefNodeHop(nodes, idx, n) < |nodes|
  decreases n
{
  RefParentsExistChar(nodes, 0);
  if n == 0 then idx
  else
    var prev := RefNodeHop(nodes, idx, n - 1);
    if prev == 0 then 0 else RefFindNodeIndex(nodes, nodes[prev].parent)
}

lemma RefNodeHopAdd(nodes: seq<FugueNode>, idx: int, a: int, b: int)
  requires RefStrictlySortedById(nodes)
  requires RefParentsExist(nodes)
  requires 0 <= idx < |nodes|
  requires a >= 0 && b >= 0
  ensures RefNodeHop(nodes, idx, a + b) == RefNodeHop(nodes, RefNodeHop(nodes, idx, a), b)
  decreases b
{
  if b > 0 {
    RefNodeHopAdd(nodes, idx, a, b - 1);
  }
}

lemma RefNodeHopEquiv(nodes: seq<FugueNode>, idx: int, steps: int)
  requires RefStrictlySortedById(nodes)
  requires RefParentsExist(nodes)
  requires 0 <= idx < |nodes|
  requires steps >= 0
  ensures RefReachesRoot(nodes, idx, steps) <==> RefNodeHop(nodes, idx, steps) == 0
  decreases steps
{
  RefParentsExistChar(nodes, 0);
  if idx == 0 {
    if steps > 0 {
      RefNodeHopEquiv(nodes, 0, steps - 1);
    }
  } else if steps > 0 {
    var p := RefFindNodeIndex(nodes, nodes[idx].parent);
    assert RefNodeHop(nodes, idx, 1) == p;
    RefNodeHopAdd(nodes, idx, 1, steps - 1);
    RefNodeHopEquiv(nodes, p, steps - 1);
  }
}

lemma RefReachesRootBounded(nodes: seq<FugueNode>, idx: int, steps: int)
  requires RefStrictlySortedById(nodes)
  requires RefParentsExist(nodes)
  requires 0 <= idx < |nodes|
  requires steps >= 0
  requires RefReachesRoot(nodes, idx, steps)
  ensures RefReachesRoot(nodes, idx, |nodes|)
  decreases steps
{
  if steps <= |nodes| {
    RefReachesRootMono(nodes, idx, steps, |nodes|);
  } else {
    var f := seq(|nodes| + 1, t requires 0 <= t <= |nodes| => RefNodeHop(nodes, idx, t));
    var a, b := PigeonholeSeq(f, |nodes|);
    RefNodeHopEquiv(nodes, idx, steps);
    RefNodeHopAdd(nodes, idx, b, steps - b);
    RefNodeHopAdd(nodes, idx, a, steps - b);
    RefNodeHopEquiv(nodes, idx, a + (steps - b));
    RefReachesRootBounded(nodes, idx, a + (steps - b));
  }
}

/** Theorem R3.1: Every valid `SpanNode[]` expands to a valid character-level Fugue tree (`RefIsValidTree`). */
lemma ValidSpanTreeExpandsValid(spans: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
{
  ValidSpanNodesChar(spans, 0);
  CanonicalAttachmentsChar(spans, 1);
  AllSpansReachRootChar(spans, 0);
  ExpandSpansStrictlySorted(spans);
  var nodes := expandSpansFrom(spans, 0);
  ExpandSpansLookup(spans, 0, 0);
  assert rleIsRootId(nodes[0].id) && nodes[0].deleted;

  forall pos | 1 <= pos < |nodes|
    ensures !(rleIsRootId(nodes[pos].parent) && nodes[pos].side.left?)
    ensures RefFindNodeIndex(nodes, nodes[pos].parent) >= 0
  {
    var i, k := ExpandSpansInverse(spans, pos);
    assert i >= 1;
    if k == 0 {
      assert isCanonicalAttachment(spans, i);
      ExpandSpansFindNode(spans, spans[i].parent);
    } else {
      assert nodes[pos].side.right?;
      var prevId := FugueId(spans[i].id.replica, spans[i].id.counter + k - 1);
      ExpandSpansLookup(spans, i, k - 1);
      RefFindNodeUnique(nodes, prevId, pos - 1);
    }
  }
  RefNoLeftRootChildrenChar(nodes, 0);
  RefParentsExistChar(nodes, 0);

  forall pos | 0 <= pos < |nodes|
    ensures RefReachesRoot(nodes, pos, |nodes|)
  {
    var i, k := ExpandSpansInverse(spans, pos);
    AllSpansReachRootElim(spans, 0, i);
    var st := ExpandSpansNodeReachesRoot(spans, i, k, |spans|);
    RefReachesRootBounded(nodes, pos, st);
  }
  RefAllReachRootChar(nodes, 0);
}

// ── Part 1: Split & Coalesce Equivalence Lemmas ─────────────────────────────

lemma ExpandSpanSplitEq(s: SpanNode, offset: int)
  requires isValidNonRootSpanNode(s)
  requires 0 < offset < s.len
  ensures var left := SpanNode(s.id, offset, s.parent, s.side, s.values[0..offset], s.deleted);
    var right := SpanNode(FugueId(s.id.replica, s.id.counter + offset), s.len - offset, FugueId(s.id.replica, s.id.counter + offset - 1), Side.right, s.values[offset..], s.deleted);
    expandSpanFrom(left, 0) + expandSpanFrom(right, 0) == expandSpanFrom(s, 0)
{
  var left := SpanNode(s.id, offset, s.parent, s.side, s.values[0..offset], s.deleted);
  var right := SpanNode(FugueId(s.id.replica, s.id.counter + offset), s.len - offset, FugueId(s.id.replica, s.id.counter + offset - 1), Side.right, s.values[offset..], s.deleted);
  var lhs := expandSpanFrom(left, 0) + expandSpanFrom(right, 0);
  var rhs := expandSpanFrom(s, 0);
  assert |lhs| == |rhs|;
  forall k | 0 <= k < |rhs|
    ensures lhs[k] == rhs[k]
  {
    ExpandSpanFromIndex(s, 0, k);
    if k < offset {
      ExpandSpanFromIndex(left, 0, k);
    } else {
      ExpandSpanFromIndex(right, 0, k - offset);
    }
  }
}

lemma ExpandSpansConcatSlice(a: seq<SpanNode>, b: seq<SpanNode>, idx: int)
  requires validSpanShapeAndOrder(a)
  requires validSpanShapeAndOrder(b)
  requires 0 <= idx <= |a| && idx <= |b|
  requires a[..idx] == b[..idx]
  ensures ExpandSpansPrefix(a, idx) == ExpandSpansPrefix(b, idx)
  decreases idx
{
  if idx > 0 {
    assert a[..idx - 1] == b[..idx - 1];
    assert a[idx - 1] == b[idx - 1];
    ExpandSpansConcatSlice(a, b, idx - 1);
  }
}

lemma ExpandSpansSuffixEq(a: seq<SpanNode>, ia: int, b: seq<SpanNode>, ib: int)
  requires validSpanShapeAndOrder(a)
  requires validSpanShapeAndOrder(b)
  requires 0 <= ia <= |a| && 0 <= ib <= |b|
  requires |a| - ia == |b| - ib
  requires a[ia..] == b[ib..]
  ensures expandSpansFrom(a, ia) == expandSpansFrom(b, ib)
  decreases |a| - ia
{
  if ia < |a| {
    assert a[ia] == b[ib];
    assert a[ia + 1..] == b[ib + 1..];
    ExpandSpansSuffixEq(a, ia + 1, b, ib + 1);
  }
}

lemma SplitSpanAtReachesRoot(spans: seq<SpanNode>, res: seq<SpanNode>, idx: int, offset: int, oldIdx: int, steps: int)
  requires isSpanTreeValidSpec(spans)
  requires 1 <= idx < |spans| && 0 < offset < spans[idx].len
  requires res == splitSpanAt(spans, idx, offset)
  requires validSpanShapeAndOrder(res) && canonicalAttachmentsFrom(res, 1)
  requires 0 <= oldIdx < |spans| && steps >= 0
  requires reachesRootSpan(spans, oldIdx, steps)
  ensures oldIdx < idx ==> reachesRootSpan(res, oldIdx, |res| - 1)
  ensures oldIdx > idx ==> reachesRootSpan(res, oldIdx + 1, |res| - 1)
  ensures oldIdx == idx ==> reachesRootSpan(res, idx, |res| - 1) && reachesRootSpan(res, idx + 1, |res| - 1)
  decreases steps
{
  ValidSpanNodesChar(spans, 0);
  ValidSpanNodesChar(res, 0);
  CanonicalAttachmentsChar(spans, 1);
  CanonicalAttachmentsChar(res, 1);
  if oldIdx == 0 {
    ReachesRootSpanMono(res, 0, 0, |res| - 1);
    return;
  }
  assert steps > 0;
  var p := findSpanContainingSpec(spans, spans[oldIdx].parent, 0);
  assert p >= 0 && reachesRootSpan(spans, p, steps - 1);
  SplitSpanAtReachesRoot(spans, res, idx, offset, p, steps - 1);
  var newIdx := if oldIdx < idx then oldIdx else if oldIdx == idx then idx else oldIdx + 1;
  assert res[newIdx].parent == spans[oldIdx].parent;
  var np := findSpanContainingSpec(res, res[newIdx].parent, 0);
  assert np >= 0;
  if p < idx {
    FindSpanContainingChar(res, res[newIdx].parent, 0);
    assert idInSpanNode(res[p], res[newIdx].parent);
    assert np == p;
  } else if p > idx {
    FindSpanContainingChar(res, res[newIdx].parent, 0);
    assert idInSpanNode(res[p + 1], res[newIdx].parent);
    assert np == p + 1;
  } else {
    assert np == idx || np == idx + 1 by {
      FindSpanContainingChar(res, res[newIdx].parent, 0);
      if idInSpanNode(res[idx], res[newIdx].parent) {
        assert np == idx;
      } else {
        assert idInSpanNode(res[idx + 1], res[newIdx].parent);
        assert np == idx + 1;
      }
    }
  }
  assert reachesRootSpan(res, np, |res| - 1);
  assert reachesRootSpan(res, newIdx, |res|);
  ReachesRootSpanBounded(res, newIdx, |res|);
  if oldIdx == idx {
    FindSpanContainingChar(res, res[idx + 1].parent, 0);
    assert idInSpanNode(res[idx], res[idx + 1].parent);
    assert findSpanContainingSpec(res, res[idx + 1].parent, 0) == idx;
    assert reachesRootSpan(res, idx + 1, |res|);
    ReachesRootSpanBounded(res, idx + 1, |res|);
  }
}

lemma SplitShapeAndOrder(spans: seq<SpanNode>, idx: int, offset: int, res: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  requires 1 <= idx < |spans| && 0 < offset < spans[idx].len
  requires res == splitSpanAt(spans, idx, offset)
  ensures validSpanShapeAndOrder(res)
{
  ValidSpanNodesChar(spans, 0);
  forall k | 0 <= k < |res|
    ensures if k == 0 then isRootSpanNode(res[0]) else isValidNonRootSpanNode(res[k])
  {
    if k < idx {
      assert res[k] == spans[k];
    } else if k > idx + 1 {
      assert res[k] == spans[k - 1];
    }
  }
  forall a, b | 0 <= a < b < |res|
    ensures spanNodesOrdered(res[a], res[b])
  {
    var oa := if a < idx then a else if a <= idx + 1 then idx else a - 1;
    var ob := if b < idx then b else if b <= idx + 1 then idx else b - 1;
    if oa < ob {
      assert spanNodesOrdered(spans[oa], spans[ob]);
    }
  }
  ValidSpanNodesChar(res, 0);
}

lemma SplitCanonicalAttachments(spans: seq<SpanNode>, idx: int, offset: int, res: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans) && validSpanShapeAndOrder(res)
  requires 1 <= idx < |spans| && 0 < offset < spans[idx].len
  requires res == splitSpanAt(spans, idx, offset)
  ensures canonicalAttachmentsFrom(res, 1)
{
  ValidSpanNodesChar(spans, 0);
  CanonicalAttachmentsChar(spans, 1);
  var left := res[idx];
  var right := res[idx + 1];
  forall j | 1 <= j < |res|
    ensures isCanonicalAttachment(res, j)
  {
    if j == idx + 1 {
      FindSpanContainingChar(res, right.parent, 0);
      assert idInSpanNode(res[idx], right.parent);
      assert findSpanContainingSpec(res, right.parent, 0) == idx;
    } else {
      var oj := if j <= idx then j else j - 1;
      assert res[j].parent == spans[oj].parent && res[j].side == spans[oj].side;
      assert isCanonicalAttachment(spans, oj);
      var op := findSpanContainingSpec(spans, spans[oj].parent, 0);
      assert op >= 0;
      FindSpanContainingChar(res, res[j].parent, 0);
      if op < idx {
        assert idInSpanNode(res[op], res[j].parent);
        assert findSpanContainingSpec(res, res[j].parent, 0) == op;
      } else if op > idx {
        assert idInSpanNode(res[op + 1], res[j].parent);
        assert findSpanContainingSpec(res, res[j].parent, 0) == op + 1;
      } else {
        if res[j].side.left? {
          assert res[j].parent.counter == left.id.counter;
          assert idInSpanNode(res[idx], res[j].parent);
          assert findSpanContainingSpec(res, res[j].parent, 0) == idx;
        } else {
          assert res[j].parent.counter == right.id.counter + (right.len - 1);
          assert idInSpanNode(res[idx + 1], res[j].parent);
          assert findSpanContainingSpec(res, res[j].parent, 0) == idx + 1;
        }
      }
    }
  }
  CanonicalAttachmentsChar(res, 1);
}

lemma SplitAcyclicity(spans: seq<SpanNode>, idx: int, offset: int, res: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans) && validSpanShapeAndOrder(res) && canonicalAttachmentsFrom(res, 1)
  requires 1 <= idx < |spans| && 0 < offset < spans[idx].len
  requires res == splitSpanAt(spans, idx, offset)
  ensures allSpansReachRootFrom(res, 0)
{
  forall k | 0 <= k < |res|
    ensures reachesRootSpan(res, k, |res|)
  {
    var ok := if k < idx then k else if k <= idx + 1 then idx else k - 1;
    AllSpansReachRootElim(spans, 0, ok);
    SplitSpanAtReachesRoot(spans, res, idx, offset, ok, |spans|);
    ReachesRootSpanMono(res, k, |res| - 1, |res|);
  }
  AllSpansReachRootChar(res, 0);
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel expandSpanFrom, 0, 0} SplitExpansionEq(spans: seq<SpanNode>, idx: int, offset: int, res: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans) && validSpanShapeAndOrder(res)
  requires 1 <= idx < |spans| && 0 < offset < spans[idx].len
  requires res == splitSpanAt(spans, idx, offset)
  ensures expandSpansFrom(res, 0) == expandSpansFrom(spans, 0)
{
  var s := spans[idx];
  var left := res[idx];
  var right := res[idx + 1];
  ExpandSpansSplitAtIdx(spans, idx);
  ExpandSpansSplitAtIdx(res, idx);
  ExpandSpansConcatSlice(spans, res, idx);
  ExpandSpansSuffixEq(spans, idx + 1, res, idx + 2);
  ExpandSpanSplitEq(s, offset);
  var pre := ExpandSpansPrefix(spans, idx);
  var suf := expandSpansFrom(spans, idx + 1);
  var el := expandSpanFrom(left, 0);
  var er := expandSpanFrom(right, 0);
  var es := expandSpanFrom(s, 0);
  assert expandSpansFrom(res, idx + 1) == er + suf;
  assert expandSpansFrom(res, idx) == el + expandSpansFrom(res, idx + 1);
  assert expandSpansFrom(spans, idx) == es + suf;
  assert el + (er + suf) == (el + er) + suf == es + suf;
}

lemma SplitSpanAtProof(spans: seq<SpanNode>, idx: int, offset: int)
  requires isSpanTreeValidSpec(spans)
  requires 1 <= idx < |spans|
  requires 0 < offset < spans[idx].len
  ensures isSpanTreeValidSpec(splitSpanAt(spans, idx, offset))
  ensures |splitSpanAt(spans, idx, offset)| == |spans| + 1
  ensures expandSpansFrom(splitSpanAt(spans, idx, offset), 0) == expandSpansFrom(spans, 0)
{
  var res := splitSpanAt(spans, idx, offset);
  SplitShapeAndOrder(spans, idx, offset, res);
  SplitCanonicalAttachments(spans, idx, offset, res);
  SplitAcyclicity(spans, idx, offset, res);
  SplitExpansionEq(spans, idx, offset, res);
}

lemma CoalesceSpanAtReachesRoot(spans: seq<SpanNode>, res: seq<SpanNode>, idx: int, oldIdx: int, steps: int)
  requires isSpanTreeValidSpec(spans)
  requires 1 <= idx && idx + 1 < |spans|
  requires validSpanShapeAndOrder(res) && canonicalAttachmentsFrom(res, 1)
  requires |res| == |spans| - 1
  requires res[..idx] == spans[..idx] && res[idx + 1..] == spans[idx + 2..]
  requires spans[idx].id.replica == spans[idx + 1].id.replica
  requires spans[idx].id.counter + spans[idx].len == spans[idx + 1].id.counter
  requires res[idx].id == spans[idx].id && res[idx].len == spans[idx].len + spans[idx + 1].len
  requires res[idx].parent == spans[idx].parent && res[idx].side == spans[idx].side
  requires spans[idx + 1].parent == FugueId(spans[idx].id.replica, spans[idx].id.counter + (spans[idx].len - 1))
  requires 0 <= oldIdx < |spans| && steps >= 0
  requires reachesRootSpan(spans, oldIdx, steps)
  ensures oldIdx <= idx ==> reachesRootSpan(res, oldIdx, |res| - 1)
  ensures oldIdx == idx + 1 ==> reachesRootSpan(res, idx, |res| - 1)
  ensures oldIdx > idx + 1 ==> reachesRootSpan(res, oldIdx - 1, |res| - 1)
  decreases steps
{
  ValidSpanNodesChar(spans, 0);
  ValidSpanNodesChar(res, 0);
  CanonicalAttachmentsChar(spans, 1);
  CanonicalAttachmentsChar(res, 1);
  if oldIdx == 0 {
    ReachesRootSpanMono(res, 0, 0, |res| - 1);
    return;
  }
  assert steps > 0;
  var p := findSpanContainingSpec(spans, spans[oldIdx].parent, 0);
  assert p >= 0 && reachesRootSpan(spans, p, steps - 1);
  CoalesceSpanAtReachesRoot(spans, res, idx, p, steps - 1);
  if oldIdx == idx + 1 {
    FindSpanContainingChar(spans, spans[idx + 1].parent, 0);
    assert idInSpanNode(spans[idx], spans[idx + 1].parent);
    assert p == idx;
    return;
  }
  var newIdx := if oldIdx <= idx then oldIdx else oldIdx - 1;
  assert res[newIdx].parent == spans[oldIdx].parent;
  var np := findSpanContainingSpec(res, res[newIdx].parent, 0);
  FindSpanContainingChar(res, res[newIdx].parent, 0);
  if p < idx {
    assert idInSpanNode(res[p], res[newIdx].parent);
    assert np == p;
  } else if p == idx || p == idx + 1 {
    assert idInSpanNode(res[idx], res[newIdx].parent);
    assert np == idx;
  } else {
    assert idInSpanNode(res[p - 1], res[newIdx].parent);
    assert np == p - 1;
  }
  assert reachesRootSpan(res, np, |res| - 1);
  assert reachesRootSpan(res, newIdx, |res|);
  ReachesRootSpanBounded(res, newIdx, |res|);
}

lemma CoalesceShapeAndOrder(spans: seq<SpanNode>, idx: int, maxCoalesceLen: int, res: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  requires canCoalesceSpanAtSpec(spans, idx, maxCoalesceLen)
  requires res == spans[0..idx] + [SpanNode(spans[idx].id, spans[idx].len + spans[idx + 1].len, spans[idx].parent, spans[idx].side, spans[idx].values + spans[idx + 1].values, spans[idx].deleted)] + spans[idx + 2..]
  ensures validSpanShapeAndOrder(res)
  ensures |res| == |spans| - 1
{
  ValidSpanNodesChar(spans, 0);
  var merged := res[idx];
  assert isValidNonRootSpanNode(merged);
  forall k | 0 <= k < |res|
    ensures if k == 0 then isRootSpanNode(res[0]) else isValidNonRootSpanNode(res[k])
  {
    if k < idx {
      assert res[k] == spans[k];
    } else if k > idx {
      assert res[k] == spans[k + 1];
    }
  }
  forall p, q | 0 <= p < q < |res|
    ensures spanNodesOrdered(res[p], res[q])
  {
    if p < idx && q < idx {
      assert spanNodesOrdered(spans[p], spans[q]);
    } else if p < idx && q == idx {
      assert spanNodesOrdered(spans[p], spans[idx]);
    } else if p < idx && q > idx {
      assert spanNodesOrdered(spans[p], spans[q + 1]);
    } else if p == idx && q > idx {
      assert spanNodesOrdered(spans[idx + 1], spans[q + 1]);
    } else {
      assert spanNodesOrdered(spans[p + 1], spans[q + 1]);
    }
  }
  ValidSpanNodesChar(res, 0);
}

lemma CoalesceCanonicalAttachments(spans: seq<SpanNode>, idx: int, maxCoalesceLen: int, res: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  requires canCoalesceSpanAtSpec(spans, idx, maxCoalesceLen)
  requires res == spans[0..idx] + [SpanNode(spans[idx].id, spans[idx].len + spans[idx + 1].len, spans[idx].parent, spans[idx].side, spans[idx].values + spans[idx + 1].values, spans[idx].deleted)] + spans[idx + 2..]
  requires validSpanShapeAndOrder(res)
  ensures canonicalAttachmentsFrom(res, 1)
{
  NoInteriorAttachChar(spans, idx, 1);
  var a := spans[idx];
  var b := spans[idx + 1];
  var merged := res[idx];
  forall j | 1 <= j < |res|
    ensures isCanonicalAttachment(res, j)
  {
    var oj := if j <= idx then j else j + 1;
    assert res[j].parent == spans[oj].parent && res[j].side == spans[oj].side;
    assert isCanonicalAttachment(spans, oj);
    var op := findSpanContainingSpec(spans, spans[oj].parent, 0);
    assert op >= 0;
    FindSpanContainingChar(res, res[j].parent, 0);
    if op < idx {
      assert idInSpanNode(res[op], res[j].parent);
      assert findSpanContainingSpec(res, res[j].parent, 0) == op;
    } else if op == idx {
      assert idInSpanNode(res[idx], res[j].parent);
      assert findSpanContainingSpec(res, res[j].parent, 0) == idx;
      if res[j].side.left? {
        assert res[j].parent.counter == a.id.counter == merged.id.counter;
      } else {
        assert oj != idx + 1;
        assert false;
      }
    } else if op == idx + 1 {
      assert idInSpanNode(res[idx], res[j].parent);
      assert findSpanContainingSpec(res, res[j].parent, 0) == idx;
      if res[j].side.left? {
        assert rleIdEq(spans[oj].parent, b.id);
        assert false;
      } else {
        assert res[j].parent.counter == b.id.counter + (b.len - 1) == merged.id.counter + (merged.len - 1);
      }
    } else {
      assert idInSpanNode(res[op - 1], res[j].parent);
      assert findSpanContainingSpec(res, res[j].parent, 0) == op - 1;
    }
  }
  CanonicalAttachmentsChar(res, 1);
}

lemma CoalesceAcyclicity(spans: seq<SpanNode>, idx: int, maxCoalesceLen: int, res: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  requires canCoalesceSpanAtSpec(spans, idx, maxCoalesceLen)
  requires res == spans[0..idx] + [SpanNode(spans[idx].id, spans[idx].len + spans[idx + 1].len, spans[idx].parent, spans[idx].side, spans[idx].values + spans[idx + 1].values, spans[idx].deleted)] + spans[idx + 2..]
  requires validSpanShapeAndOrder(res) && canonicalAttachmentsFrom(res, 1)
  ensures allSpansReachRootFrom(res, 0)
{
  AllSpansReachRootChar(spans, 0);
  forall k | 0 <= k < |res|
    ensures reachesRootSpan(res, k, |res|)
  {
    var ok := if k <= idx then k else k + 1;
    AllSpansReachRootElim(spans, 0, ok);
    CoalesceSpanAtReachesRoot(spans, res, idx, ok, |spans|);
    ReachesRootSpanMono(res, k, |res| - 1, |res|);
  }
  AllSpansReachRootChar(res, 0);
}

lemma ExpandSpanMergeEq(a: SpanNode, b: SpanNode, merged: SpanNode)
  requires isValidNonRootSpanNode(a) && isValidNonRootSpanNode(b) && isValidNonRootSpanNode(merged)
  requires a.id.replica == b.id.replica && a.deleted == b.deleted
  requires a.id.counter + a.len == b.id.counter
  requires b.side.right? && b.parent == FugueId(a.id.replica, a.id.counter + (a.len - 1))
  requires merged == SpanNode(a.id, a.len + b.len, a.parent, a.side, a.values + b.values, a.deleted)
  ensures expandSpanFrom(a, 0) + expandSpanFrom(b, 0) == expandSpanFrom(merged, 0)
{
  assert merged.values[0..a.len] == a.values;
  assert merged.values[a.len..] == b.values;
  var left := SpanNode(merged.id, a.len, merged.parent, merged.side, merged.values[0..a.len], merged.deleted);
  var right := SpanNode(FugueId(merged.id.replica, merged.id.counter + a.len), merged.len - a.len, FugueId(merged.id.replica, merged.id.counter + a.len - 1), Side.right, merged.values[a.len..], merged.deleted);
  assert left == a;
  assert right == b;
  ExpandSpanSplitEq(merged, a.len);
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel expandSpanFrom, 0, 0} CoalesceExpansionEq(spans: seq<SpanNode>, idx: int, res: seq<SpanNode>)
  requires validSpanShapeAndOrder(spans) && validSpanShapeAndOrder(res)
  requires 1 <= idx && idx + 1 < |spans|
  requires |res| == |spans| - 1
  requires res[..idx] == spans[..idx] && res[idx + 1..] == spans[idx + 2..]
  requires spans[idx].id.replica == spans[idx + 1].id.replica
  requires spans[idx].deleted == spans[idx + 1].deleted
  requires spans[idx].id.counter + spans[idx].len == spans[idx + 1].id.counter
  requires spans[idx + 1].side.right?
  requires spans[idx + 1].parent == FugueId(spans[idx].id.replica, spans[idx].id.counter + (spans[idx].len - 1))
  requires res[idx] == SpanNode(spans[idx].id, spans[idx].len + spans[idx + 1].len, spans[idx].parent, spans[idx].side, spans[idx].values + spans[idx + 1].values, spans[idx].deleted)
  ensures expandSpansFrom(res, 0) == expandSpansFrom(spans, 0)
{
  var a := spans[idx];
  var b := spans[idx + 1];
  var merged := res[idx];
  ExpandSpanMergeEq(a, b, merged);
  ExpandSpansSplitAtIdx(spans, idx);
  ExpandSpansSplitAtIdx(res, idx);
  ExpandSpansConcatSlice(spans, res, idx);
  ExpandSpansSuffixEq(spans, idx + 2, res, idx + 1);
  var pre := ExpandSpansPrefix(spans, idx);
  var suf := expandSpansFrom(spans, idx + 2);
  var ea := expandSpanFrom(a, 0);
  var eb := expandSpanFrom(b, 0);
  var em := expandSpanFrom(merged, 0);
  assert expandSpansFrom(spans, idx + 1) == eb + suf;
  assert expandSpansFrom(spans, idx) == ea + expandSpansFrom(spans, idx + 1);
  assert expandSpansFrom(res, idx) == em + expandSpansFrom(res, idx + 1);
  assert expandSpansFrom(spans, 0) == pre + (ea + (eb + suf));
  assert expandSpansFrom(res, 0) == pre + (em + suf);
  assert ea + (eb + suf) == (ea + eb) + suf == em + suf;
}

lemma CoalesceSpanAtProof(spans: seq<SpanNode>, idx: int, maxCoalesceLen: int, res: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  requires canCoalesceSpanAtSpec(spans, idx, maxCoalesceLen)
  requires res == spans[0..idx] + [SpanNode(spans[idx].id, spans[idx].len + spans[idx + 1].len, spans[idx].parent, spans[idx].side, spans[idx].values + spans[idx + 1].values, spans[idx].deleted)] + spans[idx + 2..]
  ensures isSpanTreeValidSpec(res)
  ensures |res| == |spans| - 1
  ensures expandSpansFrom(res, 0) == expandSpansFrom(spans, 0)
{
  CoalesceShapeAndOrder(spans, idx, maxCoalesceLen, res);
  CoalesceCanonicalAttachments(spans, idx, maxCoalesceLen, res);
  CoalesceAcyclicity(spans, idx, maxCoalesceLen, res);
  CoalesceExpansionEq(spans, idx, res);
}

// ── Top-Level Named R3 Part 1 Theorems ──────────────────────────────────────

/** Theorem R3.2: `splitSpanAt` preserves span-tree validity and literal `expandSpans` semantics. */
method SplitPreservesSemantics(spans: seq<SpanNode>, idx: int, offset: int)
  returns (res: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  requires 1 <= idx < |spans|
  requires 0 < offset < spans[idx].len
  ensures isSpanTreeValidSpec(res)
  ensures RefIsValidTree(expandSpansFrom(res, 0))
  ensures expandSpansFrom(res, 0) == expandSpansFrom(spans, 0)
{
  res := splitSpanAt(spans, idx, offset);
  splitSpanAt_ensures(spans, idx, offset);
  ValidSpanTreeExpandsValid(res);
}

/** Theorem R3.3: Bounded `coalesceSpanAt` preserves span-tree validity and literal `expandSpans` semantics. */
method CoalescePreservesSemantics(spans: seq<SpanNode>, idx: int, maxCoalesceLen: int)
  returns (res: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  ensures isSpanTreeValidSpec(res)
  ensures RefIsValidTree(expandSpansFrom(res, 0))
  ensures expandSpansFrom(res, 0) == expandSpansFrom(spans, 0)
{
  res := coalesceSpanAt(spans, idx, maxCoalesceLen);
  ValidSpanTreeExpandsValid(res);
}

/** Theorem R3.4: Linear `compactSpans` preserves span-tree validity and literal `expandSpans` semantics. */
method CompactSpansPreservesSemantics(spans: seq<SpanNode>, maxCoalesceLen: int)
  returns (res: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  ensures isSpanTreeValidSpec(res)
  ensures RefIsValidTree(expandSpansFrom(res, 0))
  ensures expandSpansFrom(res, 0) == expandSpansFrom(spans, 0)
{
  res := compactSpans(spans, maxCoalesceLen);
  ValidSpanTreeExpandsValid(res);
}

// ═══════════════════════════════════════════════════════════════════════════
// Part 2: Prefix-Overlap Lemma & Atomic Span Application Refinement
// ═══════════════════════════════════════════════════════════════════════════

// ── Reference Fugue Core Op & Batch Spec (exact mirror of `src/fugue.ts`) ──

ghost function RefIsValidNodeId(id: FugueId): bool
{
  id.replica > 0 && id.counter > 0
}

ghost function RefFindInsertPosFrom(nodes: seq<FugueNode>, target: FugueId, idx: int): (res: int)
  requires RefStrictlySortedById(nodes)
  requires 0 <= idx <= |nodes|
  ensures idx <= res <= |nodes|
  ensures forall k :: idx <= k < res ==> rleIdLess(nodes[k].id, target)
  ensures res < |nodes| ==> !rleIdLess(nodes[res].id, target)
  decreases |nodes| - idx
{
  if idx == |nodes| then idx
  else if !rleIdLess(nodes[idx].id, target) then idx
  else RefFindInsertPosFrom(nodes, target, idx + 1)
}

ghost function RefFindInsertPos(nodes: seq<FugueNode>, target: FugueId): int
  requires RefStrictlySortedById(nodes)
{
  RefFindInsertPosFrom(nodes, target, 0)
}

lemma RefFindInsertPosUnique(nodes: seq<FugueNode>, target: FugueId, pos: int)
  requires RefStrictlySortedById(nodes)
  requires 0 <= pos <= |nodes|
  requires forall k :: 0 <= k < pos ==> rleIdLess(nodes[k].id, target)
  requires forall k :: pos <= k < |nodes| ==> !rleIdLess(nodes[k].id, target)
  ensures RefFindInsertPos(nodes, target) == pos
{
  var r := RefFindInsertPos(nodes, target);
  if r < pos {
    assert rleIdLess(nodes[r].id, target);
  } else if pos < r {
    assert !rleIdLess(nodes[pos].id, target);
  }
}

ghost function RefCanApplyOp(nodes: seq<FugueNode>, op: FugueOp): bool
  requires RefIsValidTree(nodes)
{
  match op {
    case insert(id, parent, side, value) =>
      if !RefIsValidNodeId(id) then false
      else if rleIsRootId(parent) && side.left? then false
      else if RefFindNodeIndex(nodes, parent) < 0 then false
      else
        var existing := RefFindNodeIndex(nodes, id);
        if existing >= 0 then
          var n := nodes[existing];
          rleIdEq(n.parent, parent) && n.side == side && n.value == value
        else true
    case delete(target) =>
      RefIsValidNodeId(target) && RefFindNodeIndex(nodes, target) >= 0
  }
}

ghost function RefIntegrateInsert(nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string): seq<FugueNode>
  requires RefIsValidTree(nodes)
  requires RefIsValidNodeId(id)
  requires !(rleIsRootId(parent) && side.left?)
  requires RefFindNodeIndex(nodes, parent) >= 0
{
  if RefFindNodeIndex(nodes, id) >= 0 then nodes
  else
    var pos := RefFindInsertPos(nodes, id);
    nodes[0..pos] + [FugueNode(id, parent, side, value, false)] + nodes[pos..]
}

ghost function RefIntegrateDelete(nodes: seq<FugueNode>, target: FugueId): seq<FugueNode>
  requires RefIsValidTree(nodes)
  requires RefIsValidNodeId(target)
  requires RefFindNodeIndex(nodes, target) >= 0
{
  var idx := RefFindNodeIndex(nodes, target);
  var cur := nodes[idx];
  if cur.deleted then nodes
  else nodes[0..idx] + [FugueNode(cur.id, cur.parent, cur.side, cur.value, true)] + nodes[idx + 1..]
}

lemma RefIntegrateInsertReachesRoot(nodes: seq<FugueNode>, res: seq<FugueNode>, pos: int, oldIdx: int, steps: int)
  requires RefIsValidTree(nodes)
  requires RefStrictlySortedById(res) && RefParentsExist(res)
  requires 1 <= pos <= |nodes| && |res| == |nodes| + 1
  requires res[..pos] == nodes[..pos] && res[pos + 1..] == nodes[pos..]
  requires 0 <= oldIdx < |nodes| && steps >= 0
  requires RefReachesRoot(nodes, oldIdx, steps)
  ensures var newIdx := if oldIdx < pos then oldIdx else oldIdx + 1;
    RefReachesRoot(res, newIdx, steps)
  decreases steps
{
  RefStrictlySortedChar(nodes, 0);
  RefStrictlySortedChar(res, 0);
  RefParentsExistChar(nodes, 0);
  var newIdx := if oldIdx < pos then oldIdx else oldIdx + 1;
  if oldIdx == 0 {
    assert newIdx == 0;
  } else {
    assert steps > 0;
    var p := RefFindNodeIndex(nodes, nodes[oldIdx].parent);
    assert p >= 0 && RefReachesRoot(nodes, p, steps - 1);
    RefIntegrateInsertReachesRoot(nodes, res, pos, p, steps - 1);
    var np := if p < pos then p else p + 1;
    assert rleIdEq(res[np].id, res[newIdx].parent);
    RefFindNodeUnique(res, res[newIdx].parent, np);
  }
}

lemma RefIntegrateInsertSorted(nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string, pos: int, res: seq<FugueNode>)
  requires RefIsValidTree(nodes)
  requires RefIsValidNodeId(id)
  requires RefFindNodeIndex(nodes, id) < 0
  requires pos == RefFindInsertPos(nodes, id)
  requires res == nodes[0..pos] + [FugueNode(id, parent, side, value, false)] + nodes[pos..]
  ensures pos >= 1 && RefStrictlySortedById(res)
{
  RefStrictlySortedChar(nodes, 0);
  assert pos >= 1 by {
    assert rleIdLess(nodes[0].id, id);
  }
  forall a, b | 0 <= a < b < |res|
    ensures rleIdLess(res[a].id, res[b].id)
  {
    if a < pos && b == pos {
      assert rleIdLess(nodes[a].id, id);
    } else if a == pos && b > pos {
      assert !rleIdLess(nodes[pos].id, id);
      assert !rleIdEq(nodes[pos].id, id);
      if b > pos + 1 {
        assert rleIdLess(nodes[pos].id, nodes[b - 1].id);
      }
    } else if a < pos && b < pos {
      assert rleIdLess(nodes[a].id, nodes[b].id);
    } else if a < pos && b > pos {
      assert rleIdLess(nodes[a].id, nodes[b - 1].id);
    } else {
      assert rleIdLess(nodes[a - 1].id, nodes[b - 1].id);
    }
  }
  RefStrictlySortedChar(res, 0);
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel allSpansReachRootFrom, 0, 0} {:fuel expandSpansFrom, 0, 0} {:fuel RefTraverseSubtree, 0, 0} {:fuel RefTraverseChildren, 0, 0} {:fuel RefFilterVisibleFrom, 0, 0} RefIntegrateInsertParentsAndRoot(
  nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string, pos: int, res: seq<FugueNode>
)
  requires RefIsValidTree(nodes)
  requires RefIsValidNodeId(id)
  requires !(rleIsRootId(parent) && side.left?)
  requires RefFindNodeIndex(nodes, parent) >= 0 && RefFindNodeIndex(nodes, id) < 0
  requires pos == RefFindInsertPos(nodes, id) && 1 <= pos <= |nodes|
  requires res == nodes[0..pos] + [FugueNode(id, parent, side, value, false)] + nodes[pos..]
  requires RefStrictlySortedById(res)
  ensures RefParentsExist(res) && RefAllReachRootFrom(res, 0)
{
  RefParentsExistChar(nodes, 0);
  var oldP := RefFindNodeIndex(nodes, parent);
  var newP := if oldP < pos then oldP else oldP + 1;
  forall k | 1 <= k < |res|
    ensures RefFindNodeIndex(res, res[k].parent) >= 0
  {
    if k == pos {
      assert rleIdEq(res[newP].id, parent);
      RefFindNodeUnique(res, parent, newP);
    } else {
      var ok := if k < pos then k else k - 1;
      var op := RefFindNodeIndex(nodes, nodes[ok].parent);
      var np := if op < pos then op else op + 1;
      assert rleIdEq(res[np].id, res[k].parent);
      RefFindNodeUnique(res, res[k].parent, np);
    }
  }
  RefParentsExistChar(res, 0);
  forall k | 0 <= k < |res|
    ensures RefReachesRoot(res, k, |res|)
  {
    if k == pos {
      RefAllReachRootElim(nodes, 0, oldP);
      RefIntegrateInsertReachesRoot(nodes, res, pos, oldP, |nodes|);
      RefFindNodeUnique(res, parent, newP);
      assert RefReachesRoot(res, pos, |nodes| + 1);
    } else {
      var ok := if k < pos then k else k - 1;
      RefAllReachRootElim(nodes, 0, ok);
      RefIntegrateInsertReachesRoot(nodes, res, pos, ok, |nodes|);
      RefReachesRootMono(res, k, |nodes|, |res|);
    }
  }
  RefAllReachRootChar(res, 0);
}

lemma {:isolate_assertions} {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel allSpansReachRootFrom, 0, 0} {:fuel expandSpansFrom, 0, 0} {:fuel RefTraverseSubtree, 0, 0} {:fuel RefTraverseChildren, 0, 0} {:fuel RefFilterVisibleFrom, 0, 0} RefIntegrateInsertValid(nodes: seq<FugueNode>, id: FugueId, parent: FugueId, side: Side, value: string)
  requires RefIsValidTree(nodes)
  requires RefIsValidNodeId(id)
  requires !(rleIsRootId(parent) && side.left?)
  requires RefFindNodeIndex(nodes, parent) >= 0
  ensures RefIsValidTree(RefIntegrateInsert(nodes, id, parent, side, value))
{
  if RefFindNodeIndex(nodes, id) >= 0 {
    return;
  }
  RefNoLeftRootChildrenChar(nodes, 0);
  var pos := RefFindInsertPos(nodes, id);
  var res := RefIntegrateInsert(nodes, id, parent, side, value);
  RefIntegrateInsertSorted(nodes, id, parent, side, value, pos, res);
  forall k | 0 <= k < |res|
    ensures k == 0 || !(rleIsRootId(res[k].parent) && res[k].side.left?)
  {
    if k > 0 && k != pos {
      var ok := if k < pos then k else k - 1;
      assert res[k] == nodes[ok];
    }
  }
  RefNoLeftRootChildrenChar(res, 0);
  RefIntegrateInsertParentsAndRoot(nodes, id, parent, side, value, pos, res);
}

lemma RefIntegrateDeleteReachesRoot(nodes: seq<FugueNode>, res: seq<FugueNode>, idx: int, steps: int)
  requires RefIsValidTree(nodes)
  requires RefStrictlySortedById(res) && RefParentsExist(res)
  requires |res| == |nodes|
  requires forall k :: 0 <= k < |nodes| ==> res[k].id == nodes[k].id && res[k].parent == nodes[k].parent
  requires 0 <= idx < |nodes| && steps >= 0
  requires RefReachesRoot(nodes, idx, steps)
  ensures RefReachesRoot(res, idx, steps)
  decreases steps
{
  if idx != 0 {
    assert steps > 0;
    var p := RefFindNodeIndex(nodes, nodes[idx].parent);
    RefFindNodeUnique(res, res[idx].parent, p);
    RefIntegrateDeleteReachesRoot(nodes, res, p, steps - 1);
  }
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel allSpansReachRootFrom, 0, 0} {:fuel expandSpansFrom, 0, 0} {:fuel RefTraverseSubtree, 0, 0} {:fuel RefTraverseChildren, 0, 0} {:fuel RefFilterVisibleFrom, 0, 0} RefIntegrateDeleteValid(nodes: seq<FugueNode>, target: FugueId)
  requires RefIsValidTree(nodes)
  requires RefIsValidNodeId(target)
  requires RefFindNodeIndex(nodes, target) >= 0
  ensures RefIsValidTree(RefIntegrateDelete(nodes, target))
{
  var idx := RefFindNodeIndex(nodes, target);
  if nodes[idx].deleted {
    return;
  }
  RefStrictlySortedChar(nodes, 0);
  RefNoLeftRootChildrenChar(nodes, 0);
  RefParentsExistChar(nodes, 0);
  RefAllReachRootChar(nodes, 0);
  var res := RefIntegrateDelete(nodes, target);
  assert idx >= 1;
  RefStrictlySortedChar(res, 0);
  forall k | 0 <= k < |res|
    ensures k == 0 || !(rleIsRootId(res[k].parent) && res[k].side.left?)
  {
    assert res[k].parent == nodes[k].parent && res[k].side == nodes[k].side;
  }
  RefNoLeftRootChildrenChar(res, 0);
  assert {:split_here} true;
  forall k | 1 <= k < |res|
    ensures RefFindNodeIndex(res, res[k].parent) >= 0
  {
    var p := RefFindNodeIndex(nodes, nodes[k].parent);
    RefFindNodeUnique(res, res[k].parent, p);
  }
  RefParentsExistChar(res, 0);
  forall k | 0 <= k < |res|
    ensures RefReachesRoot(res, k, |res|)
  {
    RefAllReachRootElim(nodes, 0, k);
    RefIntegrateDeleteReachesRoot(nodes, res, k, |nodes|);
  }
  RefAllReachRootChar(res, 0);
}

ghost function RefApplyOp(nodes: seq<FugueNode>, op: FugueOp): (res: seq<FugueNode>)
  requires RefIsValidTree(nodes)
  requires RefCanApplyOp(nodes, op)
  ensures RefIsValidTree(res)
{
  match op {
    case insert(id, parent, side, value) =>
      RefIntegrateInsertValid(nodes, id, parent, side, value);
      RefIntegrateInsert(nodes, id, parent, side, value)
    case delete(target) =>
      RefIntegrateDeleteValid(nodes, target);
      RefIntegrateDelete(nodes, target)
  }
}

ghost function RefCanApplyBatchFrom(nodes: seq<FugueNode>, ops: seq<FugueOp>, idx: int): bool
  requires RefIsValidTree(nodes)
  requires 0 <= idx <= |ops|
  decreases |ops| - idx
{
  if idx == |ops| then true
  else if !RefCanApplyOp(nodes, ops[idx]) then false
  else RefCanApplyBatchFrom(RefApplyOp(nodes, ops[idx]), ops, idx + 1)
}

ghost function RefApplyBatchFrom(nodes: seq<FugueNode>, ops: seq<FugueOp>, idx: int): (res: seq<FugueNode>)
  requires RefIsValidTree(nodes)
  requires 0 <= idx <= |ops|
  requires RefCanApplyBatchFrom(nodes, ops, idx)
  ensures RefIsValidTree(res)
  decreases |ops| - idx
{
  if idx == |ops| then nodes
  else RefApplyBatchFrom(RefApplyOp(nodes, ops[idx]), ops, idx + 1)
}

lemma RefBatchShift(nodes: seq<FugueNode>, ops: seq<FugueOp>, idx: int)
  requires RefIsValidTree(nodes)
  requires 0 <= idx <= |ops|
  ensures RefCanApplyBatchFrom(nodes, ops, idx) == RefCanApplyBatchFrom(nodes, ops[idx..], 0)
  ensures RefCanApplyBatchFrom(nodes, ops, idx) ==>
    RefApplyBatchFrom(nodes, ops, idx) == RefApplyBatchFrom(nodes, ops[idx..], 0)
  decreases |ops| - idx
{
  if idx < |ops| {
    assert ops[idx..][0] == ops[idx];
    assert ops[idx..][1..] == ops[idx + 1..];
    if RefCanApplyOp(nodes, ops[idx]) {
      var nxt := RefApplyOp(nodes, ops[idx]);
      RefBatchShift(nxt, ops, idx + 1);
      RefBatchShift(nxt, ops[idx..], 1);
    }
  }
}

lemma RefBatchConcat(nodes: seq<FugueNode>, a: seq<FugueOp>, b: seq<FugueOp>)
  requires RefIsValidTree(nodes)
  ensures RefCanApplyBatchFrom(nodes, a + b, 0) <==>
    (RefCanApplyBatchFrom(nodes, a, 0) && RefCanApplyBatchFrom(RefApplyBatchFrom(nodes, a, 0), b, 0))
  ensures RefCanApplyBatchFrom(nodes, a + b, 0) ==>
    RefApplyBatchFrom(nodes, a + b, 0) == RefApplyBatchFrom(RefApplyBatchFrom(nodes, a, 0), b, 0)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    if RefCanApplyOp(nodes, a[0]) {
      var nxt := RefApplyOp(nodes, a[0]);
      RefBatchShift(nxt, a + b, 1);
      RefBatchShift(nxt, a, 1);
      RefBatchConcat(nxt, a[1..], b);
    }
  }
}

lemma RleUnpackOpFromIndex(p: PackedOp, start: int, off: int)
  requires rleIsValidPackedOp(p)
  requires 0 <= start <= rlePackedOpLogicalLen(p)
  requires 0 <= off < rlePackedOpLogicalLen(p) - start
  ensures rleUnpackOpFrom(p, start)[off] == rleUnpackOpAt(p, start + off)
  decreases off
{
  if off > 0 {
    RleUnpackOpFromIndex(p, start + 1, off - 1);
  }
}

lemma RleUnpackOpFromSplit(p: PackedOp, k: int)
  requires rleIsValidPackedOp(p)
  requires 0 <= k <= rlePackedOpLogicalLen(p)
  ensures rleUnpackOpFrom(p, 0) == rleUnpackOpFrom(p, 0)[..k] + rleUnpackOpFrom(p, k)
{
  var full := rleUnpackOpFrom(p, 0);
  var tail := rleUnpackOpFrom(p, k);
  assert |full[..k] + tail| == |full|;
  forall i | 0 <= i < |full|
    ensures (full[..k] + tail)[i] == full[i]
  {
    if i >= k {
      RleUnpackOpFromIndex(p, 0, i);
      RleUnpackOpFromIndex(p, k, i - k);
    }
  }
}

ghost function RleUnpackLogPrefix(batch: seq<PackedOp>, i: int): seq<FugueOp>
  requires rleAllValidPackedOpsFrom(batch, 0)
  requires 0 <= i <= |batch|
  decreases i
{
  if i == 0 then []
  else RleUnpackLogPrefix(batch, i - 1) + rleUnpackOpFrom(batch[i - 1], 0)
}

lemma RleUnpackLogSplit(batch: seq<PackedOp>, i: int)
  requires rleAllValidPackedOpsFrom(batch, 0)
  requires 0 <= i <= |batch|
  ensures rleUnpackLogFrom(batch, 0) == RleUnpackLogPrefix(batch, i) + rleUnpackLogFrom(batch, i)
  decreases i
{
  if i > 0 {
    RleUnpackLogSplit(batch, i - 1);
  }
}

// ── Explicit Mechanized Prefix-Overlap Lemma ────────────────────────────────

/**
 * Theorem R3.5 (`CompatibleRightChainOverlapIsPrefix`):
 * In any valid Fugue tree `nodes`, if every already-present character of a well-formed
 * right-chain `insertRun` is compatible with `op`, then the existing characters form a
 * contiguous prefix `[0 .. p)` (tombstones preserve `RefParentsExist`).
 */
lemma CompatibleRightChainOverlapIsPrefix(nodes: seq<FugueNode>, op: PackedOp)
  requires RefIsValidTree(nodes)
  requires op.insertRun? && rleIsValidPackedOp(op)
  requires !(rleIsRootId(op.parent) && op.side.left?)
  requires forall k :: 0 <= k < |op.values| ==>
    var e := rleUnpackOpAt(op, k);
    var idx := RefFindNodeIndex(nodes, e.id);
    idx >= 0 ==> (rleIdEq(nodes[idx].parent, e.parent) && nodes[idx].side == e.side && nodes[idx].value == e.value)
  ensures forall c1, c2 ::
    op.id.counter <= c1 < c2 <= op.id.counter + (|op.values| - 1) &&
    RefFindNodeIndex(nodes, FugueId(op.id.replica, c2)) >= 0 ==>
    RefFindNodeIndex(nodes, FugueId(op.id.replica, c1)) >= 0
{
  forall c1, c2 |
    op.id.counter <= c1 < c2 <= op.id.counter + (|op.values| - 1) &&
    RefFindNodeIndex(nodes, FugueId(op.id.replica, c2)) >= 0
    ensures RefFindNodeIndex(nodes, FugueId(op.id.replica, c1)) >= 0
  {
    CompatibleRightChainStepDown(nodes, op, c1 - op.id.counter, c2 - op.id.counter);
  }
}

lemma CompatibleRightChainStepDown(nodes: seq<FugueNode>, op: PackedOp, j: int, k: int)
  requires RefIsValidTree(nodes)
  requires op.insertRun? && rleIsValidPackedOp(op)
  requires !(rleIsRootId(op.parent) && op.side.left?)
  requires forall m :: 0 <= m < |op.values| ==>
    var e := rleUnpackOpAt(op, m);
    var idx := RefFindNodeIndex(nodes, e.id);
    idx >= 0 ==> (rleIdEq(nodes[idx].parent, e.parent) && nodes[idx].side == e.side && nodes[idx].value == e.value)
  requires 0 <= j <= k < |op.values|
  requires RefFindNodeIndex(nodes, FugueId(op.id.replica, op.id.counter + k)) >= 0
  ensures RefFindNodeIndex(nodes, FugueId(op.id.replica, op.id.counter + j)) >= 0
  decreases k - j
{
  RefParentsExistChar(nodes, 0);
  if j < k {
    var ek := rleUnpackOpAt(op, k);
    var idx := RefFindNodeIndex(nodes, ek.id);
    assert idx >= 1;
    assert rleIdEq(nodes[idx].parent, ek.parent);
    assert RefFindNodeIndex(nodes, nodes[idx].parent) >= 0;
    assert ek.parent == FugueId(op.id.replica, op.id.counter + k - 1);
    CompatibleRightChainStepDown(nodes, op, j, k - 1);
  }
}

lemma RefBatchPreservesExistingNode(nodes: seq<FugueNode>, ops: seq<FugueOp>, idx: int, target: FugueId, origNode: FugueNode)
  requires RefIsValidTree(nodes)
  requires 0 <= idx <= |ops|
  requires RefCanApplyBatchFrom(nodes, ops, idx)
  requires RefFindNodeIndex(nodes, target) >= 0
  requires nodes[RefFindNodeIndex(nodes, target)].parent == origNode.parent
  requires nodes[RefFindNodeIndex(nodes, target)].side == origNode.side
  requires nodes[RefFindNodeIndex(nodes, target)].value == origNode.value
  ensures var res := RefApplyBatchFrom(nodes, ops, idx);
    RefFindNodeIndex(res, target) >= 0 &&
    res[RefFindNodeIndex(res, target)].parent == origNode.parent &&
    res[RefFindNodeIndex(res, target)].side == origNode.side &&
    res[RefFindNodeIndex(res, target)].value == origNode.value
  decreases |ops| - idx
{
  if idx < |ops| {
    var nxt := RefApplyOp(nodes, ops[idx]);
    var p0 := RefFindNodeIndex(nodes, target);
    match ops[idx] {
      case insert(oid, opar, oside, oval) =>
        if RefFindNodeIndex(nodes, oid) < 0 {
          var insPos := RefFindInsertPos(nodes, oid);
          var np := if p0 < insPos then p0 else p0 + 1;
          assert nxt[np] == nodes[p0];
          RefFindNodeUnique(nxt, target, np);
        }
      case delete(dt) =>
        var dp := RefFindNodeIndex(nodes, dt);
        if !nodes[dp].deleted {
          assert nxt[p0].id == nodes[p0].id;
          assert nxt[p0].parent == nodes[p0].parent;
          assert nxt[p0].side == nodes[p0].side;
          assert nxt[p0].value == nodes[p0].value;
          RefFindNodeUnique(nxt, target, p0);
        }
    }
    RefBatchPreservesExistingNode(nxt, ops, idx + 1, target, origNode);
  }
}

lemma GapOverlapRejectsBatch(nodes: seq<FugueNode>, op: PackedOp, gapK: int, laterK: int)
  requires RefIsValidTree(nodes)
  requires op.insertRun? && rleIsValidPackedOp(op)
  requires 0 <= gapK < laterK < |op.values|
  requires RefFindNodeIndex(nodes, FugueId(op.id.replica, op.id.counter + gapK)) < 0
  requires RefFindNodeIndex(nodes, FugueId(op.id.replica, op.id.counter + laterK)) >= 0
  ensures !RefCanApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0), 0)
{
  RefParentsExistChar(nodes, 0);
  // Find smallest m0 in (gapK .. laterK] already present in `nodes`
  var m0 := gapK + 1;
  while m0 < laterK && RefFindNodeIndex(nodes, FugueId(op.id.replica, op.id.counter + m0)) < 0
    invariant gapK + 1 <= m0 <= laterK
    invariant RefFindNodeIndex(nodes, FugueId(op.id.replica, op.id.counter + m0 - 1)) < 0
    decreases laterK - m0
  {
    m0 := m0 + 1;
  }
  var idPrev := FugueId(op.id.replica, op.id.counter + m0 - 1);
  var idM0 := FugueId(op.id.replica, op.id.counter + m0);
  assert RefFindNodeIndex(nodes, idPrev) < 0;
  var origIdx := RefFindNodeIndex(nodes, idM0);
  assert origIdx >= 1;
  var origNode := nodes[origIdx];
  assert RefFindNodeIndex(nodes, origNode.parent) >= 0;
  assert !rleIdEq(origNode.parent, idPrev);

  if RefCanApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0), 0) {
    var ops := rleUnpackOpFrom(op, 0);
    RleUnpackOpFromSplit(op, m0);
    RefBatchConcat(nodes, ops[..m0], rleUnpackOpFrom(op, m0));
    var mid := RefApplyBatchFrom(nodes, ops[..m0], 0);
    RefBatchPreservesExistingNode(nodes, ops[..m0], 0, idM0, origNode);
    assert RefCanApplyOp(mid, rleUnpackOpAt(op, m0));
    assert false;
  }
}

lemma RefBatchNoOpPrefix(nodes: seq<FugueNode>, op: PackedOp, p: int)
  requires RefIsValidTree(nodes)
  requires op.insertRun? && rleIsValidPackedOp(op)
  requires !(rleIsRootId(op.parent) && op.side.left?)
  requires RefFindNodeIndex(nodes, op.parent) >= 0
  requires 0 <= p <= |op.values|
  requires forall k :: 0 <= k < p ==>
    var e := rleUnpackOpAt(op, k);
    var idx := RefFindNodeIndex(nodes, e.id);
    idx >= 0 && rleIdEq(nodes[idx].parent, e.parent) && nodes[idx].side == e.side && nodes[idx].value == e.value
  ensures RefCanApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0)[..p], 0)
  ensures RefApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0)[..p], 0) == nodes
  decreases p
{
  if p > 0 {
    RefBatchNoOpPrefix(nodes, op, p - 1);
    var ops := rleUnpackOpFrom(op, 0);
    RleUnpackOpFromIndex(op, 0, p - 1);
    assert ops[..p] == ops[..p - 1] + [ops[p - 1]];
    var ep := rleUnpackOpAt(op, p - 1);
    assert RefCanApplyOp(nodes, ep) by {
      if p - 1 > 0 {
        var prev := rleUnpackOpAt(op, p - 2);
        assert prev.id == ep.parent;
      }
    }
    assert RefApplyOp(nodes, ep) == nodes;
    RefBatchConcat(nodes, ops[..p - 1], [ep]);
  }
}

lemma RefPrefixFailRejectsBatch(nodes: seq<FugueNode>, op: PackedOp, kFail: int)
  requires RefIsValidTree(nodes)
  requires op.insertRun? && rleIsValidPackedOp(op)
  requires 0 <= kFail < |op.values|
  requires RefFindNodeIndex(nodes, rleUnpackOpAt(op, kFail).id) >= 0
  requires var e := rleUnpackOpAt(op, kFail);
    var n := nodes[RefFindNodeIndex(nodes, e.id)];
    !(rleIdEq(n.parent, e.parent) && n.side == e.side && n.value == e.value)
  ensures !RefCanApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0), 0)
{
  if RefCanApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0), 0) {
    var ops := rleUnpackOpFrom(op, 0);
    var e := rleUnpackOpAt(op, kFail);
    var origNode := nodes[RefFindNodeIndex(nodes, e.id)];
    RleUnpackOpFromSplit(op, kFail);
    RefBatchConcat(nodes, ops[..kFail], rleUnpackOpFrom(op, kFail));
    var mid := RefApplyBatchFrom(nodes, ops[..kFail], 0);
    RefBatchPreservesExistingNode(nodes, ops[..kFail], 0, e.id, origNode);
    assert RefCanApplyOp(mid, e);
    assert false;
  }
}

// ── Fresh Span Suffix Splice Refinement ─────────────────────────────────────

lemma SpliceFreshSpanReachesRoot(work: seq<SpanNode>, res: seq<SpanNode>, insPos: int, oldIdx: int, steps: int)
  requires isSpanTreeValidSpec(work)
  requires validSpanShapeAndOrder(res) && canonicalAttachmentsFrom(res, 1)
  requires 1 <= insPos <= |work| && |res| == |work| + 1
  requires res[..insPos] == work[..insPos] && res[insPos + 1..] == work[insPos..]
  requires 0 <= oldIdx < |work| && steps >= 0
  requires reachesRootSpan(work, oldIdx, steps)
  ensures var newIdx := if oldIdx < insPos then oldIdx else oldIdx + 1;
    reachesRootSpan(res, newIdx, steps)
  decreases steps
{
  var newIdx := if oldIdx < insPos then oldIdx else oldIdx + 1;
  if oldIdx == 0 {
    assert newIdx == 0;
  } else {
    assert steps > 0;
    assert isCanonicalAttachment(work, oldIdx);
    var p := findSpanContainingSpec(work, work[oldIdx].parent, 0);
    assert p >= 0 && reachesRootSpan(work, p, steps - 1);
    SpliceFreshSpanReachesRoot(work, res, insPos, p, steps - 1);
    var np := if p < insPos then p else p + 1;
    FindSpanContainingChar(res, res[newIdx].parent, 0);
    assert idInSpanNode(res[np], res[newIdx].parent);
    assert findSpanContainingSpec(res, res[newIdx].parent, 0) == np;
  }
}

lemma SpliceFreshSpanValid(work: seq<SpanNode>, insPos: int, newSpan: SpanNode)
  requires isSpanTreeValidSpec(work)
  requires isValidNonRootSpanNode(newSpan)
  requires insPos == findSpanInsertPosSpec(work, newSpan.id, 0)
  requires var p := findSpanContainingSpec(work, newSpan.parent, 0);
    p >= 0 && (if newSpan.side.left? then newSpan.parent.counter == work[p].id.counter
               else newSpan.parent.counter == work[p].id.counter + (work[p].len - 1))
  requires forall c :: newSpan.id.counter <= c <= newSpan.id.counter + (newSpan.len - 1) ==>
    findSpanContainingSpec(work, FugueId(newSpan.id.replica, c), 0) < 0
  ensures var res := work[0..insPos] + [newSpan] + work[insPos..];
    isSpanTreeValidSpec(res) && |res| == |work| + 1 && insPos >= 1
{
  ValidSpanNodesChar(work, 0);
  var res := work[0..insPos] + [newSpan] + work[insPos..];
  assert insPos >= 1 by {
    assert rleIdLess(work[0].id, newSpan.id);
  }
  // Previous span ends strictly before newSpan.id
  assert spanNodesOrdered(work[insPos - 1], newSpan) by {
    assert rleIdLess(work[insPos - 1].id, newSpan.id);
    assert findSpanContainingSpec(work, newSpan.id, 0) < 0;
    FindSpanContainingChar(work, newSpan.id, 0);
    assert !idInSpanNode(work[insPos - 1], newSpan.id);
  }
  // Next span starts strictly after newSpan's end
  if insPos < |work| {
    assert spanNodesOrdered(newSpan, work[insPos]) by {
      assert !rleIdLess(work[insPos].id, newSpan.id);
      if work[insPos].id.replica == newSpan.id.replica && work[insPos].id.counter <= newSpan.id.counter + (newSpan.len - 1) {
        var cHit := work[insPos].id.counter;
        assert newSpan.id.counter <= cHit <= newSpan.id.counter + (newSpan.len - 1);
        assert findSpanContainingSpec(work, FugueId(newSpan.id.replica, cHit), 0) < 0;
        FindSpanContainingChar(work, FugueId(newSpan.id.replica, cHit), 0);
        assert idInSpanNode(work[insPos], FugueId(newSpan.id.replica, cHit));
        assert false;
      }
    }
  }
  forall a, b | 0 <= a < b < |res|
    ensures spanNodesOrdered(res[a], res[b])
  {
    if a < insPos && b == insPos {
      if a < insPos - 1 {
        assert spanNodesOrdered(work[a], work[insPos - 1]);
      }
    } else if a == insPos && b > insPos {
      if b > insPos + 1 {
        assert spanNodesOrdered(work[insPos], work[b - 1]);
      }
    } else if a < insPos && b < insPos {
      assert spanNodesOrdered(work[a], work[b]);
    } else if a < insPos && b > insPos {
      assert spanNodesOrdered(work[a], work[b - 1]);
    } else {
      assert spanNodesOrdered(work[a - 1], work[b - 1]);
    }
  }
  forall k | 0 <= k < |res|
    ensures if k == 0 then isRootSpanNode(res[0]) else isValidNonRootSpanNode(res[k])
  {
    if k < insPos {
      assert res[k] == work[k];
    } else if k == insPos {
      assert res[k] == newSpan;
    } else {
      assert res[k] == work[k - 1];
    }
  }
  ValidSpanNodesChar(res, 0);
  assert validSpanShapeAndOrder(res);

  var oldP := findSpanContainingSpec(work, newSpan.parent, 0);
  var newP := if oldP < insPos then oldP else oldP + 1;
  forall j | 1 <= j < |res|
    ensures isCanonicalAttachment(res, j)
  {
    if j == insPos {
      FindSpanContainingChar(res, newSpan.parent, 0);
      assert idInSpanNode(res[newP], newSpan.parent);
      assert findSpanContainingSpec(res, newSpan.parent, 0) == newP;
    } else {
      var oj := if j < insPos then j else j - 1;
      assert isCanonicalAttachment(work, oj);
      var op := findSpanContainingSpec(work, work[oj].parent, 0);
      var np := if op < insPos then op else op + 1;
      FindSpanContainingChar(res, res[j].parent, 0);
      assert idInSpanNode(res[np], res[j].parent);
      assert findSpanContainingSpec(res, res[j].parent, 0) == np;
    }
  }
  CanonicalAttachmentsChar(res, 1);

  forall k | 0 <= k < |res|
    ensures reachesRootSpan(res, k, |res|)
  {
    if k == insPos {
      AllSpansReachRootElim(work, 0, oldP);
      SpliceFreshSpanReachesRoot(work, res, insPos, oldP, |work|);
      FindSpanContainingChar(res, newSpan.parent, 0);
      assert idInSpanNode(res[newP], newSpan.parent);
      assert findSpanContainingSpec(res, newSpan.parent, 0) == newP;
      assert reachesRootSpan(res, insPos, |work| + 1);
    } else {
      var ok := if k < insPos then k else k - 1;
      AllSpansReachRootElim(work, 0, ok);
      SpliceFreshSpanReachesRoot(work, res, insPos, ok, |work|);
      ReachesRootSpanMono(res, k, |work|, |res|);
    }
  }
  AllSpansReachRootChar(res, 0);
}

lemma RefApplyFreshRightChainStep(
  pre: seq<FugueNode>,
  suf: seq<FugueNode>,
  newSpan: SpanNode,
  sufRun: PackedOp,
  k: int
)
  requires isValidNonRootSpanNode(newSpan) && !newSpan.deleted
  requires sufRun == insertRun(newSpan.id, newSpan.parent, newSpan.side, newSpan.values)
  requires 0 <= k <= newSpan.len
  requires var nodes0 := pre + suf;
    RefIsValidTree(nodes0) &&
    RefFindNodeIndex(nodes0, newSpan.parent) >= 0 &&
    (forall a :: 0 <= a < |pre| ==> rleIdLess(pre[a].id, newSpan.id)) &&
    (forall b :: 0 <= b < |suf| ==> rleIdLess(FugueId(newSpan.id.replica, newSpan.id.counter + (newSpan.len - 1)), suf[b].id))
  ensures RefCanApplyBatchFrom(pre + suf, rleUnpackOpFrom(sufRun, 0)[..k], 0)
  ensures RefApplyBatchFrom(pre + suf, rleUnpackOpFrom(sufRun, 0)[..k], 0) ==
    pre + expandSpanFrom(newSpan, 0)[..k] + suf
  decreases k
{
  var nodes0 := pre + suf;
  if k == 0 {
    assert rleUnpackOpFrom(sufRun, 0)[..0] == [];
    assert expandSpanFrom(newSpan, 0)[..0] == [];
    return;
  }
  RefApplyFreshRightChainStep(pre, suf, newSpan, sufRun, k - 1);
  var ops := rleUnpackOpFrom(sufRun, 0);
  RleUnpackOpFromIndex(sufRun, 0, k - 1);
  assert ops[..k] == ops[..k - 1] + [ops[k - 1]];
  var prevNodes := RefApplyBatchFrom(nodes0, ops[..k - 1], 0);
  var mid := expandSpanFrom(newSpan, 0)[..k - 1];
  assert prevNodes == pre + mid + suf;
  var op := rleUnpackOpAt(sufRun, k - 1);
  var nodeK := expandSpanAt(newSpan, k - 1);
  assert op.insert? && op.id == nodeK.id && op.parent == nodeK.parent && op.side == nodeK.side && op.value == nodeK.value;

  // Show op.parent exists in prevNodes
  assert RefFindNodeIndex(prevNodes, op.parent) >= 0 by {
    if k - 1 == 0 {
      var origP := RefFindNodeIndex(nodes0, newSpan.parent);
      assert origP >= 0;
      if origP < |pre| {
        assert prevNodes[origP] == pre[origP];
        RefFindNodeUnique(prevNodes, op.parent, origP);
      } else {
        assert prevNodes[origP + |mid|] == suf[origP - |pre|];
        RefFindNodeUnique(prevNodes, op.parent, origP + |mid|);
      }
    } else {
      ExpandSpanFromIndex(newSpan, 0, k - 2);
      assert prevNodes[|pre| + k - 2] == expandSpanAt(newSpan, k - 2);
      assert rleIdEq(prevNodes[|pre| + k - 2].id, op.parent);
      RefFindNodeUnique(prevNodes, op.parent, |pre| + k - 2);
    }
  }

  // Show op.id is strictly between pre + mid and suf -> absent and insertPos == |pre| + (k - 1)
  forall t | 0 <= t < |pre| + (k - 1)
    ensures rleIdLess(prevNodes[t].id, op.id)
  {
    if t < |pre| {
      assert rleIdLess(pre[t].id, newSpan.id);
    } else {
      ExpandSpanFromIndex(newSpan, 0, t - |pre|);
    }
  }
  forall t | |pre| + (k - 1) <= t < |prevNodes|
    ensures rleIdLess(op.id, prevNodes[t].id)
  {
    assert prevNodes[t] == suf[t - (|pre| + (k - 1))];
  }
  assert RefFindNodeIndex(prevNodes, op.id) < 0 by {
    var f := RefFindNodeIndex(prevNodes, op.id);
    if f >= 0 {
      if f < |pre| + (k - 1) {
        assert rleIdLess(prevNodes[f].id, op.id);
      } else {
        assert rleIdLess(op.id, prevNodes[f].id);
      }
    }
  }
  RefFindInsertPosUnique(prevNodes, op.id, |pre| + (k - 1));
  assert RefCanApplyOp(prevNodes, op);
  var nextNodes := RefApplyOp(prevNodes, op);
  ExpandSpanFromPrefixStep(newSpan, k - 1);
  assert prevNodes[0..|pre| + (k - 1)] == pre + mid;
  assert prevNodes[|pre| + (k - 1)..] == suf;
  assert nextNodes == pre + expandSpanFrom(newSpan, 0)[..k] + suf;
  RefBatchConcat(nodes0, ops[..k - 1], [op]);
}

lemma SpliceFreshSpanPrefixBounds(work: seq<SpanNode>, insPos: int, newSpan: SpanNode, res: seq<SpanNode>)
  requires isSpanTreeValidSpec(work) && isSpanTreeValidSpec(res)
  requires isValidNonRootSpanNode(newSpan)
  requires 1 <= insPos <= |work|
  requires res == work[0..insPos] + [newSpan] + work[insPos..]
  ensures var pre := ExpandSpansPrefix(work, insPos);
    var suf := expandSpansFrom(work, insPos);
    (forall a :: 0 <= a < |pre| ==> rleIdLess(pre[a].id, newSpan.id)) &&
    (forall b :: 0 <= b < |suf| ==> rleIdLess(FugueId(newSpan.id.replica, newSpan.id.counter + (newSpan.len - 1)), suf[b].id))
{
  var pre := ExpandSpansPrefix(work, insPos);
  var suf := expandSpansFrom(work, insPos);
  var nodes0 := expandSpansFrom(work, 0);
  ExpandSpansSplitAtIdx(work, insPos);
  ValidSpanNodesChar(res, 0);
  forall a | 0 <= a < |pre|
    ensures rleIdLess(pre[a].id, newSpan.id)
  {
    assert pre[a] == nodes0[a];
    var ia, ka := ExpandSpansInverse(work, a);
    assert ia < insPos by {
      if ia >= insPos {
        SpanPrefixLenMono(work, insPos, ia);
      }
    }
    assert res[ia] == work[ia] && res[insPos] == newSpan;
    assert spanNodesOrdered(work[ia], newSpan);
  }
  forall b | 0 <= b < |suf|
    ensures rleIdLess(FugueId(newSpan.id.replica, newSpan.id.counter + (newSpan.len - 1)), suf[b].id)
  {
    assert suf[b] == nodes0[|pre| + b];
    var ib, kb := ExpandSpansInverse(work, |pre| + b);
    assert ib >= insPos by {
      if ib < insPos {
        SpanPrefixLenMono(work, ib + 1, insPos);
        assert |pre| + b < SpanPrefixLen(work, ib + 1) <= SpanPrefixLen(work, insPos) == |pre|;
      }
    }
    assert res[insPos] == newSpan && res[ib + 1] == work[ib];
    assert spanNodesOrdered(newSpan, work[ib]);
  }
}

lemma SpliceFreshSpanExpansionEq(work: seq<SpanNode>, insPos: int, newSpan: SpanNode, res: seq<SpanNode>)
  requires validSpanShapeAndOrder(work) && validSpanShapeAndOrder(res)
  requires isValidNonRootSpanNode(newSpan)
  requires 1 <= insPos <= |work|
  requires res == work[0..insPos] + [newSpan] + work[insPos..]
  ensures expandSpansFrom(res, 0) == ExpandSpansPrefix(work, insPos) + expandSpanFrom(newSpan, 0) + expandSpansFrom(work, insPos)
{
  ExpandSpansSplitAtIdx(res, insPos);
  ExpandSpansConcatSlice(work, res, insPos);
  ExpandSpansSuffixEq(work, insPos, res, insPos + 1);
  assert res[insPos] == newSpan;
  assert expandSpansFrom(res, insPos) == expandSpanFrom(newSpan, 0) + expandSpansFrom(res, insPos + 1);
}

lemma SpliceFreshSpanRefinesBatch(work: seq<SpanNode>, insPos: int, newSpan: SpanNode, res: seq<SpanNode>)
  requires isSpanTreeValidSpec(work)
  requires isValidNonRootSpanNode(newSpan) && !newSpan.deleted
  requires insPos == findSpanInsertPosSpec(work, newSpan.id, 0)
  requires var p := findSpanContainingSpec(work, newSpan.parent, 0);
    p >= 0 && (if newSpan.side.left? then newSpan.parent.counter == work[p].id.counter
               else newSpan.parent.counter == work[p].id.counter + (work[p].len - 1))
  requires forall c :: newSpan.id.counter <= c <= newSpan.id.counter + (newSpan.len - 1) ==>
    findSpanContainingSpec(work, FugueId(newSpan.id.replica, c), 0) < 0
  requires res == work[0..insPos] + [newSpan] + work[insPos..]
  ensures isSpanTreeValidSpec(res)
  ensures var nodes0 := expandSpansFrom(work, 0);
    var sufRun := insertRun(newSpan.id, newSpan.parent, newSpan.side, newSpan.values);
    RefIsValidTree(nodes0) &&
    RefCanApplyBatchFrom(nodes0, rleUnpackOpFrom(sufRun, 0), 0) &&
    expandSpansFrom(res, 0) == RefApplyBatchFrom(nodes0, rleUnpackOpFrom(sufRun, 0), 0)
{
  SpliceFreshSpanValid(work, insPos, newSpan);
  ValidSpanTreeExpandsValid(work);
  var pre := ExpandSpansPrefix(work, insPos);
  var suf := expandSpansFrom(work, insPos);
  ExpandSpansSplitAtIdx(work, insPos);
  ExpandSpansFindNode(work, newSpan.parent);
  SpliceFreshSpanPrefixBounds(work, insPos, newSpan, res);
  var sufRun := insertRun(newSpan.id, newSpan.parent, newSpan.side, newSpan.values);
  RefApplyFreshRightChainStep(pre, suf, newSpan, sufRun, newSpan.len);
  assert rleUnpackOpFrom(sufRun, 0)[..newSpan.len] == rleUnpackOpFrom(sufRun, 0);
  assert expandSpanFrom(newSpan, 0)[..newSpan.len] == expandSpanFrom(newSpan, 0);
  SpliceFreshSpanExpansionEq(work, insPos, newSpan, res);
}

// ── Modular Helpers for `validateInsertRunPrefix`, `validateDeleteRunRange`, `applySpanDeleteChecked` ──

ghost predicate {:opaque} InsertPrefixMatches(spans: seq<SpanNode>, nodes: seq<FugueNode>, op: PackedOp, p: int)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires op.insertRun? && rleIsValidPackedOp(op) && 0 <= p <= |op.values|
{
  forall k :: 0 <= k < p ==>
    var e := rleUnpackOpAt(op, k);
    var nIdx := RefFindNodeIndex(nodes, e.id);
    findSpanContainingSpec(spans, e.id, 0) >= 0 &&
    nIdx >= 0 &&
    rleIdEq(nodes[nIdx].parent, e.parent) &&
    nodes[nIdx].side == e.side &&
    nodes[nIdx].value == e.value
}

lemma InsertPrefixMatchesReveal(spans: seq<SpanNode>, nodes: seq<FugueNode>, op: PackedOp, p: int)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires op.insertRun? && rleIsValidPackedOp(op) && 0 <= p <= |op.values|
  requires InsertPrefixMatches(spans, nodes, op, p)
  ensures forall k :: 0 <= k < p ==>
    var e := rleUnpackOpAt(op, k);
    var nIdx := RefFindNodeIndex(nodes, e.id);
    findSpanContainingSpec(spans, e.id, 0) >= 0 &&
    nIdx >= 0 &&
    rleIdEq(nodes[nIdx].parent, e.parent) &&
    nodes[nIdx].side == e.side &&
    nodes[nIdx].value == e.value
{
  reveal InsertPrefixMatches();
}

lemma InsertPrefixMatchesInit1(spans: seq<SpanNode>, nodes: seq<FugueNode>, op: PackedOp, sIdx: int, off0: int)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires op.insertRun? && rleIsValidPackedOp(op)
  requires 0 <= sIdx < |spans| && sIdx == findSpanContainingSpec(spans, op.id, 0)
  requires off0 == op.id.counter - spans[sIdx].id.counter
  requires var par0 := if off0 == 0 then spans[sIdx].parent else FugueId(op.id.replica, op.id.counter - 1);
    var side0 := if off0 == 0 then spans[sIdx].side else Side.right;
    rleIdEq(par0, op.parent) && side0 == op.side && spans[sIdx].values[off0] == op.values[0]
  ensures InsertPrefixMatches(spans, nodes, op, 1)
{
  ExpandSpansFindNode(spans, op.id);
  ExpandSpansLookup(spans, sIdx, off0);
  reveal InsertPrefixMatches();
}

lemma InsertPrefixMatchesStep(spans: seq<SpanNode>, nodes: seq<FugueNode>, op: PackedOp, p: int, sIdx: int, off: int)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires op.insertRun? && rleIsValidPackedOp(op) && 1 <= p < |op.values|
  requires InsertPrefixMatches(spans, nodes, op, p)
  requires 0 <= sIdx < |spans| && 0 <= off < spans[sIdx].len
  requires spans[sIdx].id.replica == op.id.replica && spans[sIdx].id.counter + off == op.id.counter + p
  requires off == 0 ==> spans[sIdx].parent == FugueId(op.id.replica, op.id.counter + p - 1) && spans[sIdx].side.right?
  requires spans[sIdx].values[off] == op.values[p]
  ensures InsertPrefixMatches(spans, nodes, op, p + 1)
{
  var tid := FugueId(op.id.replica, op.id.counter + p);
  FindSpanContainingChar(spans, tid, 0);
  assert idInSpanNode(spans[sIdx], tid);
  ExpandSpansFindNode(spans, tid);
  ExpandSpansLookup(spans, sIdx, off);
  reveal InsertPrefixMatches();
}

lemma ValidateInsertStartAbsent(spans: seq<SpanNode>, op: PackedOp, nextIdx: int)
  requires isSpanTreeValidSpec(spans)
  requires op.insertRun? && rleIsValidPackedOp(op)
  requires !(rleIsRootId(op.parent) && op.side.left?)
  requires findSpanContainingSpec(spans, op.parent, 0) >= 0
  requires findSpanContainingSpec(spans, op.id, 0) < 0
  requires nextIdx == findSpanInsertPosSpec(spans, op.id, 0)
  requires !(nextIdx < |spans| && spans[nextIdx].id.replica == op.id.replica && spans[nextIdx].id.counter <= op.id.counter + (|op.values| - 1))
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures RefCanApplyBatchFrom(expandSpansFrom(spans, 0), rleUnpackOpFrom(op, 0), 0)
  ensures forall cc :: op.id.counter <= cc <= op.id.counter + (|op.values| - 1) ==>
    findSpanContainingSpec(spans, FugueId(op.id.replica, cc), 0) < 0
{
  var r := op.id.replica;
  var c := op.id.counter;
  var hi := c + (|op.values| - 1);
  forall cc | c <= cc <= hi
    ensures findSpanContainingSpec(spans, FugueId(r, cc), 0) < 0
  {
    var fk := findSpanContainingSpec(spans, FugueId(r, cc), 0);
    if fk >= 0 {
      if fk < nextIdx {
        assert rleIdLess(spans[fk].id, op.id);
        assert idInSpanNode(spans[fk], op.id);
        FindSpanContainingChar(spans, op.id, 0);
        assert false;
      } else {
        if fk > nextIdx {
          assert spanNodesOrdered(spans[nextIdx], spans[fk]);
        }
        assert spans[nextIdx].id.replica == r && spans[nextIdx].id.counter <= cc <= hi;
        assert false;
      }
    }
  }
  FreshSuffixCanApplyBatch(spans, op.id, op.parent, op.side, op.values);
}

lemma ValidateInsertMidGapCheck(spans: seq<SpanNode>, op: PackedOp, p: int, curSpan: int)
  requires isSpanTreeValidSpec(spans)
  requires op.insertRun? && rleIsValidPackedOp(op)
  requires 1 <= p < |op.values|
  requires 0 <= curSpan < |spans|
  requires spans[curSpan].id.replica == op.id.replica
  requires spans[curSpan].id.counter + spans[curSpan].len == op.id.counter + p
  requires !(curSpan + 1 < |spans| && spans[curSpan + 1].id.replica == op.id.replica && spans[curSpan + 1].id.counter == op.id.counter + p)
  ensures findSpanContainingSpec(spans, FugueId(op.id.replica, op.id.counter + p), 0) < 0
{
  var r := op.id.replica;
  var c := op.id.counter;
  var nextSpan := curSpan + 1;
  var fp := findSpanContainingSpec(spans, FugueId(r, c + p), 0);
  if fp >= 0 {
    if fp <= curSpan {
      if fp < curSpan {
        assert spanNodesOrdered(spans[fp], spans[curSpan]);
      }
      assert false;
    } else {
      if fp > nextSpan {
        assert spanNodesOrdered(spans[nextSpan], spans[fp]);
      }
      assert spanNodesOrdered(spans[curSpan], spans[nextSpan]);
      assert false;
    }
  }
}

lemma ValidateInsertMidSuffixOk(spans: seq<SpanNode>, nodes: seq<FugueNode>, op: PackedOp, p: int, curSpan: int)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires op.insertRun? && rleIsValidPackedOp(op)
  requires !(rleIsRootId(op.parent) && op.side.left?)
  requires findSpanContainingSpec(spans, op.parent, 0) >= 0
  requires 1 <= p < |op.values|
  requires InsertPrefixMatches(spans, nodes, op, p)
  requires 0 <= curSpan < |spans|
  requires spans[curSpan].id.replica == op.id.replica
  requires spans[curSpan].id.counter + spans[curSpan].len == op.id.counter + p
  requires !(curSpan + 1 < |spans| && spans[curSpan + 1].id.replica == op.id.replica && spans[curSpan + 1].id.counter <= op.id.counter + (|op.values| - 1))
  ensures RefCanApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0), 0)
  ensures forall cc :: op.id.counter + p <= cc <= op.id.counter + (|op.values| - 1) ==>
    findSpanContainingSpec(spans, FugueId(op.id.replica, cc), 0) < 0
{
  var r := op.id.replica;
  var c := op.id.counter;
  var hi := c + (|op.values| - 1);
  var nextSpan := curSpan + 1;
  forall cc | c + p <= cc <= hi
    ensures findSpanContainingSpec(spans, FugueId(r, cc), 0) < 0
  {
    var fk := findSpanContainingSpec(spans, FugueId(r, cc), 0);
    if fk >= 0 {
      if fk <= curSpan {
        if fk < curSpan {
          assert spanNodesOrdered(spans[fk], spans[curSpan]);
        }
        assert false;
      } else {
        if fk > nextSpan {
          assert spanNodesOrdered(spans[nextSpan], spans[fk]);
        }
        assert false;
      }
    }
  }
  ExpandSpansFindNode(spans, op.parent);
  InsertPrefixMatchesReveal(spans, nodes, op, p);
  RefBatchNoOpPrefix(nodes, op, p);
  RleUnpackOpFromSplit(op, p);
  RefBatchConcat(nodes, rleUnpackOpFrom(op, 0)[..p], rleUnpackOpFrom(op, p));
  var sufRun := insertRun(FugueId(r, c + p), FugueId(r, c + p - 1), Side.right, op.values[p..]);
  assert rleUnpackOpFrom(sufRun, 0) == rleUnpackOpFrom(op, p) by {
    forall m | 0 <= m < |op.values| - p
      ensures rleUnpackOpFrom(sufRun, 0)[m] == rleUnpackOpFrom(op, p)[m]
    {
      RleUnpackOpFromIndex(sufRun, 0, m);
      RleUnpackOpFromIndex(op, p, m);
    }
  }
  assert rleUnpackOpAt(op, p - 1).id == FugueId(r, c + p - 1);
  FreshSuffixCanApplyBatch(spans, FugueId(r, c + p), FugueId(r, c + p - 1), Side.right, op.values[p..]);
}

ghost predicate {:opaque} SpansCoverRange(spans: seq<SpanNode>, replica: int, lo: int, hi: int)
  requires isSpanTreeValidSpec(spans)
{
  forall c :: lo <= c <= hi ==> findSpanContainingSpec(spans, FugueId(replica, c), 0) >= 0
}

lemma SpansCoverRangeReveal(spans: seq<SpanNode>, replica: int, lo: int, hi: int)
  requires isSpanTreeValidSpec(spans)
  requires SpansCoverRange(spans, replica, lo, hi)
  ensures forall c :: lo <= c <= hi ==> findSpanContainingSpec(spans, FugueId(replica, c), 0) >= 0
{
  reveal SpansCoverRange();
}

lemma SpansCoverRangeInit(spans: seq<SpanNode>, replica: int, lo: int, firstIdx: int)
  requires isSpanTreeValidSpec(spans)
  requires 1 <= firstIdx < |spans| && idInSpanNode(spans[firstIdx], FugueId(replica, lo))
  ensures SpansCoverRange(spans, replica, lo, spans[firstIdx].id.counter + (spans[firstIdx].len - 1))
{
  reveal SpansCoverRange();
  var covered := spans[firstIdx].id.counter + (spans[firstIdx].len - 1);
  forall c | lo <= c <= covered
    ensures findSpanContainingSpec(spans, FugueId(replica, c), 0) >= 0
  {
    FindSpanContainingChar(spans, FugueId(replica, c), 0);
    assert idInSpanNode(spans[firstIdx], FugueId(replica, c));
  }
}

lemma SpansCoverRangeExtend(spans: seq<SpanNode>, replica: int, lo: int, prevCovered: int, lastIdx: int)
  requires isSpanTreeValidSpec(spans)
  requires 1 <= lastIdx < |spans| && spans[lastIdx].id.replica == replica
  requires spans[lastIdx].id.counter == prevCovered + 1
  requires SpansCoverRange(spans, replica, lo, prevCovered)
  ensures SpansCoverRange(spans, replica, lo, spans[lastIdx].id.counter + (spans[lastIdx].len - 1))
{
  reveal SpansCoverRange();
  var covered := spans[lastIdx].id.counter + (spans[lastIdx].len - 1);
  forall c | lo <= c <= covered
    ensures findSpanContainingSpec(spans, FugueId(replica, c), 0) >= 0
  {
    if c > prevCovered {
      FindSpanContainingChar(spans, FugueId(replica, c), 0);
      assert idInSpanNode(spans[lastIdx], FugueId(replica, c));
    }
  }
}

lemma ValidateDeleteGapMissing(spans: seq<SpanNode>, replica: int, lastIdx: int, covered: int)
  requires isSpanTreeValidSpec(spans)
  requires 1 <= lastIdx < |spans| && spans[lastIdx].id.replica == replica
  requires covered == spans[lastIdx].id.counter + (spans[lastIdx].len - 1)
  requires !(lastIdx + 1 < |spans| && spans[lastIdx + 1].id.replica == replica && spans[lastIdx + 1].id.counter == covered + 1)
  ensures findSpanContainingSpec(spans, FugueId(replica, covered + 1), 0) < 0
{
  var nextIdx := lastIdx + 1;
  var f := findSpanContainingSpec(spans, FugueId(replica, covered + 1), 0);
  if f >= 0 {
    if f <= lastIdx {
      if f < lastIdx {
        assert spanNodesOrdered(spans[f], spans[lastIdx]);
      }
      assert false;
    } else {
      if f > nextIdx {
        assert spanNodesOrdered(spans[nextIdx], spans[f]);
      }
      assert spanNodesOrdered(spans[lastIdx], spans[nextIdx]);
      assert false;
    }
  }
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel expandSpansFrom, 0, 0} {:fuel traverseSpanSubtree, 0, 0} {:fuel RefTraverseSubtree, 0, 0} DeleteSplitLeftProps(
  spans: seq<SpanNode>, sFirst: int, sLast: int, replica: int, lo: int, hi: int
)
  requires isSpanTreeValidSpec(spans)
  requires lo <= hi
  requires 1 <= sFirst <= sLast < |spans|
  requires idInSpanNode(spans[sFirst], FugueId(replica, lo))
  requires idInSpanNode(spans[sLast], FugueId(replica, hi))
  requires spans[sFirst].id.counter < lo
  ensures var res := splitSpanAt(spans, sFirst, lo - spans[sFirst].id.counter);
    isSpanTreeValidSpec(res) &&
    expandSpansFrom(res, 0) == expandSpansFrom(spans, 0) &&
    1 <= sFirst + 1 <= sLast + 1 < |res| &&
    res[sFirst + 1].id == FugueId(replica, lo) &&
    idInSpanNode(res[sLast + 1], FugueId(replica, hi))
{
  splitSpanAt_ensures(spans, sFirst, lo - spans[sFirst].id.counter);
  var res := splitSpanAt(spans, sFirst, lo - spans[sFirst].id.counter);
  if sFirst == sLast {
    assert res[sFirst + 1].id == FugueId(replica, lo);
    assert res[sFirst + 1].id.counter + (res[sFirst + 1].len - 1) == spans[sFirst].id.counter + (spans[sFirst].len - 1);
  } else {
    assert res[sLast + 1] == spans[sLast];
  }
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel expandSpansFrom, 0, 0} {:fuel traverseSpanSubtree, 0, 0} {:fuel RefTraverseSubtree, 0, 0} DeleteSplitRightProps(
  work: seq<SpanNode>, sFirst: int, sLast: int, replica: int, lo: int, hi: int
)
  requires isSpanTreeValidSpec(work)
  requires 1 <= sFirst <= sLast < |work|
  requires work[sFirst].id == FugueId(replica, lo)
  requires idInSpanNode(work[sLast], FugueId(replica, hi))
  requires work[sLast].id.counter + (work[sLast].len - 1) > hi
  ensures var res := splitSpanAt(work, sLast, hi - work[sLast].id.counter + 1);
    isSpanTreeValidSpec(res) &&
    expandSpansFrom(res, 0) == expandSpansFrom(work, 0) &&
    1 <= sFirst <= sLast < |res| &&
    res[sFirst].id == FugueId(replica, lo) &&
    res[sLast].id.replica == replica && res[sLast].id.counter + (res[sLast].len - 1) == hi
{
  splitSpanAt_ensures(work, sLast, hi - work[sLast].id.counter + 1);
  var res := splitSpanAt(work, sLast, hi - work[sLast].id.counter + 1);
  if sFirst < sLast {
    assert res[sFirst] == work[sFirst];
  } else {
    assert res[sLast].id == work[sLast].id == FugueId(replica, lo);
  }
}

lemma AllDeletedRangeIsNoOp(spans: seq<SpanNode>, replica: int, lo: int, hi: int, firstIdx: int, lastIdx: int)
  requires isSpanTreeValidSpec(spans)
  requires 1 <= firstIdx <= lastIdx < |spans|
  requires idInSpanNode(spans[firstIdx], FugueId(replica, lo))
  requires idInSpanNode(spans[lastIdx], FugueId(replica, hi))
  requires forall s :: firstIdx <= s <= lastIdx ==> spans[s].deleted
  ensures expandSpansFrom(spans, 0) == MarkNodesDeletedInRange(expandSpansFrom(spans, 0), replica, lo, hi)
{
  var nodes0 := expandSpansFrom(spans, 0);
  var expected := MarkNodesDeletedInRange(nodes0, replica, lo, hi);
  forall pos | 0 <= pos < |nodes0|
    ensures nodes0[pos] == expected[pos]
  {
    if nodes0[pos].id.replica == replica && lo <= nodes0[pos].id.counter <= hi {
      var si, sk := ExpandSpansInverse(spans, pos);
      ExpandSpansLookup(spans, si, sk);
      assert firstIdx <= si <= lastIdx by {
        if si < firstIdx {
          assert spanNodesOrdered(spans[si], spans[firstIdx]);
        }
        if si > lastIdx {
          assert spanNodesOrdered(spans[lastIdx], spans[si]);
        }
      }
      assert spans[si].deleted;
    }
  }
}

lemma FreshSuffixCanApplyBatch(spans: seq<SpanNode>, sufId: FugueId, sufParent: FugueId, sufSide: Side, sufValues: seq<string>)
  requires isSpanTreeValidSpec(spans)
  requires isValidNonRootSpanNode(SpanNode(sufId, |sufValues|, sufParent, sufSide, sufValues, false))
  requires findSpanContainingSpec(spans, sufParent, 0) >= 0
  requires forall c :: sufId.counter <= c <= sufId.counter + (|sufValues| - 1) ==>
    findSpanContainingSpec(spans, FugueId(sufId.replica, c), 0) < 0
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures RefCanApplyBatchFrom(expandSpansFrom(spans, 0), rleUnpackOpFrom(insertRun(sufId, sufParent, sufSide, sufValues), 0), 0)
{
  ValidSpanTreeExpandsValid(spans);
  var pIdx := findSpanContainingSpec(spans, sufParent, 0);
  var pSpan := spans[pIdx];
  var work := spans;
  if sufSide.left? && sufParent.counter > pSpan.id.counter {
    splitSpanAt_ensures(work, pIdx, sufParent.counter - pSpan.id.counter);
    work := splitSpanAt(work, pIdx, sufParent.counter - pSpan.id.counter);
  } else if sufSide.right? && sufParent.counter < pSpan.id.counter + (pSpan.len - 1) {
    splitSpanAt_ensures(work, pIdx, sufParent.counter - pSpan.id.counter + 1);
    work := splitSpanAt(work, pIdx, sufParent.counter - pSpan.id.counter + 1);
  }
  assert expandSpansFrom(work, 0) == expandSpansFrom(spans, 0);
  assert var p := findSpanContainingSpec(work, sufParent, 0);
    p >= 0 && (if sufSide.left? then sufParent.counter == work[p].id.counter
               else sufParent.counter == work[p].id.counter + (work[p].len - 1)) by {
    FindSpanContainingChar(work, sufParent, 0);
    if sufSide.left? && sufParent.counter > pSpan.id.counter {
      assert idInSpanNode(work[pIdx + 1], sufParent);
      assert findSpanContainingSpec(work, sufParent, 0) == pIdx + 1;
    } else if sufSide.right? && sufParent.counter < pSpan.id.counter + (pSpan.len - 1) {
      assert idInSpanNode(work[pIdx], sufParent);
      assert findSpanContainingSpec(work, sufParent, 0) == pIdx;
    }
  }
  forall c | sufId.counter <= c <= sufId.counter + (|sufValues| - 1)
    ensures findSpanContainingSpec(work, FugueId(sufId.replica, c), 0) < 0
  {
    var tid := FugueId(sufId.replica, c);
    ExpandSpansFindNode(spans, tid);
    ExpandSpansFindNode(work, tid);
  }
  var newSpan := SpanNode(sufId, |sufValues|, sufParent, sufSide, sufValues, false);
  var insPos := findSpanInsertPosSpec(work, sufId, 0);
  var res := work[0..insPos] + [newSpan] + work[insPos..];
  SpliceFreshSpanRefinesBatch(work, insPos, newSpan, res);
}

// ── Delete-Run Refinement (both ascending step = +1 and descending step = -1) ──

ghost function MarkNodesDeletedInRange(nodes: seq<FugueNode>, replica: int, lo: int, hi: int): seq<FugueNode>
{
  seq(|nodes|, i requires 0 <= i < |nodes| =>
    if nodes[i].id.replica == replica && lo <= nodes[i].id.counter <= hi
    then FugueNode(nodes[i].id, nodes[i].parent, nodes[i].side, nodes[i].value, true)
    else nodes[i])
}

lemma RefDeleteRunStep(nodes: seq<FugueNode>, op: PackedOp, k: int)
  requires RefIsValidTree(nodes)
  requires op.deleteRun? && rleIsValidPackedOp(op)
  requires 0 <= k <= op.len
  requires var lo := if op.step == 1 then op.start else op.start - (op.len - 1);
    var hi := if op.step == 1 then op.start + (op.len - 1) else op.start;
    forall c :: lo <= c <= hi ==> RefFindNodeIndex(nodes, FugueId(op.replica, c)) >= 0
  ensures RefCanApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0)[..k], 0)
  ensures k == 0 ==> RefApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0)[..k], 0) == nodes
  ensures k > 0 ==>
    var loK := if op.step == 1 then op.start else op.start - (k - 1);
    var hiK := if op.step == 1 then op.start + (k - 1) else op.start;
    RefApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0)[..k], 0) == MarkNodesDeletedInRange(nodes, op.replica, loK, hiK)
  decreases k
{
  if k == 0 {
    assert rleUnpackOpFrom(op, 0)[..0] == [];
    return;
  }
  RefDeleteRunStep(nodes, op, k - 1);
  var ops := rleUnpackOpFrom(op, 0);
  RleUnpackOpFromIndex(op, 0, k - 1);
  assert ops[..k] == ops[..k - 1] + [ops[k - 1]];
  var prev := RefApplyBatchFrom(nodes, ops[..k - 1], 0);
  var targetC := if op.step == 1 then op.start + (k - 1) else op.start - (k - 1);
  var target := FugueId(op.replica, targetC);
  assert ops[k - 1] == delete(target);
  var origIdx := RefFindNodeIndex(nodes, target);
  assert origIdx >= 1;
  assert prev[origIdx].id == target;
  RefFindNodeUnique(prev, target, origIdx);
  assert RefCanApplyOp(prev, delete(target));
  var next := RefApplyOp(prev, delete(target));
  var loK := if op.step == 1 then op.start else op.start - (k - 1);
  var hiK := if op.step == 1 then op.start + (k - 1) else op.start;
  var expected := MarkNodesDeletedInRange(nodes, op.replica, loK, hiK);
  forall i | 0 <= i < |nodes|
    ensures next[i] == expected[i]
  {
    if i == origIdx {
      assert nodes[i].id == target;
    } else {
      assert !rleIdEq(nodes[i].id, target) by {
        RefStrictlySortedChar(nodes, 0);
        if i < origIdx {
          assert rleIdLess(nodes[i].id, nodes[origIdx].id);
        } else {
          assert rleIdLess(nodes[origIdx].id, nodes[i].id);
        }
      }
    }
  }
  RefBatchConcat(nodes, ops[..k - 1], [delete(target)]);
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel expandSpansFrom, 0, 0} {:fuel allSpansReachRootFrom, 0, 0} RefDeleteRunMissing(
  nodes: seq<FugueNode>, op: PackedOp, missC: int
)
  requires RefIsValidTree(nodes)
  requires op.deleteRun? && rleIsValidPackedOp(op)
  requires var lo := if op.step == 1 then op.start else op.start - (op.len - 1);
    var hi := if op.step == 1 then op.start + (op.len - 1) else op.start;
    lo <= missC <= hi && RefFindNodeIndex(nodes, FugueId(op.replica, missC)) < 0
  ensures !RefCanApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0), 0)
{
  var ops := rleUnpackOpFrom(op, 0);
  var jMiss := if op.step == 1 then missC - op.start else op.start - missC;
  assert 0 <= jMiss < op.len;
  if RefCanApplyBatchFrom(nodes, ops, 0) {
    RleUnpackOpFromSplit(op, jMiss);
    RefBatchConcat(nodes, ops[..jMiss], rleUnpackOpFrom(op, jMiss));
    var mid := RefApplyBatchFrom(nodes, ops[..jMiss], 0);
    forall m | 0 <= m < jMiss
      ensures ops[..jMiss][m].delete?
    {
      RleUnpackOpFromIndex(op, 0, m);
    }
    RefDeletePrefixPreservesIds(nodes, ops[..jMiss], 0);
    assert RefFindNodeIndex(mid, FugueId(op.replica, missC)) < 0 by {
      var fm := RefFindNodeIndex(mid, FugueId(op.replica, missC));
      if fm >= 0 {
        assert nodes[fm].id == mid[fm].id;
        RefFindNodeUnique(nodes, FugueId(op.replica, missC), fm);
      }
    }
    assert rleUnpackOpAt(op, jMiss) == delete(FugueId(op.replica, missC));
    assert RefCanApplyOp(mid, rleUnpackOpAt(op, jMiss));
    assert false;
  }
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel expandSpansFrom, 0, 0} {:fuel allSpansReachRootFrom, 0, 0} RefDeleteRunChar(nodes: seq<FugueNode>, op: PackedOp)
  requires RefIsValidTree(nodes)
  requires op.deleteRun? && rleIsValidPackedOp(op)
  ensures var lo := if op.step == 1 then op.start else op.start - (op.len - 1);
    var hi := if op.step == 1 then op.start + (op.len - 1) else op.start;
    RefCanApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0), 0) <==>
      (forall c :: lo <= c <= hi ==> RefFindNodeIndex(nodes, FugueId(op.replica, c)) >= 0)
  ensures var lo := if op.step == 1 then op.start else op.start - (op.len - 1);
    var hi := if op.step == 1 then op.start + (op.len - 1) else op.start;
    RefCanApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0), 0) ==>
      RefApplyBatchFrom(nodes, rleUnpackOpFrom(op, 0), 0) == MarkNodesDeletedInRange(nodes, op.replica, lo, hi)
{
  var lo := if op.step == 1 then op.start else op.start - (op.len - 1);
  var hi := if op.step == 1 then op.start + (op.len - 1) else op.start;
  var ops := rleUnpackOpFrom(op, 0);
  if forall c :: lo <= c <= hi ==> RefFindNodeIndex(nodes, FugueId(op.replica, c)) >= 0 {
    RefDeleteRunStep(nodes, op, op.len);
    assert ops[..op.len] == ops;
  } else {
    var missC :| lo <= missC <= hi && RefFindNodeIndex(nodes, FugueId(op.replica, missC)) < 0;
    RefDeleteRunMissing(nodes, op, missC);
  }
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel allSpansReachRootFrom, 0, 0} {:fuel canonicalAttachmentsFrom, 0, 0} ApplyDeleteRangeEq(work: seq<SpanNode>, next: seq<SpanNode>, sFirst: int, sLast: int, replica: int, lo: int, hi: int)
  requires isSpanTreeValidSpec(work) && isSpanTreeValidSpec(next)
  requires 1 <= sFirst <= sLast < |work|
  requires work[sFirst].id == FugueId(replica, lo)
  requires work[sLast].id.replica == replica && work[sLast].id.counter + (work[sLast].len - 1) == hi
  requires var n0 := expandSpansFrom(work, 0);
    var n1 := expandSpansFrom(next, 0);
    |n1| == |n0| &&
    (forall pos :: 0 <= pos < |n0| ==>
      n1[pos] == (if SpanPrefixLen(work, sFirst) <= pos < SpanPrefixLen(work, sLast + 1)
                  then FugueNode(n0[pos].id, n0[pos].parent, n0[pos].side, n0[pos].value, true)
                  else n0[pos]))
  ensures expandSpansFrom(next, 0) == MarkNodesDeletedInRange(expandSpansFrom(work, 0), replica, lo, hi)
{
  ValidSpanNodesChar(work, 0);
  var n0 := expandSpansFrom(work, 0);
  var n1 := expandSpansFrom(next, 0);
  var expected := MarkNodesDeletedInRange(n0, replica, lo, hi);
  forall pos | 0 <= pos < |n0|
    ensures n1[pos] == expected[pos]
  {
    var si, sk := ExpandSpansInverse(work, pos);
    ExpandSpansLookup(work, si, sk);
    if si < sFirst {
      SpanPrefixLenMono(work, si + 1, sFirst);
      assert spanNodesOrdered(work[si], work[sFirst]);
      assert !(n0[pos].id.replica == replica && lo <= n0[pos].id.counter <= hi);
    } else if si <= sLast {
      SpanPrefixLenMono(work, sFirst, si);
      SpanPrefixLenMono(work, si + 1, sLast + 1);
      if si > sFirst {
        assert spanNodesOrdered(work[sFirst], work[si]);
      }
      if si < sLast {
        assert spanNodesOrdered(work[si], work[sLast]);
      }
      assert n0[pos].id.replica == replica && lo <= n0[pos].id.counter <= hi;
    } else {
      SpanPrefixLenMono(work, sLast + 1, si);
      assert spanNodesOrdered(work[sLast], work[si]);
      assert !(n0[pos].id.replica == replica && lo <= n0[pos].id.counter <= hi);
    }
  }
}

lemma RefDeletePrefixPreservesIds(nodes: seq<FugueNode>, ops: seq<FugueOp>, idx: int)
  requires RefIsValidTree(nodes)
  requires 0 <= idx <= |ops|
  requires forall m :: idx <= m < |ops| ==> ops[m].delete?
  requires RefCanApplyBatchFrom(nodes, ops, idx)
  ensures var res := RefApplyBatchFrom(nodes, ops, idx);
    |res| == |nodes| && (forall i :: 0 <= i < |nodes| ==> res[i].id == nodes[i].id)
  decreases |ops| - idx
{
  if idx < |ops| {
    var nxt := RefApplyOp(nodes, ops[idx]);
    assert |nxt| == |nodes| && (forall i :: 0 <= i < |nodes| ==> nxt[i].id == nodes[i].id);
    RefDeletePrefixPreservesIds(nxt, ops, idx + 1);
  }
}

lemma MarkSpanRangeDeletedProof(spans: seq<SpanNode>, sFirst: int, sLast: int, out: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  requires 1 <= sFirst <= sLast < |spans|
  requires |out| == |spans|
  requires forall i :: 0 <= i < |spans| ==>
    out[i] == (if sFirst <= i <= sLast then SpanNode(spans[i].id, spans[i].len, spans[i].parent, spans[i].side, spans[i].values, true) else spans[i])
  ensures isSpanTreeValidSpec(out)
  ensures var n0 := expandSpansFrom(spans, 0);
    var n1 := expandSpansFrom(out, 0);
    |n1| == |n0| &&
    (forall pos :: 0 <= pos < |n0| ==>
      n1[pos] == (if SpanPrefixLen(spans, sFirst) <= pos < SpanPrefixLen(spans, sLast + 1)
                  then FugueNode(n0[pos].id, n0[pos].parent, n0[pos].side, n0[pos].value, true)
                  else n0[pos]))
{
  ValidSpanNodesChar(spans, 0);
  ValidSpanNodesChar(out, 0);
  forall j | 1 <= j < |out|
    ensures isCanonicalAttachment(out, j)
  {
    assert isCanonicalAttachment(spans, j);
    var p := findSpanContainingSpec(spans, spans[j].parent, 0);
    FindSpanContainingChar(out, out[j].parent, 0);
    assert idInSpanNode(out[p], out[j].parent);
  }
  CanonicalAttachmentsChar(out, 1);
  forall k | 0 <= k < |out|
    ensures reachesRootSpan(out, k, |out|)
  {
    AllSpansReachRootElim(spans, 0, k);
    MarkDeletedSameReachesRoot(spans, out, k, |spans|);
  }
  AllSpansReachRootChar(out, 0);

  MarkDeletedSamePrefixLen(spans, out, |spans|);
  ExpandSpansFromLen(spans, 0);
  ExpandSpansFromLen(out, 0);
  var n0 := expandSpansFrom(spans, 0);
  var n1 := expandSpansFrom(out, 0);
  forall pos | 0 <= pos < |n0|
    ensures n1[pos] == (if SpanPrefixLen(spans, sFirst) <= pos < SpanPrefixLen(spans, sLast + 1)
                        then FugueNode(n0[pos].id, n0[pos].parent, n0[pos].side, n0[pos].value, true)
                        else n0[pos])
  {
    var i, k := ExpandSpansInverse(spans, pos);
    MarkDeletedSamePrefixLen(spans, out, i);
    ExpandSpansLookup(spans, i, k);
    ExpandSpansLookup(out, i, k);
    if i < sFirst {
      SpanPrefixLenMono(spans, i + 1, sFirst);
      assert pos < SpanPrefixLen(spans, sFirst);
    } else if i <= sLast {
      SpanPrefixLenMono(spans, sFirst, i);
      SpanPrefixLenMono(spans, i + 1, sLast + 1);
      assert SpanPrefixLen(spans, sFirst) <= pos < SpanPrefixLen(spans, sLast + 1);
    } else {
      SpanPrefixLenMono(spans, sLast + 1, i);
      assert pos >= SpanPrefixLen(spans, sLast + 1);
    }
  }
}

lemma MarkDeletedSameReachesRoot(spans: seq<SpanNode>, out: seq<SpanNode>, idx: int, steps: int)
  requires isSpanTreeValidSpec(spans)
  requires validSpanShapeAndOrder(out) && canonicalAttachmentsFrom(out, 1)
  requires |out| == |spans|
  requires forall i :: 0 <= i < |spans| ==> out[i].id == spans[i].id && out[i].len == spans[i].len && out[i].parent == spans[i].parent && out[i].side == spans[i].side
  requires 0 <= idx < |spans| && steps >= 0
  requires reachesRootSpan(spans, idx, steps)
  ensures reachesRootSpan(out, idx, steps)
  decreases steps
{
  if idx != 0 {
    assert steps > 0;
    assert isCanonicalAttachment(spans, idx);
    var p := findSpanContainingSpec(spans, spans[idx].parent, 0);
    FindSpanContainingChar(out, out[idx].parent, 0);
    assert idInSpanNode(out[p], out[idx].parent);
    MarkDeletedSameReachesRoot(spans, out, p, steps - 1);
  }
}

lemma MarkDeletedSamePrefixLen(spans: seq<SpanNode>, out: seq<SpanNode>, i: int)
  requires validSpanShapeAndOrder(spans) && validSpanShapeAndOrder(out)
  requires |out| == |spans|
  requires forall m :: 0 <= m < |spans| ==> out[m].len == spans[m].len
  requires 0 <= i <= |spans|
  ensures SpanPrefixLen(out, i) == SpanPrefixLen(spans, i)
  decreases i
{
  if i > 0 {
    MarkDeletedSamePrefixLen(spans, out, i - 1);
  }
}

// ── Top-Level Named R3 Part 2 Theorems ──────────────────────────────────────

/** Theorem R3.6: Single `PackedOp` span application refines `applyOpBatchChecked` exactly. */
method ApplySpanOpCheckedRefinesBatch(spans: seq<SpanNode>, op: PackedOp, maxCoalesceLen: int)
  returns (res: SpanBatchApplyResult)
  requires isSpanTreeValidSpec(spans)
  requires rleIsValidPackedOp(op)
  ensures isSpanTreeValidSpec(res.spans)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures res.ok == RefCanApplyBatchFrom(expandSpansFrom(spans, 0), rleUnpackOpFrom(op, 0), 0)
  ensures res.ok ==> expandSpansFrom(res.spans, 0) == RefApplyBatchFrom(expandSpansFrom(spans, 0), rleUnpackOpFrom(op, 0), 0)
  ensures !res.ok ==> res.spans == spans
{
  ValidSpanTreeExpandsValid(spans);
  res := applySpanOpCheckedVerified(spans, op, maxCoalesceLen);
}

/** Theorem R3.7: Atomic `PackedOp[]` batch span application refines `applyOpBatchChecked` exactly. */
method ApplySpanBatchCheckedRefinesCore(spans: seq<SpanNode>, batch: seq<PackedOp>, maxCoalesceLen: int)
  returns (res: SpanBatchApplyResult)
  requires isSpanTreeValidSpec(spans)
  requires rleAllValidPackedOpsFrom(batch, 0)
  ensures isSpanTreeValidSpec(res.spans)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures res.ok == RefCanApplyBatchFrom(expandSpansFrom(spans, 0), rleUnpackLogFrom(batch, 0), 0)
  ensures res.ok ==> expandSpansFrom(res.spans, 0) == RefApplyBatchFrom(expandSpansFrom(spans, 0), rleUnpackLogFrom(batch, 0), 0)
  ensures !res.ok ==> res.spans == spans
{
  ValidSpanTreeExpandsValid(spans);
  res := applySpanBatchCheckedVerified(spans, batch, maxCoalesceLen);
}

// ═══════════════════════════════════════════════════════════════════════════
// Part 3: Span Child Index, Traversal, Rendering, Planning & Anchor Proofs
// ═══════════════════════════════════════════════════════════════════════════

// ── Reference Fugue Core Traversal, Rendering, Planning & Anchor Specs ──────

ghost function RefCollectSideChildrenFrom(nodes: seq<FugueNode>, parentId: FugueId, side: Side, idx: int): (res: seq<int>)
  requires RefIsValidTree(nodes)
  requires 1 <= idx <= |nodes|
  ensures |res| <= |nodes| - idx
  ensures forall k :: 0 <= k < |res| ==> idx <= res[k] < |nodes| && rleIdEq(nodes[res[k]].parent, parentId) && nodes[res[k]].side == side
  ensures forall a, b :: 0 <= a < b < |res| ==> res[a] < res[b]
  decreases |nodes| - idx
{
  if idx == |nodes| then []
  else
    var rest := RefCollectSideChildrenFrom(nodes, parentId, side, idx + 1);
    if rleIdEq(nodes[idx].parent, parentId) && nodes[idx].side == side then [idx] + rest
    else rest
}

ghost function RefCollectSideChildren(nodes: seq<FugueNode>, parentId: FugueId, side: Side): (res: seq<int>)
  requires RefIsValidTree(nodes)
  ensures |res| <= |nodes|
  ensures forall k :: 0 <= k < |res| ==> 1 <= res[k] < |nodes| && rleIdEq(nodes[res[k]].parent, parentId) && nodes[res[k]].side == side
  ensures forall a, b :: 0 <= a < b < |res| ==> res[a] < res[b]
{
  RefCollectSideChildrenFrom(nodes, parentId, side, 1)
}

ghost function RefTraverseSubtree(nodes: seq<FugueNode>, idx: int, fuel: int): (res: seq<int>)
  requires RefIsValidTree(nodes)
  requires 0 <= idx < |nodes|
  requires fuel >= 0
  ensures forall k :: 0 <= k < |res| ==> 0 <= res[k] < |nodes|
  decreases fuel, 0
{
  if fuel == 0 then []
  else
    var lefts := RefCollectSideChildren(nodes, nodes[idx].id, Side.left);
    var rights := RefCollectSideChildren(nodes, nodes[idx].id, Side.right);
    var leftOrder := RefTraverseChildren(nodes, lefts, 0, fuel - 1);
    var rightOrder := RefTraverseChildren(nodes, rights, 0, fuel - 1);
    leftOrder + [idx] + rightOrder
}

ghost function RefTraverseChildren(nodes: seq<FugueNode>, children: seq<int>, pos: int, fuel: int): (res: seq<int>)
  requires RefIsValidTree(nodes)
  requires |children| <= |nodes|
  requires 0 <= pos <= |children|
  requires forall k :: 0 <= k < |children| ==> 0 <= children[k] < |nodes|
  requires fuel >= 0
  ensures forall k :: 0 <= k < |res| ==> 0 <= res[k] < |nodes|
  decreases fuel, 1 + (|children| - pos)
{
  if pos == |children| then []
  else
    var head := RefTraverseSubtree(nodes, children[pos], fuel);
    var tail := RefTraverseChildren(nodes, children, pos + 1, fuel);
    head + tail
}

ghost function RefTraverseTree(nodes: seq<FugueNode>): (res: seq<int>)
  requires RefIsValidTree(nodes)
  ensures forall k :: 0 <= k < |res| ==> 0 <= res[k] < |nodes|
{
  RefTraverseSubtree(nodes, 0, |nodes| + 1)
}

ghost function RefFilterVisibleFrom(nodes: seq<FugueNode>, order: seq<int>, idx: int): seq<int>
  requires forall k :: 0 <= k < |order| ==> 0 <= order[k] < |nodes|
  requires 0 <= idx <= |order|
  decreases |order| - idx
{
  if idx == |order| then []
  else
    var rest := RefFilterVisibleFrom(nodes, order, idx + 1);
    if !nodes[order[idx]].deleted then [order[idx]] + rest else rest
}

lemma RefFilterVisibleFromBounds(nodes: seq<FugueNode>, order: seq<int>, idx: int)
  requires forall k :: 0 <= k < |order| ==> 0 <= order[k] < |nodes|
  requires 0 <= idx <= |order|
  ensures forall k :: 0 <= k < |RefFilterVisibleFrom(nodes, order, idx)| ==>
    0 <= RefFilterVisibleFrom(nodes, order, idx)[k] < |nodes| && !nodes[RefFilterVisibleFrom(nodes, order, idx)[k]].deleted
  decreases |order| - idx
{
  if idx < |order| {
    RefFilterVisibleFromBounds(nodes, order, idx + 1);
  }
}

ghost function RefVisibleOrder(nodes: seq<FugueNode>): (res: seq<int>)
  requires RefIsValidTree(nodes)
  ensures forall k :: 0 <= k < |res| ==> 0 <= res[k] < |nodes| && !nodes[res[k]].deleted
{
  var order := RefTraverseTree(nodes);
  RefFilterVisibleFromBounds(nodes, order, 0);
  RefFilterVisibleFrom(nodes, order, 0)
}

ghost function RefRenderFromOrder(nodes: seq<FugueNode>, vis: seq<int>, idx: int): string
  requires RefIsValidTree(nodes)
  requires forall k :: 0 <= k < |vis| ==> 0 <= vis[k] < |nodes|
  requires 0 <= idx <= |vis|
  decreases |vis| - idx
{
  if idx == |vis| then ""
  else nodes[vis[idx]].value + RefRenderFromOrder(nodes, vis, idx + 1)
}

ghost function RefRenderText(nodes: seq<FugueNode>): string
  requires RefIsValidTree(nodes)
{
  RefRenderFromOrder(nodes, RefVisibleOrder(nodes), 0)
}

ghost function RefLeftmostDescendant(nodes: seq<FugueNode>, idx: int, fuel: int): (res: int)
  requires RefIsValidTree(nodes)
  requires 0 <= idx < |nodes| && fuel >= 0
  ensures 0 <= res < |nodes|
  decreases fuel
{
  if fuel == 0 then idx
  else
    var lefts := RefCollectSideChildren(nodes, nodes[idx].id, Side.left);
    if |lefts| == 0 then idx
    else RefLeftmostDescendant(nodes, lefts[0], fuel - 1)
}

ghost function RefPlanInsert(nodes: seq<FugueNode>, visIdx: int): InsertPlan
  requires RefIsValidTree(nodes)
  requires 0 <= visIdx <= |RefVisibleOrder(nodes)|
{
  var vis := RefVisibleOrder(nodes);
  var leftIdx := if visIdx == 0 then 0 else vis[visIdx - 1];
  var rights := RefCollectSideChildren(nodes, nodes[leftIdx].id, Side.right);
  if |rights| == 0 then InsertPlan(nodes[leftIdx].id, Side.right)
  else
    var rightOriginIdx := RefLeftmostDescendant(nodes, rights[0], |nodes|);
    InsertPlan(nodes[rightOriginIdx].id, Side.left)
}

ghost function RefCreateAnchorFromVisible(nodes: seq<FugueNode>, vis: seq<int>, visIdx: int, bias: AnchorBias): CursorAnchor
  requires RefIsValidTree(nodes)
  requires forall k :: 0 <= k < |vis| ==> 0 <= vis[k] < |nodes| && !nodes[vis[k]].deleted
{
  var clamped := if visIdx < 0 then 0 else if visIdx > |vis| then |vis| else visIdx;
  if |vis| == 0 then CursorAnchor(FugueId(0, 0), AnchorBias.right)
  else if bias.right? then
    if clamped == 0 then CursorAnchor(FugueId(0, 0), AnchorBias.right)
    else CursorAnchor(nodes[vis[clamped - 1]].id, AnchorBias.right)
  else if clamped < |vis| then CursorAnchor(nodes[vis[clamped]].id, AnchorBias.left)
  else CursorAnchor(nodes[vis[|vis| - 1]].id, AnchorBias.right)
}

ghost function RefCreateAnchor(nodes: seq<FugueNode>, visIdx: int, bias: AnchorBias): CursorAnchor
  requires RefIsValidTree(nodes)
{
  RefCreateAnchorFromVisible(nodes, RefVisibleOrder(nodes), visIdx, bias)
}

ghost function RefCountVisibleBefore(nodes: seq<FugueNode>, order: seq<int>, target: FugueId, bias: AnchorBias, idx: int): (res: int)
  requires RefIsValidTree(nodes)
  requires forall k :: 0 <= k < |order| ==> 0 <= order[k] < |nodes|
  requires 0 <= idx <= |order|
  ensures res >= 0
  decreases |order| - idx
{
  if idx == |order| then 0
  else
    var nodeIdx := order[idx];
    var isVis := !nodes[nodeIdx].deleted;
    if rleIdEq(nodes[nodeIdx].id, target) then
      if bias.right? && isVis then 1 else 0
    else
      (if isVis then 1 else 0) + RefCountVisibleBefore(nodes, order, target, bias, idx + 1)
}

ghost function RefResolveAnchor(nodes: seq<FugueNode>, anchorId: FugueId, bias: AnchorBias): int
  requires RefIsValidTree(nodes)
{
  RefCountVisibleBefore(nodes, RefTraverseTree(nodes), anchorId, bias, 0)
}

// ── Child-Index & Explicit-Stack Span DFS Proofs ────────────────────────────

ghost function {:opaque} CollectSpanSideChildrenPrefix(spans: seq<SpanNode>, parentSpanIdx: int, side: Side, limit: int): seq<int>
  requires isSpanTreeValidSpec(spans)
  requires 0 <= parentSpanIdx < |spans|
  requires 1 <= limit <= |spans|
  decreases limit - 1
{
  if limit == 1 then []
  else
    var prev := CollectSpanSideChildrenPrefix(spans, parentSpanIdx, side, limit - 1);
    if idInSpanNode(spans[parentSpanIdx], spans[limit - 1].parent) && spans[limit - 1].side == side then
      prev + [limit - 1]
    else
      prev
}

lemma CollectSpanSideChildrenPrefixSplit(spans: seq<SpanNode>, parentSpanIdx: int, side: Side, idx: int)
  requires isSpanTreeValidSpec(spans)
  requires 0 <= parentSpanIdx < |spans|
  requires 1 <= idx <= |spans|
  ensures CollectSpanSideChildrenPrefix(spans, parentSpanIdx, side, idx) + collectSpanSideChildrenFrom(spans, parentSpanIdx, side, idx) ==
          collectSpanSideChildren(spans, parentSpanIdx, side)
  decreases idx - 1
{
  reveal CollectSpanSideChildrenPrefix();
  if idx > 1 {
    CollectSpanSideChildrenPrefixSplit(spans, parentSpanIdx, side, idx - 1);
    assert collectSpanSideChildrenFrom(spans, parentSpanIdx, side, idx - 1) ==
      (if idInSpanNode(spans[parentSpanIdx], spans[idx - 1].parent) && spans[idx - 1].side == side
       then [idx - 1] + collectSpanSideChildrenFrom(spans, parentSpanIdx, side, idx)
       else collectSpanSideChildrenFrom(spans, parentSpanIdx, side, idx));
  }
}

ghost function SpanDepthFrom(spans: seq<SpanNode>, idx: int, steps: nat): nat
  requires isSpanTreeValidSpec(spans) && 0 <= idx < |spans|
  decreases steps
{
  if idx == 0 || steps == 0 then 0
  else
    assert isCanonicalAttachment(spans, idx);
    1 + SpanDepthFrom(spans, findSpanContainingSpec(spans, spans[idx].parent, 0), steps - 1)
}

lemma SpanDepthFromExact(spans: seq<SpanNode>, idx: int, s1: nat, s2: nat)
  requires isSpanTreeValidSpec(spans) && 0 <= idx < |spans|
  requires reachesRootSpan(spans, idx, s1) && s1 <= s2
  ensures SpanDepthFrom(spans, idx, s1) == SpanDepthFrom(spans, idx, s2)
  ensures SpanDepthFrom(spans, idx, s1) <= s1
  decreases s1
{
  if idx != 0 {
    assert isCanonicalAttachment(spans, idx);
    var p := findSpanContainingSpec(spans, spans[idx].parent, 0);
    SpanDepthFromExact(spans, p, s1 - 1, s2 - 1);
  }
}

ghost function SpanDepthFast(spans: seq<SpanNode>, idx: int): nat
  requires isSpanTreeValidSpec(spans) && 0 <= idx < |spans|
{
  SpanDepthFrom(spans, idx, |spans|)
}

ghost function SpanFrameFuel(spans: seq<SpanNode>, idx: int): nat
  requires isSpanTreeValidSpec(spans) && 0 <= idx < |spans|
{
  if SpanDepthFast(spans, idx) <= |spans| then |spans| + 1 - SpanDepthFast(spans, idx) else 1
}

lemma SpanDepthBounded(spans: seq<SpanNode>, idx: int)
  requires isSpanTreeValidSpec(spans) && 0 <= idx < |spans|
  ensures SpanDepthFast(spans, idx) <= |spans| - 1
  ensures SpanFrameFuel(spans, idx) >= 2
{
  AllSpansReachRootElim(spans, 0, idx);
  ReachesRootSpanBounded(spans, idx, |spans|);
  SpanDepthFromExact(spans, idx, |spans| - 1, |spans|);
}

lemma SpanFrameFuelChild(spans: seq<SpanNode>, p: int, c: int)
  requires isSpanTreeValidSpec(spans) && 0 <= p < |spans| && 1 <= c < |spans|
  requires idInSpanNode(spans[p], spans[c].parent)
  ensures SpanDepthFast(spans, c) <= |spans| - 1 && SpanDepthFast(spans, p) < |spans| - 1
  ensures SpanDepthFast(spans, c) == SpanDepthFast(spans, p) + 1
  ensures SpanFrameFuel(spans, p) >= 3 && SpanFrameFuel(spans, c) == SpanFrameFuel(spans, p) - 1
{
  AllSpansReachRootElim(spans, 0, c);
  ReachesRootSpanBounded(spans, c, |spans|);
  FindSpanContainingChar(spans, spans[c].parent, 0);
  assert findSpanContainingSpec(spans, spans[c].parent, 0) == p;
  assert reachesRootSpan(spans, p, |spans| - 2);
  SpanDepthFromExact(spans, c, |spans| - 1, |spans|);
  SpanDepthFromExact(spans, p, |spans| - 2, |spans|);
}

ghost predicate ValidSpanFrame(spans: seq<SpanNode>, f: int)
{
  (-|spans| <= f < 0) || (0 <= f < |spans|)
}

ghost function {:opaque} EvalSpanFrame(spans: seq<SpanNode>, f: int): seq<int>
  requires isSpanTreeValidSpec(spans) && ValidSpanFrame(spans, f)
{
  if f < 0 then [-f - 1]
  else traverseSpanSubtree(spans, f, SpanFrameFuel(spans, f))
}

ghost function {:opaque} SpanFrameWeight(spans: seq<SpanNode>, f: int): nat
  requires isSpanTreeValidSpec(spans) && ValidSpanFrame(spans, f)
{
  if f < 0 then 1
  else 2 * |traverseSpanSubtree(spans, f, SpanFrameFuel(spans, f))|
}

lemma EvalSpanFrameRoot(spans: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  ensures ValidSpanFrame(spans, 0) && EvalSpanFrame(spans, 0) == traverseSpansSpec(spans)
{
  reveal EvalSpanFrame();
  assert SpanFrameFuel(spans, 0) == |spans| + 1;
}

lemma EvalSpanFrameEmit(spans: seq<SpanNode>, f: int)
  requires isSpanTreeValidSpec(spans) && ValidSpanFrame(spans, f) && f < 0
  ensures EvalSpanFrame(spans, f) == [-f - 1] && SpanFrameWeight(spans, f) == 1
{
  reveal EvalSpanFrame();
  reveal SpanFrameWeight();
}

lemma EvalSpanFrameChildNode(spans: seq<SpanNode>, p: int, c: int)
  requires isSpanTreeValidSpec(spans) && 0 <= p < |spans| && 1 <= c < |spans|
  requires idInSpanNode(spans[p], spans[c].parent)
  ensures SpanFrameFuel(spans, p) >= 2 && SpanFrameFuel(spans, c) == SpanFrameFuel(spans, p) - 1
  ensures ValidSpanFrame(spans, c)
  ensures EvalSpanFrame(spans, c) == traverseSpanSubtree(spans, c, SpanFrameFuel(spans, p) - 1)
  ensures SpanFrameWeight(spans, c) == 2 * |traverseSpanSubtree(spans, c, SpanFrameFuel(spans, p) - 1)|
{
  SpanFrameFuelChild(spans, p, c);
  reveal EvalSpanFrame();
  reveal SpanFrameWeight();
}

lemma EvalSpanFrameExpand(spans: seq<SpanNode>, u: int)
  requires isSpanTreeValidSpec(spans) && 0 <= u < |spans|
  ensures var ff := SpanFrameFuel(spans, u);
          var l := collectSpanSideChildren(spans, u, Side.left);
          var r := collectSpanSideChildren(spans, u, Side.right);
          ff >= 1 &&
          EvalSpanFrame(spans, u) == (traverseSpanChildren(spans, l, 0, ff - 1) + [u]) + traverseSpanChildren(spans, r, 0, ff - 1) &&
          SpanFrameWeight(spans, u) == 2 * |traverseSpanChildren(spans, l, 0, ff - 1)| + 2 + 2 * |traverseSpanChildren(spans, r, 0, ff - 1)|
{
  SpanDepthBounded(spans, u);
  reveal EvalSpanFrame();
  reveal SpanFrameWeight();
}

lemma TraverseSpanChildrenStep(spans: seq<SpanNode>, children: seq<int>, pos: int, fuel: nat)
  requires isSpanTreeValidSpec(spans)
  requires |children| <= |spans| && 0 <= pos < |children|
  requires forall k :: 0 <= k < |children| ==> 0 <= children[k] < |spans|
  ensures traverseSpanChildren(spans, children, pos, fuel) ==
          traverseSpanSubtree(spans, children[pos], fuel) + traverseSpanChildren(spans, children, pos + 1, fuel)
{}

ghost function {:opaque} EvalSpanStack(spans: seq<SpanNode>, stack: seq<int>): seq<int>
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |stack| ==> ValidSpanFrame(spans, stack[k])
  decreases |stack|
{
  if |stack| == 0 then []
  else EvalSpanFrame(spans, stack[|stack| - 1]) + EvalSpanStack(spans, stack[..|stack| - 1])
}

ghost function {:opaque} SpanStackWeight(spans: seq<SpanNode>, stack: seq<int>): nat
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |stack| ==> ValidSpanFrame(spans, stack[k])
  decreases |stack|
{
  if |stack| == 0 then 0
  else SpanFrameWeight(spans, stack[|stack| - 1]) + SpanStackWeight(spans, stack[..|stack| - 1])
}

lemma EvalSpanStackEmpty(spans: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  ensures EvalSpanStack(spans, []) == [] && SpanStackWeight(spans, []) == 0
{
  reveal EvalSpanStack();
  reveal SpanStackWeight();
}

lemma EvalSpanStackPush(spans: seq<SpanNode>, s: seq<int>, f: int)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |s| ==> ValidSpanFrame(spans, s[k])
  requires ValidSpanFrame(spans, f)
  ensures EvalSpanStack(spans, s + [f]) == EvalSpanFrame(spans, f) + EvalSpanStack(spans, s)
  ensures SpanStackWeight(spans, s + [f]) == SpanFrameWeight(spans, f) + SpanStackWeight(spans, s)
{
  reveal EvalSpanStack();
  reveal SpanStackWeight();
  assert (s + [f])[..|s|] == s;
}

lemma EvalSpanStackPop(spans: seq<SpanNode>, s: seq<int>)
  requires isSpanTreeValidSpec(spans)
  requires |s| > 0
  requires forall k :: 0 <= k < |s| ==> ValidSpanFrame(spans, s[k])
  ensures EvalSpanStack(spans, s) == EvalSpanFrame(spans, s[|s| - 1]) + EvalSpanStack(spans, s[..|s| - 1])
  ensures SpanStackWeight(spans, s) == SpanFrameWeight(spans, s[|s| - 1]) + SpanStackWeight(spans, s[..|s| - 1])
{
  reveal EvalSpanStack();
  reveal SpanStackWeight();
}

lemma {:isolate_assertions} SpanPushChildStep(spans: seq<SpanNode>, frame: int, cs: seq<int>, k: int, ff: nat, prev: seq<int>, base: seq<int>)
  requires isSpanTreeValidSpec(spans) && 0 <= frame < |spans| && ff == SpanFrameFuel(spans, frame)
  requires |cs| <= |spans| && 0 <= k < |cs|
  requires forall m :: 0 <= m < |cs| ==> 1 <= cs[m] < |spans| && idInSpanNode(spans[frame], spans[cs[m]].parent)
  requires forall m :: 0 <= m < |prev| ==> ValidSpanFrame(spans, prev[m])
  requires forall m :: 0 <= m < |base| ==> ValidSpanFrame(spans, base[m])
  requires ff >= 1
  requires EvalSpanStack(spans, prev) == traverseSpanChildren(spans, cs, k + 1, ff - 1) + EvalSpanStack(spans, base)
  requires SpanStackWeight(spans, prev) == 2 * |traverseSpanChildren(spans, cs, k + 1, ff - 1)| + SpanStackWeight(spans, base)
  ensures ValidSpanFrame(spans, cs[k])
  ensures forall m :: 0 <= m < |prev + [cs[k]]| ==> ValidSpanFrame(spans, (prev + [cs[k]])[m])
  ensures EvalSpanStack(spans, prev + [cs[k]]) == traverseSpanChildren(spans, cs, k, ff - 1) + EvalSpanStack(spans, base)
  ensures SpanStackWeight(spans, prev + [cs[k]]) == 2 * |traverseSpanChildren(spans, cs, k, ff - 1)| + SpanStackWeight(spans, base)
{
  EvalSpanFrameChildNode(spans, frame, cs[k]);
  EvalSpanStackPush(spans, prev, cs[k]);
  TraverseSpanChildrenStep(spans, cs, k, ff - 1);
  var h, t, b := EvalSpanFrame(spans, cs[k]), traverseSpanChildren(spans, cs, k + 1, ff - 1), EvalSpanStack(spans, base);
  assert h + (t + b) == (h + t) + b;
}

lemma {:fuel reachesRootSpan, 0, 0} {:fuel allSpansReachRootFrom, 0, 0} {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel traverseSpansSpec, 0, 0} SpanEmitFrameStep(
  spans: seq<SpanNode>, frame: int, out: seq<int>, restStack: seq<int>, oldStack: seq<int>, oldWeight: nat
)
  requires isSpanTreeValidSpec(spans) && ValidSpanFrame(spans, frame) && frame < 0
  requires forall m :: 0 <= m < |oldStack| ==> ValidSpanFrame(spans, oldStack[m])
  requires forall m :: 0 <= m < |restStack| ==> ValidSpanFrame(spans, restStack[m])
  requires EvalSpanStack(spans, oldStack) == EvalSpanFrame(spans, frame) + EvalSpanStack(spans, restStack)
  requires oldWeight == SpanFrameWeight(spans, frame) + SpanStackWeight(spans, restStack)
  requires out + EvalSpanStack(spans, oldStack) == traverseSpansSpec(spans)
  ensures (out + [(-frame) - 1]) + EvalSpanStack(spans, restStack) == traverseSpansSpec(spans)
  ensures SpanStackWeight(spans, restStack) == oldWeight - 1
{
  EvalSpanFrameEmit(spans, frame);
  assert (out + [(-frame) - 1]) + EvalSpanStack(spans, restStack) ==
         out + ([(-frame) - 1] + EvalSpanStack(spans, restStack));
}

lemma SpanExpandJoinStep(
  spans: seq<SpanNode>, frame: int, ff: nat,
  l: seq<int>, r: seq<int>,
  stack: seq<int>, afterMid: seq<int>, afterR: seq<int>, restStack: seq<int>, oldWeight: nat
)
  requires isSpanTreeValidSpec(spans) && 0 <= frame < |spans| && ff == SpanFrameFuel(spans, frame) && ff >= 1
  requires l == collectSpanSideChildren(spans, frame, Side.left)
  requires r == collectSpanSideChildren(spans, frame, Side.right)
  requires forall m :: 0 <= m < |stack| ==> ValidSpanFrame(spans, stack[m])
  requires forall m :: 0 <= m < |afterMid| ==> ValidSpanFrame(spans, afterMid[m])
  requires forall m :: 0 <= m < |afterR| ==> ValidSpanFrame(spans, afterR[m])
  requires forall m :: 0 <= m < |restStack| ==> ValidSpanFrame(spans, restStack[m])
  requires EvalSpanStack(spans, afterR) == traverseSpanChildren(spans, r, 0, ff - 1) + EvalSpanStack(spans, restStack)
  requires SpanStackWeight(spans, afterR) == 2 * |traverseSpanChildren(spans, r, 0, ff - 1)| + SpanStackWeight(spans, restStack)
  requires EvalSpanStack(spans, afterMid) == [frame] + EvalSpanStack(spans, afterR)
  requires SpanStackWeight(spans, afterMid) == 1 + SpanStackWeight(spans, afterR)
  requires EvalSpanStack(spans, stack) == traverseSpanChildren(spans, l, 0, ff - 1) + EvalSpanStack(spans, afterMid)
  requires SpanStackWeight(spans, stack) == 2 * |traverseSpanChildren(spans, l, 0, ff - 1)| + SpanStackWeight(spans, afterMid)
  requires oldWeight == SpanFrameWeight(spans, frame) + SpanStackWeight(spans, restStack)
  ensures EvalSpanStack(spans, stack) == EvalSpanFrame(spans, frame) + EvalSpanStack(spans, restStack)
  ensures SpanStackWeight(spans, stack) == oldWeight - 1
{
  EvalSpanFrameExpand(spans, frame);
  var lSeq := traverseSpanChildren(spans, l, 0, ff - 1);
  var rSeq := traverseSpanChildren(spans, r, 0, ff - 1);
  var tail := EvalSpanStack(spans, restStack);
  assert lSeq + ([frame] + (rSeq + tail)) == ((lSeq + [frame]) + rSeq) + tail;
}

lemma SpanPushEmitMid(spans: seq<SpanNode>, frame: int, afterR: seq<int>, afterMid: seq<int>)
  requires isSpanTreeValidSpec(spans) && 0 <= frame < |spans|
  requires forall m :: 0 <= m < |afterR| ==> ValidSpanFrame(spans, afterR[m])
  requires afterMid == afterR + [-(frame + 1)]
  ensures ValidSpanFrame(spans, -(frame + 1))
  ensures forall m :: 0 <= m < |afterMid| ==> ValidSpanFrame(spans, afterMid[m])
  ensures EvalSpanStack(spans, afterMid) == [frame] + EvalSpanStack(spans, afterR)
  ensures SpanStackWeight(spans, afterMid) == 1 + SpanStackWeight(spans, afterR)
{
  EvalSpanFrameEmit(spans, -(frame + 1));
  EvalSpanStackPush(spans, afterR, -(frame + 1));
}

lemma SpanPrepareSideChildrenLoop(spans: seq<SpanNode>, frame: int, cs: seq<int>, side: Side, ff: nat)
  requires isSpanTreeValidSpec(spans) && 0 <= frame < |spans| && ff == SpanFrameFuel(spans, frame) && ff >= 1
  requires cs == collectSpanSideChildren(spans, frame, side)
  ensures |cs| <= |spans|
  ensures forall m :: 0 <= m < |cs| ==> 1 <= cs[m] < |spans| && idInSpanNode(spans[frame], spans[cs[m]].parent)
  ensures traverseSpanChildren(spans, cs, |cs|, ff - 1) == []
{}

// ── Fundamental Span-Order Expansion & Traversal Refinement ─────────────────

ghost function ExpandSpanIndices(base: int, len: int): seq<int>
  requires len >= 0
{
  seq(len, k => base + k)
}

ghost function ExpandSpanOrder(spans: seq<SpanNode>, spanOrder: seq<int>): seq<int>
  requires validSpanShapeAndOrder(spans)
  requires forall k :: 0 <= k < |spanOrder| ==> 0 <= spanOrder[k] < |spans|
  decreases |spanOrder|
{
  if |spanOrder| == 0 then []
  else ExpandSpanIndices(SpanPrefixLen(spans, spanOrder[0]), spans[spanOrder[0]].len) + ExpandSpanOrder(spans, spanOrder[1..])
}

lemma ExpandSpanOrderConcat(spans: seq<SpanNode>, a: seq<int>, b: seq<int>)
  requires validSpanShapeAndOrder(spans)
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |spans|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |spans|
  ensures ExpandSpanOrder(spans, a + b) == ExpandSpanOrder(spans, a) + ExpandSpanOrder(spans, b)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    ExpandSpanOrderConcat(spans, a[1..], b);
  }
}

lemma ExpandSpanOrderInBounds(spans: seq<SpanNode>, spanOrder: seq<int>)
  requires validSpanShapeAndOrder(spans)
  requires forall k :: 0 <= k < |spanOrder| ==> 0 <= spanOrder[k] < |spans|
  ensures forall k :: 0 <= k < |ExpandSpanOrder(spans, spanOrder)| ==> 0 <= ExpandSpanOrder(spans, spanOrder)[k] < |expandSpansFrom(spans, 0)|
  decreases |spanOrder|
{
  ExpandSpansFromLen(spans, 0);
  if |spanOrder| > 0 {
    var sIdx := spanOrder[0];
    SpanPrefixLenMono(spans, sIdx + 1, |spans|);
    ExpandSpanOrderInBounds(spans, spanOrder[1..]);
  }
}

lemma ExpandSpanOrderAllVisible(spans: seq<SpanNode>, visSpans: seq<int>)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |visSpans| ==> 0 <= visSpans[k] < |spans| && !spans[visSpans[k]].deleted
  ensures var nodes := expandSpansFrom(spans, 0);
    var exp := ExpandSpanOrder(spans, visSpans);
    forall k :: 0 <= k < |exp| ==> 0 <= exp[k] < |nodes| && !nodes[exp[k]].deleted
  decreases |visSpans|
{
  ExpandSpansFromLen(spans, 0);
  if |visSpans| > 0 {
    var sIdx := visSpans[0];
    var base := SpanPrefixLen(spans, sIdx);
    var len := spans[sIdx].len;
    SpanPrefixLenMono(spans, sIdx + 1, |spans|);
    ExpandSpanOrderAllVisible(spans, visSpans[1..]);
    var nodes := expandSpansFrom(spans, 0);
    var exp := ExpandSpanOrder(spans, visSpans);
    var tail := ExpandSpanOrder(spans, visSpans[1..]);
    forall k | 0 <= k < |exp|
      ensures 0 <= exp[k] < |nodes| && !nodes[exp[k]].deleted
    {
      if k < len {
        ExpandSpansLookup(spans, sIdx, k);
        assert exp[k] == base + k;
      } else {
        assert exp[k] == tail[k - len];
      }
    }
  }
}

lemma ExpandSpanOrderLen(spans: seq<SpanNode>, visSpans: seq<int>)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |visSpans| ==> 0 <= visSpans[k] < |spans|
  ensures |ExpandSpanOrder(spans, visSpans)| == spanVisibleCountFrom(spans, visSpans, 0)
  decreases |visSpans|
{
  if |visSpans| > 0 {
    ExpandSpanOrderLen(spans, visSpans[1..]);
    SpanVisibleCountFromShift(spans, visSpans, 1);
  }
}

lemma SpanVisibleCountFromShift(spans: seq<SpanNode>, visSpans: seq<int>, idx: int)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |visSpans| ==> 0 <= visSpans[k] < |spans|
  requires 0 <= idx <= |visSpans|
  ensures spanVisibleCountFrom(spans, visSpans, idx) == spanVisibleCountFrom(spans, visSpans[idx..], 0)
  decreases |visSpans| - idx
{
  if idx < |visSpans| {
    assert visSpans[idx..][0] == visSpans[idx];
    assert visSpans[idx..][1..] == visSpans[idx + 1..];
    SpanVisibleCountFromShift(spans, visSpans, idx + 1);
    SpanVisibleCountFromShift(spans, visSpans[idx..], 1);
  }
}

ghost function SpanVisibleCountPrefix(spans: seq<SpanNode>, visSpans: seq<int>, i: int): (res: int)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |visSpans| ==> 0 <= visSpans[k] < |spans|
  requires 0 <= i <= |visSpans|
  ensures res >= 0
  decreases i
{
  if i == 0 then 0
  else SpanVisibleCountPrefix(spans, visSpans, i - 1) + spans[visSpans[i - 1]].len
}

lemma SpanVisibleCountSplit(spans: seq<SpanNode>, visSpans: seq<int>, i: int)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |visSpans| ==> 0 <= visSpans[k] < |spans|
  requires 0 <= i <= |visSpans|
  ensures SpanVisibleCountPrefix(spans, visSpans, i) + spanVisibleCountFrom(spans, visSpans, i) == spanVisibleCountFrom(spans, visSpans, 0)
  decreases i
{
  if i > 0 {
    SpanVisibleCountSplit(spans, visSpans, i - 1);
  }
}

lemma LocateVisibleSpanExact(spans: seq<SpanNode>, visSpans: seq<int>, pos: int, i: int, cum: int)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |visSpans| ==> 0 <= visSpans[k] < |spans|
  requires 0 <= i < |visSpans|
  requires cum == SpanVisibleCountPrefix(spans, visSpans, i)
  requires 0 <= pos && cum <= pos < cum + spans[visSpans[i]].len
  ensures var exp := ExpandSpanOrder(spans, visSpans);
    pos < |exp| && exp[pos] == SpanPrefixLen(spans, visSpans[i]) + (pos - cum)
{
  ExpandSpanOrderConcat(spans, visSpans[..i], visSpans[i..]);
  assert visSpans[..i] + visSpans[i..] == visSpans;
  ExpandSpanOrderLen(spans, visSpans[..i]);
  SpanVisibleCountPrefixEq(spans, visSpans, i);
  assert |ExpandSpanOrder(spans, visSpans[..i])| == cum;
  assert visSpans[i..][0] == visSpans[i];
  var cur := ExpandSpanIndices(SpanPrefixLen(spans, visSpans[i]), spans[visSpans[i]].len);
  assert ExpandSpanOrder(spans, visSpans[i..]) == cur + ExpandSpanOrder(spans, visSpans[i + 1..]);
}

lemma SpanVisibleCountPrefixEq(spans: seq<SpanNode>, visSpans: seq<int>, i: int)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |visSpans| ==> 0 <= visSpans[k] < |spans|
  requires 0 <= i <= |visSpans|
  ensures spanVisibleCountFrom(spans, visSpans[..i], 0) == SpanVisibleCountPrefix(spans, visSpans, i)
  decreases i
{
  if i > 0 {
    assert visSpans[..i] == visSpans[..i - 1] + [visSpans[i - 1]];
    SpanVisibleCountConcat(spans, visSpans[..i - 1], [visSpans[i - 1]]);
    SpanVisibleCountPrefixEq(spans, visSpans, i - 1);
  }
}

lemma SpanVisibleCountConcat(spans: seq<SpanNode>, a: seq<int>, b: seq<int>)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |spans|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |spans|
  ensures spanVisibleCountFrom(spans, a + b, 0) == spanVisibleCountFrom(spans, a, 0) + spanVisibleCountFrom(spans, b, 0)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    SpanVisibleCountFromShift(spans, a + b, 1);
    SpanVisibleCountFromShift(spans, a, 1);
    SpanVisibleCountConcat(spans, a[1..], b);
  }
}

// ── Child-List Bijection between `SpanNode[]` and Expanded `FugueNode[]` ────

ghost function MapPrefixLen(spans: seq<SpanNode>, idxs: seq<int>): seq<int>
  requires validSpanShapeAndOrder(spans)
  requires forall k :: 0 <= k < |idxs| ==> 0 <= idxs[k] < |spans|
{
  seq(|idxs|, k requires 0 <= k < |idxs| => SpanPrefixLen(spans, idxs[k]))
}

lemma RefCollectSideChildrenUnique(
  nodes: seq<FugueNode>, parentId: FugueId, side: Side, expected: seq<int>, idx: int, pos: int
)
  requires RefIsValidTree(nodes)
  requires 1 <= idx <= |nodes| && 0 <= pos <= |expected|
  requires forall m :: 0 <= m < |expected| ==> 1 <= expected[m] < |nodes|
  requires forall a, b :: 0 <= a < b < |expected| ==> expected[a] < expected[b]
  requires pos < |expected| ==> idx <= expected[pos]
  requires forall m :: pos <= m < |expected| ==> rleIdEq(nodes[expected[m]].parent, parentId) && nodes[expected[m]].side == side
  requires forall u :: idx <= u < |nodes| && rleIdEq(nodes[u].parent, parentId) && nodes[u].side == side ==>
    exists m :: pos <= m < |expected| && expected[m] == u
  ensures RefCollectSideChildrenFrom(nodes, parentId, side, idx) == expected[pos..]
  decreases |nodes| - idx
{
  if idx == |nodes| {
    if pos < |expected| {
      assert idx <= expected[pos] < |nodes|;
      assert false;
    }
    return;
  }
  if pos < |expected| && expected[pos] == idx {
    RefCollectSideChildrenUnique(nodes, parentId, side, expected, idx + 1, pos + 1);
    assert [idx] + expected[pos + 1..] == expected[pos..];
  } else {
    assert !(rleIdEq(nodes[idx].parent, parentId) && nodes[idx].side == side) by {
      if rleIdEq(nodes[idx].parent, parentId) && nodes[idx].side == side {
        var m :| pos <= m < |expected| && expected[m] == idx;
        if m > pos {
          assert expected[pos] < expected[m];
        }
        assert false;
      }
    }
    RefCollectSideChildrenUnique(nodes, parentId, side, expected, idx + 1, pos);
  }
}

lemma SpanPrefixLenStrictMono(spans: seq<SpanNode>, a: int, b: int)
  requires validSpanShapeAndOrder(spans)
  requires 0 <= a < b <= |spans|
  ensures SpanPrefixLen(spans, a) < SpanPrefixLen(spans, b)
{
  ValidSpanNodesChar(spans, 0);
  SpanPrefixLenMono(spans, a + 1, b);
}

lemma CollectSpanSideChildrenComplete(spans: seq<SpanNode>, p: int, side: Side, c: int, idx: int) returns (m: int)
  requires isSpanTreeValidSpec(spans)
  requires 0 <= p < |spans| && 1 <= idx <= c < |spans|
  requires idInSpanNode(spans[p], spans[c].parent) && spans[c].side == side
  ensures var cs := collectSpanSideChildrenFrom(spans, p, side, idx);
    0 <= m < |cs| && cs[m] == c
  decreases c - idx
{
  if idx == c {
    return 0;
  } else {
    var mRest := CollectSpanSideChildrenComplete(spans, p, side, c, idx + 1);
    if idInSpanNode(spans[p], spans[idx].parent) && spans[idx].side == side {
      return mRest + 1;
    } else {
      return mRest;
    }
  }
}

lemma ExpandLeftChildrenAtStart(spans: seq<SpanNode>, p: int)
  requires isSpanTreeValidSpec(spans) && 0 <= p < |spans|
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures var nodes := expandSpansFrom(spans, 0);
    var base := SpanPrefixLen(spans, p);
    var cs := collectSpanSideChildren(spans, p, Side.left);
    base < |nodes| &&
    RefCollectSideChildren(nodes, nodes[base].id, Side.left) == MapPrefixLen(spans, cs)
{
  ValidSpanTreeExpandsValid(spans);
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, p + 1, |spans|);
  var nodes := expandSpansFrom(spans, 0);
  var base := SpanPrefixLen(spans, p);
  ExpandSpansLookup(spans, p, 0);
  var cs := collectSpanSideChildren(spans, p, Side.left);
  var expected := MapPrefixLen(spans, cs);

  forall m | 0 <= m < |expected|
    ensures 1 <= expected[m] < |nodes| && rleIdEq(nodes[expected[m]].parent, nodes[base].id) && nodes[expected[m]].side == Side.left
  {
    var c := cs[m];
    SpanPrefixLenMono(spans, 1, c);
    SpanPrefixLenMono(spans, c + 1, |spans|);
    ExpandSpansLookup(spans, c, 0);
    assert isCanonicalAttachment(spans, c);
    FindSpanContainingChar(spans, spans[c].parent, 0);
    assert findSpanContainingSpec(spans, spans[c].parent, 0) == p;
  }
  forall a, b | 0 <= a < b < |expected|
    ensures expected[a] < expected[b]
  {
    SpanPrefixLenStrictMono(spans, cs[a], cs[b]);
  }
  forall u | 1 <= u < |nodes| && rleIdEq(nodes[u].parent, nodes[base].id) && nodes[u].side == Side.left
    ensures exists m :: 0 <= m < |expected| && expected[m] == u
  {
    var su, ku := ExpandSpansInverse(spans, u);
    ExpandSpansLookup(spans, su, ku);
    assert ku == 0;
    assert su >= 1;
    assert idInSpanNode(spans[p], spans[su].parent);
    var m := CollectSpanSideChildrenComplete(spans, p, Side.left, su, 1);
    assert expected[m] == u;
  }
  RefCollectSideChildrenUnique(nodes, nodes[base].id, Side.left, expected, 1, 0);
}

lemma ExpandLeftChildrenInterior(spans: seq<SpanNode>, p: int, k: int)
  requires isSpanTreeValidSpec(spans) && 0 <= p < |spans| && 1 <= k < spans[p].len
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures var nodes := expandSpansFrom(spans, 0);
    var u := SpanPrefixLen(spans, p) + k;
    u < |nodes| &&
    RefCollectSideChildren(nodes, nodes[u].id, Side.left) == []
{
  ValidSpanTreeExpandsValid(spans);
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, p + 1, |spans|);
  var nodes := expandSpansFrom(spans, 0);
  var u := SpanPrefixLen(spans, p) + k;
  ExpandSpansLookup(spans, p, k);
  forall v | 1 <= v < |nodes| && rleIdEq(nodes[v].parent, nodes[u].id) && nodes[v].side == Side.left
    ensures false
  {
    var sv, kv := ExpandSpansInverse(spans, v);
    ExpandSpansLookup(spans, sv, kv);
    assert kv == 0 && sv >= 1;
    assert isCanonicalAttachment(spans, sv);
    FindSpanContainingChar(spans, spans[sv].parent, 0);
    assert idInSpanNode(spans[p], spans[sv].parent);
    assert findSpanContainingSpec(spans, spans[sv].parent, 0) == p;
    assert spans[sv].parent.counter == spans[p].id.counter;
    assert false;
  }
  RefCollectSideChildrenUnique(nodes, nodes[u].id, Side.left, [], 1, 0);
}

lemma ExpandRightChildrenInterior(spans: seq<SpanNode>, p: int, k: int)
  requires isSpanTreeValidSpec(spans) && 0 <= p < |spans| && 0 <= k < spans[p].len - 1
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures var nodes := expandSpansFrom(spans, 0);
    var u := SpanPrefixLen(spans, p) + k;
    u + 1 < |nodes| &&
    RefCollectSideChildren(nodes, nodes[u].id, Side.right) == [u + 1]
{
  ValidSpanTreeExpandsValid(spans);
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, p + 1, |spans|);
  var nodes := expandSpansFrom(spans, 0);
  var u := SpanPrefixLen(spans, p) + k;
  ExpandSpansLookup(spans, p, k);
  ExpandSpansLookup(spans, p, k + 1);
  assert p >= 1;
  SpanPrefixLenMono(spans, 1, p);
  forall v | 1 <= v < |nodes| && rleIdEq(nodes[v].parent, nodes[u].id) && nodes[v].side == Side.right
    ensures v == u + 1
  {
    var sv, kv := ExpandSpansInverse(spans, v);
    ExpandSpansLookup(spans, sv, kv);
    if kv == 0 {
      assert sv >= 1 && isCanonicalAttachment(spans, sv);
      FindSpanContainingChar(spans, spans[sv].parent, 0);
      assert idInSpanNode(spans[p], spans[sv].parent);
      assert findSpanContainingSpec(spans, spans[sv].parent, 0) == p;
      assert spans[sv].parent.counter == spans[p].id.counter + (spans[p].len - 1);
      assert false;
    } else {
      var parId := FugueId(spans[sv].id.replica, spans[sv].id.counter + kv - 1);
      assert rleIdEq(parId, nodes[u].id);
      FindSpanContainingChar(spans, parId, 0);
      assert idInSpanNode(spans[sv], parId) && idInSpanNode(spans[p], parId);
      assert sv == p;
      assert kv == k + 1;
      assert v == u + 1;
    }
  }
  RefCollectSideChildrenUnique(nodes, nodes[u].id, Side.right, [u + 1], 1, 0);
}

lemma ExpandRightChildrenAtEnd(spans: seq<SpanNode>, p: int)
  requires isSpanTreeValidSpec(spans) && 0 <= p < |spans|
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures var nodes := expandSpansFrom(spans, 0);
    var u := SpanPrefixLen(spans, p) + (spans[p].len - 1);
    var cs := collectSpanSideChildren(spans, p, Side.right);
    u < |nodes| &&
    RefCollectSideChildren(nodes, nodes[u].id, Side.right) == MapPrefixLen(spans, cs)
{
  ValidSpanTreeExpandsValid(spans);
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, p + 1, |spans|);
  var nodes := expandSpansFrom(spans, 0);
  var u := SpanPrefixLen(spans, p) + (spans[p].len - 1);
  ExpandSpansLookup(spans, p, spans[p].len - 1);
  var cs := collectSpanSideChildren(spans, p, Side.right);
  var expected := MapPrefixLen(spans, cs);

  forall m | 0 <= m < |expected|
    ensures 1 <= expected[m] < |nodes| && rleIdEq(nodes[expected[m]].parent, nodes[u].id) && nodes[expected[m]].side == Side.right
  {
    var c := cs[m];
    SpanPrefixLenMono(spans, 1, c);
    SpanPrefixLenMono(spans, c + 1, |spans|);
    ExpandSpansLookup(spans, c, 0);
    assert isCanonicalAttachment(spans, c);
    FindSpanContainingChar(spans, spans[c].parent, 0);
    assert findSpanContainingSpec(spans, spans[c].parent, 0) == p;
  }
  forall a, b | 0 <= a < b < |expected|
    ensures expected[a] < expected[b]
  {
    SpanPrefixLenStrictMono(spans, cs[a], cs[b]);
  }
  forall v | 1 <= v < |nodes| && rleIdEq(nodes[v].parent, nodes[u].id) && nodes[v].side == Side.right
    ensures exists m :: 0 <= m < |expected| && expected[m] == v
  {
    var sv, kv := ExpandSpansInverse(spans, v);
    ExpandSpansLookup(spans, sv, kv);
    if kv > 0 {
      var parId := FugueId(spans[sv].id.replica, spans[sv].id.counter + kv - 1);
      FindSpanContainingChar(spans, parId, 0);
      assert idInSpanNode(spans[sv], parId) && idInSpanNode(spans[p], parId);
      assert sv == p;
      assert kv - 1 == spans[p].len - 1;
      assert false;
    }
    assert sv >= 1;
    assert idInSpanNode(spans[p], spans[sv].parent);
    var m := CollectSpanSideChildrenComplete(spans, p, Side.right, sv, 1);
    assert expected[m] == v;
  }
  RefCollectSideChildrenUnique(nodes, nodes[u].id, Side.right, expected, 1, 0);
}

// ── Node Depth & Exact-Fuel Traversal Refinement Induction ──────────────────

ghost function RefNodeDepthFrom(nodes: seq<FugueNode>, idx: int, steps: nat): nat
  requires RefIsValidTree(nodes) && 0 <= idx < |nodes|
  decreases steps
{
  if idx == 0 || steps == 0 then 0
  else
    RefParentsExistChar(nodes, 0);
    1 + RefNodeDepthFrom(nodes, RefFindNodeIndex(nodes, nodes[idx].parent), steps - 1)
}

lemma RefNodeDepthFromExact(nodes: seq<FugueNode>, idx: int, s1: nat, s2: nat)
  requires RefIsValidTree(nodes) && 0 <= idx < |nodes|
  requires RefReachesRoot(nodes, idx, s1) && s1 <= s2
  ensures RefNodeDepthFrom(nodes, idx, s1) == RefNodeDepthFrom(nodes, idx, s2)
  ensures RefNodeDepthFrom(nodes, idx, s1) <= s1
  decreases s1
{
  if idx != 0 {
    RefParentsExistChar(nodes, 0);
    var p := RefFindNodeIndex(nodes, nodes[idx].parent);
    RefNodeDepthFromExact(nodes, p, s1 - 1, s2 - 1);
  }
}

ghost function RefNodeDepth(nodes: seq<FugueNode>, idx: int): nat
  requires RefIsValidTree(nodes) && 0 <= idx < |nodes|
{
  RefNodeDepthFrom(nodes, idx, |nodes|)
}

ghost function RefFrameFuel(nodes: seq<FugueNode>, idx: int): nat
  requires RefIsValidTree(nodes) && 0 <= idx < |nodes|
{
  if RefNodeDepth(nodes, idx) <= |nodes| then |nodes| + 1 - RefNodeDepth(nodes, idx) else 1
}

lemma RefReachesRootStrictBounded(nodes: seq<FugueNode>, idx: int)
  requires RefIsValidTree(nodes) && 0 <= idx < |nodes|
  ensures RefReachesRoot(nodes, idx, |nodes| - 1)
{
  RefAllReachRootElim(nodes, 0, idx);
  RefNodeHopEquiv(nodes, idx, |nodes|);
  var f := seq(|nodes| + 1, t requires 0 <= t <= |nodes| => RefNodeHop(nodes, idx, t));
  var a, b := PigeonholeSeq(f, |nodes|);
  RefNodeHopAdd(nodes, idx, b, |nodes| - b);
  RefNodeHopAdd(nodes, idx, a, |nodes| - b);
  RefNodeHopEquiv(nodes, idx, a + (|nodes| - b));
  RefReachesRootMono(nodes, idx, a + (|nodes| - b), |nodes| - 1);
}

lemma RefNodeDepthBounded(nodes: seq<FugueNode>, idx: int)
  requires RefIsValidTree(nodes) && 0 <= idx < |nodes|
  ensures RefNodeDepth(nodes, idx) <= |nodes| - 1
  ensures RefFrameFuel(nodes, idx) >= 2
{
  RefReachesRootStrictBounded(nodes, idx);
  RefNodeDepthFromExact(nodes, idx, |nodes| - 1, |nodes|);
}

lemma RefFrameFuelChild(nodes: seq<FugueNode>, p: int, c: int)
  requires RefIsValidTree(nodes) && 0 <= p < |nodes| && 1 <= c < |nodes|
  requires rleIdEq(nodes[c].parent, nodes[p].id)
  ensures RefNodeDepth(nodes, c) <= |nodes| - 1 && RefNodeDepth(nodes, p) < |nodes| - 1
  ensures RefNodeDepth(nodes, c) == RefNodeDepth(nodes, p) + 1
  ensures RefFrameFuel(nodes, p) >= 3 && RefFrameFuel(nodes, c) == RefFrameFuel(nodes, p) - 1
{
  RefReachesRootStrictBounded(nodes, c);
  RefFindNodeUnique(nodes, nodes[c].parent, p);
  assert RefReachesRoot(nodes, p, |nodes| - 2);
  RefNodeDepthFromExact(nodes, c, |nodes| - 1, |nodes|);
  RefNodeDepthFromExact(nodes, p, |nodes| - 2, |nodes|);
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel allSpansReachRootFrom, 0, 0} {:fuel canonicalAttachmentsFrom, 0, 0} {:fuel RefCanApplyBatchFrom, 0, 0} {:fuel RefApplyBatchFrom, 0, 0} RefTraverseInteriorChain(spans: seq<SpanNode>, nodes: seq<FugueNode>, p: int, k: int)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires 0 <= p < |spans| && 1 <= k < spans[p].len
  ensures var base := SpanPrefixLen(spans, p);
    var len := spans[p].len;
    var rights := collectSpanSideChildren(spans, p, Side.right);
    var mapped := MapPrefixLen(spans, rights);
    base + len <= |nodes| &&
    |mapped| <= |nodes| &&
    (forall m :: 0 <= m < |mapped| ==> 0 <= mapped[m] < |nodes|) &&
    RefTraverseSubtree(nodes, base + k, RefFrameFuel(nodes, base + k)) ==
      ExpandSpanIndices(base + k, len - k) +
      RefTraverseChildren(nodes, mapped, 0, RefFrameFuel(nodes, base + len - 1) - 1)
  decreases spans[p].len - k
{
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, p + 1, |spans|);
  SpanPrefixLenAtLeastIdx(spans, |spans|);
  var base := SpanPrefixLen(spans, p);
  var len := spans[p].len;
  var u := base + k;
  var rights := collectSpanSideChildren(spans, p, Side.right);
  var mapped := MapPrefixLen(spans, rights);
  forall m | 0 <= m < |mapped|
    ensures 0 <= mapped[m] < |nodes|
  {
    SpanPrefixLenMono(spans, rights[m] + 1, |spans|);
  }
  RefNodeDepthBounded(nodes, u);
  ExpandLeftChildrenInterior(spans, p, k);
  var ff := RefFrameFuel(nodes, u);
  if k == len - 1 {
    ExpandRightChildrenAtEnd(spans, p);
    assert ExpandSpanIndices(u, 1) == [u];
  } else {
    ExpandRightChildrenInterior(spans, p, k);
    ExpandSpansLookup(spans, p, k);
    ExpandSpansLookup(spans, p, k + 1);
    RefFrameFuelChild(nodes, u, u + 1);
    RefTraverseInteriorChain(spans, nodes, p, k + 1);
    assert RefTraverseChildren(nodes, [u + 1], 0, ff - 1) == RefTraverseSubtree(nodes, u + 1, ff - 1);
    assert [u] + ExpandSpanIndices(u + 1, len - (k + 1)) == ExpandSpanIndices(u, len - k);
  }
}

lemma ExpandSpanIndicesCons(base: int, len: int)
  requires len >= 1
  ensures [base] + ExpandSpanIndices(base + 1, len - 1) == ExpandSpanIndices(base, len)
{}

lemma ExpandSpanOrderSingleton(spans: seq<SpanNode>, p: int)
  requires validSpanShapeAndOrder(spans) && 0 <= p < |spans|
  ensures ExpandSpanOrder(spans, [p]) == ExpandSpanIndices(SpanPrefixLen(spans, p), spans[p].len)
{
  assert [p][1..] == [];
}

lemma ExpandSpanIndicesOne(base: int)
  ensures ExpandSpanIndices(base, 1) == [base]
{}

lemma TraverseSpanSubtreeUnfold(spans: seq<SpanNode>, p: int, sff: int)
  requires isSpanTreeValidSpec(spans) && 0 <= p < |spans| && sff >= 1
  ensures traverseSpanSubtree(spans, p, sff) ==
    (traverseSpanChildren(spans, collectSpanSideChildren(spans, p, Side.left), 0, sff - 1) + [p]) +
    traverseSpanChildren(spans, collectSpanSideChildren(spans, p, Side.right), 0, sff - 1)
{}

lemma RefTraverseSubtreeUnfold(nodes: seq<FugueNode>, u: int, nff: int)
  requires RefIsValidTree(nodes) && 0 <= u < |nodes| && nff >= 1
  ensures RefTraverseSubtree(nodes, u, nff) ==
    (RefTraverseChildren(nodes, RefCollectSideChildren(nodes, nodes[u].id, Side.left), 0, nff - 1) + [u]) +
    RefTraverseChildren(nodes, RefCollectSideChildren(nodes, nodes[u].id, Side.right), 0, nff - 1)
{}

lemma RefTraverseChildrenSingleton(nodes: seq<FugueNode>, c: int, fuel: int)
  requires RefIsValidTree(nodes) && 0 <= c < |nodes| && fuel >= 0
  ensures RefTraverseChildren(nodes, [c], 0, fuel) == RefTraverseSubtree(nodes, c, fuel)
{}

lemma {:fuel ExpandSpanOrder, 0, 0} {:fuel ExpandSpanIndices, 0, 0} {:fuel traverseSpanSubtree, 0, 0} {:fuel traverseSpanChildren, 0, 0} {:fuel RefTraverseSubtree, 0, 0} {:fuel RefTraverseChildren, 0, 0} {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel allSpansReachRootFrom, 0, 0} {:fuel canonicalAttachmentsFrom, 0, 0} {:fuel RefCanApplyBatchFrom, 0, 0} {:fuel RefApplyBatchFrom, 0, 0} {:fuel RefIsValidTree, 0, 0} TraverseSpanSubtreeRefines(spans: seq<SpanNode>, nodes: seq<FugueNode>, p: int)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires 0 <= p < |spans| && SpanPrefixLen(spans, p) < |nodes|
  ensures ExpandSpanOrder(spans, traverseSpanSubtree(spans, p, SpanFrameFuel(spans, p))) ==
          RefTraverseSubtree(nodes, SpanPrefixLen(spans, p), RefFrameFuel(nodes, SpanPrefixLen(spans, p)))
  decreases RefFrameFuel(nodes, SpanPrefixLen(spans, p)), 1, 0
{
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, p + 1, |spans|);
  SpanDepthBounded(spans, p);
  var base := SpanPrefixLen(spans, p);
  var len := spans[p].len;
  RefNodeDepthBounded(nodes, base);
  var sff := SpanFrameFuel(spans, p);
  var nff := RefFrameFuel(nodes, base);
  var lefts := collectSpanSideChildren(spans, p, Side.left);
  var rights := collectSpanSideChildren(spans, p, Side.right);

  ExpandLeftChildrenAtStart(spans, p);
  TraverseSpanChildrenRefines(spans, nodes, p, Side.left, lefts, 0, base, nff - 1);
  var lSpan := traverseSpanChildren(spans, lefts, 0, sff - 1);
  var rSpan := traverseSpanChildren(spans, rights, 0, sff - 1);
  TraverseSpanSubtreeUnfold(spans, p, sff);
  ExpandSpanOrderConcat(spans, lSpan + [p], rSpan);
  ExpandSpanOrderConcat(spans, lSpan, [p]);
  ExpandSpanOrderSingleton(spans, p);
  RefTraverseSubtreeUnfold(nodes, base, nff);

  if len == 1 {
    ExpandRightChildrenAtEnd(spans, p);
    TraverseSpanChildrenRefines(spans, nodes, p, Side.right, rights, 0, base, nff - 1);
    ExpandSpanIndicesOne(base);
  } else {
    ExpandRightChildrenInterior(spans, p, 0);
    ExpandSpansLookup(spans, p, 0);
    ExpandSpansLookup(spans, p, 1);
    RefFrameFuelChild(nodes, base, base + 1);
    RefTraverseInteriorChain(spans, nodes, p, 1);
    RefNodeDepthBounded(nodes, base + len - 1);
    SpanEndFuelLeq(spans, nodes, p, 1);
    TraverseSpanChildrenRefines(spans, nodes, p, Side.right, rights, 0, base + len - 1, RefFrameFuel(nodes, base + len - 1) - 1);
    ExpandSpanIndicesCons(base, len);
    RefTraverseChildrenSingleton(nodes, base + 1, nff - 1);
    var nLeft := RefTraverseChildren(nodes, MapPrefixLen(spans, lefts), 0, nff - 1);
    var rTail := RefTraverseChildren(nodes, MapPrefixLen(spans, rights), 0, RefFrameFuel(nodes, base + len - 1) - 1);
    assert (nLeft + [base]) + (ExpandSpanIndices(base + 1, len - 1) + rTail) ==
           (nLeft + ([base] + ExpandSpanIndices(base + 1, len - 1))) + rTail;
  }
}

lemma SpanEndFuelLeq(spans: seq<SpanNode>, nodes: seq<FugueNode>, p: int, k: int)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires 0 <= p < |spans| && 1 <= k < spans[p].len
  ensures SpanPrefixLen(spans, p) + (spans[p].len - 1) < |nodes|
  ensures RefFrameFuel(nodes, SpanPrefixLen(spans, p) + (spans[p].len - 1)) <= RefFrameFuel(nodes, SpanPrefixLen(spans, p) + k)
  decreases spans[p].len - k
{
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, p + 1, |spans|);
  var base := SpanPrefixLen(spans, p);
  if k < spans[p].len - 1 {
    ExpandSpansLookup(spans, p, k);
    ExpandSpansLookup(spans, p, k + 1);
    RefFrameFuelChild(nodes, base + k, base + k + 1);
    SpanEndFuelLeq(spans, nodes, p, k + 1);
  }
}

lemma TraverseSpanChildrenRefines(
  spans: seq<SpanNode>, nodes: seq<FugueNode>, p: int, side: Side,
  cs: seq<int>, pos: int, parentNodeIdx: int, childFuel: nat
)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires 0 <= p < |spans| && cs == collectSpanSideChildren(spans, p, side)
  requires 0 <= pos <= |cs|
  requires parentNodeIdx == (if side.left? then SpanPrefixLen(spans, p) else SpanPrefixLen(spans, p) + (spans[p].len - 1))
  requires parentNodeIdx < |nodes|
  requires childFuel == RefFrameFuel(nodes, parentNodeIdx) - 1
  requires RefFrameFuel(nodes, parentNodeIdx) >= 1
  ensures var mapped := MapPrefixLen(spans, cs);
    |mapped| <= |nodes| &&
    (forall m :: 0 <= m < |mapped| ==> 0 <= mapped[m] < |nodes|) &&
    ExpandSpanOrder(spans, traverseSpanChildren(spans, cs, pos, SpanFrameFuel(spans, p) - 1)) ==
    RefTraverseChildren(nodes, mapped, pos, childFuel)
  decreases RefFrameFuel(nodes, parentNodeIdx), 0, |cs| - pos
{
  ExpandSpansFromLen(spans, 0);
  SpanDepthBounded(spans, p);
  var mapped := MapPrefixLen(spans, cs);
  forall m | 0 <= m < |mapped|
    ensures 0 <= mapped[m] < |nodes|
  {
    SpanPrefixLenMono(spans, cs[m] + 1, |spans|);
  }
  assert |mapped| <= |nodes| by {
    SpanPrefixLenAtLeastIdx(spans, |spans|);
  }
  if pos == |cs| {
    return;
  }
  var c := cs[pos];
  SpanFrameFuelChild(spans, p, c);
  ExpandSpansLookup(spans, c, 0);
  ExpandSpansLookup(spans, p, if side.left? then 0 else spans[p].len - 1);
  assert isCanonicalAttachment(spans, c);
  FindSpanContainingChar(spans, spans[c].parent, 0);
  assert findSpanContainingSpec(spans, spans[c].parent, 0) == p;
  assert rleIdEq(nodes[mapped[pos]].parent, nodes[parentNodeIdx].id);
  RefFrameFuelChild(nodes, parentNodeIdx, mapped[pos]);
  assert RefFrameFuel(nodes, mapped[pos]) == childFuel;
  TraverseSpanSubtreeRefines(spans, nodes, c);
  TraverseSpanChildrenRefines(spans, nodes, p, side, cs, pos + 1, parentNodeIdx, childFuel);
  var head := traverseSpanSubtree(spans, c, SpanFrameFuel(spans, p) - 1);
  var tail := traverseSpanChildren(spans, cs, pos + 1, SpanFrameFuel(spans, p) - 1);
  ExpandSpanOrderConcat(spans, head, tail);
}

lemma SpanPrefixLenAtLeastIdx(spans: seq<SpanNode>, i: int)
  requires validSpanShapeAndOrder(spans) && 0 <= i <= |spans|
  ensures SpanPrefixLen(spans, i) >= i
  decreases i
{
  ValidSpanNodesChar(spans, 0);
  if i > 0 {
    SpanPrefixLenAtLeastIdx(spans, i - 1);
  }
}

lemma TraverseSpansSpecRefines(spans: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures ExpandSpanOrder(spans, traverseSpansSpec(spans)) == RefTraverseTree(expandSpansFrom(spans, 0))
{
  ValidSpanTreeExpandsValid(spans);
  var nodes := expandSpansFrom(spans, 0);
  assert SpanFrameFuel(spans, 0) == |spans| + 1;
  assert RefFrameFuel(nodes, 0) == |nodes| + 1;
  TraverseSpanSubtreeRefines(spans, nodes, 0);
}

// ── Visible Filtering & Rendering Refinement ────────────────────────────────

lemma RefFilterVisibleConcatTail(nodes: seq<FugueNode>, a: seq<int>, b: seq<int>, j: int)
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |nodes|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |nodes|
  requires 0 <= j <= |b|
  ensures RefFilterVisibleFrom(nodes, a + b, |a| + j) == RefFilterVisibleFrom(nodes, b, j)
  decreases |b| - j
{
  if j < |b| {
    assert (a + b)[|a| + j] == b[j];
    RefFilterVisibleConcatTail(nodes, a, b, j + 1);
  }
}

lemma RefFilterVisibleConcatFrom(nodes: seq<FugueNode>, a: seq<int>, b: seq<int>, i: int)
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |nodes|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |nodes|
  requires 0 <= i <= |a|
  ensures RefFilterVisibleFrom(nodes, a + b, i) == RefFilterVisibleFrom(nodes, a, i) + RefFilterVisibleFrom(nodes, b, 0)
  decreases |a| - i
{
  if i == |a| {
    RefFilterVisibleConcatTail(nodes, a, b, 0);
  } else {
    assert (a + b)[i] == a[i];
    RefFilterVisibleConcatFrom(nodes, a, b, i + 1);
  }
}

lemma RefFilterVisibleConcat(nodes: seq<FugueNode>, a: seq<int>, b: seq<int>)
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |nodes|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |nodes|
  ensures RefFilterVisibleFrom(nodes, a + b, 0) == RefFilterVisibleFrom(nodes, a, 0) + RefFilterVisibleFrom(nodes, b, 0)
{
  RefFilterVisibleConcatFrom(nodes, a, b, 0);
}

lemma RefFilterVisibleShift(nodes: seq<FugueNode>, order: seq<int>, idx: int)
  requires forall k :: 0 <= k < |order| ==> 0 <= order[k] < |nodes|
  requires 0 <= idx <= |order|
  ensures RefFilterVisibleFrom(nodes, order, idx) == RefFilterVisibleFrom(nodes, order[idx..], 0)
{
  assert order == order[..idx] + order[idx..];
  RefFilterVisibleConcatTail(nodes, order[..idx], order[idx..], 0);
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel allSpansReachRootFrom, 0, 0} {:fuel RefCanApplyBatchFrom, 0, 0} {:fuel RefApplyBatchFrom, 0, 0} RefFilterVisibleUniformSpan(spans: seq<SpanNode>, nodes: seq<FugueNode>, sIdx: int, k: int)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires 0 <= sIdx < |spans| && 0 <= k <= spans[sIdx].len
  requires SpanPrefixLen(spans, sIdx) + spans[sIdx].len <= |nodes|
  ensures var idxs := ExpandSpanIndices(SpanPrefixLen(spans, sIdx) + k, spans[sIdx].len - k);
    RefFilterVisibleFrom(nodes, idxs, 0) == (if spans[sIdx].deleted then [] else idxs)
  decreases spans[sIdx].len - k
{
  var base := SpanPrefixLen(spans, sIdx);
  var idxs := ExpandSpanIndices(base + k, spans[sIdx].len - k);
  if k < spans[sIdx].len {
    ExpandSpansLookup(spans, sIdx, k);
    RefFilterVisibleUniformSpan(spans, nodes, sIdx, k + 1);
    assert idxs[0] == base + k;
    assert idxs[1..] == ExpandSpanIndices(base + k + 1, spans[sIdx].len - (k + 1));
    RefFilterVisibleShift(nodes, idxs, 1);
  }
}

lemma FilterVisibleSpansShift(spans: seq<SpanNode>, spanOrder: seq<int>, idx: int)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |spanOrder| ==> 0 <= spanOrder[k] < |spans|
  requires 0 <= idx <= |spanOrder|
  ensures filterVisibleSpansFrom(spans, spanOrder, idx) == filterVisibleSpansFrom(spans, spanOrder[idx..], 0)
  decreases |spanOrder| - idx
{
  if idx < |spanOrder| {
    assert spanOrder[idx..][0] == spanOrder[idx];
    assert spanOrder[idx..][1..] == spanOrder[idx + 1..];
    FilterVisibleSpansShift(spans, spanOrder, idx + 1);
    FilterVisibleSpansShift(spans, spanOrder[idx..], 1);
  }
}

lemma ExpandFilterVisibleEq(spans: seq<SpanNode>, spanOrder: seq<int>)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |spanOrder| ==> 0 <= spanOrder[k] < |spans|
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures forall k :: 0 <= k < |ExpandSpanOrder(spans, spanOrder)| ==> 0 <= ExpandSpanOrder(spans, spanOrder)[k] < |expandSpansFrom(spans, 0)|
  ensures ExpandSpanOrder(spans, filterVisibleSpansFrom(spans, spanOrder, 0)) ==
          RefFilterVisibleFrom(expandSpansFrom(spans, 0), ExpandSpanOrder(spans, spanOrder), 0)
  decreases |spanOrder|
{
  ValidSpanTreeExpandsValid(spans);
  ExpandSpanOrderInBounds(spans, spanOrder);
  var nodes := expandSpansFrom(spans, 0);
  if |spanOrder| == 0 {
    return;
  }
  var sIdx := spanOrder[0];
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, sIdx + 1, |spans|);
  var head := ExpandSpanIndices(SpanPrefixLen(spans, sIdx), spans[sIdx].len);
  var tail := ExpandSpanOrder(spans, spanOrder[1..]);
  ExpandSpanOrderInBounds(spans, spanOrder[1..]);
  RefFilterVisibleUniformSpan(spans, nodes, sIdx, 0);
  RefFilterVisibleConcat(nodes, head, tail);
  ExpandFilterVisibleEq(spans, spanOrder[1..]);
  FilterVisibleSpansShift(spans, spanOrder, 1);
  if !spans[sIdx].deleted {
    assert filterVisibleSpansFrom(spans, spanOrder, 0) == [sIdx] + filterVisibleSpansFrom(spans, spanOrder[1..], 0);
    ExpandSpanOrderConcat(spans, [sIdx], filterVisibleSpansFrom(spans, spanOrder[1..], 0));
    assert ExpandSpanOrder(spans, [sIdx]) == head;
  }
}

lemma RefRenderFromOrderConcatTail(nodes: seq<FugueNode>, a: seq<int>, b: seq<int>, j: int)
  requires RefIsValidTree(nodes)
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |nodes|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |nodes|
  requires 0 <= j <= |b|
  ensures RefRenderFromOrder(nodes, a + b, |a| + j) == RefRenderFromOrder(nodes, b, j)
  decreases |b| - j
{
  if j < |b| {
    assert (a + b)[|a| + j] == b[j];
    RefRenderFromOrderConcatTail(nodes, a, b, j + 1);
  }
}

lemma RefRenderFromOrderConcatFrom(nodes: seq<FugueNode>, a: seq<int>, b: seq<int>, i: int)
  requires RefIsValidTree(nodes)
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |nodes|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |nodes|
  requires 0 <= i <= |a|
  ensures RefRenderFromOrder(nodes, a + b, i) == RefRenderFromOrder(nodes, a, i) + RefRenderFromOrder(nodes, b, 0)
  decreases |a| - i
{
  if i == |a| {
    RefRenderFromOrderConcatTail(nodes, a, b, 0);
  } else {
    assert (a + b)[i] == a[i];
    RefRenderFromOrderConcatFrom(nodes, a, b, i + 1);
  }
}

lemma RefRenderFromOrderShift(nodes: seq<FugueNode>, vis: seq<int>, idx: int)
  requires RefIsValidTree(nodes)
  requires forall k :: 0 <= k < |vis| ==> 0 <= vis[k] < |nodes|
  requires 0 <= idx <= |vis|
  ensures RefRenderFromOrder(nodes, vis, idx) == RefRenderFromOrder(nodes, vis[idx..], 0)
{
  assert vis == vis[..idx] + vis[idx..];
  RefRenderFromOrderConcatTail(nodes, vis[..idx], vis[idx..], 0);
}

lemma RefRenderFromOrderConcat(nodes: seq<FugueNode>, a: seq<int>, b: seq<int>)
  requires RefIsValidTree(nodes)
  requires forall k :: 0 <= k < |a| ==> 0 <= a[k] < |nodes|
  requires forall k :: 0 <= k < |b| ==> 0 <= b[k] < |nodes|
  ensures RefRenderFromOrder(nodes, a + b, 0) == RefRenderFromOrder(nodes, a, 0) + RefRenderFromOrder(nodes, b, 0)
{
  RefRenderFromOrderConcatFrom(nodes, a, b, 0);
}

lemma JoinSpanValuesEqRefRender(spans: seq<SpanNode>, nodes: seq<FugueNode>, sIdx: int, k: int)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires 0 <= sIdx < |spans| && 0 <= k <= spans[sIdx].len
  ensures var idxs := ExpandSpanIndices(SpanPrefixLen(spans, sIdx) + k, spans[sIdx].len - k);
    (forall m :: 0 <= m < |idxs| ==> 0 <= idxs[m] < |nodes|) &&
    joinSpanValuesFrom(spans[sIdx].values, k) == RefRenderFromOrder(nodes, idxs, 0)
  decreases spans[sIdx].len - k
{
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, sIdx + 1, |spans|);
  var base := SpanPrefixLen(spans, sIdx);
  var idxs := ExpandSpanIndices(base + k, spans[sIdx].len - k);
  if k < spans[sIdx].len {
    ExpandSpansLookup(spans, sIdx, k);
    JoinSpanValuesEqRefRender(spans, nodes, sIdx, k + 1);
    assert idxs[0] == base + k;
    assert idxs[1..] == ExpandSpanIndices(base + k + 1, spans[sIdx].len - (k + 1));
    RefRenderFromOrderShift(nodes, idxs, 1);
  }
}

lemma RenderFromVisibleSpansShift(spans: seq<SpanNode>, visSpans: seq<int>, idx: int)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |visSpans| ==> 0 <= visSpans[k] < |spans|
  requires 0 <= idx <= |visSpans|
  ensures renderFromVisibleSpansSpec(spans, visSpans, idx) == renderFromVisibleSpansSpec(spans, visSpans[idx..], 0)
  decreases |visSpans| - idx
{
  if idx < |visSpans| {
    assert visSpans[idx..][0] == visSpans[idx];
    assert visSpans[idx..][1..] == visSpans[idx + 1..];
    RenderFromVisibleSpansShift(spans, visSpans, idx + 1);
    RenderFromVisibleSpansShift(spans, visSpans[idx..], 1);
  }
}

lemma RenderFromVisibleSpansRefines(spans: seq<SpanNode>, visSpans: seq<int>)
  requires isSpanTreeValidSpec(spans)
  requires forall k :: 0 <= k < |visSpans| ==> 0 <= visSpans[k] < |spans|
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures forall k :: 0 <= k < |ExpandSpanOrder(spans, visSpans)| ==> 0 <= ExpandSpanOrder(spans, visSpans)[k] < |expandSpansFrom(spans, 0)|
  ensures renderFromVisibleSpansSpec(spans, visSpans, 0) ==
          RefRenderFromOrder(expandSpansFrom(spans, 0), ExpandSpanOrder(spans, visSpans), 0)
  decreases |visSpans|
{
  ValidSpanTreeExpandsValid(spans);
  ExpandSpanOrderInBounds(spans, visSpans);
  var nodes := expandSpansFrom(spans, 0);
  if |visSpans| == 0 {
    return;
  }
  var sIdx := visSpans[0];
  var head := ExpandSpanIndices(SpanPrefixLen(spans, sIdx), spans[sIdx].len);
  var tail := ExpandSpanOrder(spans, visSpans[1..]);
  ExpandSpanOrderInBounds(spans, visSpans[1..]);
  JoinSpanValuesEqRefRender(spans, nodes, sIdx, 0);
  RefRenderFromOrderConcat(nodes, head, tail);
  RenderFromVisibleSpansRefines(spans, visSpans[1..]);
  RenderFromVisibleSpansShift(spans, visSpans, 1);
}

lemma RenderSpanTextSpecRefines(spans: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures renderFromVisibleSpansSpec(spans, filterVisibleSpansFrom(spans, traverseSpansSpec(spans), 0), 0) ==
          RefRenderText(expandSpansFrom(spans, 0))
{
  TraverseSpansSpecRefines(spans);
  ExpandFilterVisibleEq(spans, traverseSpansSpec(spans));
  RenderFromVisibleSpansRefines(spans, filterVisibleSpansFrom(spans, traverseSpansSpec(spans), 0));
}

// ── Leftmost Descendant & `planInsertSpan` Refinement ───────────────────────

lemma LeftmostSpanDescendantFuelRefines(spans: seq<SpanNode>, nodes: seq<FugueNode>, idx: int, sf: int, nf: int)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires 0 <= idx < |spans| && SpanPrefixLen(spans, idx) < |nodes|
  requires sf >= 0 && nf >= 0
  requires sf >= |spans| - SpanDepthFast(spans, idx)
  requires nf >= |nodes| - RefNodeDepth(nodes, SpanPrefixLen(spans, idx))
  ensures SpanPrefixLen(spans, leftmostSpanDescendantSpec(spans, idx, sf)) ==
          RefLeftmostDescendant(nodes, SpanPrefixLen(spans, idx), nf)
  decreases |spans| - SpanDepthFast(spans, idx)
{
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, idx + 1, |spans|);
  SpanDepthBounded(spans, idx);
  var base := SpanPrefixLen(spans, idx);
  RefNodeDepthBounded(nodes, base);
  assert sf >= 1 && nf >= 1;
  ExpandLeftChildrenAtStart(spans, idx);
  var sLefts := collectSpanSideChildren(spans, idx, Side.left);
  var nLefts := RefCollectSideChildren(nodes, nodes[base].id, Side.left);
  if |sLefts| == 0 {
    assert |nLefts| == 0;
  } else {
    var c := sLefts[0];
    assert nLefts[0] == SpanPrefixLen(spans, c);
    SpanPrefixLenMono(spans, c + 1, |spans|);
    SpanFrameFuelChild(spans, idx, c);
    ExpandSpansLookup(spans, c, 0);
    ExpandSpansLookup(spans, idx, 0);
    assert isCanonicalAttachment(spans, c);
    FindSpanContainingChar(spans, spans[c].parent, 0);
    assert findSpanContainingSpec(spans, spans[c].parent, 0) == idx;
    RefFrameFuelChild(nodes, base, SpanPrefixLen(spans, c));
    LeftmostSpanDescendantFuelRefines(spans, nodes, c, sf - 1, nf - 1);
  }
}

lemma PlanInsertRootNoRightRefines(spans: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  requires |collectSpanSideChildren(spans, 0, Side.right)| == 0
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures InsertPlan(spans[0].id, Side.right) == RefPlanInsert(expandSpansFrom(spans, 0), 0)
{
  ValidSpanTreeExpandsValid(spans);
  ExpandRightChildrenAtEnd(spans, 0);
  ExpandSpansLookup(spans, 0, 0);
}

lemma PlanInsertRootHasRightRefines(spans: seq<SpanNode>, ro0: int)
  requires isSpanTreeValidSpec(spans)
  requires |collectSpanSideChildren(spans, 0, Side.right)| > 0
  requires ro0 == leftmostSpanDescendantSpec(spans, collectSpanSideChildren(spans, 0, Side.right)[0], |spans|)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures InsertPlan(spans[ro0].id, Side.left) == RefPlanInsert(expandSpansFrom(spans, 0), 0)
{
  ValidSpanTreeExpandsValid(spans);
  ExpandSpansFromLen(spans, 0);
  var nodes := expandSpansFrom(spans, 0);
  ExpandRightChildrenAtEnd(spans, 0);
  ExpandSpansLookup(spans, 0, 0);
  var r0 := collectSpanSideChildren(spans, 0, Side.right)[0];
  SpanPrefixLenMono(spans, r0 + 1, |spans|);
  LeftmostSpanDescendantFuelRefines(spans, nodes, r0, |spans|, |nodes|);
  ExpandSpansLookup(spans, ro0, 0);
}

lemma PlanInsertInteriorRefines(spans: seq<SpanNode>, visSpans: seq<int>, visIdx: int, leftSpanIdx: int, off: int)
  requires isSpanTreeValidSpec(spans)
  requires visSpans == filterVisibleSpansFrom(spans, traverseSpansSpec(spans), 0)
  requires 1 <= visIdx <= spanVisibleCountFrom(spans, visSpans, 0)
  requires 0 <= leftSpanIdx < |spans| && 0 <= off < spans[leftSpanIdx].len - 1
  requires visIdx - 1 < |ExpandSpanOrder(spans, visSpans)|
  requires ExpandSpanOrder(spans, visSpans)[visIdx - 1] == SpanPrefixLen(spans, leftSpanIdx) + off
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures visIdx <= |RefVisibleOrder(expandSpansFrom(spans, 0))|
  ensures InsertPlan(FugueId(spans[leftSpanIdx].id.replica, spans[leftSpanIdx].id.counter + off + 1), Side.left) ==
          RefPlanInsert(expandSpansFrom(spans, 0), visIdx)
{
  ValidSpanTreeExpandsValid(spans);
  TraverseSpansSpecRefines(spans);
  ExpandFilterVisibleEq(spans, traverseSpansSpec(spans));
  ExpandSpanOrderLen(spans, visSpans);
  var nodes := expandSpansFrom(spans, 0);
  ExpandRightChildrenInterior(spans, leftSpanIdx, off);
  ExpandLeftChildrenInterior(spans, leftSpanIdx, off + 1);
  ExpandSpansLookup(spans, leftSpanIdx, off + 1);
}

lemma PlanInsertSpanEndNoRightRefines(spans: seq<SpanNode>, visSpans: seq<int>, visIdx: int, leftSpanIdx: int)
  requires isSpanTreeValidSpec(spans)
  requires visSpans == filterVisibleSpansFrom(spans, traverseSpansSpec(spans), 0)
  requires 1 <= visIdx <= spanVisibleCountFrom(spans, visSpans, 0)
  requires 0 <= leftSpanIdx < |spans|
  requires |collectSpanSideChildren(spans, leftSpanIdx, Side.right)| == 0
  requires visIdx - 1 < |ExpandSpanOrder(spans, visSpans)|
  requires ExpandSpanOrder(spans, visSpans)[visIdx - 1] == SpanPrefixLen(spans, leftSpanIdx) + (spans[leftSpanIdx].len - 1)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures visIdx <= |RefVisibleOrder(expandSpansFrom(spans, 0))|
  ensures InsertPlan(FugueId(spans[leftSpanIdx].id.replica, spans[leftSpanIdx].id.counter + (spans[leftSpanIdx].len - 1)), Side.right) ==
          RefPlanInsert(expandSpansFrom(spans, 0), visIdx)
{
  ValidSpanTreeExpandsValid(spans);
  TraverseSpansSpecRefines(spans);
  ExpandFilterVisibleEq(spans, traverseSpansSpec(spans));
  ExpandSpanOrderLen(spans, visSpans);
  ExpandRightChildrenAtEnd(spans, leftSpanIdx);
  ExpandSpansLookup(spans, leftSpanIdx, spans[leftSpanIdx].len - 1);
}

lemma PlanInsertSpanEndHasRightRefines(spans: seq<SpanNode>, visSpans: seq<int>, visIdx: int, leftSpanIdx: int, ro: int)
  requires isSpanTreeValidSpec(spans)
  requires visSpans == filterVisibleSpansFrom(spans, traverseSpansSpec(spans), 0)
  requires 1 <= visIdx <= spanVisibleCountFrom(spans, visSpans, 0)
  requires 0 <= leftSpanIdx < |spans|
  requires |collectSpanSideChildren(spans, leftSpanIdx, Side.right)| > 0
  requires ro == leftmostSpanDescendantSpec(spans, collectSpanSideChildren(spans, leftSpanIdx, Side.right)[0], |spans|)
  requires visIdx - 1 < |ExpandSpanOrder(spans, visSpans)|
  requires ExpandSpanOrder(spans, visSpans)[visIdx - 1] == SpanPrefixLen(spans, leftSpanIdx) + (spans[leftSpanIdx].len - 1)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures visIdx <= |RefVisibleOrder(expandSpansFrom(spans, 0))|
  ensures InsertPlan(spans[ro].id, Side.left) == RefPlanInsert(expandSpansFrom(spans, 0), visIdx)
{
  ValidSpanTreeExpandsValid(spans);
  TraverseSpansSpecRefines(spans);
  ExpandFilterVisibleEq(spans, traverseSpansSpec(spans));
  ExpandSpanOrderLen(spans, visSpans);
  var nodes := expandSpansFrom(spans, 0);
  ExpandRightChildrenAtEnd(spans, leftSpanIdx);
  var r0 := collectSpanSideChildren(spans, leftSpanIdx, Side.right)[0];
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, r0 + 1, |spans|);
  LeftmostSpanDescendantFuelRefines(spans, nodes, r0, |spans|, |nodes|);
  ExpandSpansLookup(spans, ro, 0);
}

// ── Anchor Resolution Span Step Lemmas ──────────────────────────────────────

lemma RefCountVisibleBeforeShift(nodes: seq<FugueNode>, order: seq<int>, target: FugueId, bias: AnchorBias, idx: int)
  requires RefIsValidTree(nodes)
  requires forall k :: 0 <= k < |order| ==> 0 <= order[k] < |nodes|
  requires 0 <= idx <= |order|
  ensures RefCountVisibleBefore(nodes, order, target, bias, idx) == RefCountVisibleBefore(nodes, order[idx..], target, bias, 0)
  decreases |order| - idx
{
  if idx < |order| {
    assert order[idx..][0] == order[idx];
    assert order[idx..][1..] == order[idx + 1..];
    RefCountVisibleBeforeShift(nodes, order, target, bias, idx + 1);
    RefCountVisibleBeforeShift(nodes, order[idx..], target, bias, 1);
  }
}

lemma RefCountVisibleBeforeHitSpanFrom(
  spans: seq<SpanNode>, nodes: seq<FugueNode>, sIdx: int, k: int, rest: seq<int>, anchorId: FugueId, bias: AnchorBias
)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires 0 <= sIdx < |spans| && idInSpanNode(spans[sIdx], anchorId)
  requires var off := anchorId.counter - spans[sIdx].id.counter; 0 <= k <= off
  requires forall m :: 0 <= m < |rest| ==> 0 <= rest[m] < |nodes|
  ensures var idxs := ExpandSpanIndices(SpanPrefixLen(spans, sIdx) + k, spans[sIdx].len - k) + rest;
    var off := anchorId.counter - spans[sIdx].id.counter;
    (forall m :: 0 <= m < |idxs| ==> 0 <= idxs[m] < |nodes|) &&
    RefCountVisibleBefore(nodes, idxs, anchorId, bias, 0) ==
      (if spans[sIdx].deleted then 0 else if bias.right? then (off - k) + 1 else (off - k))
  decreases (anchorId.counter - spans[sIdx].id.counter) - k
{
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, sIdx + 1, |spans|);
  var base := SpanPrefixLen(spans, sIdx);
  var off := anchorId.counter - spans[sIdx].id.counter;
  var head := ExpandSpanIndices(base + k, spans[sIdx].len - k);
  var idxs := head + rest;
  ExpandSpansLookup(spans, sIdx, k);
  assert idxs[0] == base + k;
  if k == off {
    assert rleIdEq(nodes[base + k].id, anchorId);
  } else {
    assert !rleIdEq(nodes[base + k].id, anchorId);
    assert idxs[1..] == ExpandSpanIndices(base + k + 1, spans[sIdx].len - (k + 1)) + rest;
    RefCountVisibleBeforeShift(nodes, idxs, anchorId, bias, 1);
    RefCountVisibleBeforeHitSpanFrom(spans, nodes, sIdx, k + 1, rest, anchorId, bias);
  }
}

lemma RefCountVisibleBeforeHitSpan(
  spans: seq<SpanNode>, nodes: seq<FugueNode>, sIdx: int, rest: seq<int>, anchorId: FugueId, bias: AnchorBias
)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires 0 <= sIdx < |spans| && idInSpanNode(spans[sIdx], anchorId)
  requires forall m :: 0 <= m < |rest| ==> 0 <= rest[m] < |nodes|
  ensures var idxs := ExpandSpanIndices(SpanPrefixLen(spans, sIdx), spans[sIdx].len) + rest;
    var off := anchorId.counter - spans[sIdx].id.counter;
    (forall m :: 0 <= m < |idxs| ==> 0 <= idxs[m] < |nodes|) &&
    RefCountVisibleBefore(nodes, idxs, anchorId, bias, 0) ==
      (if spans[sIdx].deleted then 0 else if bias.right? then off + 1 else off)
{
  RefCountVisibleBeforeHitSpanFrom(spans, nodes, sIdx, 0, rest, anchorId, bias);
}

lemma RefCountVisibleBeforeMissSpanFrom(
  spans: seq<SpanNode>, nodes: seq<FugueNode>, sIdx: int, k: int, rest: seq<int>, anchorId: FugueId, bias: AnchorBias
)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires 0 <= sIdx < |spans| && !idInSpanNode(spans[sIdx], anchorId)
  requires 0 <= k <= spans[sIdx].len
  requires forall m :: 0 <= m < |rest| ==> 0 <= rest[m] < |nodes|
  ensures var idxs := ExpandSpanIndices(SpanPrefixLen(spans, sIdx) + k, spans[sIdx].len - k) + rest;
    (forall m :: 0 <= m < |idxs| ==> 0 <= idxs[m] < |nodes|) &&
    RefCountVisibleBefore(nodes, idxs, anchorId, bias, 0) ==
      (if spans[sIdx].deleted then 0 else spans[sIdx].len - k) + RefCountVisibleBefore(nodes, rest, anchorId, bias, 0)
  decreases spans[sIdx].len - k
{
  ExpandSpansFromLen(spans, 0);
  SpanPrefixLenMono(spans, sIdx + 1, |spans|);
  var base := SpanPrefixLen(spans, sIdx);
  var head := ExpandSpanIndices(base + k, spans[sIdx].len - k);
  var idxs := head + rest;
  if k == spans[sIdx].len {
    assert head == [];
    assert idxs == rest;
  } else {
    ExpandSpansLookup(spans, sIdx, k);
    assert !rleIdEq(nodes[base + k].id, anchorId);
    assert idxs[0] == base + k;
    assert idxs[1..] == ExpandSpanIndices(base + k + 1, spans[sIdx].len - (k + 1)) + rest;
    RefCountVisibleBeforeShift(nodes, idxs, anchorId, bias, 1);
    RefCountVisibleBeforeMissSpanFrom(spans, nodes, sIdx, k + 1, rest, anchorId, bias);
  }
}

lemma RefCountVisibleBeforeMissSpan(
  spans: seq<SpanNode>, nodes: seq<FugueNode>, sIdx: int, rest: seq<int>, anchorId: FugueId, bias: AnchorBias
)
  requires isSpanTreeValidSpec(spans) && RefIsValidTree(nodes) && nodes == expandSpansFrom(spans, 0)
  requires 0 <= sIdx < |spans| && !idInSpanNode(spans[sIdx], anchorId)
  requires forall m :: 0 <= m < |rest| ==> 0 <= rest[m] < |nodes|
  ensures var idxs := ExpandSpanIndices(SpanPrefixLen(spans, sIdx), spans[sIdx].len) + rest;
    (forall m :: 0 <= m < |idxs| ==> 0 <= idxs[m] < |nodes|) &&
    RefCountVisibleBefore(nodes, idxs, anchorId, bias, 0) ==
      (if spans[sIdx].deleted then 0 else spans[sIdx].len) + RefCountVisibleBefore(nodes, rest, anchorId, bias, 0)
{
  RefCountVisibleBeforeMissSpanFrom(spans, nodes, sIdx, 0, rest, anchorId, bias);
}

// ── Top-Level Named R3 Part 3 Theorems ──────────────────────────────────────

/** Theorem R3.8: Explicit-stack `traverseSpansFast` refines `traverseTree(expandSpans(spans))`. */
method TraverseSpansRefinesCore(spans: seq<SpanNode>) returns (order: seq<int>)
  requires isSpanTreeValidSpec(spans)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures forall k :: 0 <= k < |order| ==> 0 <= order[k] < |spans|
  ensures ExpandSpanOrder(spans, order) == RefTraverseTree(expandSpansFrom(spans, 0))
{
  order := traverseSpansFast(spans);
  TraverseSpansSpecRefines(spans);
}

/** Theorem R3.9: `renderSpanText` produces the exact same text as `renderText(expandSpans(spans))`. */
method RenderSpanTextRefinesCore(spans: seq<SpanNode>) returns (text: string)
  requires isSpanTreeValidSpec(spans)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures text == RefRenderText(expandSpansFrom(spans, 0))
{
  text := renderSpanText(spans);
}

/** Theorem R3.10: `planInsertSpan` (with O(1) interior fast path) refines `planInsert(expandSpans(spans), visIdx)`. */
method PlanInsertSpanRefinesCore(spans: seq<SpanNode>, visIdx: int) returns (plan: InsertPlan)
  requires isSpanTreeValidSpec(spans)
  requires RefIsValidTree(expandSpansFrom(spans, 0)) && 0 <= visIdx <= |RefVisibleOrder(expandSpansFrom(spans, 0))|
  ensures plan == RefPlanInsert(expandSpansFrom(spans, 0), visIdx)
{
  var index := buildSpanChildIndex(spans);
  var order := traverseSpansWithIndex(spans, index);
  var vis := visibleSpanOrder(spans, order);
  TraverseSpansSpecRefines(spans);
  ExpandFilterVisibleEq(spans, order);
  ExpandSpanOrderLen(spans, vis);
  plan := planInsertSpan(spans, index, vis, visIdx);
}

/** Theorem R3.11: `createSpanAnchor` refines `createAnchor(expandSpans(spans), visIdx, bias)`. */
method CreateSpanAnchorRefinesCore(spans: seq<SpanNode>, visIdx: int, bias: AnchorBias) returns (anchor: CursorAnchor)
  requires isSpanTreeValidSpec(spans)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures anchor == RefCreateAnchor(expandSpansFrom(spans, 0), visIdx, bias)
{
  var order := traverseSpansFast(spans);
  var vis := visibleSpanOrder(spans, order);
  TraverseSpansSpecRefines(spans);
  ExpandFilterVisibleEq(spans, order);
  anchor := createSpanAnchor(spans, vis, visIdx, bias);
}

/** Theorem R3.12: `resolveSpanAnchor` refines `resolveAnchor(expandSpans(spans), anchorId, bias)`. */
method ResolveSpanAnchorRefinesCore(spans: seq<SpanNode>, anchorId: FugueId, bias: AnchorBias) returns (offset: int)
  requires isSpanTreeValidSpec(spans)
  ensures RefIsValidTree(expandSpansFrom(spans, 0))
  ensures offset == RefResolveAnchor(expandSpansFrom(spans, 0), anchorId, bias)
{
  var order := traverseSpansFast(spans);
  TraverseSpansSpecRefines(spans);
  offset := resolveSpanAnchor(spans, order, anchorId, bias);
}

// ── R3.1 O(S log S) `buildSpanSideBuckets` & `compactSpans` Helpers ─────────

lemma CollectSpanSideChildrenPrefixLenMono(spans: seq<SpanNode>, p: int, side: Side, a: int, b: int)
  requires isSpanTreeValidSpec(spans) && 0 <= p < |spans| && 1 <= a <= b <= |spans|
  ensures |CollectSpanSideChildrenPrefix(spans, p, side, a)| <= |CollectSpanSideChildrenPrefix(spans, p, side, b)|
  decreases b - a
{
  reveal CollectSpanSideChildrenPrefix();
  if a < b {
    CollectSpanSideChildrenPrefixLenMono(spans, p, side, a, b - 1);
  }
}

ghost function CompactRunLen(spans: seq<SpanNode>, i: int, u: int): int
  requires validSpanShapeAndOrder(spans) && 0 <= i <= u <= |spans|
  decreases u - i
{
  if u == i then 0
  else CompactRunLen(spans, i, u - 1) + spans[u - 1].len
}

ghost function ConcatSpanValues(spans: seq<SpanNode>, i: int, u: int): seq<string>
  requires validSpanShapeAndOrder(spans) && 0 <= i <= u <= |spans|
  decreases u - i
{
  if u == i then []
  else ConcatSpanValues(spans, i, u - 1) + spans[u - 1].values
}

ghost predicate CompactMergeableEdge(spans: seq<SpanNode>, t: int)
  requires isSpanTreeValidSpec(spans) && 1 <= t && t + 1 < |spans|
{
  spans[t + 1].id.replica == spans[t].id.replica &&
  spans[t + 1].deleted == spans[t].deleted &&
  spans[t].id.counter <= RLE_MAX_SAFE_INT - spans[t].len &&
  spans[t].id.counter + spans[t].len == spans[t + 1].id.counter &&
  spans[t + 1].side.right? &&
  spans[t + 1].parent == FugueId(spans[t].id.replica, spans[t].id.counter + (spans[t].len - 1)) &&
  |collectSpanSideChildren(spans, t + 1, Side.left)| == 0 &&
  |collectSpanSideChildren(spans, t, Side.right)| == 1
}

ghost predicate {:opaque} OutNoForbiddenAttach(out: seq<SpanNode>, spans: seq<SpanNode>, i: int)
  requires isSpanTreeValidSpec(spans) && 1 <= i <= |spans|
{
  forall m :: 1 <= m < |out| ==>
    var p := findSpanContainingSpec(spans, out[m].parent, 0);
    p >= 0 &&
    (out[m].side.left? ==> |collectSpanSideChildren(spans, p, Side.left)| > 0) &&
    (out[m].side.right? && i <= p && p + 1 < |spans| &&
     idInSpanNode(spans[p], spans[p + 1].parent) && spans[p + 1].side.right? ==>
     |collectSpanSideChildren(spans, p, Side.right)| > 1)
}

lemma OutNoForbiddenAttachInit(spans: seq<SpanNode>)
  requires isSpanTreeValidSpec(spans)
  ensures OutNoForbiddenAttach([spans[0]], spans, 1)
{
  reveal OutNoForbiddenAttach();
}

lemma OutNoForbiddenAttachPush(out: seq<SpanNode>, spans: seq<SpanNode>, i: int, end: int, item: SpanNode)
  requires isSpanTreeValidSpec(spans) && 1 <= i <= end < |spans|
  requires OutNoForbiddenAttach(out, spans, i)
  requires item.parent == spans[i].parent && item.side == spans[i].side
  ensures OutNoForbiddenAttach(out + [item], spans, end + 1)
{
  reveal OutNoForbiddenAttach();
  assert isCanonicalAttachment(spans, i);
  var p := findSpanContainingSpec(spans, spans[i].parent, 0);
  assert p >= 0 && idInSpanNode(spans[p], spans[i].parent);
  if spans[i].side.left? {
    var m := CollectSpanSideChildrenComplete(spans, p, Side.left, i, 1);
    assert |collectSpanSideChildren(spans, p, Side.left)| > 0;
  } else if end + 1 <= p && p + 1 < |spans| && idInSpanNode(spans[p], spans[p + 1].parent) && spans[p + 1].side.right? {
    var m1 := CollectSpanSideChildrenComplete(spans, p, Side.right, i, 1);
    var m2 := CollectSpanSideChildrenComplete(spans, p, Side.right, p + 1, 1);
    var cs := collectSpanSideChildren(spans, p, Side.right);
    assert cs[m1] == i && cs[m2] == p + 1 && i != p + 1;
    assert m1 != m2;
    assert |cs| > 1;
  }
}

lemma CompactRunSpanProps(spans: seq<SpanNode>, i: int, end: int)
  requires isSpanTreeValidSpec(spans) && 1 <= i <= end < |spans|
  requires forall t :: i <= t < end ==> CompactMergeableEdge(spans, t)
  ensures spans[i].id.replica == spans[end].id.replica
  ensures spans[i].deleted == spans[end].deleted
  ensures spans[i].id.counter + CompactRunLen(spans, i, end + 1) == spans[end].id.counter + spans[end].len
  ensures CompactRunLen(spans, i, end + 1) <= RLE_MAX_SAFE_INT
  ensures |ConcatSpanValues(spans, i, end + 1)| == CompactRunLen(spans, i, end + 1)
  decreases end - i
{
  ValidSpanNodesChar(spans, 0);
  if i == end {
    assert CompactRunLen(spans, i, i + 1) == spans[i].len;
    assert |ConcatSpanValues(spans, i, i + 1)| == |spans[i].values| == spans[i].len;
  } else {
    CompactRunSpanProps(spans, i, end - 1);
    assert CompactMergeableEdge(spans, end - 1);
  }
}

lemma {:fuel validSpanNodesAndOrderFrom, 0, 0} {:fuel allSpansReachRootFrom, 0, 0} {:fuel expandSpansFrom, 0, 0} {:fuel RefIsValidTree, 0, 0} {:fuel RefTraverseSubtree, 0, 0} {:fuel RefTraverseChildren, 0, 0} {:fuel RefFilterVisibleFrom, 0, 0} CompactRunMergeStep(
  spans: seq<SpanNode>, out: seq<SpanNode>, i: int, end: int, k: int
)
  requires isSpanTreeValidSpec(spans) && 1 <= i <= k <= end < |spans|
  requires |out| >= 1 && out[0] == spans[0]
  requires isSpanTreeValidSpec(out + spans[i..])
  requires OutNoForbiddenAttach(out, spans, i)
  requires forall t :: i <= t < end ==> CompactMergeableEdge(spans, t)
  ensures var acc := SpanNode(
      spans[i].id,
      CompactRunLen(spans, i, k + 1),
      spans[i].parent,
      spans[i].side,
      ConcatSpanValues(spans, i, k + 1),
      spans[i].deleted
    );
    var cur := (out + [acc]) + spans[k + 1..];
    isSpanTreeValidSpec(cur) &&
    expandSpansFrom(cur, 0) == expandSpansFrom(out + spans[i..], 0)
  decreases k - i
{
  if k == i {
    assert CompactRunLen(spans, i, i + 1) == spans[i].len;
    assert ConcatSpanValues(spans, i, i + 1) == spans[i].values;
    var acc := SpanNode(spans[i].id, CompactRunLen(spans, i, i + 1), spans[i].parent, spans[i].side, ConcatSpanValues(spans, i, i + 1), spans[i].deleted);
    assert acc == spans[i];
    assert (out + [acc]) + spans[i + 1..] == out + spans[i..];
    return;
  }
  CompactRunMergeStep(spans, out, i, end, k - 1);
  CompactRunSpanProps(spans, i, k - 1);
  CompactRunSpanProps(spans, i, k);
  assert CompactMergeableEdge(spans, k - 1);

  var accPrev := SpanNode(
    spans[i].id,
    CompactRunLen(spans, i, k),
    spans[i].parent,
    spans[i].side,
    ConcatSpanValues(spans, i, k),
    spans[i].deleted
  );
  var prevCur := (out + [accPrev]) + spans[k..];
  var idx := |out|;
  assert prevCur[idx] == accPrev;
  assert prevCur[idx + 1] == spans[k];

  // Show noInteriorAttachFrom(prevCur, idx, 1)
  assert {:split_here} true;
  var aEndCounter := accPrev.id.counter + (accPrev.len - 1);
  assert aEndCounter == spans[k - 1].id.counter + (spans[k - 1].len - 1);
  reveal OutNoForbiddenAttach();
  forall m | 1 <= m < |prevCur|
    ensures !(prevCur[m].side.left? && rleIdEq(prevCur[m].parent, spans[k].id)) &&
            !(m != idx + 1 && prevCur[m].side.right? && prevCur[m].parent.replica == accPrev.id.replica && prevCur[m].parent.counter == aEndCounter)
  {
    if m < idx {
      assert prevCur[m] == out[m];
      if out[m].side.left? && rleIdEq(out[m].parent, spans[k].id) {
        FindSpanContainingChar(spans, out[m].parent, 0);
        assert idInSpanNode(spans[k], out[m].parent);
        assert findSpanContainingSpec(spans, out[m].parent, 0) == k;
        assert false;
      }
      if out[m].side.right? && out[m].parent.replica == accPrev.id.replica && out[m].parent.counter == aEndCounter {
        FindSpanContainingChar(spans, out[m].parent, 0);
        assert idInSpanNode(spans[k - 1], out[m].parent);
        assert findSpanContainingSpec(spans, out[m].parent, 0) == k - 1;
        assert idInSpanNode(spans[k - 1], spans[k].parent);
        assert false;
      }
    } else if m == idx {
      assert prevCur[m].parent == spans[i].parent && prevCur[m].side == spans[i].side;
      if spans[i].side.left? && rleIdEq(spans[i].parent, spans[k].id) {
        var cIdx := CollectSpanSideChildrenComplete(spans, k, Side.left, i, 1);
        assert false;
      }
      if spans[i].side.right? && spans[i].parent.replica == accPrev.id.replica && spans[i].parent.counter == aEndCounter {
        assert idInSpanNode(spans[k - 1], spans[i].parent);
        var m1 := CollectSpanSideChildrenComplete(spans, k - 1, Side.right, i, 1);
        var m2 := CollectSpanSideChildrenComplete(spans, k - 1, Side.right, k, 1);
        var cs := collectSpanSideChildren(spans, k - 1, Side.right);
        assert cs[m1] == i && cs[m2] == k && i != k && m1 != m2;
        assert false;
      }
    } else if m > idx + 1 {
      var orig := k + (m - (idx + 1));
      assert prevCur[m] == spans[orig] && orig > k;
      if spans[orig].side.left? && rleIdEq(spans[orig].parent, spans[k].id) {
        var cIdx := CollectSpanSideChildrenComplete(spans, k, Side.left, orig, 1);
        assert false;
      }
      if spans[orig].side.right? && spans[orig].parent.replica == accPrev.id.replica && spans[orig].parent.counter == aEndCounter {
        assert idInSpanNode(spans[k - 1], spans[orig].parent);
        var m1 := CollectSpanSideChildrenComplete(spans, k - 1, Side.right, orig, 1);
        var m2 := CollectSpanSideChildrenComplete(spans, k - 1, Side.right, k, 1);
        var cs := collectSpanSideChildren(spans, k - 1, Side.right);
        assert cs[m1] == orig && cs[m2] == k && orig != k && m1 != m2;
        assert false;
      }
    }
  }
  NoInteriorAttachChar(prevCur, idx, 1);
  assert {:split_here} true;
  var merged := SpanNode(
    accPrev.id,
    accPrev.len + spans[k].len,
    accPrev.parent,
    accPrev.side,
    accPrev.values + spans[k].values,
    accPrev.deleted
  );
  assert canCoalesceSpanAtSpec(prevCur, idx, RLE_MAX_SAFE_INT);
  var nextCur := (prevCur[0..idx] + [merged]) + prevCur[idx + 2..];
  CoalesceSpanAtProof(prevCur, idx, RLE_MAX_SAFE_INT, nextCur);
  assert prevCur[0..idx] == out;
  assert prevCur[idx + 2..] == spans[k + 1..];
  assert nextCur == (out + [merged]) + spans[k + 1..];
}

lemma CompactRunMergeProof(spans: seq<SpanNode>, out: seq<SpanNode>, i: int, end: int, merged: SpanNode)
  requires isSpanTreeValidSpec(spans) && 1 <= i <= end < |spans|
  requires |out| >= 1 && out[0] == spans[0]
  requires isSpanTreeValidSpec(out + spans[i..])
  requires OutNoForbiddenAttach(out, spans, i)
  requires forall t :: i <= t < end ==> CompactMergeableEdge(spans, t)
  requires merged == SpanNode(
    FugueId(spans[i].id.replica, spans[i].id.counter),
    CompactRunLen(spans, i, end + 1),
    FugueId(spans[i].parent.replica, spans[i].parent.counter),
    spans[i].side,
    ConcatSpanValues(spans, i, end + 1),
    spans[i].deleted
  )
  ensures isSpanTreeValidSpec((out + [merged]) + spans[end + 1..])
  ensures expandSpansFrom((out + [merged]) + spans[end + 1..], 0) == expandSpansFrom(out + spans[i..], 0)
{
  CompactRunMergeStep(spans, out, i, end, end);
}
