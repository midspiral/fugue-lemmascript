// ═══════════════════════════════════════════════════════════════════════════
// Formal Operation-Log Compression & Interval Membership Proofs (R1, Zero Axioms)
// Verified directly alongside `src/fugue_log.dfy`.
//
// Proves:
//   1. `IsIdInIdSpansExact`          — O(log S) binary search over sorted disjoint `IdSpan[]`
//   2. `PackSortedIdsMembershipExact` — `packSortedIdsToSpans` preserves exact ID membership
//   3. `UnpackOpExact` & `UnpackLogExact` — stack-safe iterative unpacking equals recursive spec
//   4. `PackedLogLogicalLenExact`    — logical op count equals `|unpackLogSpec(log, 0)|`
//   5. `AppendPackedOpRefinesConcat` — bounded incremental append equals `unpackLog(log) + [op]`
//   6. `UnpackPackRoundTrip`         — `unpackLog(packLog(ops, maxRunLen)) == ops` (inserts +
//                                      ascending AND descending delete runs, overflow-safe)
//   7. `CompactPackedLogPreservesUnpack` — re-compacting preserves exact unpacked ops
// ═══════════════════════════════════════════════════════════════════════════

lemma ValidSortedIdSpansChar(spans: seq<IdSpan>, idx: int)
  requires 0 <= idx <= |spans|
  ensures validSortedIdSpansFrom(spans, idx) <==>
    (forall k :: idx <= k < |spans| ==> isValidIdSpan(spans[k])) &&
    (forall a, b :: idx <= a < b < |spans| ==> isValidIdSpan(spans[a]) && isValidIdSpan(spans[b]) && idSpanLess(spans[a], spans[b]))
  decreases |spans| - idx
{
  if idx < |spans| {
    ValidSortedIdSpansChar(spans, idx + 1);
    if validSortedIdSpansFrom(spans, idx) {
      forall a, b | idx <= a < b < |spans|
        ensures isValidIdSpan(spans[a]) && isValidIdSpan(spans[b]) && idSpanLess(spans[a], spans[b])
      {
        if a == idx && b > idx + 1 {
          assert idSpanLess(spans[idx], spans[idx + 1]);
          assert idSpanLess(spans[idx + 1], spans[b]);
        }
      }
    }
  }
}

lemma IdInSpansLinearChar(spans: seq<IdSpan>, target: FugueId, idx: int)
  requires 0 <= idx <= |spans|
  ensures idInSpansLinearFrom(spans, target, idx) <==>
    exists k :: idx <= k < |spans| && idInSpan(spans[k], target)
  decreases |spans| - idx
{
  if idx < |spans| {
    IdInSpansLinearChar(spans, target, idx + 1);
  }
}

lemma ValidSortedIdsChar(ids: seq<FugueId>, idx: int)
  requires 0 <= idx <= |ids|
  ensures validSortedIdsFrom(ids, idx) <==>
    (forall k :: idx <= k < |ids| ==> isSafePositiveId(ids[k])) &&
    (forall a, b :: idx <= a < b < |ids| ==> fugueIdLess(ids[a], ids[b]))
  decreases |ids| - idx
{
  if idx < |ids| {
    ValidSortedIdsChar(ids, idx + 1);
    if validSortedIdsFrom(ids, idx) {
      forall a, b | idx <= a < b < |ids|
        ensures fugueIdLess(ids[a], ids[b])
      {
        if a == idx && b > idx + 1 {
          assert fugueIdLess(ids[idx], ids[idx + 1]);
          assert fugueIdLess(ids[idx + 1], ids[b]);
        }
      }
    }
  }
}

lemma IdInIdsLinearChar(ids: seq<FugueId>, target: FugueId, idx: int)
  requires 0 <= idx <= |ids|
  ensures idInIdsLinearFrom(ids, target, idx) <==>
    exists k :: idx <= k < |ids| && fugueIdEq(ids[k], target)
  decreases |ids| - idx
{
  if idx < |ids| {
    IdInIdsLinearChar(ids, target, idx + 1);
  }
}

lemma AppendValidIdSpan(spans: seq<IdSpan>, sp: IdSpan)
  requires isValidSortedIdSpansSpec(spans)
  requires isValidIdSpan(sp)
  requires |spans| > 0 ==> idSpanLess(spans[|spans| - 1], sp)
  ensures isValidSortedIdSpansSpec(spans + [sp])
  ensures forall x: FugueId ::
    idInSpansLinearFrom(spans + [sp], x, 0) <==>
      (idInSpansLinearFrom(spans, x, 0) || idInSpan(sp, x))
{
  ValidSortedIdSpansChar(spans, 0);
  var res := spans + [sp];
  forall a, b | 0 <= a < b < |res|
    ensures isValidIdSpan(res[a]) && isValidIdSpan(res[b]) && idSpanLess(res[a], res[b])
  {
    if b == |spans| {
      if a < |spans| - 1 {
        assert idSpanLess(spans[a], spans[|spans| - 1]);
        assert idSpanLess(spans[|spans| - 1], sp);
      }
    }
  }
  ValidSortedIdSpansChar(res, 0);
  forall x: FugueId
    ensures idInSpansLinearFrom(res, x, 0) <==> (idInSpansLinearFrom(spans, x, 0) || idInSpan(sp, x))
  {
    IdInSpansLinearChar(spans, x, 0);
    IdInSpansLinearChar(res, x, 0);
    if idInSpansLinearFrom(res, x, 0) {
      var k :| 0 <= k < |res| && idInSpan(res[k], x);
      if k < |spans| {
        assert idInSpan(spans[k], x);
      } else {
        assert idInSpan(sp, x);
      }
    }
    if idInSpansLinearFrom(spans, x, 0) {
      var k :| 0 <= k < |spans| && idInSpan(spans[k], x);
      assert res[k] == spans[k];
    }
    if idInSpan(sp, x) {
      assert res[|spans|] == sp;
    }
  }
}

lemma AllValidPackedOpsChar(log: seq<PackedOp>, idx: int)
  requires 0 <= idx <= |log|
  ensures allValidPackedOpsFrom(log, idx) <==>
    forall k :: idx <= k < |log| ==> isValidPackedOp(log[k])
  decreases |log| - idx
{
  if idx < |log| {
    AllValidPackedOpsChar(log, idx + 1);
  }
}

lemma AllSafeFugueOpsChar(ops: seq<FugueOp>, idx: int)
  requires 0 <= idx <= |ops|
  ensures allSafeFugueOpsFrom(ops, idx) <==>
    forall k :: idx <= k < |ops| ==> isSafeFugueOp(ops[k])
  decreases |ops| - idx
{
  if idx < |ops| {
    AllSafeFugueOpsChar(ops, idx + 1);
  }
}

lemma UnpackOpFromIndex(p: PackedOp, start: int, off: int)
  requires isValidPackedOp(p)
  requires 0 <= start <= packedOpLogicalLen(p)
  requires 0 <= off < packedOpLogicalLen(p) - start
  ensures unpackOpFrom(p, start)[off] == unpackOpAt(p, start + off)
  decreases off
{
  if off > 0 {
    UnpackOpFromIndex(p, start + 1, off - 1);
  }
}

lemma UnpackOpFromSplit(p: PackedOp, a: int, b: int)
  requires isValidPackedOp(p)
  requires 0 <= a <= b <= packedOpLogicalLen(p)
  ensures unpackOpFrom(p, a) == unpackOpFrom(p, a)[..b - a] + unpackOpFrom(p, b)
  decreases b - a
{
  if a < b {
    UnpackOpFromSplit(p, a + 1, b);
  }
}

lemma UnpackOpFromPrefixStep(p: PackedOp, k: int)
  requires isValidPackedOp(p)
  requires 0 <= k < packedOpLogicalLen(p)
  ensures unpackOpFrom(p, 0)[..k] + [unpackOpAt(p, k)] == unpackOpFrom(p, 0)[..k + 1]
{
  UnpackOpFromIndex(p, 0, k);
}

lemma UnpackOpFromSafe(p: PackedOp, k: int)
  requires isValidPackedOp(p)
  requires 0 <= k <= packedOpLogicalLen(p)
  ensures allSafeFugueOpsSpec(unpackOpFrom(p, k))
  decreases packedOpLogicalLen(p) - k
{
  var s := unpackOpFrom(p, k);
  forall i | 0 <= i < |s|
    ensures isSafeFugueOp(s[i])
  {
    UnpackOpFromIndex(p, k, i);
    unpackOpAt_ensures(p, k + i);
  }
  AllSafeFugueOpsChar(s, 0);
}

lemma UnpackLogSpecPrefix(log: seq<PackedOp>, i: int)
  requires isValidPackedLogSpec(log)
  requires 0 <= i <= |log|
  requires allValidPackedOpsFrom(log, i)
  ensures isValidPackedLogSpec(log[..i])
  ensures unpackLogSpec(log, 0) == unpackLogSpec(log[..i], 0) + unpackLogSpec(log, i)
{
  AllValidPackedOpsChar(log, 0);
  AllValidPackedOpsChar(log[..i], 0);
  AllValidPackedOpsChar(log[i..], 0);
  UnpackLogSpecConcat(log[..i], log[i..]);
  assert log[..i] + log[i..] == log;
  UnpackLogSpecSlice(log, i);
}

lemma UnpackLogSpecSlice(log: seq<PackedOp>, idx: int)
  requires 0 <= idx <= |log|
  requires allValidPackedOpsFrom(log, idx)
  ensures isValidPackedLogSpec(log[idx..])
  ensures unpackLogSpec(log, idx) == unpackLogSpec(log[idx..], 0)
  decreases |log| - idx
{
  AllValidPackedOpsChar(log, idx);
  AllValidPackedOpsChar(log[idx..], 0);
  if idx < |log| {
    UnpackLogSpecSlice(log, idx + 1);
    assert log[idx..][0] == log[idx];
    assert log[idx..][1..] == log[idx + 1..];
    AllValidPackedOpsChar(log[idx..], 1);
    UnpackLogSpecShift(log[idx..], 1);
  }
}

lemma UnpackLogSpecShift(log: seq<PackedOp>, idx: int)
  requires 0 <= idx <= |log|
  requires allValidPackedOpsFrom(log, idx)
  ensures isValidPackedLogSpec(log[idx..])
  ensures unpackLogSpec(log, idx) == unpackLogSpec(log[idx..], 0)
  decreases |log| - idx
{
  AllValidPackedOpsChar(log, idx);
  AllValidPackedOpsChar(log[idx..], 0);
  if idx < |log| {
    assert log[idx..][0] == log[idx];
    UnpackLogSpecShift(log, idx + 1);
    AllValidPackedOpsChar(log[idx..], 1);
    UnpackLogSpecShift(log[idx..], 1);
    assert log[idx..][1..] == log[idx + 1..];
  }
}

lemma UnpackLogSpecConcat(a: seq<PackedOp>, b: seq<PackedOp>)
  requires isValidPackedLogSpec(a) && isValidPackedLogSpec(b)
  ensures isValidPackedLogSpec(a + b)
  ensures unpackLogSpec(a + b, 0) == unpackLogSpec(a, 0) + unpackLogSpec(b, 0)
  decreases |a|
{
  AllValidPackedOpsChar(a, 0);
  AllValidPackedOpsChar(b, 0);
  AllValidPackedOpsChar(a + b, 0);
  if |a| == 0 {
    assert a + b == b;
  } else {
    var tail := a[1..];
    AllValidPackedOpsChar(tail, 0);
    UnpackLogSpecConcat(tail, b);
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == tail + b;
    AllValidPackedOpsChar(a + b, 1);
    AllValidPackedOpsChar(a, 1);
    UnpackLogSpecShift(a + b, 1);
    UnpackLogSpecShift(a, 1);
  }
}

lemma UnpackLogSpecAppend(log: seq<PackedOp>, p: PackedOp)
  requires isValidPackedLogSpec(log) && isValidPackedOp(p)
  ensures isValidPackedLogSpec(log + [p])
  ensures unpackLogSpec(log + [p], 0) == unpackLogSpec(log, 0) + unpackOpFrom(p, 0)
{
  AllValidPackedOpsChar([p], 0);
  UnpackLogSpecConcat(log, [p]);
  assert unpackLogSpec([p], 0) == unpackOpFrom(p, 0);
}

lemma UnpackLogSpecSafe(log: seq<PackedOp>, idx: int)
  requires 0 <= idx <= |log|
  requires allValidPackedOpsFrom(log, idx)
  ensures allSafeFugueOpsSpec(unpackLogSpec(log, idx))
  decreases |log| - idx
{
  AllValidPackedOpsChar(log, idx);
  if idx == |log| {
    AllSafeFugueOpsChar([], 0);
  } else {
    UnpackOpFromSafe(log[idx], 0);
    UnpackLogSpecSafe(log, idx + 1);
    var a := unpackOpFrom(log[idx], 0);
    var b := unpackLogSpec(log, idx + 1);
    AllSafeFugueOpsChar(a, 0);
    AllSafeFugueOpsChar(b, 0);
    AllSafeFugueOpsChar(a + b, 0);
  }
}

lemma ExtendPackedOpUnpack(prev: PackedOp, op: FugueOp, maxRunLen: int)
  requires isValidPackedOp(prev) && isSafeFugueOp(op) && maxRunLen >= 1
  requires canExtendPackedOp(prev, op, maxRunLen)
  ensures isValidPackedOp(extendPackedOp(prev, op, maxRunLen))
  ensures unpackOpFrom(extendPackedOp(prev, op, maxRunLen), 0) == unpackOpFrom(prev, 0) + [op]
{
  var ext := extendPackedOp(prev, op, maxRunLen);
  var s1 := unpackOpFrom(ext, 0);
  var s2 := unpackOpFrom(prev, 0) + [op];
  assert |s1| == |s2|;
  forall k | 0 <= k < |s1|
    ensures s1[k] == s2[k]
  {
    UnpackOpFromIndex(ext, 0, k);
    if k < packedOpLogicalLen(prev) {
      UnpackOpFromIndex(prev, 0, k);
      assert s1[k] == unpackOpAt(ext, k);
      assert s2[k] == unpackOpAt(prev, k);
      assert s1[k] == s2[k];
    } else {
      assert k == packedOpLogicalLen(prev);
      assert s1[k] == unpackOpAt(ext, k);
      assert s1[k] == op;
    }
  }
}

// ── Top-Level Named R1 Theorems ────────────────────────────────────────────

/** Theorem R1.1: `packLog` followed by `unpackLog` is an exact lossless identity. */
method UnpackPackRoundTrip(ops: seq<FugueOp>, maxRunLen: int)
  requires allSafeFugueOpsSpec(ops) && maxRunLen >= 1
  ensures true
{
  var packed := packLog(ops, maxRunLen);
  var unpacked := unpackLog(packed);
  assert unpacked == ops;
}

/** Theorem R1.2: Bounded incremental append refines exact log concatenation. */
lemma AppendPackedOpRefinesConcat(log: seq<PackedOp>, op: FugueOp, maxCoalesceLen: int)
  requires isValidPackedLogSpec(log) && isSafeFugueOp(op) && maxCoalesceLen >= 1
  ensures isValidPackedLogSpec(appendPackedOp(log, op, maxCoalesceLen))
  ensures unpackLogSpec(appendPackedOp(log, op, maxCoalesceLen), 0) == unpackLogSpec(log, 0) + [op]
{
  appendPackedOp_ensures(log, op, maxCoalesceLen);
}

/** Theorem R1.3: Linear compaction preserves the exact unpacked operation sequence. */
method CompactPackedLogPreservesUnpack(log: seq<PackedOp>, maxRunLen: int)
  requires isValidPackedLogSpec(log) && maxRunLen >= 1
  ensures true
{
  var compacted := compactPackedLog(log, maxRunLen);
  var u1 := unpackLog(compacted);
  var u2 := unpackLog(log);
  assert u1 == u2;
}

/** Theorem R1.4: Logical operation count equals unpacked length (independent of compression). */
method PackedLogLogicalLenExact(log: seq<PackedOp>)
  requires isValidPackedLogSpec(log)
  ensures true
{
  var n := packedLogLogicalLen(log);
  var u := unpackLog(log);
  assert n == |u|;
}

/** Theorem R1.5: `packSortedIdsToSpans` + binary search `isIdInIdSpans` preserve exact membership. */
method PackSortedIdsMembershipExact(ids: seq<FugueId>, x: FugueId)
  requires isValidSortedIdsSpec(ids)
  ensures true
{
  var spans := packSortedIdsToSpans(ids);
  var found := isIdInIdSpans(spans, x);
  assert found == idInIdsLinearFrom(ids, x, 0);
}

/** Theorem R1.6: Iterative stack-safe validators agree identically with their recursive specs. */
method IterativeValidatorsExact(spans: seq<IdSpan>, ids: seq<FugueId>, log: seq<PackedOp>, ops: seq<FugueOp>)
  ensures true
{
  var okSpans := isValidSortedIdSpans(spans);
  assert okSpans == isValidSortedIdSpansSpec(spans);
  var okIds := isValidSortedIds(ids);
  assert okIds == isValidSortedIdsSpec(ids);
  var okLog := isValidPackedLog(log);
  assert okLog == isValidPackedLogSpec(log);
  var okOps := allSafeFugueOps(ops);
  assert okOps == allSafeFugueOpsSpec(ops);
}

// ═══════════════════════════════════════════════════════════════════════════
// Part 4 (R2): Interval DVV & Compressed Causal Delta Proofs
// ═══════════════════════════════════════════════════════════════════════════

lemma ValidDvvEntriesChar(entries: seq<DvvEntry>, idx: int)
  requires 0 <= idx <= |entries|
  ensures validDvvEntriesFrom(entries, idx) <==>
    (forall k :: idx <= k < |entries| ==> isValidDvvEntry(entries[k])) &&
    (forall a, b :: idx <= a < b < |entries| ==> entries[a].replica < entries[b].replica)
  decreases |entries| - idx
{
  if idx < |entries| {
    ValidDvvEntriesChar(entries, idx + 1);
    if validDvvEntriesFrom(entries, idx) {
      forall a, b | idx <= a < b < |entries|
        ensures entries[a].replica < entries[b].replica
      {
        if a == idx && b > idx + 1 {
          assert entries[idx].replica < entries[idx + 1].replica;
          assert entries[idx + 1].replica < entries[b].replica;
        }
      }
    }
  }
}

lemma LookupDvvPrefixChar(entries: seq<DvvEntry>, replica: int, idx: int)
  requires isValidDvvEntriesSpec(entries)
  requires 0 <= idx <= |entries|
  ensures (forall k :: idx <= k < |entries| ==> entries[k].replica != replica) ==>
    lookupDvvPrefixSpec(entries, replica, idx) == 0
  ensures forall k :: idx <= k < |entries| && entries[k].replica == replica ==>
    lookupDvvPrefixSpec(entries, replica, idx) == entries[k].prefix
  decreases |entries| - idx
{
  ValidDvvEntriesChar(entries, 0);
  if idx < |entries| {
    LookupDvvPrefixChar(entries, replica, idx + 1);
    if entries[idx].replica == replica {
      forall k | idx <= k < |entries| && entries[k].replica == replica
        ensures k == idx
      {
        if k > idx {
          assert entries[idx].replica < entries[k].replica;
        }
      }
    }
  }
}

lemma AppendValidDvvEntry(entries: seq<DvvEntry>, e: DvvEntry)
  requires isValidDvvEntriesSpec(entries)
  requires isValidDvvEntry(e)
  requires |entries| > 0 ==> entries[|entries| - 1].replica < e.replica
  ensures isValidDvvEntriesSpec(entries + [e])
  ensures forall r: int ::
    lookupDvvPrefixSpec(entries + [e], r, 0) ==
      (if r == e.replica then e.prefix else lookupDvvPrefixSpec(entries, r, 0))
{
  ValidDvvEntriesChar(entries, 0);
  var res := entries + [e];
  forall a, b | 0 <= a < b < |res|
    ensures res[a].replica < res[b].replica
  {
    if b == |entries| && a < |entries| - 1 {
      assert entries[a].replica < entries[|entries| - 1].replica;
    }
  }
  ValidDvvEntriesChar(res, 0);
  forall r: int
    ensures lookupDvvPrefixSpec(res, r, 0) == (if r == e.replica then e.prefix else lookupDvvPrefixSpec(entries, r, 0))
  {
    LookupDvvPrefixChar(entries, r, 0);
    LookupDvvPrefixChar(res, r, 0);
    if r == e.replica {
      assert res[|entries|].replica == r;
    } else if exists k :: 0 <= k < |entries| && entries[k].replica == r {
      var k :| 0 <= k < |entries| && entries[k].replica == r;
      assert res[k] == entries[k];
    }
  }
}

lemma ValidSafeSortedTreeNodesChar(nodes: seq<FugueNode>, idx: int)
  requires 1 <= idx <= |nodes|
  ensures validSafeSortedTreeNodesFrom(nodes, idx) <==>
    (forall k :: idx <= k < |nodes| ==> isSafePositiveId(nodes[k].id)) &&
    (forall a, b :: idx <= a < b < |nodes| ==> fugueIdLess(nodes[a].id, nodes[b].id))
  decreases |nodes| - idx
{
  if idx < |nodes| {
    ValidSafeSortedTreeNodesChar(nodes, idx + 1);
    if validSafeSortedTreeNodesFrom(nodes, idx) {
      forall a, b | idx <= a < b < |nodes|
        ensures fugueIdLess(nodes[a].id, nodes[b].id)
      {
        if a == idx && b > idx + 1 {
          assert fugueIdLess(nodes[idx].id, nodes[idx + 1].id);
          assert fugueIdLess(nodes[idx + 1].id, nodes[b].id);
        }
      }
    }
  }
}

lemma NodeIdInTreeChar(nodes: seq<FugueNode>, target: FugueId, idx: int)
  requires 0 <= idx <= |nodes|
  ensures nodeIdInTreeFrom(nodes, target, idx) <==>
    exists m :: idx <= m < |nodes| && fugueIdEq(nodes[m].id, target)
  decreases |nodes| - idx
{
  if idx < |nodes| {
    NodeIdInTreeChar(nodes, target, idx + 1);
  }
}

lemma NodeDeletedInTreeChar(nodes: seq<FugueNode>, target: FugueId, idx: int)
  requires 0 <= idx <= |nodes|
  ensures nodeDeletedInTreeFrom(nodes, target, idx) <==>
    exists m :: idx <= m < |nodes| && fugueIdEq(nodes[m].id, target) && nodes[m].deleted
  decreases |nodes| - idx
{
  if idx < |nodes| {
    NodeDeletedInTreeChar(nodes, target, idx + 1);
  }
}

ghost predicate {:opaque} InsertCoverageUpTo(
  nodes: seq<FugueNode>,
  entries: seq<DvvEntry>,
  dots: seq<IdSpan>,
  limit: int
)
  requires 1 <= limit <= |nodes|
{
  forall x: FugueId :: isSafePositiveId(x) ==>
    (((x.counter <= lookupDvvPrefixSpec(entries, x.replica, 0)) || idInSpansLinearFrom(dots, x, 0)) <==>
      (exists m :: 1 <= m < limit && fugueIdEq(nodes[m].id, x)))
}

ghost predicate {:opaque} EntriesTrackedUpTo(
  nodes: seq<FugueNode>,
  entries: seq<DvvEntry>,
  limit: int
)
  requires 1 <= limit <= |nodes|
{
  forall k :: 0 <= k < |entries| ==> exists m :: 1 <= m < limit && nodes[m].id == FugueId(entries[k].replica, 1)
}

ghost predicate {:opaque} DeleteCoverageUpTo(
  nodes: seq<FugueNode>,
  deleted: seq<IdSpan>,
  limit: int
)
  requires 1 <= limit <= |nodes|
{
  forall x: FugueId :: idInSpansLinearFrom(deleted, x, 0) <==>
    (exists m :: 1 <= m < limit && fugueIdEq(nodes[m].id, x) && nodes[m].deleted)
}

lemma ComputeSpanSyncInit(nodes: seq<FugueNode>)
  requires |nodes| >= 1
  ensures InsertCoverageUpTo(nodes, [], [], 1)
  ensures EntriesTrackedUpTo(nodes, [], 1)
  ensures DeleteCoverageUpTo(nodes, [], 1)
{
  reveal InsertCoverageUpTo();
  reveal EntriesTrackedUpTo();
  reveal DeleteCoverageUpTo();
}

lemma ComputeSpanSyncEntryStep(
  nodes: seq<FugueNode>,
  entries: seq<DvvEntry>,
  dots: seq<IdSpan>,
  i: int,
  j: int,
  r: int,
  len: int
)
  requires isSafeSortedTreeNodesSpec(nodes)
  requires 1 <= i < j <= |nodes|
  requires len == j - i && 1 <= len <= MAX_SAFE_INT
  requires r == nodes[i].id.replica && nodes[i].id.counter == 1
  requires forall k :: i <= k < j ==> nodes[k].id == FugueId(r, 1 + (k - i))
  requires isValidDvvEntriesSpec(entries)
  requires EntriesTrackedUpTo(nodes, entries, i)
  requires InsertCoverageUpTo(nodes, entries, dots, i)
  ensures isValidDvvEntriesSpec(entries + [DvvEntry(r, len)])
  ensures EntriesTrackedUpTo(nodes, entries + [DvvEntry(r, len)], j)
  ensures InsertCoverageUpTo(nodes, entries + [DvvEntry(r, len)], dots, j)
{
  reveal EntriesTrackedUpTo();
  reveal InsertCoverageUpTo();
  ValidSafeSortedTreeNodesChar(nodes, 1);
  ValidDvvEntriesChar(entries, 0);
  var e := DvvEntry(r, len);
  if |entries| > 0 {
    var m :| 1 <= m < i && nodes[m].id == FugueId(entries[|entries| - 1].replica, 1);
    assert fugueIdLess(nodes[m].id, nodes[i].id);
  }
  AppendValidDvvEntry(entries, e);
  forall k | 0 <= k < |entries + [e]|
    ensures exists m :: 1 <= m < j && nodes[m].id == FugueId((entries + [e])[k].replica, 1)
  {
    if k < |entries| {
      var m :| 1 <= m < i && nodes[m].id == FugueId(entries[k].replica, 1);
      assert 1 <= m < j && nodes[m].id == FugueId((entries + [e])[k].replica, 1);
    } else {
      assert nodes[i].id == FugueId(r, 1);
    }
  }
  forall x: FugueId | isSafePositiveId(x)
    ensures ((x.counter <= lookupDvvPrefixSpec(entries + [e], x.replica, 0)) || idInSpansLinearFrom(dots, x, 0)) <==>
      (exists m :: 1 <= m < j && fugueIdEq(nodes[m].id, x))
  {
    if x.replica == r {
      LookupDvvPrefixChar(entries, r, 0);
      if exists k :: 0 <= k < |entries| && entries[k].replica == r {
        var k :| 0 <= k < |entries| && entries[k].replica == r;
        var m0 :| 1 <= m0 < i && nodes[m0].id == FugueId(r, 1);
        assert fugueIdLess(nodes[m0].id, nodes[i].id);
        assert false;
      }
      assert lookupDvvPrefixSpec(entries, r, 0) == 0;
      if x.counter <= len {
        var idx := i + (x.counter - 1);
        assert i <= idx < j && nodes[idx].id == x;
      }
      if exists m :: 1 <= m < j && fugueIdEq(nodes[m].id, x) {
        var m :| 1 <= m < j && fugueIdEq(nodes[m].id, x);
        if m >= i {
          assert nodes[m].id == FugueId(r, 1 + (m - i));
          assert x.counter <= len;
        }
      }
    } else {
      if exists m :: 1 <= m < j && fugueIdEq(nodes[m].id, x) {
        var m :| 1 <= m < j && fugueIdEq(nodes[m].id, x);
        assert m < i;
      }
    }
  }
}

lemma ComputeSpanSyncDotStep(
  nodes: seq<FugueNode>,
  entries: seq<DvvEntry>,
  dots: seq<IdSpan>,
  i: int,
  j: int,
  r: int,
  start: int,
  len: int
)
  requires isSafeSortedTreeNodesSpec(nodes)
  requires 1 <= i < j <= |nodes|
  requires len == j - i && 1 <= len <= MAX_SAFE_INT
  requires r == nodes[i].id.replica && start == nodes[i].id.counter
  requires start <= MAX_SAFE_INT - (len - 1)
  requires forall k :: i <= k < j ==> nodes[k].id == FugueId(r, start + (k - i))
  requires isValidSortedIdSpansSpec(dots)
  requires EntriesTrackedUpTo(nodes, entries, i)
  requires |dots| > 0 ==> (i > 1 && isValidIdSpan(dots[|dots| - 1]) &&
    (dots[|dots| - 1].replica < nodes[i - 1].id.replica ||
      (dots[|dots| - 1].replica == nodes[i - 1].id.replica && dots[|dots| - 1].start + (dots[|dots| - 1].len - 1) <= nodes[i - 1].id.counter)))
  requires InsertCoverageUpTo(nodes, entries, dots, i)
  ensures isValidSortedIdSpansSpec(dots + [IdSpan(r, start, len)])
  ensures EntriesTrackedUpTo(nodes, entries, j)
  ensures InsertCoverageUpTo(nodes, entries, dots + [IdSpan(r, start, len)], j)
{
  reveal EntriesTrackedUpTo();
  reveal InsertCoverageUpTo();
  ValidSafeSortedTreeNodesChar(nodes, 1);
  var sp := IdSpan(r, start, len);
  if |dots| > 0 {
    assert fugueIdLess(nodes[i - 1].id, nodes[i].id);
    assert idSpanLess(dots[|dots| - 1], sp);
  }
  AppendValidIdSpan(dots, sp);
  forall x: FugueId | isSafePositiveId(x)
    ensures ((x.counter <= lookupDvvPrefixSpec(entries, x.replica, 0)) || idInSpansLinearFrom(dots + [sp], x, 0)) <==>
      (exists m :: 1 <= m < j && fugueIdEq(nodes[m].id, x))
  {
    if idInSpan(sp, x) {
      var idx := i + (x.counter - start);
      assert i <= idx < j && nodes[idx].id == x;
    }
    if exists m :: 1 <= m < j && fugueIdEq(nodes[m].id, x) {
      var m :| 1 <= m < j && fugueIdEq(nodes[m].id, x);
      if m >= i {
        assert nodes[m].id == FugueId(r, start + (m - i));
        assert idInSpan(sp, x);
      }
    }
  }
}

lemma ComputeSpanSyncDelSkip(nodes: seq<FugueNode>, deleted: seq<IdSpan>, d: int)
  requires 1 <= d < |nodes|
  requires !nodes[d].deleted
  requires DeleteCoverageUpTo(nodes, deleted, d)
  ensures DeleteCoverageUpTo(nodes, deleted, d + 1)
{
  reveal DeleteCoverageUpTo();
}

lemma ComputeSpanSyncDelStep(
  nodes: seq<FugueNode>,
  deleted: seq<IdSpan>,
  d: int,
  j: int,
  r: int,
  start: int,
  len: int
)
  requires isSafeSortedTreeNodesSpec(nodes)
  requires 1 <= d < j <= |nodes|
  requires len == j - d && 1 <= len <= MAX_SAFE_INT
  requires r == nodes[d].id.replica && start == nodes[d].id.counter
  requires start <= MAX_SAFE_INT - (len - 1)
  requires forall k :: d <= k < j ==> nodes[k].id == FugueId(r, start + (k - d)) && nodes[k].deleted
  requires isValidSortedIdSpansSpec(deleted)
  requires |deleted| > 0 ==> (d > 1 && isValidIdSpan(deleted[|deleted| - 1]) &&
    (deleted[|deleted| - 1].replica < nodes[d - 1].id.replica ||
      (deleted[|deleted| - 1].replica == nodes[d - 1].id.replica && deleted[|deleted| - 1].start + (deleted[|deleted| - 1].len - 1) <= nodes[d - 1].id.counter)))
  requires DeleteCoverageUpTo(nodes, deleted, d)
  ensures isValidSortedIdSpansSpec(deleted + [IdSpan(r, start, len)])
  ensures DeleteCoverageUpTo(nodes, deleted + [IdSpan(r, start, len)], j)
{
  reveal DeleteCoverageUpTo();
  ValidSafeSortedTreeNodesChar(nodes, 1);
  var sp := IdSpan(r, start, len);
  if |deleted| > 0 {
    assert fugueIdLess(nodes[d - 1].id, nodes[d].id);
    assert idSpanLess(deleted[|deleted| - 1], sp);
  }
  AppendValidIdSpan(deleted, sp);
  forall x: FugueId
    ensures idInSpansLinearFrom(deleted + [sp], x, 0) <==>
      (exists m :: 1 <= m < j && fugueIdEq(nodes[m].id, x) && nodes[m].deleted)
  {
    if idInSpan(sp, x) {
      var idx := d + (x.counter - start);
      assert d <= idx < j && nodes[idx].id == x && nodes[idx].deleted;
    }
    if exists m :: 1 <= m < j && fugueIdEq(nodes[m].id, x) && nodes[m].deleted {
      var m :| 1 <= m < j && fugueIdEq(nodes[m].id, x) && nodes[m].deleted;
      if m >= d {
        assert nodes[m].id == FugueId(r, start + (m - d));
        assert idInSpan(sp, x);
      }
    }
  }
}

lemma ComputeSpanSyncFinish(
  nodes: seq<FugueNode>,
  entries: seq<DvvEntry>,
  dots: seq<IdSpan>,
  deleted: seq<IdSpan>
)
  requires |nodes| >= 1
  requires InsertCoverageUpTo(nodes, entries, dots, |nodes|)
  requires DeleteCoverageUpTo(nodes, deleted, |nodes|)
  ensures forall op: FugueOp :: (isSafeFugueOp(op) ==>
    (isOpKnownInSpanDvvSpec(VerifiedSpanSyncState(entries, dots, deleted), op) <==>
      (if op.insert? then nodeIdInTreeFrom(nodes, op.id, 1) else nodeDeletedInTreeFrom(nodes, op.target, 1))))
{
  reveal InsertCoverageUpTo();
  reveal DeleteCoverageUpTo();
  forall op: FugueOp | isSafeFugueOp(op)
    ensures isOpKnownInSpanDvvSpec(VerifiedSpanSyncState(entries, dots, deleted), op) <==>
      (if op.insert? then nodeIdInTreeFrom(nodes, op.id, 1) else nodeDeletedInTreeFrom(nodes, op.target, 1))
  {
    match op {
      case insert(oid, _, _, _) =>
        NodeIdInTreeChar(nodes, oid, 1);
      case delete(tid) =>
        NodeDeletedInTreeChar(nodes, tid, 1);
    }
  }
}

lemma FilterUnpackedDeltaShift(ops: seq<FugueOp>, remote: VerifiedSpanSyncState, idx: int)
  requires 0 <= idx <= |ops|
  ensures filterUnpackedDeltaSpec(ops, remote, idx) == filterUnpackedDeltaSpec(ops[idx..], remote, 0)
  decreases |ops| - idx
{
  if idx < |ops| {
    FilterUnpackedDeltaShift(ops, remote, idx + 1);
    assert ops[idx..][0] == ops[idx];
    assert ops[idx..][1..] == ops[idx + 1..];
    FilterUnpackedDeltaShift(ops[idx..], remote, 1);
  }
}

lemma FilterUnpackedDeltaConcat(a: seq<FugueOp>, b: seq<FugueOp>, remote: VerifiedSpanSyncState)
  ensures filterUnpackedDeltaSpec(a + b, remote, 0) ==
    filterUnpackedDeltaSpec(a, remote, 0) + filterUnpackedDeltaSpec(b, remote, 0)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    var tail := a[1..];
    FilterUnpackedDeltaConcat(tail, b, remote);
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == tail + b;
    FilterUnpackedDeltaShift(a + b, remote, 1);
    FilterUnpackedDeltaShift(a, remote, 1);
  }
}

lemma FilterUnpackedDeltaAllKnown(ops: seq<FugueOp>, remote: VerifiedSpanSyncState)
  requires forall k :: 0 <= k < |ops| ==> isOpKnownInSpanDvvSpec(remote, ops[k])
  ensures filterUnpackedDeltaSpec(ops, remote, 0) == []
  decreases |ops|
{
  if |ops| > 0 {
    FilterUnpackedDeltaAllKnown(ops[1..], remote);
    FilterUnpackedDeltaShift(ops, remote, 1);
  }
}

lemma FilterUnpackedDeltaNoneKnown(ops: seq<FugueOp>, remote: VerifiedSpanSyncState)
  requires forall k :: 0 <= k < |ops| ==> !isOpKnownInSpanDvvSpec(remote, ops[k])
  ensures filterUnpackedDeltaSpec(ops, remote, 0) == ops
  decreases |ops|
{
  if |ops| > 0 {
    FilterUnpackedDeltaNoneKnown(ops[1..], remote);
    FilterUnpackedDeltaShift(ops, remote, 1);
  }
}

lemma FilterUnpackedDeltaPrefixStep(ops: seq<FugueOp>, k: int, remote: VerifiedSpanSyncState)
  requires 0 <= k < |ops|
  ensures filterUnpackedDeltaSpec(ops[..k + 1], remote, 0) ==
    filterUnpackedDeltaSpec(ops[..k], remote, 0) +
      (if !isOpKnownInSpanDvvSpec(remote, ops[k]) then [ops[k]] else [])
{
  assert ops[..k + 1] == ops[..k] + [ops[k]];
  FilterUnpackedDeltaConcat(ops[..k], [ops[k]], remote);
}

// ── Top-Level Named R2 Theorems ────────────────────────────────────────────

/** Theorem R2.1: Direct O(N) interval DVV `computeSpanSyncState` matches exact tree & tombstone membership. */
method SpanDvvExactTreeMembership(nodes: seq<FugueNode>, op: FugueOp)
  returns (state: VerifiedSpanSyncState, known: bool)
  requires isSafeSortedTreeNodesSpec(nodes) && isSafeFugueOp(op)
  ensures isValidSpanSyncStateSpec(state)
  ensures known == isOpKnownInSpanDvvSpec(state, op)
  ensures known == (if op.insert? then nodeIdInTreeFrom(nodes, op.id, 1) else nodeDeletedInTreeFrom(nodes, op.target, 1))
{
  state := computeSpanSyncState(nodes);
  known := isOpKnownInSpanDvv(state, op);
}

/** Theorem R2.2: `compressSyncState` preserves exact op membership against flat `VerifiedSyncState`. */
method CompressSyncStateMembershipEquiv(flat: VerifiedSyncState, op: FugueOp)
  returns (spanState: VerifiedSpanSyncState, known: bool)
  requires isValidDvvEntriesSpec(flat.entries) && isValidSortedIdsSpec(flat.dots) && isValidSortedIdsSpec(flat.deleted)
  ensures isValidSpanSyncStateSpec(spanState)
  ensures known == isOpKnownInSpanDvvSpec(spanState, op)
  ensures known == isOpKnownInFlatDvvSpec(flat, op)
{
  spanState := compressSyncState(flat);
  known := isOpKnownInSpanDvv(spanState, op);
}

/** Theorem R2.3: Compressed causal delta export equals filtering unpacked ops in causal order. */
method ExportSpanDeltaExact(log: seq<PackedOp>, remote: VerifiedSpanSyncState, maxRunLen: int)
  returns (delta: seq<PackedOp>, unpackedDelta: seq<FugueOp>)
  requires isValidPackedLogSpec(log) && isValidSpanSyncStateSpec(remote) && maxRunLen >= 1
  ensures isValidPackedLogSpec(delta)
  ensures unpackedDelta == unpackLogSpec(delta, 0)
  ensures unpackedDelta == filterUnpackedDeltaSpec(unpackLogSpec(log, 0), remote, 0)
{
  delta := exportSpanDelta(log, remote, maxRunLen);
  unpackedDelta := unpackLog(delta);
}

/** Theorem R2.4: Iterative stack-safe R2 DVV & tree-order validators match their recursive specs. */
method SpanDvvValidatorsExact(entries: seq<DvvEntry>, state: VerifiedSpanSyncState, nodes: seq<FugueNode>)
  returns (okE: bool, okS: bool, okN: bool)
  ensures okE == isValidDvvEntriesSpec(entries)
  ensures okS == isValidSpanSyncStateSpec(state)
  ensures okN == isSafeSortedTreeNodesSpec(nodes)
{
  okE := isValidDvvEntries(entries);
  okS := isValidSpanSyncState(state);
  okN := isSafeSortedTreeNodes(nodes);
}
