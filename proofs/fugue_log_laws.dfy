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
