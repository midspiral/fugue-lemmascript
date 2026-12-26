# What is proved about `fugue-lemmascript`?

**Dafny proves when replicas converge and what survives compression.** The proofs impose no fixed limit on history length. Each theorem states the assumptions it needs. Quint checks a bounded sync protocol. Tests exercise the TypeScript implementation. No single proof covers the path from a keystroke through storage to another screen.

## Why can two copies of `a` merge to the empty string?

Alice and Bob start with `aa`. Replica 7 gave each letter a distinct `(replica, counter)` ID. Alice deletes the first letter while Bob deletes the second.

| Before sync | Alice | Bob |
| --- | --- | --- |
| Text on screen | `a` | `a` |
| ID still visible | `(7, 2)` | `(7, 1)` |
| Deletion to send | `(7, 1)` | `(7, 2)` |

Deleting a letter hides it but keeps its ID in the tree as a *tombstone*. Each replica already knows both insertions and lacks one deletion. After exchanging [exactly those operations][export], both trees contain two tombstones and both screens are empty.

If they had deleted the **same** letter, one `a` would survive. A text diff sees `aa` → `a` in either case. **Replicas can converge on the wrong edit.** The [selection test][selection] checks that `applyTextEdit` targets the intended IDs given the users’ cursor positions.

## When does convergence follow?

Both replicas start from the same valid [Fugue tree][core]. A history is [causal][causal] if each operation is [applicable][ready] in sequence. An insert needs its parent and a delete needs its target. Histories are [compatible][compatible] when insertions that reuse an ID agree on its parent, side and value.

- **Same operations, different order.** [`StrongEventualConsistency`][sec] gives identical trees and text for two causal permutations of the same multiset of compatible operations. Ready, compatible operations [commute][commute]. [Repeating an applicable operation][repeat] has no further effect.
- **Different operations, then sync.** [`ExportDeltaConverges`][exchange] starts with compatible causal histories from a common base, valid insert IDs and non-root delete targets. Each replica sends a *delta* containing the operations the other lacks. Both deltas are applicable in order. Both finish with the same tree and text.

The delta proof uses [summaries computed from the actual trees][membership]. If a peer knows counters 1 and 3 but lacks 2, claiming a prefix of 3 would skip counter 2. Fugue’s dotted version vector records prefix 1 and a separate entry for 3. It tracks deletions separately, as in the `aa` example.

## What else does Dafny prove?

| Question | Proved result and its scope |
| --- | --- |
| Can two replicas disagree about the order of shared characters? | Compatible causal histories from a common base agree on the [relative order of shared IDs][order], including tombstones. [Replaying an insertion][contents] cannot revive a deleted ID. |
| What does non-interleaving mean? | [Sibling subtrees][siblings] occupy separate intervals in traversal order. An insertion planned [immediately after][forward] or [immediately before][backward] a fresh character attaches as its child. |
| Where does an edit land? | At a valid visible offset, a planned insertion with a fresh ID [lands at that offset][place]. [Deleting a visible character][delete] removes just that character from the rendered text. |
| Does a cursor stay put? | Creating and resolving an anchor on the [same tree][anchor] returns the original offset for either bias. On an edited valid tree, resolution [stays in bounds][bounds]. |
| What does undo restore? | Immediate undo restores the text after [one insertion][undoins] or [one deletion][undodel]. The proof also covers [two deletes at the same offset][undotwo] undone in reverse order. Restored characters get fresh IDs. Longer collaborative histories are tested. |
| Can a batch fail halfway? | The [checked batch operation][batch] accepts exactly causal sequences. Rejection returns the original tree. A single user edit can span several messages. |

## How do these proofs reach the compressed implementation?

Version 0.3 groups log operations into *runs* and chains of tree nodes into *spans*. Two replicas can agree on every character, parent and tombstone even when their span boundaries differ.

| Representation | What the proof compares |
| --- | --- |
| Operation log | For safe integer IDs and a positive run limit, the [pack/unpack round trip][pack] returns the original operations in order. [Compaction][compactlog] preserves that sequence. |
| Sync summary | For a valid tree with safe integer IDs, the [interval summary][interval] recognizes exactly the known insertions and tombstones. [Exporting a compressed delta][filter] gives the same operations in the same order as filtering the expanded log. |
| Document tree | [Splitting][split] and [compacting][compact] valid spans preserve every expanded node. On a valid span tree, [checked application][spanbatch] of well-formed runs agrees with the character reference on acceptance and the expanded result. Rejection keeps the original spans. [Traversal][traversal], [rendering][render], [insertion planning][plan] and [anchors][spananchor] also have reference proofs. |

**The three proof modules are separate.** LemmaScript translates TypeScript functions and contracts to Dafny. The span proofs use [handwritten Dafny definitions of the character operations][mirror]. The log proofs define membership and filtering locally. The link from these definitions to the original character core rests on [inspection][transfer] and differential tests for the [log][logtest] and [tree][treetest].

**The runtime has additional paths.** `FugueDoc` calls the verified [span traversal][layout] and [delta filter][runtimeexport]. The proved summary builder takes character nodes. The [runtime builder][summary] reads spans directly. The [batch staging code][stage] also has a separate implementation. Tests cover [summary equivalence][summarytest], [cached edits and undo][edittest] and [intervening edits during a staged write][stagetest].

## What does the sync model cover?

TLC exhaustively checks [ten safety invariants][invariants] in the Quint protocol model. They cover committed edits, rejection recovery and agreement between the server and a connected client once resync and message delivery finish. The [model][protocol] has three client slots and room for two characters. Clients can make up to two insert edits in total and cannot delete. The server processes one write at a time and can restart once. Late packets and permission changes are possible. A [separate two-peer simulation][document] covers deletes, undo, redo and out-of-order delivery.

The [sync replay harness][wire] splits combined messages into individual edits to match the model. If offline edits `A` and `BY` arrive together and only two characters fit, the [runtime test][capacity] checks that the room rejects all of `ABY` and the client retains all three characters for recovery.

[`handleOpsAsync`][async] queues writes and waits for the storage callback before acknowledging new operations. [Synchronous writes][sync] bypass that queue. A durable room must serialize writes and report success only after saving. Eventual delivery, storage durability and the correctness of the translation and proof tools remain assumptions.

## Reproducing the checks

Follow the [CI setup][ci] for the toolchain, then run the commands below from the repository root. In a linked proof, read `requires` for assumptions, `ensures` for guarantees and `assert` for facts checked inside the proof.

| Command | Evidence |
| --- | --- |
| `npm run verify:core` | Dafny checks for the character, log and span modules |
| `npm run quint:check` | Typecheck both models and run document scenarios and 1,000 sampled traces |
| `npm run quint:verify` | Exhaustive TLC check of the bounded sync protocol |
| `npm run test:mbt` and `npm run test:sync-mbt` | Trace replay against [`FugueDoc`][replay], `SyncClient` and `SyncRoom` |
| `npm test` | Unit, differential, randomized and regression tests |
| `npm run test:mutate` | Check [12 changes to the protocol model][mutants] against their target invariants |

Source links point to [revision `6370db4`][revision].

[export]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L3853
[selection]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/test/fugue.test.ts#L1024
[core]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/src/fugue.ts
[causal]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L466
[ready]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/src/fugue.ts#L323
[compatible]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L199
[sec]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L542
[commute]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L437
[repeat]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L157
[exchange]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L4578
[membership]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L3745
[order]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L4391
[contents]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L4481
[siblings]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L1231
[forward]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L1550
[backward]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L3614
[place]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L3428
[delete]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L1769
[anchor]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L1401
[bounds]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/src/fugue.dfy#L792
[undoins]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L3884
[undodel]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L3929
[undotwo]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L4139
[batch]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_laws.dfy#L3682
[pack]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_log_laws.dfy#L331
[compactlog]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_log_laws.dfy#L350
[interval]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_log_laws.dfy#L844
[filter]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_log_laws.dfy#L868
[split]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_rle_laws.dfy#L1379
[compact]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_rle_laws.dfy#L1406
[spanbatch]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_rle_laws.dfy#L3019
[traversal]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_rle_laws.dfy#L4729
[render]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_rle_laws.dfy#L4740
[plan]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_rle_laws.dfy#L4749
[spananchor]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_rle_laws.dfy#L4764
[mirror]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/proofs/fugue_rle_laws.dfy#L1713
[transfer]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/DESIGN_RLE.md#L349
[logtest]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/test/fugue_log.test.ts#L486
[treetest]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/test/fugue_rle.test.ts#L573
[layout]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/src/doc.ts#L1177
[runtimeexport]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/src/doc.ts#L3418
[summary]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/src/doc.ts#L3402
[stage]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/src/doc.ts#L2745
[summarytest]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/test/fugue_rle.test.ts#L1024
[edittest]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/test/fugue_rle.test.ts#L1112
[stagetest]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/test/sync.test.ts#L3469
[invariants]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/specs/sync_protocol.qnt#L824
[protocol]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/specs/sync_protocol.qnt#L30
[document]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/specs/sync.qnt#L30
[wire]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/test/sync_mbt.mjs#L10
[capacity]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/test/sync.test.ts#L3336
[async]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/src/sync.ts#L2410
[sync]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/src/sync.ts#L2381
[ci]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/.github/workflows/verify.yml
[replay]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/test/mbt.mjs#L69
[mutants]: https://github.com/midspiral/fugue-lemmascript/blob/6370db430b8030bb88c468b7bf862e06e949ae8e/scripts/mutate-protocol.mjs#L32
[revision]: https://github.com/midspiral/fugue-lemmascript/commit/6370db430b8030bb88c468b7bf862e06e949ae8e
