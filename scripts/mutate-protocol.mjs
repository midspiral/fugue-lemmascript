/**
 * Individual Per-Invariant Negative-Control Mutation Suite for `specs/sync_protocol.qnt`.
 *
 * Unlike a conjunction-only check, every mutant here is verified against its SPECIFIC
 * individual invariant (`--invariant=<targetInvariant>`), proving that EVERY SINGLE
 * invariant in `ProtocolSafetyInv` (all 10, including R2's `LogicalCapacityInv`,
 * partial-overlap delta subtraction, and ack-span matching) is individually non-vacuous!
 */

import { execFileSync } from "node:child_process"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { envWithLocalBins, resolveLsqCli } from "./tooling.mjs"

const SPEC_PATH = resolve("specs/sync_protocol.qnt")
const baseSource = readFileSync(SPEC_PATH, "utf8")

const REQUIRED_INVARIANTS = [
  "UniqueClientReplicasInv",
  "PairwiseCompatibleInv",
  "NoLostCommittedOpsInv",
  "NoDoubledIntentsOnServerInv",
  "NoDoubledIntentsOnClientInv",
  "NoLostLiveEditsInv",
  "NoUnauthorizedCommitInv",
  "NoLostRejectionRecoveryInv",
  "SyncedClientMatchesServerInv",
  "LogicalCapacityInv",
]

const MUTANTS = [
  {
    name: "M1: Clone/second editor restores original instance's replicaId instead of minting fresh ID",
    targetInvariant: "UniqueClientReplicasInv",
    target:
      '      // Fresh client instance ALWAYS mints a brand-new immutable replicaId (never restores "b"\'s)!\n      clientReplica\' = clientReplica.set("c", 4),',
    replacement:
      '      // MUTANT M1: restore original tab replicaId from storage!\n      clientReplica\' = clientReplica.set("c", clientReplica.get("b")),',
  },
  {
    name: "M2: Reconnect remaps unacked ops to new IDs (breaks idempotence on persistBatch / half-open reload)",
    targetInvariant: "NoDoubledIntentsOnServerInv",
    target:
      '    // Dafny Theorem 18 (`ExportDeltaConverges`): export exact ops missing from serverSyncState\n    val toSend = merged.exclude(serverOps)',
    replacement:
      '    // MUTANT M2: remap unacked ops to new counter IDs on welcome!\n    val toSend = merged.exclude(serverOps).map(op => { id: { replica: clientReplica.get(c), counter: op.id.counter + 10 }, deps: op.deps, intent: op.intent, ch: op.ch, logicalLen: op.logicalLen })',
  },
  {
    name: "M3: Rejected client resets clientCounter to 0 on same replicaId (ID reuse!)",
    targetInvariant: "PairwiseCompatibleInv",
    target: '      // NEVER reset clientCounter on rejection!\n      clientCounter\' = clientCounter,',
    replacement:
      '      // MUTANT M3: reset counter to 0 after rejection!\n      clientCounter\' = clientCounter.set(c, 0),',
  },
  {
    name: "M4: Reconnect remaps unacked ops to new IDs -> peer receives duplicate intent into clientOps",
    targetInvariant: "NoDoubledIntentsOnClientInv",
    target:
      '    // Dafny Theorem 18 (`ExportDeltaConverges`): export exact ops missing from serverSyncState\n    val toSend = merged.exclude(serverOps)',
    replacement:
      '    // MUTANT M4: remap unacked ops to new counter IDs on welcome!\n    val toSend = merged.exclude(serverOps).map(op => { id: { replica: clientReplica.get(c), counter: op.id.counter + 10 }, deps: op.deps, intent: op.intent, ch: op.ch, logicalLen: op.logicalLen })',
  },
  {
    name: "M5: Room restart drops persisted serverOps (loses committed writes)",
    targetInvariant: "NoLostCommittedOpsInv",
    target:
      '      pendingRejectOps\' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),\n      serverOps\' = serverOps,',
    replacement:
      '      pendingRejectOps\' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),\n      // MUTANT M5: lose committed ops on room restart!\n      serverOps\' = Set(),',
  },
  {
    name: "M6: Server skips RBAC canWrite check -> read-only viewer commits unauthorized op",
    targetInvariant: "NoUnauthorizedCommitInv",
    target:
      '    val allowed = pendingRejectCount.get(c) == 0 and serverWriteAllowed.get(c) and capOk and causalOk and noConflictingIds(batch, serverOps)',
    replacement:
      '    // MUTANT M6: omit serverWriteAllowed RBAC check!\n    val allowed = pendingRejectCount.get(c) == 0 and capOk and causalOk and noConflictingIds(batch, serverOps)',
  },
  {
    name: "M7: Client stays connected after stale rejection without sending fresh hello (silent divergence!)",
    targetInvariant: "SyncedClientMatchesServerInv",
    target:
      '      // Trigger post-rejection resync (`hello` -> `welcome`) before client is considered synced!\n      clientConnected\' = clientConnected.set(c, false),\n      clientAwaitingResync\' = clientAwaitingResync.set(c, true),',
    replacement:
      '      // MUTANT M7: skip post-rejection hello resync (stays connected on stale rollback snapshot!)\n      clientConnected\' = clientConnected,\n      clientAwaitingResync\' = clientAwaitingResync,',
  },
  {
    name: "M8: Rejection overwrites recovery text instead of ignoring redundant rejections & accumulating",
    targetInvariant: "NoLostRejectionRecoveryInv",
    target:
      '      // Accumulate (NEVER overwrite!) recovery intents across rejections\n      clientRecoveryIntents\' = clientRecoveryIntents.set(c, clientRecoveryIntents.get(c).union(rolledBack)),',
    replacement:
      '      // MUTANT M8: overwrite recovery text on each rejection instead of accumulating!\n      clientRecoveryIntents\' = clientRecoveryIntents.set(c, rolledBack),',
  },
  {
    name: "M9: Tab reload drops unacked edits from saved snapshot instead of persisting causalLog + unacked",
    targetInvariant: "NoLostLiveEditsInv",
    target:
      '      // Fresh reloaded tab ALWAYS mints a brand-new immutable replicaId (4) for new edits!\n      clientReplica\' = clientReplica.set("c", 4),\n      clientCounter\' = clientCounter.set("c", 0),\n      clientOps\' = clientOps.set("c", clientOps.get("b")),',
    replacement:
      '      // MUTANT M9: drop unacked ops during reload!\n      clientReplica\' = clientReplica.set("c", 4),\n      clientCounter\' = clientCounter.set("c", 0),\n      clientOps\' = clientOps.set("c", clientOps.get("b").exclude(clientUnacked.get("b"))),',
  },
  {
    name: "M10 (R2): Logical-cap bypass — server counts packed runs instead of logical op length",
    targetInvariant: "LogicalCapacityInv",
    target:
      '    val newLogical = totalLogicalNodes(batch.exclude(serverOps))\n    val capOk = totalLogicalNodes(serverOps) + newLogical <= MAX_SERVER_LOGICAL_NODES',
    replacement:
      '    // MUTANT M10: check packed run count instead of logical character count!\n    val capOk = serverOps.size() + batch.exclude(serverOps).size() <= MAX_SERVER_LOGICAL_NODES',
  },
  {
    name: "M11 (R2): Ack-span mismatch — deliverAck clears all unacked ops from same replica outside acked span",
    targetInvariant: "SyncedClientMatchesServerInv",
    target:
      '      clientUnacked\' = clientUnacked.set(c, clientUnacked.get(c).filter(op => not(acks.contains(op.id)))),',
    replacement:
      '      // MUTANT M11: over-broad ack-span match clears unacked ops on same replica outside acked counter span!\n      clientUnacked\' = clientUnacked.set(c, clientUnacked.get(c).filter(op => not(acks.exists(a => a.replica == op.id.replica)))),',
  },
  {
    name: "M12 (R2): Partial-overlap reconnect loss — connectAndWelcome drops missing suffix on replica already seen by server",
    targetInvariant: "SyncedClientMatchesServerInv",
    target:
      '    // Dafny Theorem 18 (`ExportDeltaConverges`): export exact ops missing from serverSyncState\n    val toSend = merged.exclude(serverOps)',
    replacement:
      '    // MUTANT M12: faulty interval DVV subtraction drops missing suffix whenever server already has any op from same replica!\n    val toSend = merged.exclude(serverOps).filter(op => not(serverOps.exists(s => s.id.replica == op.id.replica)))',
  },
]

// Verify every single invariant in `ProtocolSafetyInv` is individually targeted by at least one mutant!
const covered = new Set(MUTANTS.map((m) => m.targetInvariant))
for (const inv of REQUIRED_INVARIANTS) {
  if (!covered.has(inv)) {
    throw new Error(`Protocol invariant ${inv} is NOT covered by any individual mutant!`)
  }
}

const lsqCli = resolveLsqCli()
const env = envWithLocalBins()
const workDir = mkdtempSync(join(tmpdir(), "fugue-tlc-mutants-"))

let caught = 0
try {
  for (const mutant of MUTANTS) {
    if (!baseSource.includes(mutant.target)) {
      throw new Error(`Mutant target snippet not found in ${SPEC_PATH} for ${mutant.name}`)
    }
    const mutated = baseSource.replace(mutant.target, mutant.replacement)
    const mutantFile = join(workDir, `mutant_${caught + 1}.qnt`)
    writeFileSync(mutantFile, mutated, "utf8")

    let failedAsExpected = false
    let output = ""
    try {
      execFileSync(
        process.execPath,
        [
          lsqCli,
          "verify",
          mutantFile,
          `--invariant=${mutant.targetInvariant}`,
          "--main=sync_protocol",
          "--verifier=tlc",
        ],
        { env, cwd: workDir, stdio: "pipe", encoding: "utf8" },
      )
    } catch (err) {
      output = `${err.stdout ?? ""}\n${err.stderr ?? ""}`
      if (
        output.includes("Invariant") &&
        (output.includes("violated") || output.includes("violation"))
      ) {
        failedAsExpected = true
      } else {
        throw new Error(
          `Mutant "${mutant.name}" exited non-zero WITHOUT violating ${mutant.targetInvariant}:\n${output}`,
        )
      }
    }

    if (!failedAsExpected) {
      throw new Error(
        `VACUOUS INVARIANT DETECTED! Mutant "${mutant.name}" PASSED TLC against individual invariant ${mutant.targetInvariant}!`,
      )
    }
    caught += 1
    console.log(`ok   [CAUGHT by TLC --invariant=${mutant.targetInvariant}] ${mutant.name}`)
  }
  console.log(
    `\nok   individual per-invariant mutation suite: ${caught}/${MUTANTS.length} mutants caught across ${REQUIRED_INVARIANTS.length}/${REQUIRED_INVARIANTS.length} individual invariants!`,
  )
} finally {
  rmSync(workDir, { recursive: true, force: true })
}
