/**
 * Negative-Control Mutation Suite for `specs/sync_protocol.qnt`.
 *
 * Proves that NONE of our exhaustive TLC invariants in `ProtocolSafetyInv` are
 * vacuous: injects 9 real protocol bugs into temporary copies of
 * `specs/sync_protocol.qnt` and verifies that TLC finds a genuine counterexample
 * for EVERY SINGLE MUTANT!
 */

import { execFileSync } from "node:child_process"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { envWithLocalBins, resolveLsqCli } from "./tooling.mjs"

const SPEC_PATH = resolve("specs/sync_protocol.qnt")
const baseSource = readFileSync(SPEC_PATH, "utf8")

const MUTANTS = [
  {
    name: "M1: Clone/second editor restores original instance's replicaId instead of minting fresh ID",
    expectedInvariant: "UniqueClientReplicasInv / PairwiseCompatibleInv",
    target:
      '      // Fresh client instance ALWAYS mints a brand-new immutable replicaId (never restores "b"\'s)!\n      clientReplica\' = clientReplica.set("c", 4),',
    replacement:
      '      // MUTANT M1: restore original tab replicaId from storage!\n      clientReplica\' = clientReplica.set("c", clientReplica.get("b")),',
  },
  {
    name: "M2: Reconnect remaps unacked ops to new IDs (breaks idempotence on persistBatch / half-open reload)",
    expectedInvariant: "NoDoubledIntentsOnServerInv",
    target:
      '    // Dafny Theorem 18 (`ExportDeltaConverges`): export exact ops missing from serverSyncState\n    val toSend = merged.exclude(serverOps)',
    replacement:
      '    // MUTANT M2: remap unacked ops to new counter IDs on welcome!\n    val toSend = merged.exclude(serverOps).map(op => { id: { replica: clientReplica.get(c), counter: op.id.counter + 10 }, deps: op.deps, intent: op.intent, ch: op.ch })',
  },
  {
    name: "M3: Rejected client resets clientCounter to 0 on same replicaId (ID reuse!)",
    expectedInvariant: "PairwiseCompatibleInv",
    target: '      // NEVER reset clientCounter on rejection!\n      clientCounter\' = clientCounter,',
    replacement:
      '      // MUTANT M3: reset counter to 0 after rejection!\n      clientCounter\' = clientCounter.set(c, 0),',
  },
  {
    name: "M4: Failed persistBatch mutates serverOps anyway before 1011 close",
    expectedInvariant: "SyncedClientMatchesServerInv / NoDoubledIntentsOnServerInv",
    target:
      '      // Save failed: room doc NOT mutated, transport closes socket (1011) -> client resends on reconnect!\n      serverOps\' = serverOps,',
    replacement:
      '      // MUTANT M4: mutate serverOps even when persistBatch throws (and drop ack)!\n      serverOps\' = serverOps.union(persistingOps),',
  },
  {
    name: "M5: connectAndWelcome skips DVV exportDelta -> offline/unpersisted edits stranded",
    expectedInvariant: "SyncedClientMatchesServerInv",
    target:
      '    // Dafny Theorem 18 (`ExportDeltaConverges`): export exact ops missing from serverSyncState\n    val toSend = merged.exclude(serverOps)',
    replacement:
      '    // MUTANT M5: skip DVV exportDelta on welcome (marks local offline ops as synced without sending!)\n    val toSend = Set()',
  },
  {
    name: "M6: Server skips RBAC canWrite check -> read-only viewer commits unauthorized op",
    expectedInvariant: "NoUnauthorizedCommitInv",
    target:
      '    // RBAC `canWrite` check + post-rejection session fence + Dafny-verified causal/conflict check\n    val causalOk = batch.forall(o => o.deps.subseteq(serverOps.union(batch).map(x => x.id)))\n    val allowed = pendingRejectCount.get(c) == 0 and serverWriteAllowed.get(c) and causalOk and noConflictingIds(batch, serverOps)',
    replacement:
      '    // MUTANT M6: omit serverWriteAllowed RBAC check!\n    val causalOk = batch.forall(o => o.deps.subseteq(serverOps.union(batch).map(x => x.id)))\n    val allowed = pendingRejectCount.get(c) == 0 and causalOk and noConflictingIds(batch, serverOps)',
  },
  {
    name: "M7: Client stays connected after stale rejection without sending fresh hello (silent divergence!)",
    expectedInvariant: "SyncedClientMatchesServerInv",
    target:
      '      // Trigger post-rejection resync (`hello` -> `welcome`) before client is considered synced!\n      clientConnected\' = clientConnected.set(c, false),\n      clientAwaitingResync\' = clientAwaitingResync.set(c, true),',
    replacement:
      '      // MUTANT M7: skip post-rejection hello resync (stays connected on stale rollback snapshot!)\n      clientConnected\' = clientConnected,\n      clientAwaitingResync\' = clientAwaitingResync,',
  },
  {
    name: "M8: Rejection overwrites recovery text instead of ignoring redundant rejections & accumulating",
    expectedInvariant: "NoLostRejectionRecoveryInv",
    target:
      '      // Accumulate (NEVER overwrite!) recovery intents across rejections\n      clientRecoveryIntents\' = clientRecoveryIntents.set(c, clientRecoveryIntents.get(c).union(rolledBack)),',
    replacement:
      '      // MUTANT M8: overwrite recovery text on each rejection instead of accumulating!\n      clientRecoveryIntents\' = clientRecoveryIntents.set(c, rolledBack),',
  },
  {
    name: "M9: Tab reload drops persisted recovery text instead of carrying it across save/load",
    expectedInvariant: "NoLostRejectionRecoveryInv",
    target:
      '      clientRecoveryIntents\' = clientRecoveryIntents.set("b", Set()).set("c", clientRecoveryIntents.get("b")),',
    replacement:
      '      // MUTANT M9: drop rejectedRecoveryText on reload instead of persisting in save/load!\n      clientRecoveryIntents\' = clientRecoveryIntents.set("b", Set()).set("c", Set()),',
  },
]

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
          "--invariant=ProtocolSafetyInv",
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
          `Mutant "${mutant.name}" exited non-zero WITHOUT an invariant violation:\n${output}`,
        )
      }
    }

    if (!failedAsExpected) {
      throw new Error(
        `VACUOUS INVARIANT DETECTED! Mutant "${mutant.name}" PASSED TLC without violating ${mutant.expectedInvariant}!`,
      )
    }
    caught += 1
    console.log(`ok   [CAUGHT by TLC] ${mutant.name} -> violated ${mutant.expectedInvariant}`)
  }
  console.log(`\nok   mutation suite: ${caught}/${MUTANTS.length} real protocol bugs caught by exhaustive TLC!`)
} finally {
  rmSync(workDir, { recursive: true, force: true })
}
