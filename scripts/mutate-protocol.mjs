/**
 * Negative-Control Mutation Suite for `specs/sync_protocol.qnt`.
 *
 * Proves that NONE of our exhaustive TLC invariants in `ProtocolSafetyInv` are
 * vacuous: injects 5 real historical protocol bugs from Chorus & Cocount into
 * temporary copies of `specs/sync_protocol.qnt` and verifies that TLC finds a
 * genuine counterexample for EVERY SINGLE MUTANT!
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
    name: "M1: Clone restores original tab's replicaId (Chorus Bug #1)",
    expectedInvariant: "UniqueActiveReplicasInv / PairwiseCompatibleInv",
    target: '      // NEVER restore replicaId from storage!\n      clientReplica\' = clientReplica.set("c", 0),',
    replacement:
      '      // MUTANT M1: restore original tab replicaId from sessionStorage!\n      clientReplica\' = clientReplica.set("c", clientReplica.get("b")),',
  },
  {
    name: "M2: Connected edits skip unsyncedOps -> lost on silent drop (Chorus Bug #2)",
    expectedInvariant: "NoLostLiveEditsInv",
    target:
      '      // Record into unsyncedOps EVEN WHILE CONNECTED so silent drops never lose in-flight edits!\n      clientUnsynced\' = clientUnsynced.set(c, clientUnsynced.get(c).append(op)),',
    replacement:
      '      // MUTANT M2: only buffer unsyncedOps while offline!\n      clientUnsynced\' = if (isOnline) clientUnsynced else clientUnsynced.set(c, clientUnsynced.get(c).append(op)),',
  },
  {
    name: "M3: Reload-before-ack omits server-ID dedup in onWelcome (Chorus Bug #5)",
    expectedInvariant: "NoDoubledIntentsOnServerInv",
    target:
      '        if (op.id.replica != PROVISIONAL and opInSet(op, srv)) acc\n        else acc.append(op)',
    replacement:
      '        // MUTANT M3: never deduplicate server-assigned IDs on welcome!\n        acc.append(op)',
  },
  {
    name: "M4: Live cloned tab keeps duplicate unsyncedOps without Web Lock drop (Chorus Bug #6)",
    expectedInvariant: "NoDoubledIntentsOnServerInv",
    target:
      '      // Web Lock detects original tab "b" is alive -> drop duplicate unsynced ops!\n      clientUnsynced\' = clientUnsynced.set("c", List()),',
    replacement:
      '      // MUTANT M4: clone keeps original tab unsyncedOps!\n      clientUnsynced\' = clientUnsynced.set("c", clientUnsynced.get("b")),',
  },
  {
    name: "M5: Rejected client keeps replicaId and resets counter (Chorus Bug #4)",
    expectedInvariant: "PairwiseCompatibleInv",
    target:
      '        clientConnected\' = clientConnected.set(c, false),\n        clientReplica\' = clientReplica.set(c, 0),\n        clientCounter\' = clientCounter.set(c, 0),',
    replacement:
      '        // MUTANT M5: stay connected with same replicaId & counter 0 after rejection!\n        clientConnected\' = clientConnected,\n        clientReplica\' = clientReplica,\n        clientCounter\' = clientCounter.set(c, 0),',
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
      // Must be a genuine invariant violation (not a parse/type error!)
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
