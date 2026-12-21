import { execFileSync } from "node:child_process"
import { envWithLocalBins, resolveLscCli } from "./tooling.mjs"

const mode = process.argv[2] || "dafny"
const env = envWithLocalBins()

if (mode === "quint-run") {
  execFileSync("quint", ["typecheck", "specs/sync.qnt"], { stdio: "inherit", env })
  execFileSync(
    "quint",
    ["test", "specs/sync.qnt", "--main=fugue_sync", "--backend=typescript", "--max-samples=20"],
    { stdio: "inherit", env },
  )
  execFileSync(
    "quint",
    [
      "run",
      "specs/sync.qnt",
      "--main=fugue_sync",
      "--backend=typescript",
      "--invariant=SyncSafetyInv",
      "--witnesses",
      "offlineMergeWitness",
      "outOfOrderDeliveryWitness",
      "concurrentNonInterleavingWitness",
      "undoAndSyncWitness",
      "--max-steps=30",
      "--max-samples=1000",
      "--seed=0x42",
      "--verbosity=1",
    ],
    { stdio: "inherit", env },
  )
} else {
  execFileSync(process.execPath, [resolveLscCli(), "check", "--backend=" + mode, "src/fugue.ts"], {
    stdio: "inherit",
    env,
  })
}
