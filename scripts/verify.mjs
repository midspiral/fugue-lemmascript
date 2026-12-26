import { execFileSync } from "node:child_process"
import { rmSync } from "node:fs"
import { envWithLocalBins, resolveLscCli, resolveLsqCli } from "./tooling.mjs"

const mode = process.argv[2] || "dafny"
const env = envWithLocalBins()

if (mode === "quint-run") {
  execFileSync("quint", ["typecheck", "specs/sync.qnt"], { stdio: "inherit", env })
  execFileSync("quint", ["typecheck", "specs/sync_protocol.qnt"], { stdio: "inherit", env })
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
      "leftAndRightAttachWitness",
      "deleteUndoAndRedoWitness",
      "--max-steps=30",
      "--max-samples=1000",
      "--seed=0x42",
      "--verbosity=1",
    ],
    { stdio: "inherit", env },
  )
} else if (mode === "quint-verify") {
  try {
    execFileSync(
      process.execPath,
      [
        resolveLsqCli(),
        "verify",
        "specs/sync_protocol.qnt",
        "--invariant=ProtocolSafetyInv",
        "--main=sync_protocol",
        "--verifier=tlc",
      ],
      { stdio: "inherit", env },
    )
  } finally {
    rmSync("_apalache-out", { recursive: true, force: true })
  }
} else {
  const cliTargets = process.argv.slice(3)
  const targets =
    cliTargets.length > 0
      ? cliTargets
      : ["src/fugue.ts", "src/fugue_log.ts", "src/fugue_rle.ts"]
  for (const target of targets) {
    const args = [resolveLscCli(), "check", "--backend=" + mode]
    if (mode === "dafny" && process.env.DAFNY_SOLVER_PATH) {
      args.push(`--extra-flags=--solver-path:${process.env.DAFNY_SOLVER_PATH}`)
    }
    args.push(target)
    execFileSync(process.execPath, args, {
      stdio: "inherit",
      env,
    })
  }
}
