import { existsSync } from "node:fs"
import { delimiter, resolve } from "node:path"

export function tryResolveLsRoot() {
  const candidates = [
    process.env.LEMMASCRIPT_ROOT,
    process.env.LEMMASCRIPT,
    ".tooling/LemmaScript",
    "../LemmaScript",
  ].filter(Boolean)
  for (const dir of candidates) {
    const root = resolve(dir)
    if (existsSync(resolve(root, "tools/dist/lsc.js"))) return root
  }
  return null
}

export function resolveLsRoot() {
  const root = tryResolveLsRoot()
  if (root) return root
  throw new Error("Build LemmaScript first (or set LEMMASCRIPT_ROOT).")
}

export function resolveLscCli() {
  return resolve(resolveLsRoot(), "tools/dist/lsc.js")
}

export function resolveLsqCli() {
  const candidates = [
    process.env.LEMMASCRIPT_QUINT_ROOT,
    ".tooling/lemmascript-quint",
    "../lemmascript-quint",
  ].filter(Boolean)
  for (const dir of candidates) {
    const cli = resolve(dir, "dist/cli.js")
    if (existsSync(cli)) return cli
  }
  throw new Error("Build lemmascript-quint first (or set LEMMASCRIPT_QUINT_ROOT).")
}

export function envWithLocalBins(extra = {}) {
  const localBin = resolve("node_modules/.bin")
  const brewJavaBin = "/opt/homebrew/opt/openjdk/bin"
  const prefixes = []
  if (existsSync(localBin)) prefixes.push(localBin)
  if (existsSync(brewJavaBin)) prefixes.push(brewJavaBin)
  const curPath = process.env.PATH || ""
  const nextPath = prefixes.length > 0 ? `${prefixes.join(delimiter)}${delimiter}${curPath}` : curPath
  const lsRoot = tryResolveLsRoot()
  return {
    ...process.env,
    PATH: nextPath,
    ...(lsRoot ? { LEMMASCRIPT: lsRoot } : {}),
    ...extra,
  }
}
