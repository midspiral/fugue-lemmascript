#!/usr/bin/env node
/**
 * Verifies local file links, Markdown heading anchors, and line-anchored (#L<n>)
 * source links across top-level documentation files.
 *
 * Line-anchored links must carry a Markdown title giving an expected substring
 * on the target line, e.g.:
 *   [sec]: proofs/fugue_laws.dfy#L542 "StrongEventualConsistency(nodes: seq<FugueNode>"
 *
 * Usage:
 *   node .github/scripts/check-doc-links.mjs [--fix] [file.md ...]
 */

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");

const args = process.argv.slice(2);
const fixMode = args.includes("--fix");
const explicitFiles = args.filter((a) => !a.startsWith("--"));

const mdFiles =
  explicitFiles.length > 0
    ? explicitFiles.map((f) => path.resolve(process.cwd(), f))
    : fs
        .readdirSync(ROOT)
        .filter((f) => f.endsWith(".md"))
        .sort()
        .map((f) => path.join(ROOT, f));

const fileLinesCache = new Map();
const headingSlugsCache = new Map();

function readLines(absPath) {
  let lines = fileLinesCache.get(absPath);
  if (!lines) {
    lines = fs.readFileSync(absPath, "utf8").split(/\r?\n/);
    fileLinesCache.set(absPath, lines);
  }
  return lines;
}

/**
 * GitHub-compatible Markdown heading slugifier.
 * Matches how GitHub turns e.g. "### Trusted Runtime & Caller Assumptions"
 * into "trusted-runtime--caller-assumptions".
 */
function githubSlug(headingText) {
  return headingText
    .replace(/!\[([^\]]*)\]\([^)]*\)/g, "$1")
    .replace(/\[([^\]]+)\]\([^)]*\)/g, "$1")
    .replace(/[`*_~]/g, "")
    .trim()
    .toLowerCase()
    .replace(/[^\p{L}\p{N}\s_-]/gu, "")
    .replace(/ /g, "-");
}

function getHeadingSlugs(absPath) {
  let slugs = headingSlugsCache.get(absPath);
  if (slugs) return slugs;
  slugs = new Set();
  const counts = new Map();
  let fence = null;
  for (const line of readLines(absPath)) {
    const fenceMatch = line.match(/^\s*(`{3,}|~{3,})/);
    if (fenceMatch) {
      const marker = fenceMatch[1];
      if (!fence) {
        fence = { char: marker[0], len: marker.length };
      } else if (marker[0] === fence.char && marker.length >= fence.len) {
        fence = null;
      }
      continue;
    }
    if (fence) continue;
    const h = line.match(/^#{1,6}\s+(.+?)\s*#*\s*$/);
    if (!h) continue;
    const base = githubSlug(h[1]);
    const seen = counts.get(base) ?? 0;
    counts.set(base, seen + 1);
    slugs.add(seen === 0 ? base : `${base}-${seen}`);
  }
  headingSlugsCache.set(absPath, slugs);
  return slugs;
}

/**
 * Extract inline links `[text](target)` or `[text](target "title")` from a single
 * non-fenced line, skipping spans inside backtick code.
 */
function extractInlineLinks(line) {
  const results = [];
  let i = 0;
  while (i < line.length) {
    if (line[i] === "`") {
      let ticks = 0;
      while (i + ticks < line.length && line[i + ticks] === "`") ticks++;
      const close = line.indexOf("`".repeat(ticks), i + ticks);
      if (close === -1) break;
      i = close + ticks;
      continue;
    }
    if (line[i] === "[") {
      // Find matching closing `]`, skipping inline code spans inside link text.
      let j = i + 1;
      let depth = 1;
      while (j < line.length && depth > 0) {
        if (line[j] === "`") {
          let ticks = 0;
          while (j + ticks < line.length && line[j + ticks] === "`") ticks++;
          const close = line.indexOf("`".repeat(ticks), j + ticks);
          if (close === -1) {
            j = line.length;
            break;
          }
          j = close + ticks;
          continue;
        }
        if (line[j] === "\\") {
          j += 2;
          continue;
        }
        if (line[j] === "[") depth++;
        else if (line[j] === "]") depth--;
        j++;
      }
      if (depth === 0 && line[j] === "(") {
        // Parse `(target)` or `(target "title")` / `(target 'title')`, honoring quotes.
        let k = j + 1;
        let quote = null;
        while (k < line.length) {
          const ch = line[k];
          if (quote) {
            if (ch === "\\") {
              k += 2;
              continue;
            }
            if (ch === quote) quote = null;
          } else {
            if (ch === '"' || ch === "'") quote = ch;
            else if (ch === ")") break;
          }
          k++;
        }
        if (k < line.length && line[k] === ")") {
          const inner = line.slice(j + 1, k).trim();
          const m = inner.match(/^<?([^\s>]+)>?(?:\s+(?:"([^"]*)"|'([^']*)'))?$/);
          if (m) {
            results.push({
              kind: "inline",
              rawTarget: m[1],
              title: m[2] ?? m[3] ?? null,
            });
          }
          i = k + 1;
          continue;
        }
      }
    }
    i++;
  }
  return results;
}

function isExternalTarget(target) {
  return /^(?:https?:|mailto:|tel:|data:)/i.test(target);
}

let checkedLinks = 0;
let checkedLineAnchors = 0;
let fixedCount = 0;
const errors = [];

for (const mdPath of mdFiles) {
  const relMd = path.relative(ROOT, mdPath);
  const originalContent = fs.readFileSync(mdPath, "utf8");
  const lines = originalContent.split(/\r?\n/);
  let modified = false;
  let fence = null;

  for (let idx = 0; idx < lines.length; idx++) {
    const lineNo = idx + 1;
    let line = lines[idx];

    const fenceMatch = line.match(/^\s*(`{3,}|~{3,})/);
    if (fenceMatch) {
      const marker = fenceMatch[1];
      if (!fence) {
        fence = { char: marker[0], len: marker.length };
      } else if (marker[0] === fence.char && marker.length >= fence.len) {
        fence = null;
      }
      continue;
    }
    if (fence) continue;

    const linksOnLine = [];

    // Reference-style link definition: `[id]: target` or `[id]: target "title"`
    const refMatch = line.match(
      /^\s*\[([^\]]+)\]:\s*<?([^\s>]+)>?(?:\s+(?:"([^"]*)"|'([^']*)'))?\s*$/,
    );
    if (refMatch) {
      linksOnLine.push({
        kind: "ref",
        label: refMatch[1],
        rawTarget: refMatch[2],
        title: refMatch[3] ?? refMatch[4] ?? null,
      });
    } else {
      linksOnLine.push(...extractInlineLinks(line));
    }

    for (const link of linksOnLine) {
      if (isExternalTarget(link.rawTarget)) continue;

      const hashIdx = link.rawTarget.indexOf("#");
      const targetPart = hashIdx === -1 ? link.rawTarget : link.rawTarget.slice(0, hashIdx);
      const fragment = hashIdx === -1 ? null : link.rawTarget.slice(hashIdx + 1);

      const resolvedTarget =
        targetPart === "" ? mdPath : path.resolve(path.dirname(mdPath), targetPart);

      checkedLinks++;

      if (!fs.existsSync(resolvedTarget)) {
        errors.push(`${relMd}:${lineNo}: missing target file "${link.rawTarget}"`);
        continue;
      }

      if (!fragment) continue;

      const lineAnchor = fragment.match(/^L(\d+)(?:-L(\d+))?$/);
      if (lineAnchor) {
        checkedLineAnchors++;
        const startLine = Number(lineAnchor[1]);
        const endLine = lineAnchor[2] ? Number(lineAnchor[2]) : null;
        const targetLines = readLines(resolvedTarget);

        if (!link.title || link.title.trim() === "") {
          errors.push(
            `${relMd}:${lineNo}: line-anchored link "${link.rawTarget}" must include a title with the expected symbol/text on line ${startLine}`,
          );
          continue;
        }

        const expected = link.title;
        const inRange =
          startLine >= 1 &&
          startLine <= targetLines.length &&
          (endLine === null || (endLine >= startLine && endLine <= targetLines.length));
        const actualLine = inRange ? targetLines[startLine - 1] : null;

        if (!inRange || !actualLine.includes(expected)) {
          const matchingLines = [];
          for (let k = 0; k < targetLines.length; k++) {
            if (targetLines[k].includes(expected)) matchingLines.push(k + 1);
          }

          if (fixMode && endLine === null && matchingLines.length === 1) {
            const newLine = matchingLines[0];
            const updatedTarget = `${targetPart}#L${newLine}`;
            line = line.replace(link.rawTarget, updatedTarget);
            lines[idx] = line;
            modified = true;
            fixedCount++;
            console.log(
              `[fixed] ${relMd}:${lineNo}: ${link.rawTarget} -> ${updatedTarget} ("${expected}")`,
            );
          } else {
            const hint =
              matchingLines.length === 0
                ? `not found anywhere in ${targetPart}`
                : `found at line(s) ${matchingLines.join(", ")}`;
            const actualDesc = inRange
              ? JSON.stringify(actualLine.trim())
              : `<out of range: file has ${targetLines.length} lines>`;
            errors.push(
              `${relMd}:${lineNo}: ${link.rawTarget} expected "${expected}" on line ${startLine}, got ${actualDesc} (${hint})`,
            );
          }
        }
      } else if (resolvedTarget.endsWith(".md")) {
        const slugs = getHeadingSlugs(resolvedTarget);
        if (!slugs.has(fragment.toLowerCase())) {
          errors.push(
            `${relMd}:${lineNo}: heading anchor "#${fragment}" not found in ${path.relative(ROOT, resolvedTarget)}`,
          );
        }
      }
    }
  }

  if (modified) {
    const eol = originalContent.includes("\r\n") ? "\r\n" : "\n";
    fs.writeFileSync(mdPath, lines.join(eol), "utf8");
  }
}

if (errors.length > 0) {
  console.error(`Doc link check failed (${errors.length} error${errors.length === 1 ? "" : "s"}):`);
  for (const err of errors) {
    console.error(`  - ${err}`);
  }
  process.exit(1);
}

const fixNote = fixedCount > 0 ? `, ${fixedCount} auto-fixed` : "";
console.log(
  `Doc links OK: ${checkedLinks} local links checked (${checkedLineAnchors} line-anchored) across ${mdFiles.length} markdown files${fixNote}.`,
);
