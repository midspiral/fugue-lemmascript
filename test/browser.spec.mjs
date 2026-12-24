/**
 * Real Headless Chromium (Playwright) Browser Integration Suite for
 * `fugue-lemmascript/react` (`useFugueTextarea`) + `fugue-lemmascript/browser`
 * + `SyncRoom` over a live WebSocket server.
 *
 * Tests 10 real browser scenarios:
 *   1. Two concurrent typists in real Chromium (proves `flushSync` prevents typing loss)
 *   2. IME composition (`compositionstart` -> remote edit -> `compositionend`) -> no `ni你好`
 *   3. Live cloned tab sharing `localStorage` (NO Web Locks!) -> zero doubled offline draft
 *   4. Reload-before-ack in real Chromium -> `"hi!"` never becomes `"hi!!"`
 *   5. Server `1011` save-failure close recovery + Delete x2 / Undo x2 -> `"hi there"`
 *   6. Vanilla `/browser` (`bindTextarea` + `WebSocketSyncDriver`, zero React)
 *   7. React `<StrictMode>` offline draft reload x10 -> 0 drafts dropped
 *   8. Inline `url={() => ...}` under `<StrictMode>` -> 0 spurious reconnects
 *   9. Two closed offline tabs sharing `localStorage` -> reopening restores BOTH drafts
 *  10. Two live `<Editor />` instances for the SAME note on ONE page under `<StrictMode>` x10 -> 0/10 doubled!
 */

import assert from "node:assert/strict"
import { existsSync, readdirSync } from "node:fs"
import http from "node:http"
import { homedir } from "node:os"
import { join, resolve } from "node:path"
import { build } from "esbuild"
import { chromium } from "playwright-core"
import { WebSocketServer } from "ws"
import { SyncRoom, parseClientMessage } from "../dist/index.js"

function findChromiumExecutable() {
  if (process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH) {
    return process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH
  }
  try {
    const def = chromium.executablePath()
    if (def && existsSync(def)) return def
  } catch {
    // fallback below
  }

  const cacheRoots = [
    join(homedir(), "Library/Caches/ms-playwright"),
    join(homedir(), ".cache/ms-playwright"),
  ]
  for (const root of cacheRoots) {
    if (!existsSync(root)) continue
    for (const entry of readdirSync(root).sort().reverse()) {
      if (entry.startsWith("chromium_headless_shell-")) {
        const mac = join(root, entry, "chrome-headless-shell-mac-arm64/chrome-headless-shell")
        if (existsSync(mac)) return mac
        const linux = join(root, entry, "chrome-linux/headless_shell")
        if (existsSync(linux)) return linux
      }
      if (entry.startsWith("chromium-")) {
        const mac = join(
          root,
          entry,
          "chrome-mac-arm64/Google Chrome for Testing.app/Contents/MacOS/Google Chrome for Testing",
        )
        if (existsSync(mac)) return mac
        const linux = join(root, entry, "chrome-linux/chrome")
        if (existsSync(linux)) return linux
      }
    }
  }

  const macChrome = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
  if (existsSync(macChrome)) return macChrome

  return undefined
}

async function bundleReactHarness() {
  const entrySource = `
    import React from "react"
    import { createRoot } from "react-dom/client"
    import { useFugueTextarea } from "./src/react.ts"

    function SingleEditor({ id, room, storageKey, inlineUrl, userId }) {
      const [renderTick, setRenderTick] = React.useState(0)
      const [activeRoom, setActiveRoom] = React.useState(room)
      const wsUrl = (window.location.protocol === "https:" ? "wss://" : "ws://") + window.location.host + "/ws/" + activeRoom
      const editor = useFugueTextarea({
        url: inlineUrl ? () => wsUrl : wsUrl,
        storageKey,
        userId,
      })

      const handle = {
        goOffline: editor.goOffline,
        goOnline: editor.goOnline,
        getStatus: () => editor.status,
        getText: () => editor.client.getText(),
        hasUnsyncedOps: () => editor.client.hasUnsyncedOps(),
        getRoomMismatch: () => editor.roomMismatch,
        getRejectedDraft: () => editor.rejectedDraft,
        switchRoom: (nextRoom) => setActiveRoom(nextRoom),
        forceRerender: () => setRenderTick((t) => t + 1),
        undo: editor.undo,
        redo: editor.redo,
      }
      if (id === "editor") window.__fugue = handle
      window.__fugueById = window.__fugueById || {}
      window.__fugueById[id] = handle

      return React.createElement(
        "div",
        { "data-tick": renderTick, "data-room": activeRoom },
        React.createElement("div", { id: id + "-status" }, editor.status),
        React.createElement("textarea", {
          id,
          rows: 10,
          cols: 60,
          ...editor.textareaProps,
        }),
      )
    }

    function Harness() {
      const params = new URLSearchParams(window.location.search)
      const room = params.get("room") || "default"
      const storageKey = params.get("storageKey") || undefined
      const userId = params.get("userId") || undefined
      const inlineUrl = params.get("inlineUrl") === "1"
      const twoEditors = params.get("twoEditors") === "1"

      if (twoEditors) {
        return React.createElement(
          "div",
          null,
          React.createElement(SingleEditor, { id: "editor", room, storageKey, inlineUrl, userId }),
          React.createElement(SingleEditor, { id: "editor2", room, storageKey, inlineUrl, userId }),
        )
      }
      return React.createElement(SingleEditor, { id: "editor", room, storageKey, inlineUrl, userId })
    }

    const strict = new URLSearchParams(window.location.search).get("strict") === "1"
    const app = strict
      ? React.createElement(React.StrictMode, null, React.createElement(Harness))
      : React.createElement(Harness)
    createRoot(document.getElementById("root")).render(app)
  `

  const res = await build({
    stdin: {
      contents: entrySource,
      resolveDir: resolve("."),
      loader: "tsx",
    },
    bundle: true,
    write: false,
    format: "esm",
    platform: "browser",
    define: {
      "process.env.NODE_ENV": JSON.stringify("production"),
    },
  })
  return res.outputFiles[0].text
}

function createTestServer(bundleJs) {
  const rooms = new Map()
  let sessionSeq = 0

  function getRoomState(name, opts = {}) {
    let state = rooms.get(name)
    if (!state) {
      state = {
        room: new SyncRoom({
          roomId: name,
          maxNodes: opts.maxNodes ?? 50_000,
          maxOpsPerMessage: 2_000,
        }),
        sockets: new Map(),
        connectCount: 0,
        suppressNextAck: false,
        failNextSave: false,
      }
      rooms.set(name, state)
    }
    return state
  }

  const server = http.createServer((req, res) => {
    const url = new URL(req.url || "/", "http://127.0.0.1")
    if (url.pathname === "/bundle.js") {
      res.writeHead(200, { "content-type": "application/javascript; charset=utf-8" })
      res.end(bundleJs)
      return
    }
    res.writeHead(200, { "content-type": "text/html; charset=utf-8" })
    res.end(
      `<!doctype html><html><body><div id="root"></div><script type="module" src="/bundle.js"></script></body></html>`,
    )
  })

  const wss = new WebSocketServer({ noServer: true })
  server.on("upgrade", (req, socket, head) => {
    const url = new URL(req.url || "/", "http://127.0.0.1")
    const roomName = url.pathname.replace(/^\/ws\//, "") || "default"
    wss.handleUpgrade(req, socket, head, (ws) => {
      const state = getRoomState(roomName)
      const sid = `s${++sessionSeq}`
      state.connectCount += 1
      state.room.connect(sid)
      state.sockets.set(sid, ws)

      ws.on("message", async (raw) => {
        let parsed
        try {
          parsed = parseClientMessage(JSON.parse(raw.toString()))
        } catch {
          return
        }
        if (!parsed) return
        if (parsed.type === "hello") {
          const h = await state.room.handleHelloAsync(sid, parsed)
          if (h.ok && ws.readyState === 1) ws.send(JSON.stringify(h.welcome))
          return
        }
        if (parsed.type === "ops") {
          const res = await state.room.handleOpsAsync(sid, parsed.ops, async () => {
            if (state.failNextSave) {
              state.failNextSave = false
              throw new Error("simulated SQLite write failure")
            }
          })
          if (res.ok) {
            if (state.suppressNextAck) {
              state.suppressNextAck = false
            } else if (ws.readyState === 1) {
              ws.send(JSON.stringify(res.ack))
            }
            if (res.broadcast) {
              const payload = JSON.stringify(res.broadcast)
              for (const [otherId, otherWs] of state.sockets) {
                if (otherId !== sid && otherWs.readyState === 1) {
                  otherWs.send(payload)
                }
              }
            }
          } else if (res.shouldCloseSocket) {
            ws.close(1011, "save failed")
          } else if (res.rejected && ws.readyState === 1) {
            ws.send(JSON.stringify(res.rejected))
          }
        }
      })

      ws.on("close", () => {
        state.sockets.delete(sid)
        state.room.disconnect(sid)
      })
    })
  })

  return {
    getRoomState,
    async start() {
      await new Promise((r) => server.listen(0, "127.0.0.1", r))
      const addr = server.address()
      return `http://127.0.0.1:${addr.port}`
    },
    async stop() {
      for (const state of rooms.values()) {
        for (const ws of state.sockets.values()) {
          try {
            ws.close()
          } catch {
            // ignore
          }
        }
      }
      wss.close()
      await new Promise((r) => server.close(r))
    },
  }
}

async function waitForConnected(page, id = "editor") {
  await page.waitForFunction(
    (elId) => {
      const h = elId === "editor" ? window.__fugue : window.__fugueById?.[elId]
      return Boolean(h && h.getStatus() === "connected")
    },
    id,
    { timeout: 5000 },
  )
}

async function waitForValue(page, expected, timeout = 5000, id = "editor") {
  await page.waitForFunction(
    ({ exp, elId }) => document.getElementById(elId)?.value === exp,
    { exp: expected, elId: id },
    { timeout },
  )
}

const executablePath = findChromiumExecutable()
const bundleJs = await bundleReactHarness()
const srv = createTestServer(bundleJs)
const baseUrl = await srv.start()
const browser = await chromium.launch({ headless: true, executablePath })

try {
  // ── Test 1: Two concurrent typists in real Chromium (production React + flushSync) ──
  {
    const roomName = "concurrent-typists"
    const roomState = srv.getRoomState(roomName)
    roomState.room.connect("seed")
    const seedOps = []
    let prev = { replica: 0, counter: 0 }
    for (let i = 1; i <= 1000; i++) {
      const id = { replica: 777_777, counter: i }
      seedOps.push({ tag: "insert", id, parent: prev, side: "right", value: "." })
      prev = id
    }
    assert.equal(roomState.room.handleOps("seed", seedOps).ok, true)
    roomState.room.disconnect("seed")

    const ctx1 = await browser.newContext()
    const ctx2 = await browser.newContext()
    const p1 = await ctx1.newPage()
    const p2 = await ctx2.newPage()

    await p1.goto(`${baseUrl}/?room=${roomName}`)
    await p2.goto(`${baseUrl}/?room=${roomName}`)
    await Promise.all([waitForConnected(p1), waitForConnected(p2)])
    await Promise.all([waitForValue(p1, ".".repeat(1000)), waitForValue(p2, ".".repeat(1000))])

    await p1.locator("#editor").click()
    await p1.evaluate(() => {
      const el = document.getElementById("editor")
      el.setSelectionRange(0, 0)
    })
    await p2.locator("#editor").click()
    await p2.evaluate(() => {
      const el = document.getElementById("editor")
      el.setSelectionRange(el.value.length, el.value.length)
    })

    const text1 = "a".repeat(120)
    const text2 = "b".repeat(120)
    await Promise.all([
      p1.keyboard.type(text1, { delay: 10 }),
      p2.keyboard.type(text2, { delay: 10 }),
    ])

    const expected = `${text1}${".".repeat(1000)}${text2}`
    await Promise.all([waitForValue(p1, expected, 8000), waitForValue(p2, expected, 8000)])
    assert.equal(roomState.room.getText(), expected)
    assert.equal(roomState.room.getText().length, 1240)
    await ctx1.close()
    await ctx2.close()
    console.log("ok   [Chromium] Test 1: 2 concurrent typists (1,000 base + 240 rapid keys) -> 0 chars lost!")
  }

  // ── Test 2: IME composition while remote peer edits mid-composition ──
  {
    const roomName = "ime-composition"
    const roomState = srv.getRoomState(roomName)
    const ctx1 = await browser.newContext()
    const ctx2 = await browser.newContext()
    const p1 = await ctx1.newPage()
    const p2 = await ctx2.newPage()

    await p1.goto(`${baseUrl}/?room=${roomName}`)
    await p2.goto(`${baseUrl}/?room=${roomName}`)
    await Promise.all([waitForConnected(p1), waitForConnected(p2)])

    await p1.locator("#editor").focus()
    await p1.evaluate(() => {
      const el = document.getElementById("editor")
      el.dispatchEvent(new CompositionEvent("compositionstart", { bubbles: true, data: "" }))
      const setter = Object.getOwnPropertyDescriptor(HTMLTextAreaElement.prototype, "value").set
      setter.call(el, "ni")
      el.setSelectionRange(2, 2)
      el.dispatchEvent(new Event("input", { bubbles: true }))
    })

    await p2.locator("#editor").focus()
    await p2.keyboard.type("REMOTE ", { delay: 5 })
    await waitForValue(p2, "REMOTE ")
    await new Promise((r) => setTimeout(r, 80))

    const midVal = await p1.locator("#editor").inputValue()
    assert.equal(midVal, "ni", `Expected untouched IME buffer "ni", got ${JSON.stringify(midVal)}`)

    await p1.evaluate(() => {
      const el = document.getElementById("editor")
      const setter = Object.getOwnPropertyDescriptor(HTMLTextAreaElement.prototype, "value").set
      setter.call(el, "你好")
      el.setSelectionRange(2, 2)
      el.dispatchEvent(new Event("input", { bubbles: true }))
      el.dispatchEvent(new CompositionEvent("compositionend", { bubbles: true, data: "你好" }))
    })

    await p1.waitForFunction(
      () => {
        const v = document.getElementById("editor")?.value
        return v === "REMOTE 你好" || v === "你好REMOTE "
      },
      undefined,
      { timeout: 5000 },
    )
    const final1 = await p1.locator("#editor").inputValue()
    await waitForValue(p2, final1)
    assert.equal(roomState.room.getText(), final1)
    assert.equal(final1.includes("ni"), false, `IME left stale pinyin: ${JSON.stringify(final1)}`)
    await ctx1.close()
    await ctx2.close()
    console.log(`ok   [Chromium] Test 2: IME composition mid-remote-edit -> ${JSON.stringify(final1)} (no "ni你好"!)`)
  }

  // ── Test 3: Live cloned tab sharing localStorage (NO Web Locks!) -> zero doubled offline draft ──
  {
    const roomName = "cloned-tab"
    const storageKey = "fugue-test-clone"
    const roomState = srv.getRoomState(roomName)
    const ctx = await browser.newContext()
    const tab1 = await ctx.newPage()

    await tab1.goto(`${baseUrl}/?room=${roomName}&storageKey=${storageKey}`)
    await waitForConnected(tab1)
    await tab1.locator("#editor").focus()
    await tab1.keyboard.type("hi")
    await tab1.waitForFunction(() => !window.__fugue.hasUnsyncedOps(), { timeout: 5000 })
    assert.equal(roomState.room.getText(), "hi")

    // Tab 1 goes offline and types " there" (saved immediately to per-instance draft in localStorage!)
    await tab1.evaluate(() => window.__fugue.goOffline())
    await tab1.keyboard.type(" there")
    assert.equal(await tab1.locator("#editor").inputValue(), "hi there")

    // Open Tab 2 in same BrowserContext while Tab 1 is still open offline -> Tab 2 loads "hi there"
    // with the exact same immutable op IDs and syncs it ONCE; then Tab 1 reconnects too!
    const tab2 = await ctx.newPage()
    await tab2.goto(`${baseUrl}/?room=${roomName}&storageKey=${storageKey}`)
    await waitForConnected(tab2)
    await waitForValue(tab2, "hi there")

    await tab1.evaluate(() => window.__fugue.goOnline())
    await Promise.all([waitForConnected(tab1), waitForValue(tab1, "hi there"), waitForValue(tab2, "hi there")])
    await tab1.waitForFunction(() => !window.__fugue.hasUnsyncedOps(), { timeout: 5000 })
    assert.equal(roomState.room.getText(), "hi there")
    await ctx.close()
    console.log('ok   [Chromium] Test 3: Live cloned tab (no Web Locks!) -> "hi there" (never doubled!)')
  }

  // ── Test 4: Reload-before-ack in real Chromium -> "hi!" never becomes "hi!!" ──
  {
    const roomName = "reload-before-ack"
    const storageKey = "fugue-test-reload"
    const roomState = srv.getRoomState(roomName)
    const ctx = await browser.newContext()
    const page = await ctx.newPage()

    await page.goto(`${baseUrl}/?room=${roomName}&storageKey=${storageKey}`)
    await waitForConnected(page)
    await page.locator("#editor").focus()
    await page.keyboard.type("hi")
    await page.waitForFunction(() => !window.__fugue.hasUnsyncedOps(), { timeout: 5000 })

    roomState.suppressNextAck = true
    await page.keyboard.type("!")
    const deadline = Date.now() + 5000
    while (roomState.room.getText() !== "hi!" && Date.now() < deadline) {
      await new Promise((r) => setTimeout(r, 15))
    }
    assert.equal(roomState.room.getText(), "hi!")
    assert.equal(await page.evaluate(() => window.__fugue.hasUnsyncedOps()), true)

    await page.reload()
    await waitForConnected(page)
    await page.waitForFunction(() => !window.__fugue.hasUnsyncedOps(), { timeout: 5000 })
    assert.equal(await page.locator("#editor").inputValue(), "hi!")
    assert.equal(roomState.room.getText(), "hi!")
    await ctx.close()
    console.log('ok   [Chromium] Test 4: Reload-before-ack -> "hi!" (never doubled!)')
  }

  // ── Test 5: Server 1011 save-failure recovery + Delete x2 & Undo x2 in real Chromium ──
  {
    const roomName = "save-fail-and-undo"
    const roomState = srv.getRoomState(roomName)
    const ctx1 = await browser.newContext()
    const ctx2 = await browser.newContext()
    const p1 = await ctx1.newPage()
    const p2 = await ctx2.newPage()

    await p1.goto(`${baseUrl}/?room=${roomName}`)
    await p2.goto(`${baseUrl}/?room=${roomName}`)
    await Promise.all([waitForConnected(p1), waitForConnected(p2)])

    roomState.failNextSave = true
    await p1.locator("#editor").focus()
    await p1.keyboard.type("hi there", { delay: 15 })
    await Promise.all([waitForValue(p1, "hi there", 6000), waitForValue(p2, "hi there", 6000)])
    assert.equal(roomState.room.getText(), "hi there")

    await p1.evaluate(() => {
      const el = document.getElementById("editor")
      el.focus()
      el.setSelectionRange(0, 0)
    })
    await p1.keyboard.press("Delete")
    await waitForValue(p1, "i there")
    await p1.keyboard.press("Delete")
    await waitForValue(p1, " there")
    await waitForValue(p2, " there")

    const undoKey = process.platform === "darwin" ? "Meta+z" : "Control+z"
    await p1.keyboard.press(undoKey)
    await waitForValue(p1, "i there")
    await p1.keyboard.press(undoKey)
    await waitForValue(p1, "hi there")
    await waitForValue(p2, "hi there")
    assert.equal(roomState.room.getText(), "hi there")
    await ctx1.close()
    await ctx2.close()
    console.log('ok   [Chromium] Test 5: 1011 save-failure recovery + Delete x2 / Undo x2 -> "hi there"!')
  }

  // ── Test 6: Vanilla `fugue-lemmascript/browser` (`bindTextarea` + `WebSocketSyncDriver`, zero React) ──
  {
    const vanillaBundle = await build({
      stdin: {
        contents: `
          import { SyncClient } from "./src/sync.ts"
          import { WebSocketSyncDriver, bindTextarea } from "./src/browser.ts"
          const params = new URLSearchParams(window.location.search)
          const room = params.get("room") || "vanilla"
          const wsUrl = (window.location.protocol === "https:" ? "wss://" : "ws://") + window.location.host + "/ws/" + room
          const textarea = document.createElement("textarea")
          textarea.id = "editor"
          document.getElementById("root").appendChild(textarea)
          const client = new SyncClient()
          let driver
          const binding = bindTextarea(textarea, client, {
            onLocalChunks: (chunks) => driver.sendChunks(chunks),
          })
          driver = new WebSocketSyncDriver(client, {
            url: wsUrl,
            onWelcomeMessage: (msg) => binding.applyWelcome(msg),
            onRemoteOpsMessage: (ops) => binding.applyRemoteOps(ops),
          })
          window.__fugue = { getStatus: () => driver.getStatus() }
          driver.connect()
        `,
        resolveDir: resolve("."),
        loader: "ts",
      },
      bundle: true,
      write: false,
      format: "esm",
      platform: "browser",
    })

    const roomName = "vanilla-browser"
    const roomState = srv.getRoomState(roomName)
    const ctx1 = await browser.newContext()
    const ctx2 = await browser.newContext()
    const p1 = await ctx1.newPage()
    const p2 = await ctx2.newPage()

    const serveVanilla = async (route) => {
      await route.fulfill({
        status: 200,
        contentType: "application/javascript; charset=utf-8",
        body: vanillaBundle.outputFiles[0].text,
      })
    }
    await p1.route("**/bundle.js", serveVanilla)
    await p2.route("**/bundle.js", serveVanilla)

    await p1.goto(`${baseUrl}/?room=${roomName}`)
    await p2.goto(`${baseUrl}/?room=${roomName}`)
    await Promise.all([waitForConnected(p1), waitForConnected(p2)])

    await p1.locator("#editor").focus()
    await p1.keyboard.type("vanilla ")
    await waitForValue(p2, "vanilla ")

    await p2.locator("#editor").focus()
    await p2.evaluate(() => {
      const el = document.getElementById("editor")
      el.setSelectionRange(el.value.length, el.value.length)
    })
    await p2.keyboard.type("works!")
    await Promise.all([waitForValue(p1, "vanilla works!"), waitForValue(p2, "vanilla works!")])
    assert.equal(roomState.room.getText(), "vanilla works!")
    await ctx1.close()
    await ctx2.close()
    console.log('ok   [Chromium] Test 6: Vanilla /browser (`bindTextarea` + `WebSocketSyncDriver`, zero React) -> "vanilla works!"')
  }

  // ── Test 7: React <StrictMode> offline draft reload x10 in real Chromium ──
  {
    const roomName = "strict-mode-draft"
    const storageKey = "fugue-test-strict"
    const ctx = await browser.newContext()
    const page = await ctx.newPage()

    for (let i = 0; i < 10; i++) {
      const draft = `strict-draft-${i}`
      await page.goto(`${baseUrl}/?room=${roomName}-${i}&storageKey=${storageKey}-${i}&strict=1`)
      await waitForConnected(page)
      await page.evaluate(() => window.__fugue.goOffline())
      await page.locator("#editor").focus()
      await page.keyboard.type(draft)
      await waitForValue(page, draft)

      await page.reload()
      await waitForConnected(page)
      await waitForValue(page, draft, 5000)
      assert.equal(srv.getRoomState(`${roomName}-${i}`).room.getText(), draft)
    }
    await ctx.close()
    console.log("ok   [Chromium] Test 7: React <StrictMode> offline draft reload (10/10 runs) -> 0 drafts dropped!")
  }

  // ── Test 8: Inline `url={() => ...}` in React <StrictMode> -> zero reconnect loop! ──
  {
    const roomName = "inline-url-stability"
    const roomState = srv.getRoomState(roomName)
    const ctx = await browser.newContext()
    const page = await ctx.newPage()

    await page.goto(`${baseUrl}/?room=${roomName}&inlineUrl=1&strict=1`)
    await waitForConnected(page)
    const connectsAfterMount = roomState.connectCount
    for (let i = 0; i < 10; i++) {
      await page.evaluate(() => window.__fugue.forceRerender())
      await new Promise((r) => setTimeout(r, 30))
    }
    await new Promise((r) => setTimeout(r, 300))
    assert.equal(
      roomState.connectCount,
      connectsAfterMount,
      `Inline url={() => ...} triggered reconnect loop (${connectsAfterMount} -> ${roomState.connectCount})`,
    )
    await ctx.close()
    console.log("ok   [Chromium] Test 8: Inline url={() => ...} under <StrictMode> -> 0 spurious reconnects!")
  }

  // ── Test 9: Two offline tabs sharing localStorage close -> Tab C recovers BOTH drafts! ──
  {
    const roomName = "two-offline-tabs-union"
    const storageKey = "fugue-test-two-offline"
    const ctx = await browser.newContext()
    const tabA = await ctx.newPage()
    const tabB = await ctx.newPage()

    await tabA.goto(`${baseUrl}/?room=${roomName}&storageKey=${storageKey}&strict=1`)
    await waitForConnected(tabA)
    await tabA.evaluate(() => window.__fugue.goOffline())

    await tabB.goto(`${baseUrl}/?room=${roomName}&storageKey=${storageKey}&strict=1`)
    await waitForConnected(tabB)
    await tabB.evaluate(() => window.__fugue.goOffline())

    await tabA.locator("#editor").focus()
    await tabA.keyboard.type("AAA")
    await waitForValue(tabA, "AAA")

    await tabB.locator("#editor").focus()
    await tabB.keyboard.type("BBB")
    await waitForValue(tabB, "BBB")

    await tabA.close()
    await tabB.close()

    const tabC = await ctx.newPage()
    await tabC.goto(`${baseUrl}/?room=${roomName}&storageKey=${storageKey}&strict=1`)
    await waitForConnected(tabC)
    await tabC.waitForFunction(
      () => {
        const v = document.getElementById("editor")?.value
        return v === "AAABBB" || v === "BBBAAA"
      },
      undefined,
      { timeout: 5000 },
    )
    const recovered = await tabC.locator("#editor").inputValue()
    assert.equal(srv.getRoomState(roomName).room.getText(), recovered)
    await ctx.close()
    console.log(`ok   [Chromium] Test 9: Two closed offline tabs -> Tab C merged BOTH drafts (${JSON.stringify(recovered)})!`)
  }

  // ── Test 10 (Review Must-Fix #2): Two live <Editor /> instances for the SAME note on ONE page x10! ──
  {
    const ctx = await browser.newContext()
    const page = await ctx.newPage()

    for (let i = 0; i < 10; i++) {
      const roomName = `two-editors-one-page-${i}`
      const storageKey = `fugue-test-two-ed-${i}`
      const draft = `shared-draft-${i}`

      // Seed an offline draft in localStorage first
      await page.goto(`${baseUrl}/?room=${roomName}&storageKey=${storageKey}&strict=1`)
      await waitForConnected(page)
      await page.evaluate(() => window.__fugue.goOffline())
      await page.locator("#editor").focus()
      await page.keyboard.type(draft)
      await waitForValue(page, draft)

      // Now mount TWO live useFugueTextarea editors for the SAME note on ONE page under <StrictMode>!
      await page.goto(`${baseUrl}/?room=${roomName}&storageKey=${storageKey}&strict=1&twoEditors=1`)
      await Promise.all([waitForConnected(page, "editor"), waitForConnected(page, "editor2")])
      await Promise.all([
        waitForValue(page, draft, 5000, "editor"),
        waitForValue(page, draft, 5000, "editor2"),
      ])
      await page.waitForFunction(
        () => !window.__fugueById.editor.hasUnsyncedOps() && !window.__fugueById.editor2.hasUnsyncedOps(),
        undefined,
        { timeout: 5000 },
      )
      assert.equal(
        srv.getRoomState(roomName).room.getText(),
        draft,
        `Run ${i}: two editors on one page doubled the draft!`,
      )
    }

    await ctx.close()
    console.log("ok   [Chromium] Test 10: Two live editors for same note on one page under <StrictMode> (10/10 runs) -> 0 doubled!")
  }

  // ── Test 11 (Review Round 3 Must-Fix #1): Switching notes NEVER leaks Note 1 into Note 2! ──
  {
    const ctx = await browser.newContext()
    const page = await ctx.newPage()

    // Case A: No storageKey — switch `url` prop in-place from note-1 to note-2
    const n1a = "switch-note-1a"
    const n2a = "switch-note-2a"
    srv.getRoomState(n2a)
    await page.goto(`${baseUrl}/?room=${n1a}&strict=1`)
    await waitForConnected(page)
    await page.locator("#editor").focus()
    await page.keyboard.type("SECRET NOTE 1")
    await page.waitForFunction(() => !window.__fugue.hasUnsyncedOps(), { timeout: 5000 })
    assert.equal(srv.getRoomState(n1a).room.getText(), "SECRET NOTE 1")

    await page.evaluate((next) => window.__fugue.switchRoom(next), n2a)
    await waitForConnected(page)
    await waitForValue(page, "", 5000)
    await new Promise((r) => setTimeout(r, 150))
    assert.equal(srv.getRoomState(n2a).room.getText(), "", "Note 2 received Note 1 text with no storageKey!")

    // Case B: Fixed storageKey — switch `url` prop from note-1b to note-2b
    const n1b = "switch-note-1b"
    const n2b = "switch-note-2b"
    srv.getRoomState(n2b)
    await page.goto(`${baseUrl}/?room=${n1b}&storageKey=fixed-key&strict=1`)
    await waitForConnected(page)
    await page.locator("#editor").focus()
    await page.keyboard.type("FIXED KEY NOTE 1")
    await page.waitForFunction(() => !window.__fugue.hasUnsyncedOps(), { timeout: 5000 })
    assert.equal(srv.getRoomState(n1b).room.getText(), "FIXED KEY NOTE 1")

    await page.evaluate((next) => window.__fugue.switchRoom(next), n2b)
    await waitForConnected(page)
    await waitForValue(page, "", 5000)
    await new Promise((r) => setTimeout(r, 150))
    assert.equal(srv.getRoomState(n2b).room.getText(), "", "Note 2 received Note 1 text with fixed storageKey!")

    // Case C: Fixed storageKey + inlineUrl (no urlScope) navigated to note-2c -> roomId mismatch blocks upload!
    const n1c = "switch-note-1c"
    const n2c = "switch-note-2c"
    srv.getRoomState(n2c)
    await page.goto(`${baseUrl}/?room=${n1c}&storageKey=fixed-inline&inlineUrl=1`)
    await waitForConnected(page)
    await page.locator("#editor").focus()
    await page.keyboard.type("INLINE NOTE 1")
    await page.waitForFunction(() => !window.__fugue.hasUnsyncedOps(), { timeout: 5000 })

    await page.goto(`${baseUrl}/?room=${n2c}&storageKey=fixed-inline&inlineUrl=1`)
    await page.waitForFunction(
      () => window.__fugue?.getRoomMismatch()?.reason === "room_id_mismatch",
      undefined,
      { timeout: 5000 },
    )
    assert.equal(srv.getRoomState(n2c).room.getText(), "", "Note 2 received Note 1 text despite roomId mismatch!")
    await ctx.close()
    console.log("ok   [Chromium] Test 11: Switching notes (no key, fixed key, inlineUrl) -> 0 bytes leaked into Note 2!")
  }

  // ── Test 12 (Review Round 3 Must-Fix #2): Rejected draft cleared on reload (never resurrects across 3 reloads!) ──
  {
    const roomName = "rejected-draft-no-resurrect"
    const storageKey = "fugue-test-reject-clear"
    const roomState = srv.getRoomState(roomName, { maxNodes: 6 }) // ROOT + 5 chars max
    const ctx = await browser.newContext()
    const page = await ctx.newPage()

    await page.goto(`${baseUrl}/?room=${roomName}&storageKey=${storageKey}&strict=1`)
    await waitForConnected(page)
    await page.locator("#editor").focus()
    await page.keyboard.type("abc")
    await page.waitForFunction(() => !window.__fugue.hasUnsyncedOps(), { timeout: 5000 })
    assert.equal(roomState.room.getText(), "abc")

    // Go offline and type 5 more chars (exceeds maxNodes=6), then reload -> rejected once & pruned!
    await page.evaluate(() => window.__fugue.goOffline())
    await page.keyboard.type("TOOLONG")
    await waitForValue(page, "abcTOOLONG")

    await page.reload()
    await page.waitForFunction(() => window.__fugue?.getRejectedDraft() !== null, undefined, { timeout: 5000 })
    await waitForValue(page, "abc", 5000)

    // Reload 3 more times -> rejected draft NEVER comes back, and a valid edit "!" syncs cleanly!
    for (let r = 0; r < 3; r++) {
      await page.reload()
      await waitForConnected(page)
      await new Promise((res) => setTimeout(res, 120))
      assert.equal(await page.evaluate(() => window.__fugue.getRejectedDraft()), null, `Reload ${r}: rejected draft resurrected!`)
      assert.equal(await page.locator("#editor").inputValue(), r === 0 ? "abc" : "abc!")
      if (r === 0) {
        await page.locator("#editor").focus()
        await page.evaluate(() => {
          const el = document.getElementById("editor")
          el.setSelectionRange(el.value.length, el.value.length)
        })
        await page.keyboard.type("!")
        await page.waitForFunction(() => !window.__fugue.hasUnsyncedOps(), { timeout: 5000 })
      }
    }
    assert.equal(roomState.room.getText(), "abc!")
    await ctx.close()
    console.log('ok   [Chromium] Test 12: Rejected offline draft cleared on rejection (0 resurrections across 3 reloads)!')
  }

  console.log("\nok   all 12 real-Chromium Playwright browser integration tests passed!")
} finally {
  await browser.close()
  await srv.stop()
}
