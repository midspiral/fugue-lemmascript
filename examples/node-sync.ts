/**
 * Minimal Node.js example consuming `fugue-lemmascript` directly from source.
 *
 * Run with:
 *   npm run example:node
 */

import assert from "node:assert/strict"
import { FugueDoc, applyTextDiff } from "fugue-lemmascript"

const alice = new FugueDoc(1)
const bob = new FugueDoc(2)

// Reactive subscription (works in Node or UI frameworks)
let aliceNotifications = 0
const unsub = alice.subscribe(() => {
  aliceNotifications += 1
})

// 1. Shared base text
bob.applyRemoteOps(alice.insert(0, "Local-first []"))
const aliceCursor = alice.createAnchor(13, "right") // between '[' and ']'

// 2. Concurrent offline edits at the exact same position
applyTextDiff(alice, "Local-first [hello]")
bob.insert(13, "world")

// 3. Dotted Version Vector delta sync (only missing ops cross the wire)
const deltaAB = alice.exportDelta(bob.getSyncState())
const deltaBA = bob.exportDelta(alice.getSyncState())
bob.applyDelta(deltaAB)
alice.applyDelta(deltaBA)

assert.equal(alice.toString(), bob.toString())
assert.equal(FugueDoc.treesEqual(alice, bob), true)

// 4. Local undo + snapshot persistence round-trip
bob.applyRemoteOps(alice.undo())
assert.equal(alice.toString(), "Local-first [world]")
assert.equal(bob.toString(), "Local-first [world]")

const restored = FugueDoc.load(bob.save())
assert.equal(FugueDoc.treesEqual(restored, alice), true)

unsub()

console.log("ok   examples/node-sync.ts")
console.log(`     synced delta: Alice->Bob (${deltaAB.length} ops), Bob->Alice (${deltaBA.length} ops)`)
console.log(`     after Alice undo: ${JSON.stringify(alice.toString())}`)
console.log(`     resolved Alice anchor: offset ${alice.resolveAnchor(aliceCursor)}`)
console.log(`     Alice subscriber notifications: ${aliceNotifications}`)
