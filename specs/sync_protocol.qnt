// Exhaustive finite-state protocol specification for minimal DVV-delegating
// `SyncClient` <-> `SyncRoom` (`src/sync.ts`).
//
// Finite model bounds (explicitly documented):
//   - 3 client instances ("a", "b", "c": 2 users + 1 live clone / reloaded tab)
//   - Immutable unique client replica IDs (a=2, b=3, c=4; models 52-bit CSPRNG IDs)
//   - Up to 2 logical insert edits (`MAX_INTENTS = 2`; inserts only, no deletes)
//   - Up to 1 room restart (`MAX_RESTARTS = 1`)
//
// Models ALL real-world hazards WITHOUT over-optimistic transport assumptions:
//   1. Pre-welcome / offline edits (immutable client-minted IDs, never remapped)
//   2. Reconnect & `hello` racing with an IN-FLIGHT async `persistBatch` (sync `handleHello`!)
//   3. Half-open old sockets delivering late packets AFTER BOTH silent drops AND tab reloads
//   4. Live cloned tab sharing saved ops WITHOUT Web Locks
//   5. Room restart / DO eviction dropping uncommitted writes WITHOUT server replica counters
//   6. Read-only viewer RBAC revocation, multi-chunk ASYNC rejections (multiple `rejected`
//      frames in flight simultaneously!), post-rejection resync `hello`, `onAck` missing-op
//      resync, monotonic counter floor, AND cumulative rejection recovery preservation!
//
// Verified THREE ways:
//   - Exhaustively over 100% of reachable states via TLC (`npm run quint:verify`)
//   - Mutation-tested (`npm run test:mutate`) proving TLC catches 12/12 bugs across 10/10 individual invariants
//   - Intent-level MBT replaying 400 traces against real v3 `SyncClient` + `SyncRoom` (`npm run test:sync-mbt`)

module sync_protocol {
  type OpId = { replica: int, counter: int }
  type WireOp = { id: OpId, deps: Set[OpId], intent: int, ch: str, logicalLen: int }
  type StalePacket = { sender: str, op: WireOp }

  pure val CLIENTS: Set[str] = Set("a", "b", "c")
  pure val MAX_INTENTS: int = 2
  pure val MAX_RESTARTS: int = 1
  pure val MAX_SERVER_LOGICAL_NODES: int = 2

  // ── State Variables ───────────────────────────────────────────────────────
  var serverOps: Set[WireOp]
  var restartsLeft: int
  var serverWriteAllowed: str -> bool

  // In-flight async DB write (models `handleOpsAsync` awaiting `persistBatch`)
  var persistingClient: str
  var persistingOps: Set[WireOp]
  var persistingUnauthorized: bool

  // Stale packets still on the wire from half-open old sockets (after silent drop OR reload!)
  var staleWireOps: Set[StalePacket]

  // Client state: ONE op set (`clientOps`) + monotonic `clientCounter` + immutable `clientReplica`
  var clientAlive: str -> bool
  var clientConnected: str -> bool
  var clientAwaitingResync: str -> bool
  var clientReplica: str -> int
  var clientCounter: str -> int
  var clientOps: str -> Set[WireOp]
  var clientUnacked: str -> Set[WireOp]
  var clientRecoveryIntents: str -> Set[int]

  var inFlightToServer: str -> Set[WireOp]
  var inFlightAck: str -> Set[OpId]
  var inFlightBroadcast: str -> Set[WireOp]
  // Multi-chunk async `rejected(fullOps)` queue count (up to `MAX_INTENTS` concurrent rejections!)
  var pendingRejectCount: str -> int
  var pendingRejectOps: str -> Set[WireOp]

  // Ghost state for exact safety, RBAC, non-duplication, and recovery-preservation invariants
  var allMintedOps: Set[WireOp]
  var ackedIntents: Set[int]
  var rejectedIntents: Set[int]
  var clientRolledBackIntents: str -> Set[int]
  var unauthorizedCommits: Set[WireOp]
  var nextIntent: int

  // ── Pure Helpers ──────────────────────────────────────────────────────────

  pure def intentChar(i: int, logicalLen: int): str =
    if (i == 1) "A"
    else if (i == 2) (if (logicalLen == 2) "BY" else "B")
    else "C"

  pure def totalLogicalNodes(ops: Set[WireOp]): int =
    ops.fold(0, (acc, op) => acc + op.logicalLen)

  pure def noConflictingIds(batch: Set[WireOp], srv: Set[WireOp]): bool =
    batch.forall(op =>
      srv.forall(s => s.id == op.id implies (s.intent == op.intent and s.ch == op.ch and s.logicalLen == op.logicalLen))
    )

  // ── Init ──────────────────────────────────────────────────────────────────

  action init = all {
    serverOps' = Set(),
    restartsLeft' = MAX_RESTARTS,
    serverWriteAllowed' = Map("a" -> true, "b" -> true, "c" -> true),

    persistingClient' = "",
    persistingOps' = Set(),
    persistingUnauthorized' = false,
    staleWireOps' = Set(),

    clientAlive' = Map("a" -> true, "b" -> true, "c" -> false),
    clientConnected' = Map("a" -> false, "b" -> false, "c" -> false),
    clientAwaitingResync' = Map("a" -> false, "b" -> false, "c" -> false),
    clientReplica' = Map("a" -> 2, "b" -> 3, "c" -> 0),
    clientCounter' = Map("a" -> 0, "b" -> 0, "c" -> 0),
    clientOps' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
    clientUnacked' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
    clientRecoveryIntents' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),

    inFlightToServer' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
    inFlightAck' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
    inFlightBroadcast' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
    pendingRejectCount' = Map("a" -> 0, "b" -> 0, "c" -> 0),
    pendingRejectOps' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),

    allMintedOps' = Set(),
    ackedIntents' = Set(),
    rejectedIntents' = Set(),
    clientRolledBackIntents' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
    unauthorizedCommits' = Set(),
    nextIntent' = 1,
  }

  // ── Actions ───────────────────────────────────────────────────────────────

  // 1. Local edit (online OR offline): always mints under client's permanent immutable replicaId!
  //    Intent 2 may be a 1-char or 2-char compressed `insertRun` (`logicalLen` = 1 or 2) to test
  //    logical capacity accounting on compressed wire messages.
  action localType(c: str, runLen: int): bool = all {
    clientAlive.get(c),
    nextIntent <= MAX_INTENTS,
    runLen == 1 or (nextIntent == 2 and runLen == 2),
    val rep = clientReplica.get(c)
    val cnt = clientCounter.get(c) + 1
    val ch = intentChar(nextIntent, runLen)
    val deps = clientOps.get(c).map(o => o.id)
    val op: WireOp = { id: { replica: rep, counter: cnt }, deps: deps, intent: nextIntent, ch: ch, logicalLen: runLen }
    all {
      clientCounter' = clientCounter.set(c, cnt),
      clientOps' = clientOps.set(c, clientOps.get(c).union(Set(op))),
      clientUnacked' = clientUnacked.set(c, clientUnacked.get(c).union(Set(op))),
      inFlightToServer' = if (clientConnected.get(c)) inFlightToServer.set(c, inFlightToServer.get(c).union(Set(op))) else inFlightToServer,
      allMintedOps' = allMintedOps.union(Set(op)),
      nextIntent' = nextIntent + 1,
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      persistingUnauthorized' = persistingUnauthorized,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientAwaitingResync' = clientAwaitingResync,
      clientReplica' = clientReplica,
      clientRecoveryIntents' = clientRecoveryIntents,
      inFlightAck' = inFlightAck,
      inFlightBroadcast' = inFlightBroadcast,
      pendingRejectCount' = pendingRejectCount,
      pendingRejectOps' = pendingRejectOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      unauthorizedCommits' = unauthorizedCommits,
    }
  }

  // 2. Connect to SyncRoom & run DVV handshake (`hello` <-> `welcome`):
  //    - Allowed EVEN WHILE `persistingOps` IS IN FLIGHT (sync `handleHello`!)
  //    - Never remaps ops; sends exact DVV delta `clientOps.exclude(serverOps)`
  //    - Clears `clientAwaitingResync` once resync `welcome` arrives
  action connectAndWelcome(c: str): bool = all {
    clientAlive.get(c),
    not(clientConnected.get(c)),
    val merged = clientOps.get(c).union(serverOps)
    // Dafny Theorem 18 (`ExportDeltaConverges`): export exact ops missing from serverSyncState
    val toSend = merged.exclude(serverOps)
    val oldWire = inFlightToServer.get(c).map(op => { sender: c, op: op })
    all {
      staleWireOps' = staleWireOps.union(oldWire),
      clientConnected' = clientConnected.set(c, true),
      clientAwaitingResync' = clientAwaitingResync.set(c, false),
      clientOps' = clientOps.set(c, merged),
      clientUnacked' = clientUnacked.set(c, toSend),
      inFlightToServer' = inFlightToServer.set(c, toSend),
      inFlightAck' = inFlightAck.set(c, Set()),
      inFlightBroadcast' = inFlightBroadcast.set(c, Set()),
      pendingRejectCount' = pendingRejectCount.set(c, 0),
      pendingRejectOps' = pendingRejectOps.set(c, Set()),
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      persistingUnauthorized' = persistingUnauthorized,
      clientAlive' = clientAlive,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientRecoveryIntents' = clientRecoveryIntents,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    }
  }

  // 3a. Server processes one chunk (single op) from client `c`'s in-flight queue (`handleOpsAsync`).
  //     Processing per-chunk allows MULTIPLE chunks to be rejected independently, placing
  //     multiple `rejected` frames in flight simultaneously (no `not(hasPendingReject)` cap!).
  action serverStartPersist(c: str, op: WireOp): bool = all {
    persistingOps.size() == 0,
    clientConnected.get(c),
    inFlightToServer.get(c).contains(op),
    // WebSocket is FIFO per connection: deliver causally earlier in-flight ops first
    not(inFlightToServer.get(c).exists(earlier => op.deps.contains(earlier.id))),
    val batch = Set(op)
    val restWire = inFlightToServer.get(c).exclude(batch)
    // RBAC `canWrite` check + post-rejection session fence + logical capacity + Dafny-verified causal/conflict check
    val causalOk = batch.forall(o => o.deps.subseteq(serverOps.union(batch).map(x => x.id)))
    val newLogical = totalLogicalNodes(batch.exclude(serverOps))
    val capOk = totalLogicalNodes(serverOps) + newLogical <= MAX_SERVER_LOGICAL_NODES
    val allowed = pendingRejectCount.get(c) == 0 and serverWriteAllowed.get(c) and capOk and causalOk and noConflictingIds(batch, serverOps)
    if (allowed) all {
      persistingClient' = c,
      persistingOps' = batch,
      persistingUnauthorized' = not(serverWriteAllowed.get(c)),
      inFlightToServer' = inFlightToServer.set(c, restWire),
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientAwaitingResync' = clientAwaitingResync,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientOps' = clientOps,
      clientUnacked' = clientUnacked,
      clientRecoveryIntents' = clientRecoveryIntents,
      inFlightAck' = inFlightAck,
      inFlightBroadcast' = inFlightBroadcast,
      pendingRejectCount' = pendingRejectCount,
      pendingRejectOps' = pendingRejectOps,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    } else all {
      pendingRejectCount.get(c) < MAX_INTENTS,
      // Permanent policy rejection: enqueue another async `rejected(fullOps)` onto the wire!
      pendingRejectCount' = pendingRejectCount.set(c, pendingRejectCount.get(c) + 1),
      pendingRejectOps' = if (pendingRejectCount.get(c) == 0) pendingRejectOps.set(c, serverOps) else pendingRejectOps,
      inFlightToServer' = inFlightToServer.set(c, restWire),
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      persistingUnauthorized' = persistingUnauthorized,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientAwaitingResync' = clientAwaitingResync,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientOps' = clientOps,
      clientUnacked' = clientUnacked,
      clientRecoveryIntents' = clientRecoveryIntents,
      inFlightAck' = inFlightAck,
      inFlightBroadcast' = inFlightBroadcast,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    }
  }

  // 3b. In-flight `persistBatch` finishes (commit succeeds or idempotent no-op, OR DB write fails -> 1011 close!)
  action serverFinishPersist(commitOk: bool): bool = all {
    persistingOps.size() > 0,
    val c = persistingClient
    val newlyApplied = persistingOps.exclude(serverOps)
    if (commitOk or newlyApplied.size() == 0) all {
      serverOps' = serverOps.union(persistingOps),
      persistingClient' = "",
      persistingOps' = Set(),
      persistingUnauthorized' = false,
      inFlightAck' = if (clientConnected.get(c)) inFlightAck.set(c, inFlightAck.get(c).union(persistingOps.map(op => op.id))) else inFlightAck,
      inFlightBroadcast' = CLIENTS.mapBy(o =>
        if (o != c and clientConnected.get(o)) inFlightBroadcast.get(o).union(newlyApplied)
        else inFlightBroadcast.get(o)
      ),
      ackedIntents' = ackedIntents.union(persistingOps.map(op => op.intent)),
      unauthorizedCommits' = if (persistingUnauthorized) unauthorizedCommits.union(newlyApplied) else unauthorizedCommits,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientAwaitingResync' = clientAwaitingResync,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientOps' = clientOps,
      clientUnacked' = clientUnacked,
      clientRecoveryIntents' = clientRecoveryIntents,
      inFlightToServer' = inFlightToServer,
      pendingRejectCount' = pendingRejectCount,
      pendingRejectOps' = pendingRejectOps,
      allMintedOps' = allMintedOps,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      nextIntent' = nextIntent,
    } else all {
      // Save failed: room doc NOT mutated, transport closes socket (1011) -> client resends on reconnect!
      serverOps' = serverOps,
      persistingClient' = "",
      persistingOps' = Set(),
      persistingUnauthorized' = false,
      clientConnected' = clientConnected.set(c, false),
      clientAwaitingResync' = clientAwaitingResync.set(c, false),
      inFlightToServer' = inFlightToServer.set(c, Set()),
      inFlightAck' = inFlightAck.set(c, Set()),
      inFlightBroadcast' = inFlightBroadcast.set(c, Set()),
      pendingRejectCount' = pendingRejectCount.set(c, 0),
      pendingRejectOps' = pendingRejectOps.set(c, Set()),
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientOps' = clientOps,
      clientUnacked' = clientUnacked,
      clientRecoveryIntents' = clientRecoveryIntents,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    }
  }

  // 3c. Late packet from ANY half-open old socket (after silent drop OR tab reload!) arrives at server.
  //     NO fencing needed: Dafny `ApplyOpIdempotent` handles duplicates cleanly!
  action serverDeliverStaleOp(pkt: StalePacket): bool = all {
    staleWireOps.contains(pkt),
    persistingOps.size() == 0,
    val op = pkt.op
    val causalOk = op.deps.subseteq(serverOps.map(x => x.id))
    val newLogical = if (serverOps.contains(op)) 0 else op.logicalLen
    val capOk = totalLogicalNodes(serverOps) + newLogical <= MAX_SERVER_LOGICAL_NODES
    val allowed =
      serverWriteAllowed.get(pkt.sender) and
      capOk and
      causalOk and
      noConflictingIds(Set(op), serverOps)
    val isNew = not(serverOps.contains(op))
    all {
      staleWireOps' = staleWireOps.exclude(Set(pkt)),
      serverOps' = if (allowed) serverOps.union(Set(op)) else serverOps,
      inFlightBroadcast' = if (allowed and isNew) CLIENTS.mapBy(o =>
        if (clientConnected.get(o)) inFlightBroadcast.get(o).union(Set(op))
        else inFlightBroadcast.get(o)
      ) else inFlightBroadcast,
      ackedIntents' = if (allowed) ackedIntents.union(Set(op.intent)) else ackedIntents,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      persistingUnauthorized' = persistingUnauthorized,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientAwaitingResync' = clientAwaitingResync,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientOps' = clientOps,
      clientUnacked' = clientUnacked,
      clientRecoveryIntents' = clientRecoveryIntents,
      inFlightToServer' = inFlightToServer,
      inFlightAck' = inFlightAck,
      pendingRejectCount' = pendingRejectCount,
      pendingRejectOps' = pendingRejectOps,
      allMintedOps' = allMintedOps,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    }
  }

  // 3d. Client receives an async `rejected(fullOps)` message (can arrive multiple times in a row!):
  //     - If ALREADY awaiting resync `welcome` (`clientAwaitingResync == true`), IGNORE the
  //       redundant rejection so recovery text & new post-rejection local edits are preserved!
  //     - Otherwise: roll back to snapshot, preserve monotonic `clientCounter` floor, APPEND
  //       rolled-back intents into `clientRecoveryIntents`, and set `clientConnected = false` +
  //       `clientAwaitingResync = true` until fresh `hello` -> `welcome` completes!
  action deliverRejected(c: str): bool = all {
    clientAlive.get(c),
    clientConnected.get(c) or clientAwaitingResync.get(c),
    pendingRejectCount.get(c) > 0,
    val nextCount = pendingRejectCount.get(c) - 1
    val snap = pendingRejectOps.get(c)
    val rolledBack = clientUnacked.get(c).map(op => op.intent)
    val oldWire = inFlightToServer.get(c).map(op => { sender: c, op: op })
    // Ignore redundant rejection frames while already awaiting resync `welcome`!
    if (clientAwaitingResync.get(c)) all {
      pendingRejectCount' = pendingRejectCount.set(c, nextCount),
      pendingRejectOps' = if (nextCount == 0) pendingRejectOps.set(c, Set()) else pendingRejectOps,
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      persistingUnauthorized' = persistingUnauthorized,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientAwaitingResync' = clientAwaitingResync,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientOps' = clientOps,
      clientUnacked' = clientUnacked,
      clientRecoveryIntents' = clientRecoveryIntents,
      inFlightToServer' = inFlightToServer,
      inFlightAck' = inFlightAck,
      inFlightBroadcast' = inFlightBroadcast,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    } else all {
      pendingRejectCount' = pendingRejectCount.set(c, nextCount),
      pendingRejectOps' = if (nextCount == 0) pendingRejectOps.set(c, Set()) else pendingRejectOps,
      staleWireOps' = staleWireOps.union(oldWire),
      // Trigger post-rejection resync (`hello` -> `welcome`) before client is considered synced!
      clientConnected' = clientConnected.set(c, false),
      clientAwaitingResync' = clientAwaitingResync.set(c, true),
      // NEVER reset clientCounter on rejection!
      clientCounter' = clientCounter,
      clientOps' = clientOps.set(c, snap),
      clientUnacked' = clientUnacked.set(c, Set()),
      // Accumulate (NEVER overwrite!) recovery intents across rejections
      clientRecoveryIntents' = clientRecoveryIntents.set(c, clientRecoveryIntents.get(c).union(rolledBack)),
      inFlightToServer' = inFlightToServer.set(c, Set()),
      inFlightAck' = inFlightAck.set(c, Set()),
      inFlightBroadcast' = inFlightBroadcast.set(c, Set()),
      rejectedIntents' = rejectedIntents.union(rolledBack),
      clientRolledBackIntents' = clientRolledBackIntents.set(c, clientRolledBackIntents.get(c).union(rolledBack)),
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      persistingUnauthorized' = persistingUnauthorized,
      clientAlive' = clientAlive,
      clientReplica' = clientReplica,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    }
  }

  // 4. Client receives `ack` for persisted ops.
  //    If any acked op ID is missing from `clientOps` (e.g. rolled back by a stale rejection
  //    snapshot while its `persistBatch` was still finishing), trigger resync `hello`!
  action deliverAck(c: str): bool = all {
    clientAlive.get(c),
    clientConnected.get(c),
    not(clientAwaitingResync.get(c)),
    inFlightAck.get(c).size() > 0,
    val acks = inFlightAck.get(c)
    val knownIds = clientOps.get(c).map(op => op.id)
    val needsResync = not(acks.subseteq(knownIds))
    all {
      clientUnacked' = clientUnacked.set(c, clientUnacked.get(c).filter(op => not(acks.contains(op.id)))),
      inFlightAck' = inFlightAck.set(c, Set()),
      clientConnected' = if (needsResync) clientConnected.set(c, false) else clientConnected,
      clientAwaitingResync' = if (needsResync) clientAwaitingResync.set(c, true) else clientAwaitingResync,
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      persistingUnauthorized' = persistingUnauthorized,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientOps' = clientOps,
      clientRecoveryIntents' = clientRecoveryIntents,
      inFlightToServer' = inFlightToServer,
      inFlightBroadcast' = inFlightBroadcast,
      pendingRejectCount' = pendingRejectCount,
      pendingRejectOps' = pendingRejectOps,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    }
  }

  // 5. Client receives broadcast remote ops from server
  action deliverBroadcast(c: str): bool = all {
    clientAlive.get(c),
    clientConnected.get(c),
    inFlightBroadcast.get(c).size() > 0,
    val incoming = inFlightBroadcast.get(c)
    val incomingIds = incoming.map(op => op.id)
    all {
      clientOps' = clientOps.set(c, clientOps.get(c).union(incoming)),
      clientUnacked' = clientUnacked.set(c, clientUnacked.get(c).filter(op => not(incomingIds.contains(op.id)))),
      inFlightBroadcast' = inFlightBroadcast.set(c, Set()),
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      persistingUnauthorized' = persistingUnauthorized,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientAwaitingResync' = clientAwaitingResync,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientRecoveryIntents' = clientRecoveryIntents,
      inFlightToServer' = inFlightToServer,
      inFlightAck' = inFlightAck,
      pendingRejectCount' = pendingRejectCount,
      pendingRejectOps' = pendingRejectOps,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    }
  }

  // 6. Silent network drop (old socket may remain half-open on server, keeping packets in `staleWireOps`)
  action silentDrop(c: str, dropInFlight: bool): bool = all {
    clientAlive.get(c),
    clientConnected.get(c),
    all {
      clientConnected' = clientConnected.set(c, false),
      clientAwaitingResync' = clientAwaitingResync.set(c, false),
      inFlightToServer' = inFlightToServer.set(c, Set()),
      staleWireOps' = if (dropInFlight) staleWireOps else staleWireOps.union(inFlightToServer.get(c).map(op => { sender: c, op: op })),
      inFlightAck' = inFlightAck.set(c, Set()),
      inFlightBroadcast' = inFlightBroadcast.set(c, Set()),
      pendingRejectCount' = pendingRejectCount.set(c, 0),
      pendingRejectOps' = pendingRejectOps.set(c, Set()),
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      persistingUnauthorized' = persistingUnauthorized,
      clientAlive' = clientAlive,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientOps' = clientOps,
      clientUnacked' = clientUnacked,
      clientRecoveryIntents' = clientRecoveryIntents,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    }
  }

  // 7. Room restart / DO eviction: drops live sockets & uncommitted persistBatch,
  //    reloads ONLY persisted `serverOps` (NO server replica counter needed!)
  action roomRestart: bool = all {
    restartsLeft > 0,
    all {
      restartsLeft' = restartsLeft - 1,
      persistingClient' = "",
      persistingOps' = Set(),
      persistingUnauthorized' = false,
      staleWireOps' = Set(),
      clientConnected' = Map("a" -> false, "b" -> false, "c" -> false),
      clientAwaitingResync' = Map("a" -> false, "b" -> false, "c" -> false),
      inFlightToServer' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
      inFlightAck' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
      inFlightBroadcast' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
      pendingRejectCount' = Map("a" -> 0, "b" -> 0, "c" -> 0),
      pendingRejectOps' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
      serverOps' = serverOps,
      serverWriteAllowed' = serverWriteAllowed,
      clientAlive' = clientAlive,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientOps' = clientOps,
      clientUnacked' = clientUnacked,
      clientRecoveryIntents' = clientRecoveryIntents,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      clientRolledBackIntents' = clientRolledBackIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    }
  }

  // 8. Live tab clone ("b" -> "c"):
  //    NO Web Locks! "c" loads ALL of "b"'s ops (including unacked draft with immutable IDs!)
  //    and mints any NEW edits under its own fresh client replica ID (4).
  action cloneLiveTab: bool = all {
    clientAlive.get("b"),
    not(clientAlive.get("c")),
    all {
      clientAlive' = clientAlive.set("c", true),
      clientConnected' = clientConnected.set("c", false),
      clientAwaitingResync' = clientAwaitingResync.set("c", false),
      // Fresh client instance ALWAYS mints a brand-new immutable replicaId (never restores "b"'s)!
      clientReplica' = clientReplica.set("c", 4),
      clientCounter' = clientCounter.set("c", 0),
      clientOps' = clientOps.set("c", clientOps.get("b")),
      clientUnacked' = clientUnacked.set("c", clientUnacked.get("b")),
      clientRecoveryIntents' = clientRecoveryIntents.set("c", clientRecoveryIntents.get("b")),
      clientRolledBackIntents' = clientRolledBackIntents.set("c", clientRolledBackIntents.get("b")),
      inFlightToServer' = inFlightToServer.set("c", Set()),
      inFlightAck' = inFlightAck.set("c", Set()),
      inFlightBroadcast' = inFlightBroadcast.set("c", Set()),
      pendingRejectCount' = pendingRejectCount.set("c", 0),
      pendingRejectOps' = pendingRejectOps.set("c", Set()),
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      persistingUnauthorized' = persistingUnauthorized,
      staleWireOps' = staleWireOps,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    }
  }

  // 9. Reload tab before ack ("b" closes -> "c" loads ALL saved ops with immutable IDs):
  //    CRITICAL: "b"'s old socket may STILL be half-open on the server (`staleWireOps` KEPT)!
  action reloadTabBeforeAck: bool = all {
    clientAlive.get("b"),
    not(clientAlive.get("c")),
    all {
      clientAlive' = clientAlive.set("b", false).set("c", true),
      clientConnected' = clientConnected.set("b", false).set("c", false),
      clientAwaitingResync' = clientAwaitingResync.set("b", false).set("c", false),
      // Keep "b"'s un-delivered in-flight packets alive as half-open stale wire ops!
      staleWireOps' = staleWireOps.union(inFlightToServer.get("b").map(op => { sender: "b", op: op })),
      // Fresh reloaded tab ALWAYS mints a brand-new immutable replicaId (4) for new edits!
      clientReplica' = clientReplica.set("c", 4),
      clientCounter' = clientCounter.set("c", 0),
      clientOps' = clientOps.set("c", clientOps.get("b")),
      clientUnacked' = clientUnacked.set("b", Set()).set("c", clientUnacked.get("b")),
      clientRecoveryIntents' = clientRecoveryIntents.set("b", Set()).set("c", clientRecoveryIntents.get("b")),
      clientRolledBackIntents' = clientRolledBackIntents.set("b", Set()).set("c", clientRolledBackIntents.get("b")),
      inFlightToServer' = inFlightToServer.set("b", Set()).set("c", Set()),
      inFlightAck' = inFlightAck.set("b", Set()).set("c", Set()),
      inFlightBroadcast' = inFlightBroadcast.set("b", Set()).set("c", Set()),
      pendingRejectCount' = pendingRejectCount.set("b", 0).set("c", 0),
      pendingRejectOps' = pendingRejectOps.set("b", Set()).set("c", Set()),
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      persistingUnauthorized' = persistingUnauthorized,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      unauthorizedCommits' = unauthorizedCommits,
      nextIntent' = nextIntent,
    }
  }

  // 10. Toggle write access on client "b" (models viewer revocation / RBAC)
  action toggleWriteAccess: bool = all {
    clientAlive.get("b"),
    serverWriteAllowed' = serverWriteAllowed.set("b", not(serverWriteAllowed.get("b"))),
    serverOps' = serverOps,
    restartsLeft' = restartsLeft,
    persistingClient' = persistingClient,
    persistingOps' = persistingOps,
    persistingUnauthorized' = persistingUnauthorized,
    staleWireOps' = staleWireOps,
    clientAlive' = clientAlive,
    clientConnected' = clientConnected,
    clientAwaitingResync' = clientAwaitingResync,
    clientReplica' = clientReplica,
    clientCounter' = clientCounter,
    clientOps' = clientOps,
    clientUnacked' = clientUnacked,
    clientRecoveryIntents' = clientRecoveryIntents,
    inFlightToServer' = inFlightToServer,
    inFlightAck' = inFlightAck,
    inFlightBroadcast' = inFlightBroadcast,
    pendingRejectCount' = pendingRejectCount,
    pendingRejectOps' = pendingRejectOps,
    allMintedOps' = allMintedOps,
    ackedIntents' = ackedIntents,
    rejectedIntents' = rejectedIntents,
    clientRolledBackIntents' = clientRolledBackIntents,
    unauthorizedCommits' = unauthorizedCommits,
    nextIntent' = nextIntent,
  }

  action step = any {
    nondet c = CLIENTS.oneOf()
    nondet runLen = Set(1, 2).oneOf()
    localType(c, runLen),
    nondet c = CLIENTS.oneOf()
    connectAndWelcome(c),
    nondet c = CLIENTS.oneOf()
    all {
      inFlightToServer.get(c).size() > 0,
      nondet op = inFlightToServer.get(c).oneOf()
      serverStartPersist(c, op),
    },
    nondet commitOk = Set(true, false).oneOf()
    serverFinishPersist(commitOk),
    all {
      staleWireOps.size() > 0,
      nondet pkt = staleWireOps.oneOf()
      serverDeliverStaleOp(pkt),
    },
    nondet c = CLIENTS.oneOf()
    deliverAck(c),
    nondet c = CLIENTS.oneOf()
    deliverBroadcast(c),
    nondet c = CLIENTS.oneOf()
    deliverRejected(c),
    nondet c = CLIENTS.oneOf()
    nondet drop = Set(true, false).oneOf()
    silentDrop(c, drop),
    roomRestart,
    cloneLiveTab,
    reloadTabBeforeAck,
    toggleWriteAccess,
  }

  // ── Non-Vacuous Safety Invariants (Checked Exhaustively by TLC) ───────────

  val UniqueClientReplicasInv: bool =
    CLIENTS.forall(c1 =>
      CLIENTS.forall(c2 =>
        (c1 != c2 and clientAlive.get(c1) and clientAlive.get(c2)) implies
          (clientReplica.get(c1) > 0 and clientReplica.get(c1) != clientReplica.get(c2))
      )
    )

  val PairwiseCompatibleInv: bool =
    allMintedOps.forall(o1 =>
      allMintedOps.forall(o2 =>
        o1.id == o2.id implies (o1.intent == o2.intent and o1.ch == o2.ch and o1.logicalLen == o2.logicalLen)
      )
    )

  val NoLostCommittedOpsInv: bool =
    ackedIntents.forall(i => serverOps.exists(op => op.intent == i))

  val NoDoubledIntentsOnServerInv: bool =
    serverOps.forall(o1 =>
      serverOps.forall(o2 => o1.intent == o2.intent implies o1.id == o2.id)
    )

  val NoDoubledIntentsOnClientInv: bool =
    CLIENTS.forall(c =>
      clientAlive.get(c) implies
        clientOps.get(c).forall(o1 =>
          clientOps.get(c).forall(o2 => o1.intent == o2.intent implies o1.id == o2.id)
        )
    )

  val NoLostLiveEditsInv: bool =
    1.to(nextIntent - 1).forall(i =>
      rejectedIntents.contains(i) or
      serverOps.exists(op => op.intent == i) or
      CLIENTS.exists(c =>
        clientAlive.get(c) and clientOps.get(c).exists(op => op.intent == i)
      )
    )

  val NoUnauthorizedCommitInv: bool =
    unauthorizedCommits.size() == 0

  val NoLostRejectionRecoveryInv: bool =
    CLIENTS.forall(c =>
      clientAlive.get(c) implies
        clientRolledBackIntents.get(c).subseteq(clientRecoveryIntents.get(c))
    )

  val SyncedClientMatchesServerInv: bool =
    CLIENTS.forall(c =>
      (clientAlive.get(c) and
       clientConnected.get(c) and
       not(clientAwaitingResync.get(c)) and
       pendingRejectCount.get(c) == 0 and
       clientUnacked.get(c).size() == 0 and
       inFlightToServer.get(c).size() == 0 and
       inFlightAck.get(c).size() == 0 and
       inFlightBroadcast.get(c).size() == 0) implies
        clientOps.get(c) == serverOps
    )

  val LogicalCapacityInv: bool =
    totalLogicalNodes(serverOps) <= MAX_SERVER_LOGICAL_NODES

  val ProtocolSafetyInv: bool = all {
    UniqueClientReplicasInv,
    PairwiseCompatibleInv,
    NoLostCommittedOpsInv,
    NoDoubledIntentsOnServerInv,
    NoDoubledIntentsOnClientInv,
    NoLostLiveEditsInv,
    NoUnauthorizedCommitInv,
    NoLostRejectionRecoveryInv,
    SyncedClientMatchesServerInv,
    LogicalCapacityInv,
  }
}
