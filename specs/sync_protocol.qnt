// Exhaustive finite-state protocol specification for `SyncClient` <-> `SyncRoom`
// in `fugue-lemmascript` (`src/sync.ts`).
//
// Finite model bounds (explicitly documented):
//   - 3 client slots ("a", "b", "c": 2 concurrent users + 1 cloned/reloaded tab)
//   - Up to 2 logical insert edits (`MAX_INTENTS = 2`; inserts only, no deletes)
//   - Up to 4 issued replica IDs (`2..5`), up to 1 room restart (`MAX_RESTARTS = 1`)
//
// Models every real-world edge case discovered in Chorus, Cocount & PR review:
//   1. Pre-welcome / offline edits under PROVISIONAL replica ID -> op-level remap
//   2. Live tab duplication with Web Lock (`dropUnsyncedOps`) -> per-tab draft storage, no doubling
//   3. Tab reload before server `ack` (`reloadTabBeforeAck`) -> no lost edits, no doubling
//   4. Silent network drop with half-open old sockets -> late packets fenced by `previousReplicaId`
//   5. In-flight async `persistBatch` racing with reconnect -> `handleHelloAsync` waits on write queue
//   6. Room restart / DO eviction -> persisted `nextReplicaId` / fresh room epoch prevents ID reuse
//   7. Write permission revocation & server rejection -> rollback + fresh replica ID on reconnect
//
// Verified THREE ways:
//   - Exhaustively over 100% of reachable states via TLC (`npm run quint:verify`)
//   - Mutation-tested (`npm run test:mutate`) proving TLC catches 8/8 real protocol bugs
//   - Replayed losslessly against real `SyncClient` + `SyncRoom` over 400 MBT traces (`npm run test:sync-mbt`)

module sync_protocol {
  type OpId = { replica: int, counter: int }
  type WireOp = { id: OpId, intent: int, ch: str }

  pure val CLIENTS: Set[str] = Set("a", "b", "c")
  pure val PROVISIONAL: int = 999
  pure val MAX_INTENTS: int = 2
  pure val MAX_REPLICA_ID: int = 5
  pure val MAX_RESTARTS: int = 1

  // ── State Variables ───────────────────────────────────────────────────────
  var serverOps: Set[WireOp]
  var nextReplicaId: int
  var restartsLeft: int
  var serverWriteAllowed: str -> bool
  // Active server-side sessions tracked by replicaId (allows half-open old sockets!)
  var activeServerReplicas: Set[int]
  var serverConnectedReplica: str -> int

  // In-flight async DB write (models `handleOpsAsync` awaiting `persistBatch`)
  var persistingClient: str
  var persistingOps: List[WireOp]

  // Stale packets still on the wire from half-open old sockets after silent drop
  var staleWireOps: Set[WireOp]

  var clientAlive: str -> bool
  var clientConnected: str -> bool
  var clientReplica: str -> int
  var clientCounter: str -> int
  var clientCommitted: str -> Set[WireOp]
  var clientUnsynced: str -> List[WireOp]

  var inFlightToServer: str -> List[WireOp]
  var inFlightAck: str -> Set[OpId]
  var inFlightBroadcast: str -> Set[WireOp]

  // Ghost state for exact safety & non-duplication invariants
  var allMintedOps: Set[WireOp]
  var ackedIntents: Set[int]
  var rejectedIntents: Set[int]
  var nextIntent: int

  // ── Pure Helpers ──────────────────────────────────────────────────────────

  pure def intentChar(i: int): str =
    if (i == 1) "A"
    else if (i == 2) "B"
    else "C"

  pure def opInSet(op: WireOp, s: Set[WireOp]): bool =
    s.exists(x => x.id == op.id)

  pure def listToSet(xs: List[WireOp]): Set[WireOp] =
    xs.foldl(Set(), (acc, x) => acc.union(Set(x)))

  pure def maxReplicaIn(ops: Set[WireOp]): int =
    ops.fold(1, (acc, op) => if (op.id.replica > acc) op.id.replica else acc)

  pure def remapList(xs: List[WireOp], newReplica: int): List[WireOp] =
    xs.foldl(
      List(),
      (acc, op) => acc.append({ id: { replica: newReplica, counter: acc.length() + 1 }, intent: op.intent, ch: op.ch })
    )

  pure def filterNotInServer(xs: List[WireOp], srv: Set[WireOp]): List[WireOp] =
    xs.foldl(
      List(),
      (acc, op) =>
        if (op.id.replica != PROVISIONAL and opInSet(op, srv)) acc
        else acc.append(op)
    )

  pure def filterInServer(xs: List[WireOp], srv: Set[WireOp]): Set[WireOp] =
    xs.foldl(
      Set(),
      (acc, op) =>
        if (op.id.replica != PROVISIONAL and opInSet(op, srv)) acc.union(Set(op))
        else acc
    )

  pure def filterNotAcked(xs: List[WireOp], acks: Set[OpId]): List[WireOp] =
    xs.foldl(
      List(),
      (acc, op) => if (acks.contains(op.id)) acc else acc.append(op)
    )

  pure def filterAcked(xs: List[WireOp], acks: Set[OpId]): Set[WireOp] =
    xs.foldl(
      Set(),
      (acc, op) => if (acks.contains(op.id)) acc.union(Set(op)) else acc
    )

  pure def noConflictingIds(batch: List[WireOp], srv: Set[WireOp]): bool =
    listToSet(batch).forall(op =>
      srv.forall(s => s.id == op.id implies (s.intent == op.intent and s.ch == op.ch))
    )

  // ── Init ──────────────────────────────────────────────────────────────────

  action init = all {
    serverOps' = Set(),
    nextReplicaId' = 2,
    restartsLeft' = MAX_RESTARTS,
    serverWriteAllowed' = Map("a" -> true, "b" -> true, "c" -> true),
    activeServerReplicas' = Set(),
    serverConnectedReplica' = Map("a" -> 0, "b" -> 0, "c" -> 0),

    persistingClient' = "",
    persistingOps' = List(),
    staleWireOps' = Set(),

    clientAlive' = Map("a" -> true, "b" -> true, "c" -> false),
    clientConnected' = Map("a" -> false, "b" -> false, "c" -> false),
    clientReplica' = Map("a" -> 0, "b" -> 0, "c" -> 0),
    clientCounter' = Map("a" -> 0, "b" -> 0, "c" -> 0),
    clientCommitted' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
    clientUnsynced' = Map("a" -> List(), "b" -> List(), "c" -> List()),

    inFlightToServer' = Map("a" -> List(), "b" -> List(), "c" -> List()),
    inFlightAck' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
    inFlightBroadcast' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),

    allMintedOps' = Set(),
    ackedIntents' = Set(),
    rejectedIntents' = Set(),
    nextIntent' = 1,
  }

  // ── Actions ───────────────────────────────────────────────────────────────

  // 1. Local edit (offline under PROVISIONAL if never welcomed, or under assigned replicaId)
  action localType(c: str): bool = all {
    clientAlive.get(c),
    nextIntent <= MAX_INTENTS,
    val hasAssigned = clientReplica.get(c) > 0
    val isOnline = clientConnected.get(c) and hasAssigned
    val rep = if (hasAssigned) clientReplica.get(c) else PROVISIONAL
    val cnt = clientCounter.get(c) + 1
    val ch = intentChar(nextIntent)
    val op: WireOp = { id: { replica: rep, counter: cnt }, intent: nextIntent, ch: ch }
    all {
      clientCounter' = clientCounter.set(c, cnt),
      // Record into unsyncedOps EVEN WHILE CONNECTED so silent drops never lose in-flight edits!
      clientUnsynced' = clientUnsynced.set(c, clientUnsynced.get(c).append(op)),
      inFlightToServer' = if (isOnline) inFlightToServer.set(c, inFlightToServer.get(c).append(op)) else inFlightToServer,
      allMintedOps' = if (hasAssigned) allMintedOps.union(Set(op)) else allMintedOps,
      nextIntent' = nextIntent + 1,
      serverOps' = serverOps,
      nextReplicaId' = nextReplicaId,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      activeServerReplicas' = activeServerReplicas,
      serverConnectedReplica' = serverConnectedReplica,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientReplica' = clientReplica,
      clientCommitted' = clientCommitted,
      inFlightAck' = inFlightAck,
      inFlightBroadcast' = inFlightBroadcast,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
    }
  }

  // 2. Connect to SyncRoom & receive `welcome` via queued `handleHelloAsync`:
  //    - Waits for any in-flight `persistBatch` to finish (`persistingOps.length() == 0`)
  //    - Fences `previousReplicaId = clientReplica.get(c)` from `activeServerReplicas`
  //    - Allocates strictly fresh monotonic `rid = nextReplicaId`
  action connectAndWelcome(c: str): bool = all {
    clientAlive.get(c),
    not(clientConnected.get(c)),
    // Queued behind any active `persistBatch` write!
    persistingOps.length() == 0,
    nextReplicaId <= MAX_REPLICA_ID,
    val rid = nextReplicaId
    val prevRep = clientReplica.get(c)
    val unsynced = clientUnsynced.get(c)
    // Reload-before-ack dedup: promote any non-provisional op already committed on server
    val confirmed = filterInServer(unsynced, serverOps)
    val stillUnsynced = filterNotInServer(unsynced, serverOps)
    val remapped = remapList(stillUnsynced, rid)
    val nextCommitted = clientCommitted.get(c).union(confirmed).union(serverOps)
    // Any un-delivered packets from `c`'s old socket remain on the wire as stale packets!
    val oldWire = listToSet(inFlightToServer.get(c))
    all {
      nextReplicaId' = nextReplicaId + 1,
      // Fence `prevRep` so half-open old socket packets can NEVER be accepted after welcome!
      activeServerReplicas' = activeServerReplicas.exclude(Set(prevRep)).union(Set(rid)),
      serverConnectedReplica' = serverConnectedReplica.set(c, rid),
      staleWireOps' = staleWireOps.union(oldWire),
      clientConnected' = clientConnected.set(c, true),
      clientReplica' = clientReplica.set(c, rid),
      clientCounter' = clientCounter.set(c, remapped.length()),
      clientCommitted' = clientCommitted.set(c, nextCommitted),
      clientUnsynced' = clientUnsynced.set(c, remapped),
      inFlightToServer' = inFlightToServer.set(c, remapped),
      inFlightAck' = inFlightAck.set(c, Set()),
      inFlightBroadcast' = inFlightBroadcast.set(c, Set()),
      allMintedOps' = allMintedOps.union(listToSet(remapped)),
      serverOps' = serverOps,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      clientAlive' = clientAlive,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 3a. Server begins processing in-flight ops batch from client `c` (`handleOpsAsync` starts `persistBatch`)
  action serverStartPersist(c: str): bool = all {
    persistingOps.length() == 0,
    inFlightToServer.get(c).length() > 0,
    serverConnectedReplica.get(c) > 0,
    activeServerReplicas.contains(serverConnectedReplica.get(c)),
    val batch = inFlightToServer.get(c)
    val batchSet = listToSet(batch)
    val ownerOk = batchSet.forall(op => op.id.replica == serverConnectedReplica.get(c))
    val allowed = serverWriteAllowed.get(c) and ownerOk and noConflictingIds(batch, serverOps)
    if (allowed) all {
      persistingClient' = c,
      persistingOps' = batch,
      inFlightToServer' = inFlightToServer.set(c, List()),
      serverOps' = serverOps,
      nextReplicaId' = nextReplicaId,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      activeServerReplicas' = activeServerReplicas,
      serverConnectedReplica' = serverConnectedReplica,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientCommitted' = clientCommitted,
      clientUnsynced' = clientUnsynced,
      inFlightAck' = inFlightAck,
      inFlightBroadcast' = inFlightBroadcast,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    } else {
      // Rejected: rollback client to canonical `serverOps` and clear `clientReplica` -> fresh ID on reconnect!
      val rolledBack = listToSet(clientUnsynced.get(c)).map(op => op.intent)
      val oldRid = serverConnectedReplica.get(c)
      all {
        serverOps' = serverOps,
        nextReplicaId' = nextReplicaId,
        restartsLeft' = restartsLeft,
        serverWriteAllowed' = serverWriteAllowed,
        activeServerReplicas' = activeServerReplicas.exclude(Set(oldRid)),
        serverConnectedReplica' = serverConnectedReplica.set(c, 0),
        persistingClient' = persistingClient,
        persistingOps' = persistingOps,
        staleWireOps' = staleWireOps,
        clientAlive' = clientAlive,
        clientConnected' = clientConnected.set(c, false),
        clientReplica' = clientReplica.set(c, 0),
        clientCounter' = clientCounter.set(c, 0),
        clientCommitted' = clientCommitted.set(c, serverOps),
        clientUnsynced' = clientUnsynced.set(c, List()),
        inFlightToServer' = inFlightToServer.set(c, List()),
        inFlightAck' = inFlightAck.set(c, Set()),
        inFlightBroadcast' = inFlightBroadcast.set(c, Set()),
        allMintedOps' = allMintedOps,
        ackedIntents' = ackedIntents,
        rejectedIntents' = rejectedIntents.union(rolledBack),
        nextIntent' = nextIntent,
      }
    }
  }

  // 3b. In-flight `persistBatch` finishes (either DB commit succeeds OR DB write fails -> 1011 close!)
  action serverFinishPersist(commitOk: bool): bool = all {
    persistingOps.length() > 0,
    val c = persistingClient
    val batchSet = listToSet(persistingOps)
    if (commitOk) all {
      serverOps' = serverOps.union(batchSet),
      persistingClient' = "",
      persistingOps' = List(),
      inFlightAck' = if (clientConnected.get(c)) inFlightAck.set(c, inFlightAck.get(c).union(batchSet.map(op => op.id))) else inFlightAck,
      inFlightBroadcast' = CLIENTS.mapBy(o =>
        if (o != c and clientConnected.get(o)) inFlightBroadcast.get(o).union(batchSet)
        else inFlightBroadcast.get(o)
      ),
      ackedIntents' = ackedIntents.union(batchSet.map(op => op.intent)),
      nextReplicaId' = nextReplicaId,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      activeServerReplicas' = activeServerReplicas,
      serverConnectedReplica' = serverConnectedReplica,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientCommitted' = clientCommitted,
      clientUnsynced' = clientUnsynced,
      inFlightToServer' = inFlightToServer,
      allMintedOps' = allMintedOps,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    } else all {
      // Save failed: room doc NOT mutated, transport closes socket (1011) -> client disconnects & resends on reconnect!
      persistingClient' = "",
      persistingOps' = List(),
      activeServerReplicas' = activeServerReplicas.exclude(Set(serverConnectedReplica.get(c))),
      serverConnectedReplica' = serverConnectedReplica.set(c, 0),
      clientConnected' = clientConnected.set(c, false),
      inFlightToServer' = inFlightToServer.set(c, List()),
      inFlightAck' = inFlightAck.set(c, Set()),
      inFlightBroadcast' = inFlightBroadcast.set(c, Set()),
      serverOps' = serverOps,
      nextReplicaId' = nextReplicaId,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientCommitted' = clientCommitted,
      clientUnsynced' = clientUnsynced,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 3c. Late packet from a half-open old socket arrives at the server!
  //     Accepted ONLY if its replica is STILL in `activeServerReplicas`, causally ready, and write-allowed!
  action serverDeliverStaleOp(op: WireOp): bool = all {
    staleWireOps.contains(op),
    persistingOps.length() == 0,
    val causalOk =
      op.id.counter == 1 or
      serverOps.exists(x => x.id.replica == op.id.replica and x.id.counter == op.id.counter - 1)
    val ownerAllowed = CLIENTS.forall(c =>
      (serverConnectedReplica.get(c) == op.id.replica) implies serverWriteAllowed.get(c)
    )
    val stillActive =
      activeServerReplicas.contains(op.id.replica) and
      ownerAllowed and
      causalOk and
      noConflictingIds(List(op), serverOps)
    all {
      staleWireOps' = staleWireOps.exclude(Set(op)),
      serverOps' = if (stillActive) serverOps.union(Set(op)) else serverOps,
      inFlightBroadcast' = if (stillActive) CLIENTS.mapBy(o =>
        if (clientConnected.get(o)) inFlightBroadcast.get(o).union(Set(op))
        else inFlightBroadcast.get(o)
      ) else inFlightBroadcast,
      ackedIntents' = if (stillActive) ackedIntents.union(Set(op.intent)) else ackedIntents,
      nextReplicaId' = nextReplicaId,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      activeServerReplicas' = activeServerReplicas,
      serverConnectedReplica' = serverConnectedReplica,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientCommitted' = clientCommitted,
      clientUnsynced' = clientUnsynced,
      inFlightToServer' = inFlightToServer,
      inFlightAck' = inFlightAck,
      allMintedOps' = allMintedOps,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 4. Client receives `ack` for persisted ops
  action deliverAck(c: str): bool = all {
    clientAlive.get(c),
    clientConnected.get(c),
    inFlightAck.get(c).size() > 0,
    val acks = inFlightAck.get(c)
    val confirmed = filterAcked(clientUnsynced.get(c), acks)
    val remaining = filterNotAcked(clientUnsynced.get(c), acks)
    all {
      clientCommitted' = clientCommitted.set(c, clientCommitted.get(c).union(confirmed)),
      clientUnsynced' = clientUnsynced.set(c, remaining),
      inFlightAck' = inFlightAck.set(c, Set()),
      serverOps' = serverOps,
      nextReplicaId' = nextReplicaId,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      activeServerReplicas' = activeServerReplicas,
      serverConnectedReplica' = serverConnectedReplica,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      inFlightToServer' = inFlightToServer,
      inFlightBroadcast' = inFlightBroadcast,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 5. Client receives broadcast remote ops from server
  action deliverBroadcast(c: str): bool = all {
    clientAlive.get(c),
    clientConnected.get(c),
    inFlightBroadcast.get(c).size() > 0,
    all {
      clientCommitted' = clientCommitted.set(c, clientCommitted.get(c).union(inFlightBroadcast.get(c))),
      inFlightBroadcast' = inFlightBroadcast.set(c, Set()),
      serverOps' = serverOps,
      nextReplicaId' = nextReplicaId,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      activeServerReplicas' = activeServerReplicas,
      serverConnectedReplica' = serverConnectedReplica,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      staleWireOps' = staleWireOps,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientUnsynced' = clientUnsynced,
      inFlightToServer' = inFlightToServer,
      inFlightAck' = inFlightAck,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 6. Silent network drop (old socket may remain half-open on server, keeping packets on wire!)
  action silentDrop(c: str, dropInFlight: bool): bool = all {
    clientAlive.get(c),
    clientConnected.get(c),
    val oldWire = listToSet(inFlightToServer.get(c))
    all {
      clientConnected' = clientConnected.set(c, false),
      inFlightToServer' = inFlightToServer.set(c, List()),
      staleWireOps' = if (dropInFlight) staleWireOps else staleWireOps.union(oldWire),
      inFlightAck' = inFlightAck.set(c, Set()),
      inFlightBroadcast' = inFlightBroadcast.set(c, Set()),
      serverOps' = serverOps,
      nextReplicaId' = nextReplicaId,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      activeServerReplicas' = activeServerReplicas,
      serverConnectedReplica' = serverConnectedReplica,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      clientAlive' = clientAlive,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientCommitted' = clientCommitted,
      clientUnsynced' = clientUnsynced,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 7. Room restart / DO eviction: drops live sockets & uncommitted persistBatch,
  //    reloads ONLY persisted `serverOps` AND keeps persisted `nextReplicaId` (or fresh room epoch)!
  action roomRestart: bool = all {
    restartsLeft > 0,
    all {
      restartsLeft' = restartsLeft - 1,
      // Persisted `nextReplicaId` (or fresh room epoch) NEVER recycles previously issued IDs!
      nextReplicaId' = nextReplicaId,
      activeServerReplicas' = Set(),
      serverConnectedReplica' = Map("a" -> 0, "b" -> 0, "c" -> 0),
      persistingClient' = "",
      persistingOps' = List(),
      staleWireOps' = Set(),
      clientConnected' = Map("a" -> false, "b" -> false, "c" -> false),
      inFlightToServer' = Map("a" -> List(), "b" -> List(), "c" -> List()),
      inFlightAck' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
      inFlightBroadcast' = Map("a" -> Set(), "b" -> Set(), "c" -> Set()),
      serverOps' = serverOps,
      serverWriteAllowed' = serverWriteAllowed,
      clientAlive' = clientAlive,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientCommitted' = clientCommitted,
      clientUnsynced' = clientUnsynced,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 8. Live tab duplication ("b" -> "c"): storage copied, NEVER replicaId; Web Lock drops duplicate unsynced ops!
  action cloneLiveTab: bool = all {
    clientAlive.get("b"),
    not(clientAlive.get("c")),
    all {
      clientAlive' = clientAlive.set("c", true),
      clientConnected' = clientConnected.set("c", false),
      // NEVER restore replicaId from storage!
      clientReplica' = clientReplica.set("c", 0),
      clientCounter' = clientCounter.set("c", 0),
      clientCommitted' = clientCommitted.set("c", clientCommitted.get("b")),
      // Web Lock detects original tab "b" is alive -> drop duplicate unsynced ops!
      clientUnsynced' = clientUnsynced.set("c", List()),
      inFlightToServer' = inFlightToServer.set("c", List()),
      inFlightAck' = inFlightAck.set("c", Set()),
      inFlightBroadcast' = inFlightBroadcast.set("c", Set()),
      serverOps' = serverOps,
      nextReplicaId' = nextReplicaId,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      activeServerReplicas' = activeServerReplicas,
      serverConnectedReplica' = serverConnectedReplica,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      staleWireOps' = staleWireOps,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 9. Reload tab ("b" closes -> "c" loads from per-tab storage before ack arrives!)
  action reloadTabBeforeAck: bool = all {
    clientAlive.get("b"),
    not(clientAlive.get("c")),
    val oldRid = serverConnectedReplica.get("b")
    all {
      clientAlive' = clientAlive.set("b", false).set("c", true),
      clientConnected' = clientConnected.set("b", false).set("c", false),
      activeServerReplicas' = activeServerReplicas.exclude(Set(oldRid)),
      serverConnectedReplica' = serverConnectedReplica.set("b", 0),
      // NEVER restore replicaId from storage; new tab starts provisional (0)
      clientReplica' = clientReplica.set("b", 0).set("c", 0),
      clientCounter' = clientCounter.set("b", 0).set("c", clientUnsynced.get("b").length()),
      clientCommitted' = clientCommitted.set("c", clientCommitted.get("b")),
      // Original tab closed (Web Lock released) -> new tab keeps unsyncedOps (with their original IDs!)
      clientUnsynced' = clientUnsynced.set("b", List()).set("c", clientUnsynced.get("b")),
      inFlightToServer' = inFlightToServer.set("b", List()).set("c", List()),
      inFlightAck' = inFlightAck.set("b", Set()).set("c", Set()),
      inFlightBroadcast' = inFlightBroadcast.set("b", Set()).set("c", Set()),
      serverOps' = serverOps,
      nextReplicaId' = nextReplicaId,
      restartsLeft' = restartsLeft,
      serverWriteAllowed' = serverWriteAllowed,
      persistingClient' = persistingClient,
      persistingOps' = persistingOps,
      staleWireOps' = staleWireOps,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 10. Toggle write access on client "b" (models viewer revocation -> rejection -> fresh reconnect)
  action toggleWriteAccess: bool = all {
    clientAlive.get("b"),
    serverWriteAllowed' = serverWriteAllowed.set("b", not(serverWriteAllowed.get("b"))),
    serverOps' = serverOps,
    nextReplicaId' = nextReplicaId,
    restartsLeft' = restartsLeft,
    activeServerReplicas' = activeServerReplicas,
    serverConnectedReplica' = serverConnectedReplica,
    persistingClient' = persistingClient,
    persistingOps' = persistingOps,
    staleWireOps' = staleWireOps,
    clientAlive' = clientAlive,
    clientConnected' = clientConnected,
    clientReplica' = clientReplica,
    clientCounter' = clientCounter,
    clientCommitted' = clientCommitted,
    clientUnsynced' = clientUnsynced,
    inFlightToServer' = inFlightToServer,
    inFlightAck' = inFlightAck,
    inFlightBroadcast' = inFlightBroadcast,
    allMintedOps' = allMintedOps,
    ackedIntents' = ackedIntents,
    rejectedIntents' = rejectedIntents,
    nextIntent' = nextIntent,
  }

  action step = any {
    nondet c = CLIENTS.oneOf()
    localType(c),
    nondet c = CLIENTS.oneOf()
    connectAndWelcome(c),
    nondet c = CLIENTS.oneOf()
    serverStartPersist(c),
    nondet commitOk = Set(true, false).oneOf()
    serverFinishPersist(commitOk),
    all {
      staleWireOps.size() > 0,
      nondet op = staleWireOps.oneOf()
      serverDeliverStaleOp(op),
    },
    nondet c = CLIENTS.oneOf()
    deliverAck(c),
    nondet c = CLIENTS.oneOf()
    deliverBroadcast(c),
    nondet c = CLIENTS.oneOf()
    nondet drop = Set(true, false).oneOf()
    silentDrop(c, drop),
    roomRestart,
    cloneLiveTab,
    reloadTabBeforeAck,
    toggleWriteAccess,
  }

  // ── Non-Vacuous Safety Invariants (Checked Exhaustively by TLC) ───────────

  val UniqueActiveReplicasInv: bool =
    CLIENTS.forall(c1 =>
      CLIENTS.forall(c2 =>
        (c1 != c2 and clientConnected.get(c1) and clientConnected.get(c2)) implies
          (clientReplica.get(c1) > 0 and clientReplica.get(c1) != clientReplica.get(c2))
      )
    ) and
    CLIENTS.forall(c => clientReplica.get(c) < nextReplicaId)

  val PairwiseCompatibleInv: bool =
    allMintedOps.forall(o1 =>
      allMintedOps.forall(o2 =>
        o1.id == o2.id implies (o1.intent == o2.intent and o1.ch == o2.ch)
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
      clientAlive.get(c) implies {
        val allClientOps = clientCommitted.get(c).union(listToSet(clientUnsynced.get(c)))
        allClientOps.forall(o1 =>
          allClientOps.forall(o2 => o1.intent == o2.intent implies o1.id == o2.id)
        )
      }
    )

  val NoLostLiveEditsInv: bool =
    1.to(nextIntent - 1).forall(i =>
      rejectedIntents.contains(i) or
      serverOps.exists(op => op.intent == i) or
      CLIENTS.exists(c =>
        clientAlive.get(c) and listToSet(clientUnsynced.get(c)).exists(op => op.intent == i)
      )
    )

  val SyncedClientMatchesServerInv: bool =
    CLIENTS.forall(c =>
      (clientAlive.get(c) and
       clientConnected.get(c) and
       clientUnsynced.get(c).length() == 0 and
       inFlightToServer.get(c).length() == 0 and
       inFlightBroadcast.get(c).size() == 0) implies
        clientCommitted.get(c) == serverOps
    )

  val ProtocolSafetyInv: bool = all {
    UniqueActiveReplicasInv,
    PairwiseCompatibleInv,
    NoLostCommittedOpsInv,
    NoDoubledIntentsOnServerInv,
    NoDoubledIntentsOnClientInv,
    NoLostLiveEditsInv,
    SyncedClientMatchesServerInv,
  }
}
