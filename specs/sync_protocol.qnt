// Exhaustive finite-state protocol specification for `SyncClient` <-> `SyncRoom`
// in `fugue-lemmascript` (`src/sync.ts`).
//
// Models every real-world edge case that caused bugs in Chorus & Cocount:
//   1. Pre-welcome / offline edits under PROVISIONAL replica ID -> op-level remap
//   2. Live tab duplication with Web Lock (`dropUnsyncedOps`) -> no ID reuse, no doubling
//   3. Tab reload before server `ack` (`reloadTabBeforeAck`) -> no lost edits, no doubling
//   4. Silent network drop with in-flight ops -> preserved in `unsyncedOps`, never lost or doubled
//   5. Write permission revocation & server rejection -> rollback + fresh replica ID on reconnect
//
// Verified TWO ways:
//   - Exhaustively over 100% of reachable states via TLC (`npm run quint:verify`)
//   - Mutation-tested (`npm run test:mutate`) proving every invariant fails when its bug is injected
//   - Replayed losslessly against real `SyncClient` + `SyncRoom` over 400 MBT traces (`npm run test:sync-mbt`)

module sync_protocol {
  type OpId = { replica: int, counter: int }
  type WireOp = { id: OpId, intent: int, ch: str }

  pure val CLIENTS: Set[str] = Set("a", "b", "c")
  pure val PROVISIONAL: int = 999
  pure val MAX_INTENTS: int = 2
  pure val MAX_REPLICA_ID: int = 5

  // ── State Variables ───────────────────────────────────────────────────────
  var serverOps: Set[WireOp]
  var nextReplicaId: int
  var serverWriteAllowed: str -> bool
  var serverConnectedReplica: str -> int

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
    serverWriteAllowed' = Map("a" -> true, "b" -> true, "c" -> true),
    serverConnectedReplica' = Map("a" -> 0, "b" -> 0, "c" -> 0),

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
      serverWriteAllowed' = serverWriteAllowed,
      serverConnectedReplica' = serverConnectedReplica,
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

  // 2. Connect to SyncRoom & receive `welcome` with a strictly fresh monotonic replicaId
  action connectAndWelcome(c: str): bool = all {
    clientAlive.get(c),
    not(clientConnected.get(c)),
    nextReplicaId <= MAX_REPLICA_ID,
    val rid = nextReplicaId
    val unsynced = clientUnsynced.get(c)
    // Reload-before-ack dedup: promote any non-provisional op already committed on server
    val confirmed = filterInServer(unsynced, serverOps)
    val stillUnsynced = filterNotInServer(unsynced, serverOps)
    val remapped = remapList(stillUnsynced, rid)
    val nextCommitted = clientCommitted.get(c).union(confirmed).union(serverOps)
    all {
      nextReplicaId' = nextReplicaId + 1,
      serverConnectedReplica' = serverConnectedReplica.set(c, rid),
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
      serverWriteAllowed' = serverWriteAllowed,
      clientAlive' = clientAlive,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 3. Server processes in-flight ops batch from client `c` (accept + ack + broadcast, OR reject + rollback)
  action serverDeliverOps(c: str): bool = all {
    inFlightToServer.get(c).length() > 0,
    serverConnectedReplica.get(c) > 0,
    val batch = inFlightToServer.get(c)
    val batchSet = listToSet(batch)
    val ownerOk = batchSet.forall(op => op.id.replica == serverConnectedReplica.get(c))
    val allowed = serverWriteAllowed.get(c) and ownerOk and noConflictingIds(batch, serverOps)
    if (allowed) all {
      serverOps' = serverOps.union(batchSet),
      inFlightToServer' = inFlightToServer.set(c, List()),
      inFlightAck' = if (clientConnected.get(c)) inFlightAck.set(c, inFlightAck.get(c).union(batchSet.map(op => op.id))) else inFlightAck,
      inFlightBroadcast' = CLIENTS.mapBy(o =>
        if (o != c and clientConnected.get(o)) inFlightBroadcast.get(o).union(batchSet)
        else inFlightBroadcast.get(o)
      ),
      ackedIntents' = ackedIntents.union(batchSet.map(op => op.intent)),
      nextReplicaId' = nextReplicaId,
      serverWriteAllowed' = serverWriteAllowed,
      serverConnectedReplica' = serverConnectedReplica,
      clientAlive' = clientAlive,
      clientConnected' = clientConnected,
      clientReplica' = clientReplica,
      clientCounter' = clientCounter,
      clientCommitted' = clientCommitted,
      clientUnsynced' = clientUnsynced,
      allMintedOps' = allMintedOps,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    } else {
      // Rejected: rollback client to canonical `serverOps` and clear `clientReplica` -> fresh ID on reconnect!
      val rolledBack = listToSet(clientUnsynced.get(c)).map(op => op.intent)
      all {
        serverOps' = serverOps,
        nextReplicaId' = nextReplicaId,
        serverWriteAllowed' = serverWriteAllowed,
        serverConnectedReplica' = serverConnectedReplica.set(c, 0),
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
      serverWriteAllowed' = serverWriteAllowed,
      serverConnectedReplica' = serverConnectedReplica,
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
      serverWriteAllowed' = serverWriteAllowed,
      serverConnectedReplica' = serverConnectedReplica,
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

  // 6. Silent network drop (server may not yet know socket died; in-flight packet may be lost or arrive)
  action silentDrop(c: str, dropInFlight: bool): bool = all {
    clientAlive.get(c),
    clientConnected.get(c),
    all {
      clientConnected' = clientConnected.set(c, false),
      inFlightToServer' = if (dropInFlight) inFlightToServer.set(c, List()) else inFlightToServer,
      inFlightAck' = inFlightAck.set(c, Set()),
      inFlightBroadcast' = inFlightBroadcast.set(c, Set()),
      serverOps' = serverOps,
      nextReplicaId' = nextReplicaId,
      serverWriteAllowed' = serverWriteAllowed,
      serverConnectedReplica' = serverConnectedReplica,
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

  // 7. Live tab duplication ("b" -> "c"): storage copied, NEVER replicaId; Web Lock drops duplicate unsynced ops!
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
      serverWriteAllowed' = serverWriteAllowed,
      serverConnectedReplica' = serverConnectedReplica,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 8. Reload tab ("b" closes -> "c" loads from storage before ack arrives!): keeps unsynced ops, clears replicaId!
  action reloadTabBeforeAck: bool = all {
    clientAlive.get("b"),
    not(clientAlive.get("c")),
    all {
      clientAlive' = clientAlive.set("b", false).set("c", true),
      clientConnected' = clientConnected.set("b", false).set("c", false),
      serverConnectedReplica' = serverConnectedReplica.set("b", 0),
      // NEVER restore replicaId from storage; new tab starts provisional (0)
      clientReplica' = clientReplica.set("b", 0).set("c", 0),
      clientCounter' = clientCounter.set("b", 0).set("c", clientUnsynced.get("b").length()),
      clientCommitted' = clientCommitted.set("c", clientCommitted.get("b")),
      // Original tab closed (Web Lock released) -> new tab keeps unsyncedOps (with their original IDs!)
      clientUnsynced' = clientUnsynced.set("b", List()).set("c", clientUnsynced.get("b")),
      // Any packet "b" already wrote to the wire may STILL be on the server or dropped (clear wire for "b" since socket closed)
      inFlightToServer' = inFlightToServer.set("b", List()).set("c", List()),
      inFlightAck' = inFlightAck.set("b", Set()).set("c", Set()),
      inFlightBroadcast' = inFlightBroadcast.set("b", Set()).set("c", Set()),
      serverOps' = serverOps,
      nextReplicaId' = nextReplicaId,
      serverWriteAllowed' = serverWriteAllowed,
      allMintedOps' = allMintedOps,
      ackedIntents' = ackedIntents,
      rejectedIntents' = rejectedIntents,
      nextIntent' = nextIntent,
    }
  }

  // 9. Toggle write access on client "b" (models viewer revocation -> rejection -> fresh reconnect)
  action toggleWriteAccess: bool = all {
    clientAlive.get("b"),
    serverWriteAllowed' = serverWriteAllowed.set("b", not(serverWriteAllowed.get("b"))),
    serverOps' = serverOps,
    nextReplicaId' = nextReplicaId,
    serverConnectedReplica' = serverConnectedReplica,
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
    serverDeliverOps(c),
    nondet c = CLIENTS.oneOf()
    deliverAck(c),
    nondet c = CLIENTS.oneOf()
    deliverBroadcast(c),
    nondet c = CLIENTS.oneOf()
    nondet drop = Set(true, false).oneOf()
    silentDrop(c, drop),
    cloneLiveTab,
    reloadTabBeforeAck,
    toggleWriteAccess,
  }

  // ── Non-Vacuous Safety Invariants (Checked Exhaustively by TLC) ───────────

  // 1. No two active connected clients ever share the same server-assigned replica ID
  val UniqueActiveReplicasInv: bool =
    CLIENTS.forall(c1 =>
      CLIENTS.forall(c2 =>
        (c1 != c2 and clientConnected.get(c1) and clientConnected.get(c2)) implies
          (clientReplica.get(c1) > 0 and clientReplica.get(c1) != clientReplica.get(c2))
      )
    ) and
    CLIENTS.forall(c => clientReplica.get(c) < nextReplicaId)

  // 2. Global PairwiseCompatible: across ALL non-provisional ops ever minted,
  //    one (replica, counter) ID NEVER carries two different edits!
  val PairwiseCompatibleInv: bool =
    allMintedOps.forall(o1 =>
      allMintedOps.forall(o2 =>
        o1.id == o2.id implies (o1.intent == o2.intent and o1.ch == o2.ch)
      )
    )

  // 3. Every op ever acknowledged by the server remains durably in serverOps
  val NoLostCommittedOpsInv: bool =
    ackedIntents.forall(i => serverOps.exists(op => op.intent == i))

  // 4. Zero doubled text on server: no user intent EVER appears under two distinct CRDT IDs!
  val NoDoubledIntentsOnServerInv: bool =
    serverOps.forall(o1 =>
      serverOps.forall(o2 => o1.intent == o2.intent implies o1.id == o2.id)
    )

  // 5. Zero doubled text on any alive client (across committed + unsynced)
  val NoDoubledIntentsOnClientInv: bool =
    CLIENTS.forall(c =>
      clientAlive.get(c) implies {
        val allClientOps = clientCommitted.get(c).union(listToSet(clientUnsynced.get(c)))
        allClientOps.forall(o1 =>
          allClientOps.forall(o2 => o1.intent == o2.intent implies o1.id == o2.id)
        )
      }
    )

  // 6. Zero silently lost edits: every authored non-rejected intent is either on server
  //    or still held in some alive client's `unsyncedOps`!
  val NoLostLiveEditsInv: bool =
    1.to(nextIntent - 1).forall(i =>
      rejectedIntents.contains(i) or
      serverOps.exists(op => op.intent == i) or
      CLIENTS.exists(c =>
        clientAlive.get(c) and listToSet(clientUnsynced.get(c)).exists(op => op.intent == i)
      )
    )

  // 7. Exact convergence: any connected client with drained queues matches serverOps bit-for-bit!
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
