# Sub-property Audit Run: scratch copies, trailing followers, exclusive store ownership, single-acquisition reads

**Batch**: `security-properties.md#isolation-of-auxiliary-and-scratch-state-instances` (children) and `#commit-path-serialization-and-consistent-snapshots/single-acquisition-consistent-reads`

**Items audited**:
- A (Scratch copies never write through — template assembly, mempool admission and projection operate on clones whose mutations never reach live coin, bridge or history state): **the claim's intent holds, but the wording does not.** Bridge and history projections use real deep-copy scratch objects. Mempool admission and template placement are read-only. The coin-state projection is *not* a clone: it applies to the live engine and reverts. That revert is exact (with a preflight and a root check) and nothing can observe the intermediate state, but a fault on that path is absorbed by `Reopen()` with no latch. This gap is the existing issue `template-projection-absorbs-coin-state-faults-via-reopen-without-latch`. No new issue.
- B (Trailing followers stay bound to the active chain — trailing instances revert to the fork and reconcile on reorg, and check their root against the header at their height): **the argument closes for apply and for reconcile.** Every forward step is root-checked against the header at that height (follower) or the header with that hash (producer). Positions are tracked by hash, and an unidentifiable position leads to a rebuild or Stalled. Two gaps remain. Reverts are not root-checked, and a blocked follow-up apply can leave the follower serving an unchecked reverted state (existing issue `trailing-replica-revert-not-checked-against-parent-header-root`). The producer replica also ignores `FailedOpen()` and feeds its unrecovered allocator into witness building (**new Info issue filed**).
- C (Exclusive store ownership — each durable store is opened and mutated by exactly one engine instance in one process): **the argument closes.** A datadir `.lock` is taken before `NodeContext` exists. Each store directory has exactly one owning object. Every reopen or rebuild destroys the old handle before reopening or `remove_all`. All writers of the shared non-LevelDB `aggregates/` store run under `cs_main`. No issue.
- D (Single-acquisition consistent reads — every multi-part answer (proof with block hash, floor with tip, registry with tip identity) is assembled under one lock acquisition so all parts describe the same tip): **the argument closes except for one known gap.** Registry, eligibility, anchor snapshot, header info, chain info, aggregate status, raw-transaction and frontier-status answers each use one acquisition. Bridge membership, history proof, aggregate bytes and getblock read several times but key every read to one hash. `getmembershipproof` mixes branches across two acquisitions (existing issue `membership-proof-and-blockhash-read-under-separate-locks-mix-branches`). `getfinalityinfo` reads the floor, tip height and floor backing in separate acquisitions. Monotonicity keeps that answer from contradicting itself, so I did not file it (details below).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Bridge projection on a value-copy scratch`: every projection or packing path works on `BridgeState::ProjectionScratch()` or on a default-constructed `BridgeState`. Neither is backed by a directory, has snapshots, or shares a pointer with the live state. **Holds.**
- Inside A: `Live-engine coin-state projection exactly reverted and unobservable`: `ProjectPlacedStateRoot` applies to live `m_state` under `cs_main` and reverts through `RevertPlaced` (with the `validate_placed_undo` preflight) plus `back == expected_back`. Nothing reaches disk without `Checkpoint`, which the projection never calls. **Holds on the success path.** On the fault path it reopens with no latch (existing issue). A REJECTED self-revert inside `apply_block_placed` is not root-checked by the projection, but the connect path does not check it either (see observations).
- Inside A: `Read-only producer-side views`: `AssignPlacement` (const `ICoinState&`), `ComputeRingTransition` (local ring), `FrontierRootOfAncestry` (local `HistoryArchive` plus a hash-keyed cache), mempool liveness oracle, release admission (const `BridgeState&` under `cs_main`). **Holds.**
- Inside B: `Forward replay root-checked at every height`. **Holds** for both replicas.
- Inside B: `Revert root-checked`. **Gap**, existing issue.
- Inside B: `Position identity by hash, not height`: follower under `cs_main`; producer hash-keyed with a parent-link check. **Holds.**
- Inside B: `Reopen honours the store's own open verdict`. **Gap for the producer** (new Info issue); holds for the follower.
- Inside C: `Cross-process exclusion`: datadir `.lock` plus LevelDB LOCK. **Holds.**
- Inside C: `In-process single instance per directory, old handle closed before reopen or wipe`. **Holds.**
- Inside D: `Hash-keyed multi-step answers`. **Holds** for history proof, bridge membership, aggregate bytes and getblock.
- Inside D: `Replica-served answers labelled by the replica's own identity`. **Gap** (existing membership issue).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; the property paragraph and full tree.
- Failure modes: "Auxiliary or scratch state instances write through to or drift from live state" (all children) and "Commit-path serialization or snapshot consistency broken" (all children).
- Prior runs: `finality-floor-isolation-serialization-light-client.md` (the parents' run) and `startup-reconcile-recovery-discipline-fault-poisoning-verdicts.md` (producer `FailedOpen` observation). Existing issues: template-projection, trailing-replica-revert, membership-proof.
- Code read:
  - `chainstate/bridge_state.{hpp,cpp}` (members, caches, `ProjectionScratch`, `ProjectOnto`, `RevertTo`);
  - `node/node_context.cpp`: `PruneUnappliableBridgeTxs`, `ProjectedBridgeRoot*`, `GetBlockTemplate`, `ConnectAssembledBlock`, `AssignPlacementForMint`, `DeriveV9Transition`, `ComputeRingTransition`, `FrontierRootOfAncestry`, `ProjectPlacedStateRoot`, `PackReleaseMempoolBatches`, `Startup` store opens, `with_tip_lock`, `BuildProducerEnv`, `DriveFrontier`, `ProduceBundleUpTo`, `UpdateForReorg` tail, `CommitAggregate`, aggregate accept, `HeldAggregateForBlockHex`, `ActiveAggregateBytes`, `GetBridgeMembership`, `GetBlockHeaderInfo`, `GetBlockchainInfo`, `GetBridgeEligibility`, `GetBridgeRegistrationDetails`, `GetAnchorSnapshot`, `GetConfirmedTx`, `GetBlockBody`, `GetAggproofStatus`;
  - `ledger/coin_state.cpp` (`OpenDurableInto`, `ApplyPlaced`, `RevertPlaced`, `Checkpoint`, `Reopen`);
  - `consensus/indexed_engine_inc.hpp` (`apply_block_placed`, `validate_placed_undo`, `revert_placed*`, `reopen`); `consensus/state_engine.hpp` `root()`, `reopen()`;
  - `node/frontier_state.hpp`, `node/frontier_follower.cpp`, `node/producer_trailing.hpp`, `node/node_producer_env.hpp`, `node/producer_pointer.hpp`; `consensus/fold/witness_emitter.cpp` (`BuildStateWitnesses`, `AssembleWitnessBundle`); `chainstate/aggregate_store.{hpp,cpp}`; `node/history_service.hpp` (ownership); `node/init.cpp` (datadir lock, init order); `mempool/mempool.cpp` and `release_admission.cpp` (state access);
  - `rpc/light_serve.cpp` (allowlist); `rpc/node_rpc.cpp`: getaggregatebytes, getcoin, getrawtransaction, getblock, getblockheader, getblockchaininfo, getfinalityinfo, getaggproofinfo, getfrontierinfo, gethistoryproof, getanchor, and the handlers of getchaintxstats, getblockstats and getmininginfo.

## Argument summary

### A — Scratch copies never write through

Claim, strongest reading: no template, mint, mempool-admission or projection path leaves any mutation in live `m_state`, `m_bridge` or `m_history`, in RAM or on disk, and no other reader observes a transient one.

1. **Bridge.** `ProjectionScratch()` (bridge_state.cpp:762-771) copy-assigns `m_registry` and `m_nullifier` into a new `BridgeState`. Both are `specie_core` structs of `std::map` leaves and `std::vector` journals, which are value types (registry_tree.hpp:43-45, nullifier_tree.hpp:38-40). It also copies `m_nullifier_keys` (`unordered_set`), `m_reg_words` (`std::map`) and the two `std::optional` root caches. It does **not** copy `m_dir` (so the scratch is non-durable and `Persist` cannot target `bridge/`), `m_snapshots`, `m_binding` or the `shared_ptr` encode cache. No pointer or handle is shared. Callers:
   - `PruneUnappliableBridgeTxs` (node_context.cpp:265);
   - `ProjectedBridgeRoot` (:370);
   - `PackReleaseMempoolBatches` (:5603);
   - `BridgeState::ProjectedRootFor` (:789).
   The witness builder (:3712) and `GetBridgeMembership` (:1822) use default-constructed `BridgeState`s loaded from `SnapshotBlobFor` (const, returns a copy) or replayed from bodies. `ProjectOnto` is called only on scratch instances (grep: node_context.cpp:364). **Holds.**
2. **Coin state.** No clone exists. `ProjectPlacedStateRoot` (node_context.cpp:5515-5587) runs `m_state->ApplyPlaced` on the live durable engine under `cs_main` (`AssertLockHeld`). Its callers are `ConnectAssembledBlock` :2038, :2262, `GetBlockTemplate` :2500, and :2600, all inside `LOCK(cs_main)`. Why nothing escapes:
   - (i) **Durability.** Mutations are staged in `Store` (state_engine.hpp:581-661). Only `commit()` (reached via `Checkpoint`) writes, and projection never calls `Checkpoint`. The live engine is always durable (`CoinState(m_state_dir)`, node_context.cpp:473), so the `Reopen()` fallback really restores the last checkpoint. The non-durable `Reopen` restores nothing, but it is never the live engine.
   - (ii) **Exact revert.** `RevertPlaced` runs `validate_placed_undo` (indexed_engine_inc.hpp:340-399). That function regenerates the allocator journal and requires exact `h`/free/holes/pending equality before `revert_placed` (`SPECIE_ENSURE` preflight). The guard additionally requires `back == expected_back`, the pre-apply root. Off-root state is therefore verified by the preflight and the tree by the root.
   - (iii) **Unobservable.** Every reader of `m_state` holds `cs_main`: `CoinIsLive`, the mempool oracle (`EXCLUSIVE_LOCKS_REQUIRED`), and `EnginePersistedRoot`. The frontier and producer replicas are separate engines in separate directories.
   - (iv) **Faults.** On `IO_ERROR`/`CORRUPT` the code calls `Reopen()`, with `EmitFatalError` only if `Reopen` fails. This is the existing issue's gap: no latch, and the soundness memo is not reset.
   - (v) **REJECTED.** `apply_block_placed` self-reverts through `revert_placed_unchecked`, which uses the in-block journal kept in lockstep by `alloc_apply`. The projection does not compare the root afterwards. Neither does the connect path (`block_commit.cpp:242-244` returns `COINSTATE_REJECTED` directly). Connect relies only on a once-per-process memoized deep check before condemning. So the projection is no weaker than its sibling. REJECTED is practically unreachable from a template, because `AssignPlacement` builds the placement from the same live view. **Recorded, not filed.**
   - (vi) **Read-only helpers.** `AssignPlacement` takes `const ICoinState&` (block_transition.hpp:53-56) and uses `PeekCreates` on a copy of the allocator (coin_state.cpp:262, 347). `ComputeRingTransition` builds a local ring.

   **Holds on the success path**; the fault path is the existing issue.
3. **History.** Template headers carry no history field computed from live state here. `FrontierRootOfAncestry` reads `m_history->RootAtCount` (const, hash-keyed) or replays into a local `HistoryArchive`. Its memo `m_frontier_root_cache` is keyed by block hash and holds a pure function of the ancestry. **Holds.**
4. **Mempool admission.** `Mempool::Accept` reads liveness through the oracle under `cs_main`. Release admission receives `const BridgeState&` inside `with_tip_lock` (node_context.cpp:863-871, `LOCK(cs_main)`). Neither can mutate coin or bridge state. **Holds.**
5. **Failure modes checked.**
   - Apply-then-revert guard: covered by (2).
   - Shared mutable storage or shallow copy: none (1).
   - Scratch omits state: the bridge scratch includes registration words and nullifier keys. It omits snapshots and binding, which projections never read.
   - Dry-run mutates a shared memo: `m_bridge_unapp` is mutated by `PruneUnappliableBridgeTxs` (const method, mutable cache). That is template policy, not derived state; see out-of-scope.

### B — Trailing followers stay bound to the active chain

Claim: each trailing replica (membership `FrontierState`, producer `ProducerTrailing`) is at all times either at a block on the active chain whose header `stateRoot` equals its engine root, or not serving or emitting. After a reorg it reverts to the fork and re-advances. After a restart it reconciles or rebuilds.

1. **Forward apply anchored to the header.**
   - Follower `ApplyOne` (frontier_state.hpp:223-252): the header root is the active-chain `stateRoot` at h, the hash is the active hash at h, the placed block is read by that hash, and `applied_root != header_root` latches Stalled. All three reads happen under `cs_main`: `DriveFrontier` asserts it (node_context.cpp:4780-4787) and every activation entry point calls it inside the same `cs_main` section.
   - Producer `ApplyOne` (producer_trailing.hpp:130-166): hash read once, `parent_hash == m_cur_hash`, then the header root and placed block are read **by hash**, and a mismatch latches Stalled. The producer runs off `cs_main`, but every read after the hash is immutable.
   - The witness is re-bound: `AssembleWitnessBundle` returns `BundleStale` unless the view root equals the anchor's parent root, read by hash (witness_emitter.cpp:385-386), and `anchor_after` re-checks the anchor's identity.
2. **Reorg.**
   - The follower is told the LCA (`OnReorg`), and `OnTipAdvanced` also reverts by hash until `GetBlockHash(m_height) == m_cur_hash`, so a missed event is self-healing.
   - The producer receives the LCA through the atomic `SignalProducerReorg`, consumed on its own thread, so a single thread drives the replica. `CatchUpTo` reverts while `!OnActiveChainAt`.
   - Reverts read journals by `(height, hash)`.
   - **Gap:** `RevertOne` discards `reverted_root`, and `OnReorg` checkpoints without a root check. If the follow-up apply is *blocked* (not Stalled), the follower stays `CanServe()` on an unchecked reverted state. This is the existing issue `trailing-replica-revert-not-checked-against-parent-header-root`. Restart catches it: `Reconcile` finds a root mismatch and rebuilds.
3. **Final root check.** `OnTipAdvanced` and `CatchUpTo` compare the root at their final height (follower by height under `cs_main`; producer by hash). The check is skipped only when the header root cannot be read, which cannot happen for `m_height ≤ tip` on the follower or for a known hash on the producer.
4. **Restart.**
   - Follower `Reconcile` (frontier_state.hpp:160-197): a root match at the cursor plus a hash match (or a null cursor hash) gives Done; a root match within a 16-block forward probe gives adopt and checkpoint; anything else gives NeedRebuild, which `DriveGuarded` turns into `Rebuild()` (handles closed, then `remove_all`).
   - A root-only adoption can adopt a different height with an identical tree. Membership proofs depend only on the tree, and a later apply or revert with a mismatched allocator fails the preflight and goes Stalled.
   - A malformed cursor file falls back to height 0, then the probe, then a rebuild.
   - Producer `BuildProducerEnv`: root at the pointer height must equal the active header root, otherwise wipe and rebuild from genesis. **Gap:** `FailedOpen()` is not consulted, unlike the follower (frontier_follower.cpp:104, 149). A store whose allocator did not recover but whose tree root matches is reused, and its allocator feeds `PeekCreates` in `BuildStateWitnesses` (witness_emitter.cpp:101). This corrects the prior run's premise that "the producer reads only Root()". A poisoned store throws out of init. **Filed (Info).**
5. **Serving gate.** Follower `Prove`/`ServeMembership` require `CanServe()` (Ok and not deferred) and `!m_unavailable`. The producer emits only when `CatchUpTo` returns true and assembly succeeds.
6. **Failure modes checked.**
   - Replica unchecked against the header: apply is checked; revert is not (existing issue).
   - Durable position lags or leads: handled by probe or rebuild. Cursor writes are silent on failure, which restart handles.
   - Height-indexed reads across a reorg: follower under `cs_main`; producer hash-keyed.
   - Serving a stalled replica: gated, except in the blocked-after-revert window (existing issue).

### C — Exclusive store ownership

Claim: no durable store is opened by two engine instances at once, in one process or across processes.

1. **Cross-process.** `AppInitLockDataDirectory` takes `<datadir-net>/.lock` (init.cpp:275-283, called at :739) before `AppInitMain` constructs `NodeContext` (:331), and `NodeContext`'s constructor already opens `bridge/`. All stores live under that same directory (node_context.cpp:205-206, 421, 431, 435, 473, 593; history_service.hpp:43; :4022). LevelDB's own LOCK covers the LevelDB stores (`coinstate`, `frontierstate`, `producerstate`, `blockdb`, `history`). No other binary in the tree opens these directories (grep over node/, wallet/, relayer/, prover/; `anchord` keeps its own SPV file).
2. **In-process owners.**
   - `blocks` → `m_bodies`; `aggregates` → `m_agg_store`; `blockdb` → `m_db`; `coinstate` → `m_state`; `bridge` → `m_bridge`.
   - `frontierstate` → `FrontierFollower::m_trailing`; `producerstate` → `m_producer_trailing`; `history` → `HistoryService::m_store` (a value member).
   - Each is constructed once: `Startup` is called once (init.cpp:538), and `BuildProducerEnv` is guarded by `if (m_producer_env) return` and called on mutually exclusive `-prove`/`-provemock` paths.
   - `BlockCommit` and the sinks receive references or raw pointers to the same instances, not new ones.
3. **Reopen and rebuild.**
   - `CoinState::Reopen` resets the engine and then calls `OpenDurableInto` (coin_state.cpp:678-688).
   - `FrontierFollower::Rebuild` resets `m_state` and `m_trailing` and then calls `remove_all` (frontier_follower.cpp:121-136).
   - `BuildProducerEnv` resets and then calls `remove_all` (:4035-4038).
   - No path opens a second handle while the first is alive.
4. **Shared non-LevelDB stores with several writers.** `AggregateStore` has no internal lock and uses one fixed `<id>.agg.tmp` name, so two concurrent writers for the same id could interleave. Every writer, however, runs under `LOCK(cs_main)`: `CommitAggregate` (:4639), the accept path (:4579), and `EraseProvablyBadAggregateAt` (asserts `cs_main`). Off-lock readers (`Has`/`Read`) see whole files because of the rename. **Holds** (by a lock discipline enforced by convention, not by the store itself).

### D — Single-acquisition consistent reads

Claim: every answer whose parts must describe the same tip or block is assembled under one acquisition, or keyed throughout to one immutable identity.

- Single acquisition (recursive `cs_main`):
  - `GetBridgeEligibility` and `GetBridgeRegistrationDetails` (tip identity with registry, node_context.cpp:5415-5480);
  - `GetAnchorSnapshot` (tip, H and id);
  - `GetBlockHeaderInfo` (on_active_chain, confirmations, next hash);
  - `GetBlockchainInfo`; `GetAggproofStatus` (tip, coverage, aggregate size);
  - `getrawtransaction` (outer `LOCK(cs_main)` around mempool, tx location, active-chain check and header info);
  - `HeadersBytesRange`; `getfrontierinfo` (`GetStatus` under the follower's `m_mtx`).
- Hash-keyed multi-acquisition:
  - `gethistoryproof` (every step keyed by `tip_hex`, and `ServeProofAtTip` checks the archive leaf against it);
  - `GetBridgeMembership` (identity and ancestry captured under one lock, then bodies replayed by hash and verified against the captured `bridgeRoot`);
  - `ActiveAggregateBytes`/`HeldAggregateForBlockHex` (hash and height under the lock; file read by that hash);
  - getblock and getblockstats (hash first, then header and body by hash).
- **Gap: `getmembershipproof`.** Proof and height come from the follower under `m_mtx`, then the block hash by height under `cs_main`. This is the existing issue.
- **`getfinalityinfo`** (node_rpc.cpp:3015-3058) reads `FinalityFloor()`, `Height()`, conflicts, SPV status, `BtcFloorBackingStatus()`, `IsFloorUnbacked()` and the refused branch in separate acquisitions. It returns no block hash. The floor is read before the height, the floor is monotone, and no disconnect goes below it, so `finality_floor ≤ height` always holds. The backing fields can describe a floor raised between the reads. The answer is informational, nothing in the node consumes it, and it cannot contradict itself in a way that affects derived state. **Not filed**; recorded as a wording deviation.
- Node-internal multi-part reads: `NodeProducerEnv::Cov()` reads `Height()` and then `ActiveBlockId(height)` in separate acquisitions and walks the coverage across many more. It is a producer hint whose results are re-bound by hash (`Assemble`/`Commit`). That belongs to the sibling leaf "Background results bound to their tip"; see out-of-batch notes.

## Issues filed
- `audits/state-consistency/issues/plausible/producer-trailing-replica-ignores-failedopen-reuses-unrecovered-allocator.md` (Info)

Existing issues referenced (not re-filed): `template-projection-absorbs-coin-state-faults-via-reopen-without-latch.md` (A), `trailing-replica-revert-not-checked-against-parent-header-root.md` (B), `membership-proof-and-blockhash-read-under-separate-locks-mix-branches.md` (D).

## Unanchored findings
- None.

## Out-of-scope observations
- `PruneUnappliableBridgeTxs` caches txids of bridge transactions that did not apply at one tip (`m_bridge_unapp`, up to 4096 entries) and evicts only 4 entries per tip change. A lock or register transaction that becomes applicable at the next tip (for example once its chain is registered) can be left out of this node's templates for hundreds of blocks. This is template policy and liveness (node-liveness), not derived state.
- `getmininginfo` reads `GetBlockchainInfo()` and then the tip header by hash in a later acquisition. These are statistics only.

## Out-of-batch observations (for sibling leaves)
- "Background results bound to their tip": `NodeProducerEnv::Cov()` (node_producer_env.hpp:55-76) takes `(Height(), ActiveBlockId(Height()))` across two acquisitions and walks `ActiveBlockId(h+1)` across many. A reorg during the walk can return a coverage height that mixes branches. Its consumers re-bind by hash (`Assemble`: `prev_agg` read by parent hash and `anchor_after`; `Commit`: active check), and `m_producer_cursor_height` is used only for logs and test waits. This looks harmless, but that leaf's dispatch should confirm it.
- "Consensus-rejected transitions leave state consistent": the self-revert of a REJECTED `apply_block_placed` (indexed_engine_inc.hpp:317-322) is never root-checked on either the connect or the projection path. Connect relies on a once-per-process memoized deep check (`OurStateProvenSoundBeforeCondemn`, coin_state_commit_sink_graft.cpp:189-221). The revert is exact by construction (lockstep journal), but this is fragile.

## Items to add to enumeration lists
- **To `security-properties.md`**:
  - Reword A, or split it. Suggested new leaf (also proposed by the parents' run): "Live-engine projections are exactly reverted and unobservable — a projection run on the live coin-state engine is reverted with off-root state verified before the lock is released, any fault on that path latches rather than being absorbed by a reopen, and no reader observes the transient state."
  - Under B: "Trailing replicas honour their store's open verdict — a replica whose store reported a failed open or a failed consistency check is rebuilt, never reused because its root matches."
  - Under D: "Serving labels come from the serving instance — a replica reports the block identity its own state is at, rather than having a caller look it up later by height." (repeated from the parents' run)
- **To `failure-modes.md`**:
  - "Auxiliary replica reused after a failed open: a trailing replica's store reports a failed open or consistency check, but the replica is adopted because its root matches the header, and its unrecovered off-root state (allocator) feeds later work."
  - "Unlocked multi-writer file store relies on an outside lock: a store with fixed temporary names and no internal lock (aggregate store) is safe only while every writer holds the chain lock; a writer added off-lock could publish an interleaved file."
- **To `code-locations.md`**:
  - `node/src/node/node_context.cpp` `BuildProducerEnv()` lines 4018-4050: root-only reconcile of the producer replica; does not check `FailedOpen`.
  - `node/src/consensus/fold/witness_emitter.cpp` `BuildStateWitnesses()` lines 63-200: reads the trailing replica's allocator through `PeekCreates` for placeholder indices; `AssembleWitnessBundle()` lines 372-404: parent-root `BundleStale` gate.
  - `node/src/node/init.cpp` `AppInitLockDataDirectory()` lines 275-283: datadir exclusivity.
  - `node/src/chainstate/aggregate_store.cpp` `Write()` lines 36-80: fixed temp-file name; relies on callers holding `cs_main`.
  - `node/src/rpc/node_rpc.cpp` `getfinalityinfo` handler lines 3015-3058: multi-acquisition floor, height and backing read.
- **To `spec-statements.md`**: none.

## Missing from targets
- None.

## Ambiguities / uncertainties
- A's wording ("operate on clones") is false for the coin-state projection, which runs on the live engine. I judged the sub-property by its intent (no mutation reaches live state or is observable). A reviewer who takes the wording literally would mark A as violated by design. That would be a list fix, not a code bug.
- I did not trace whether the fold circuit constrains placeholder indices to the allocator. That decides whether the producer `FailedOpen` issue leads to fold failure (liveness) or to an aggregate that differs from honest producers but is still valid. Neither outcome diverges consensus state, because aggregates are verified.
- `getfinalityinfo`: I judged the multi-acquisition read harmless because of floor monotonicity. If operators use `floor_unbacked` together with `finality_floor` as one fact in the runbook, a coordinator may want it filed as Info.
