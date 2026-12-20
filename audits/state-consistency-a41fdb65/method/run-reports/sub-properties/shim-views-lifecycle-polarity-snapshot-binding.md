# Sub-property Audit Run: shim views, shell lifecycle, shim verdict polarity, bridge snapshot binding

**Batch**: `security-properties.md#vendored-bitcoin-shell-integration` (children A–C) and `#bridge-state-as-a-chain-derived-cache` (child D)

**Items audited**:
- A (Shim views track the live manager): **the argument has a gap, already filed.** The chain view, block lookup, IBD flag and global params all read live state. The one copied pointer, `m_best_header`, is refreshed only by shim calls and by tip-change signals, so it goes stale after any live best-header change made outside the shim that leaves the tip where it is. That is the root cause of the existing issue `shim-best-header-stale-after-invalidate-reconsider`. This run found more triggers for it (RPC `submitblock`/mint paths, coverage- or aggregate-driven activation that condemns a block without moving the tip, and the startup window). It was not re-filed. Impact is limited to peer-to-peer sync heuristics; no derived state is affected.
- B (Shell-originated mutation goes through the node lifecycle): **the argument closes except for the existing issue `shim-header-acceptance-bypasses-fatal-latch`.** Block submission and activation from peer threads go only through `NodeContext::SubmitBlock` / `NodeContext::ActivateBestChain`, under cs_main and followed by `UpdateForReorg`. Header acceptance is the single direct live mutation, and it is serialized under cs_main. Validation-signal consumers are either no-ops or re-check the current active chain before acting. Node-level reorg effects are driven synchronously by `UpdateForReorg`, not by signals.
- C (Verdict polarity preserved across the shim): **argument closes.** Both shim mappings are exhaustive. STORAGE and SYSTEM_ERROR never reach a punishing result, and TIME_FUTURE, LOW_WORK, coverage-pending and deferred map to results that don't punish the peer. The shell holds no block-verdict cache of its own: every cached-invalid answer comes from the live `BLOCK_FAILED_*` flags or `m_preindex_rejects`, and the shell never writes `nStatus`.
- D (Snapshot binding and invalidation): **argument closes.** Snapshots are keyed by the full block hash, which commits to the parent. Every insertion records the state that comes before that block. The only consumers are a disconnect of that exact block (`RestoreTo` followed by a check against the parent's bridgeRoot, else a rebuild) and the witness builder (checked against the parent's bridgeRoot). A snapshot for an abandoned block can therefore only be looked up by that block's own hash. Ring-order quirks only cost performance, because the fallback is a verified rebuild.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Startup seeding of shell copies` — the shell's tip copies (`m_best_header`, PeerManager `m_best_height`/`m_best_block_time`) are seeded from the live manager when the peer stack starts, and no tip event is dropped between the shim snapshot and signal-sink registration. **Gap.** `m_best_height`/`m_best_block_time` are never seeded (`SetBestBlock` is called only from `UpdatedBlockTip`). Events dispatched before `SetSignalSink(&I)` (peer_stack.cpp:266, which runs after `connman->Start`) go to a null sink. The only consumers are the version-message starting height (log only) and `ApproximateBestBlockDepth` (NODE_NETWORK_LIMITED desirability, which Specie does not use), so this is an out-of-scope observation and was not filed.
- Inside A: `Refresh on every live best-header mutation` — **gap** (existing issue plus the variants listed below).
- Inside B: `Shim fallbacks unreachable in production` — `Chainstate::ActivateBestChain`'s direct `m_live->ActivateBestChain` fallback (no `UpdateForReorg`) and `ProcessNewBlock`'s header-only fallback run only when the activator or submitter is unset. `PeerStack::PeerStack` sets both before `Start` registers any peer machinery. **Holds by construction.**
- Inside B: `Signal consumers carry their own event context` — **holds** (details below).
- Inside D: `Per-hash content correctness of every insertion` — **holds**, and depends on "engine tracks tip" at `OnConnect` time (backstopped by connect-time root comparison and disconnect-time parent-root verification).
- Inside D: `Lookup sites use only the exact hash` — **holds**.

**Context loaded**:
- Code: `p2p/shim/validation.h`, `p2p/shim/validation_shim.cpp` (whole), `p2p/shim/node/blockstorage.h`, `p2p/shim/blockstorage_shim.cpp`, `p2p/shim/txmempool.h`, `p2p/shim/node/txdownloadman_shim.cpp` (event handlers), `node/peer_stack.cpp` (whole), `node/init.cpp` (AppInitMain peer/RPC ordering, `Shutdown`), `rpc/rpc_server_init.cpp` (g_node_ctx binding), `rpc/shim/node/context.h`. In `p2p/net_processing.cpp`: MaybePunishNodeForBlock, BlockConnected/Disconnected, UpdatedBlockTip, BlockChecked, ProcessGetBlockData activation, ProcessHeadersMessage, ProcessBlock, aggregate handler, SendMessages best-header / announcement sections, and all `m_best_header`/`ActiveChain` read sites with their lock contexts. In `bitcoin_shell/validationinterface.cpp`: which signals are async and which are synchronous. In `chainstate/chainstate_manager.cpp`: AcceptBlockHeader, ProcessNewBlockHeader, DispatchNotifications, ActivateBestChain, ValidateReorg/DisconnectToFork/ConnectFromFork, ConnectTip/DisconnectTip, InvalidBlockFound, pre-index reject cache, RecalculateBestHeader, InvalidateBlock, ReconsiderBlock. Also `chainstate/block_submit_outcome.h`, `chainstate/validation.hpp` (RejectClass), `chainstate/consensus_graft.cpp` (ContextualCheckBlockHeader), `chainstate/bridge_state.hpp`/`.cpp` (snapshot ring, RestoreTo, Decode generation, RevertTo, reg-words writes), `chainstate/coin_state_commit_sink_graft.cpp` (OnConnect, OnDisconnect). In `node/node_context.cpp`: Startup wiring of the bridge rebuilder/verifier, startup bridge reconcile, RebuildBridgeTo, BridgeMatchesCommittedRoot, GetConfirmedBridgeWitnessByHash, SubmitBlock, ActivateBestChain, the aggregate-adoption and coverage-retry activation sites, DeriveV9Transition, ComputeRingTransition.
- Failure modes: 69 (activation entry skipping reorg effects), 80 (peer-layer copies diverge), 85 (primed snapshots bound wrong), 53/57/60/61 (snapshot residue, wrong-block undo, unverified restore, retention), 192–196 (shell copies/signals/threads drift), 198–202 (snapshot binding, abandoned branch, ring trimming).
- Existing issues read as research: `shim-best-header-stale-after-invalidate-reconsider`, `shim-header-acceptance-bypasses-fatal-latch`, `commit-sink-unwired-admission-and-bridge-root-verifiers-default-permissive`, `weak-subjectivity-gate-maps-uncomputable-root-to-invalid`. Prior run log `best-header-reactivate-shared-layout-shell-flags.md` was skimmed for overlap only.

---

## Argument summary

### A — Shim views track the live manager

**Claim (strongest reading).** Whenever vendored shell code reads one of the following, the value equals the live `specie::chainstate::ChainstateManager`'s current value under cs_main:
- the shim `ChainstateManager`'s `m_best_header`;
- its chain view (`ActiveChain`/`ActiveTip`/`ActiveHeight`);
- its block lookup;
- its IBD flag, params and min-chain-work;
- the process-global pointers (`g_live_manager`, `g_live_params`, global `Params()`, `g_node_ctx`);
- PeerManager's tip copy (`m_best_height`, `m_best_block_time`).

The adversary is any peer timing messages around tip or best-header changes, plus operator and background events.

**Steps:**
1. *Chain view is live, not copied.* The shim ctor (validation_shim.cpp:273) builds `m_active` over `const_cast<CChain&>(live.ActiveChain())`. That is a reference to `block_manager_.m_active_chain` (block_manager.hpp:30, chainstate_manager.hpp:114). Every `ActiveChain()`/`ActiveTip()` read in net_processing therefore sees the live vector. All read sites were checked to run under `LOCK(cs_main)` (ProcessHeadersMessage 2361, inv loop 3200 `LOCK2`, cmpctblock 3701, SendMessages 4824, BlockRequestAllowed asserts cs_main). The shim removes the upstream `EXCLUSIVE_LOCKS_REQUIRED`, so this discipline is now upheld by convention rather than by the compiler. **Holds.**
2. *Block lookup is live.* `node::BlockManager::LookupBlockIndex` forwards to `m_live->LookupBlockIndex` (blockstorage_shim.cpp:86-92). Index entries are never erased (no erase on the block-index map anywhere in `chainstate/`), so the `CBlockIndex*` values net_processing keeps (`pindexBestKnownBlock`, `m_blocks_for_headers_relay` lookups) stay valid. **Holds.**
3. *IBD, params, min work.* `IsInitialBlockDownload` forwards to the live atomic (chainstate_manager.cpp:930). `m_params_shell`, `m_min_chain_work` and global `Params()` (peer_stack.cpp:122, 215) are all built from the immutable live `ChainParams`. **Holds.**
4. *Process-global pointers.* `g_live_manager`/`g_live_params` are set in the shim ctor and restored LIFO in the dtor (validation_shim.cpp:263-281). They are read only by `HasValidProofOfWork` (459-465). In production there is exactly one PeerStack (init.cpp:577), destroyed before the NodeContext (init.cpp:304-306). `g_node_ctx` binds PeerStack-owned pointers (rpc_server_init.cpp:99-114). RPC is stopped first in `Shutdown` (init.cpp:302), so no RPC reads a dead PeerStack. The `chainman` and `validation_signals` fields are never set, and no RPC dereferences them. Its `mempool` points at the empty shim pool, used only by `getnetworkinfo` relay-fee fields. **Holds** for state consistency.
5. *`m_best_header` copy.* This is a plain `CBlockIndex*` field (validation.h:115) that net_processing reads directly. Writers:
   - shim ctor (272);
   - shim `ProcessNewBlockHeaders` (342, 349);
   - shim `ProcessNewBlock` (376, 420);
   - `PeerStack::Impl::OnUpdatedBlockTip` (peer_stack.cpp:116), which is synchronous under cs_main inside `DispatchNotifications`;
   - net_processing 4829 (only when null, which cannot happen after genesis init).

   Live writers of `m_best_header` (chainstate_manager.cpp): `AcceptBlockHeader` 166, `RecalculateBestHeader` 690-696 (called from `InvalidBlockFound` 596, `SeedCandidatesAfterRecovery` 715, `InvalidateBlock` 1133, `ReconsiderBlock` 1222), genesis 958. The copy matches the live value only when every live write is followed by a shim refresh before net_processing reads again. **Gap.** A refresh happens after shim calls and after tip changes, but not after these:
   - RPC `invalidateblock`/`reconsiderblock` that leave the tip unchanged. Already filed as `shim-best-header-stale-after-invalidate-reconsider`.
   - `NodeContext::SubmitBlock` called from RPC/mining rather than the shim (node_context.cpp:2942 accept), when the block ends up STORED/AGG_PENDING or a lower-work side branch. The live best header rises and the copy stays low.
   - Background activation sites: aggregate adoption 4562-4568 and 4600-4607, `RetryWithheldCoverageIfArmed` 4716-4722, producer coverage advance 4938-4944. When these hit `ConnectStatus::INVALID` → `InvalidBlockFound` → `RecalculateBestHeader` and the tip does not move, `ActivateBestChain` pushes no `UpdatedBlockTip` (chainstate_manager.cpp:456-460), so the copy can stay on a FAILED header.
   - A failed reorg that ends on the entry tip (disconnect, failed connect, reconnect) also emits no `UpdatedBlockTip`, while `InvalidBlockFound` has recomputed the best header.
   - Startup: the shim ctor snapshots at init.cpp:577, but the signal sink is registered only at the end of `Start` (peer_stack.cpp:266). Background producer/coverage activation between those points (producer kicked at init.cpp:557) is not mirrored.

   All of these share the existing issue's root cause: the copy is refreshed on tip change rather than on best-header change. The impact is the same too: locators and staleness heuristics in net_processing (3259, 3707, 1395-1397, 1846, 2209, 4842-4853, 5062). None of them feeds connect, fork choice or any persisted or served chain-derived value. **Not re-filed.** Recommended for the existing issue's validator or a variant sweep.
6. *PeerManager tip copy* (`m_best_height`/`m_best_block_time`, net_processing.cpp:490-491). Written only by `SetBestBlock` (368), which is called only from the async `UpdatedBlockTip` handler (1672). Nothing seeds it at start (no `SetBestBlock` call outside net_processing). It stays at -1/0s until the first tip change. Consumers are the version-message starting height (1036; received heights are only logged, 2926) and `ApproximateBestBlockDepth` (847, used only for NODE_NETWORK_LIMITED, which Specie does not advertise). **Gap with no derived-state impact.** Recorded as an out-of-scope observation and not filed.

**Failure-mode cross-check.** FM 195 (copies refreshed only on some calls) is realized but already filed. FM 196 (raw pointers bound once): `BindLive` and `g_node_ctx` lifetimes hold under the init/shutdown ordering. FM 80 (peer-layer copies diverge after a reorg): a reorg that moves the tip always refreshes via `OnUpdatedBlockTip`.

**Test that would confirm the variants.** A regtest functional test with two nodes. Node B mines a higher-work branch Y whose first block fails at connect (for example a stateRoot mismatch on a block whose ring and exec roots are correct). With aggproof enforced on A, deliver Y's headers and bodies (AGG_PENDING), then deliver a covering aggregate so `VerifyStoreAndNoteAggRound` → adoption → activation runs. Observe A's next `getheaders` locator (debug log at net_processing.cpp:3261): it still starts at Y's FAILED tip.

### B — Shell-originated mutation goes through the node lifecycle

**Claim.** Every path by which a peer thread (message handler, scheduler) or vendored shell code reaches the following goes through a node entry point that:
- holds cs_main for the whole mutation;
- honours the fatal latch;
- runs node-level reorg effects (`UpdateForReorg`) on every tip change.

The covered actions are header acceptance, block submission, activation or any derived-state mutation. In addition, every asynchronous validation-signal consumer acts on the event's own data, or re-checks the current state, rather than treating the current tip as the event's.

**Inventory of shell → live calls.** The full set of `m_chainman.*` calls in net_processing is ActiveChain, ActiveChainstate, ActiveTip, CurrentChainstate, GetHistoricalBlockRange, IsInitialBlockDownload, MinimumChainWork, ProcessNewBlock, ProcessNewBlockHeaders, ProcessTransaction, ReportHeadersPresync and m_blockman. The full set of `ActivateBestChain` calls is at 1826 and 3488. Other peer-originated mutators:
- the mempool bridge (`AcceptSpecieTx` 3664, under `LOCK(cs_main)`, into `node.Mempool().Accept`);
- aggregate relay (`VerifyStoreAndNoteAggRound` → `NodeContext` adoption sites, which take cs_main and run `UpdateForReorg`);
- release-batch relay (bridge-release scope).

**Steps:**
1. *Block submission.* `ChainstateManager::ProcessNewBlock` (shim 354-413) calls `m_block_submitter`, which `PeerStack::PeerStack` binds to `NodeContext::SubmitBlock` (peer_stack.cpp:132-135) before `Start`. `SubmitBlock` (node_context.cpp:2783-3007):
   - checks the fatal latch under cs_main in both phases (2805, 2879);
   - runs off-lock body work on values that depend only on the block bytes and the immutable parent height;
   - re-checks known, failed and pre-index status after re-locking (2885-2895);
   - re-looks up `parent` (2902);
   - runs `ActivateBestChain`, then `UpdateForReorg` if the tip moved, even when activation failed (2968-2971).

   **Holds.**
2. *Activation.* `Chainstate::ActivateBestChain` (shim 449-456) calls `m_chain_activator`, which is `NodeContext::ActivateBestChain` (peer_stack.cpp:136). That function takes `LOCK(cs_main)`, calls the live `ActivateBestChain` (latch-checked at chainstate_manager.cpp:386), then `UpdateForReorg` if the tip changed (node_context.cpp:3009-3018). The peer-thread trigger (`need_activate_chain` at 1817-1828) is upstream behaviour and reaches only this entry. **Holds.** Note: any peer can trigger a full activation pass through `getdata` for a body-holding block that is not `BLOCK_VALID_SCRIPTS`. Activation is idempotent at quiescence, so this is a liveness matter only.
3. *Header acceptance.* Shim `ProcessNewBlockHeaders` (306-351) holds `LOCK(cs_main)` and calls the live `AcceptBlockHeader` directly. This is a serialized mutation of the block index and best header, but it skips the `HadFatalError()` gate that `ProcessNewBlockHeader` (173-182) and every other live mutator enforce. Already filed as `shim-header-acceptance-bypasses-fatal-latch` (Info). No other node-level effect is due on header-only acceptance: no candidate can be added without a body, and SubmitBlock calls the same `AcceptBlockHeader`. **Gap = existing issue.**
4. *Fallbacks.* The direct `m_live->ActivateBestChain` (455) and header-only `ProcessNewBlock` (415-421) branches run only when the activator or submitter is unset. In production both are set in the PeerStack constructor before the connection manager starts. **Holds by construction.** These would become a real entry-point bypass if a future construction path forgot the setters; noted as a fragility only.
5. *Signals.* The live manager collects `PendingNotification`s during a mutation and calls `DispatchNotifications` under cs_main (chainstate_manager.cpp:223-239, 463, 1135). `PeerStack::Impl` (60-119) re-fires them into `ValidationSignals`. Connected, Disconnected and UpdatedBlockTip are queued on the serial scheduler and delivered after cs_main is released (validationinterface.cpp:179-256). `BlockChecked` is synchronous (268-273). Consumers:
   - `PeerManagerImpl::BlockConnected`/`BlockDisconnected` (1482-1508) call `TxDownloadManager::BlockConnected`/`BlockDisconnected`, which are empty in the shim (txdownloadman_shim.cpp:73-75). They also update `m_last_tip_update` and the stall timeout, which are liveness heuristics.
   - `UpdatedBlockTip` (1670-1697) calls `SetBestBlock` with the event's own `pindexNew` and queues announcements by walking the event's immutable `pprev` links to the event's fork. Before sending, SendMessages re-checks `ActiveChain()[pindex->nHeight] != pindex` (4874, 4939) and falls back if the block was reorged out. The serial FIFO queue means the last applied `SetBestBlock` is the latest tip.
   - `BlockChecked` (1700-1722) touches only peer score and `mapBlockSource`.

   No signal consumer mutates chain-derived state. Off-root reorg effects (mempool, tx index, follower, producer) are applied synchronously by `NodeContext::UpdateForReorg` under cs_main at every call site (2968-2971, 3014-3017, 2435-2437, 4565-4567, 4604-4606, 4719-4721, 4941-4943). The shim's best-header refresh in `OnUpdatedBlockTip` is synchronous, not queued. **Holds.**
6. *Dropped events.* `ActivateBestChain` returns early without dispatching on SYSTEM_ERROR (429), on failed-tip rollback failure (401-417) and on network expiry (448). Every one of those paths has latched a fatal error first (`EmitFatalError`/`LatchFatalError`, verified at 475, 506, 533→586-590, 539, and in `IsNetworkExpired`). Events before `SetSignalSink` and after `Stop` are dropped, but the consumers are heuristics only. **Holds.**

**Failure-mode cross-check.** FM 69: no activation entry skips `UpdateForReorg`. FM 193: async delivery is real, but consumers carry their own context or re-check. FM 194: `OnBlockConnected`/`OnBlockDisconnected` ignore the `ReadBlock` result (peer_stack.cpp:105, 110), but the only consumer is a no-op and `vtx` is always empty anyway. Recorded as out-of-scope.

### C — Verdict polarity preserved across the shim

**Claim.**
- (i) The shim maps each Specie outcome to a `BlockValidationState` such that a local fault (STORAGE/SYSTEM_ERROR) never produces a punishing or condemning result.
- (ii) Not-yet-available outcomes (TIME_FUTURE, ORPHAN, AGG_PENDING, STORED, LOW_WORK) do not produce a "block consensus-invalid" result.
- (iii) Nothing on the shell side records a block as invalid. Any cached-invalid answer comes from live state, and the shell cannot condemn a block for a non-intrinsic cause.

**Steps:**
1. *Headers mapping* (validation_shim.cpp:324-341). The switch over `RejectClass` covers all five enumerators (validation.hpp:39-45):
   - TIME_FUTURE→`BLOCK_TIME_FUTURE` (no punish, net_processing.cpp:1378);
   - CACHED_INVALID→`BLOCK_CACHED_INVALID`;
   - MISSING_PREV→`BLOCK_MISSING_PREV`;
   - STORAGE→`BLOCK_RESULT_UNSET` (no punish, 1357);
   - CONSENSUS→`BLOCK_INVALID_HEADER`.

   No switch default exists, and every null return from `AcceptBlockHeader` sets a class. Its own returns are at 88-158. `ContextualCheckBlockHeader` (consensus_graft.cpp:85-118) uses CONSENSUS only for diffbits and MTP and TIME_FUTURE for both future-time rules. `CheckBlockHeader`/`Fields` use CONSENSUS only. The add-to-index failure uses `Error` (STORAGE). **(i) and (ii) hold for headers.**
2. *Blocks mapping.* `DispositionOf` (block_submit_outcome.h:49-73) is exhaustive with no default. SYSTEM_ERROR→OUR_FAULT, and for OUR_FAULT the shim fires no `BlockChecked` (381). The remaining outcomes map to non-punishing results:
   - ORPHAN→MISSING_PREV;
   - TIME_FUTURE→TIME_FUTURE;
   - AGG_PENDING→`Invalid(UNSET)`;
   - STORED→`Invalid(UNSET)`;
   - LOW_WORK→`HEADER_LOW_WORK`.

   Only INVALID→`BLOCK_CONSENSUS` and CACHED_INVALID→`BLOCK_CACHED_INVALID` punish. In `SubmitBlock`, every local-fault branch returns SYSTEM_ERROR: no tip (2810, 2884), parent body unreadable (`bf_io_err` 2906), ring-ancestor body unreadable (`io_err` 2918, ComputeRingTransition sets `io_error` for any non-genesis ancestor body failure), body write failure (2949), failed marker persistence (`MarkHeaderFailedOnStructuralReject` false), activation failure (2973), and RejectClass STORAGE (2983). Every INVALID return comes after the body is bound to `payloadRoot` (2851-2855), or is a header or size property of the submitted bytes. **(i) and (ii) hold.** The final `bi FAILED → INVALID` (2989-2991) reports descendant failure caused by an ancestor found invalid in the same activation. That is intrinsic to the branch, but blames the child's sender (peer-scoring only; out of scope).
3. *No shell-side verdict cache.* net_processing contains no write to `nStatus`, no `BLOCK_FAILED_*` reference and no per-hash block reject set. Its only "known" checks are `AlreadyHaveBlock` (live lookup, 1726) and the warning at 2385. `mapBlockSource` is erased by `BlockChecked` or by `ProcessBlock`'s `!new_block` branch (2713-2716), so an OUR_FAULT entry does not linger. Every cached-invalid verdict the shell sees comes from the live `IdxFailed` or `m_preindex_rejects`, whose polarity belongs to the already-audited live-side items. **(iii) holds.**

**Failure-mode cross-check.** FM "faults are never verdicts" at the shim boundary: holds. FM 341 (shim wrappers skip inherited checks): the shim header path skips the fatal latch (existing issue), and nothing in the polarity logic.

### D — Snapshot binding and invalidation

**Claim.**
- (i) Every in-RAM bridge snapshot entry `(block_hash, blob)` holds exactly the bridge state that comes before `block_hash`, which is the post-state of `block_hash`'s parent on the parent's own branch.
- (ii) Every consumer looks up by the exact hash of the block it is about to undo or witness, and checks the blob against that block's parent's committed bridgeRoot before relying on it (or falls back to a verified rebuild).
- (iii) No path selects a snapshot by height or by tip.

Snapshots for abandoned branches therefore can never be applied to an active block. Persisted `bridge.dat` binding is a sibling item and is touched only where startup consumes it.

**Steps:**
1. *Key strength.* The key is the full 32-byte block hash (`BlockHashWord(bh)`, coin_state_commit_sink_graft.cpp:324, 337, 440). The header commits to `hashPrevBlock` and to height (through the parent link), so the state that comes before a given key is unique across branches. `SnapshotFor` replaces any existing entry for the hash (bridge_state.cpp:260-273), so the deque never holds two entries for one hash. `RestoreTo` and `SnapshotBlobFor` search for that exact hash. The only height-keyed accessor is `ReplaceBridgeSnapshotForTest` under `SPECIE_TEST_SEAMS`. **Holds.**
2. *Insertion sites.* There are exactly two (complete grep of `SnapshotFor(` outside tests):
   - `OnConnect` (324). The snapshot is taken immediately before `m_commit.Connect`, while `ConnectTip` asserts `pindexNew->pprev == tip` (chainstate_manager.cpp:758) and the live coin-state root was just checked against the parent (277-297). For the bridge, any non-OK commit result removes the entry (336-337). On OK, `BlockCommit` checked the post-block bridgeRoot against the header, and a wrong pre-state would have produced BRIDGE_MISMATCH. `OurBridgeProvenSoundBeforeCondemn` then poisons the engine. The surviving entry therefore holds the true parent post-state, up to the registration words, which the bridgeRoot does not cover (sibling item "Uncommitted bridge data"). Registration words are written only on a new registration (bridge_state.cpp:599) and erased on revert for unregistered chains (208), so they too are a function of the registry.
   - `RebuildBridgeTo` priming (node_context.cpp:984-991). `SnapshotFor(idx)` runs before `ApplyBlock(idx)`. The parent's root was compared to its header in the previous iteration, because the comparison runs for every `h >= prime_from` and priming starts at `h > prime_from`; for h=1 the parent is the genesis-Reset state.

   **Holds.**
3. *Consumer sites.*
   - `OnDisconnect` (439-466): `RestoreTo(bh)`, where `bh` is the tip being disconnected. Then `m_verify_bridge_root(*parent)`, wired in Startup at node_context.cpp:490-493 to `BridgeMatchesCommittedRoot`, which compares the live root with the parent's committed bridgeRoot including the parent's op digest. On a miss or mismatch it rebuilds through `RebuildBridgeTo(parent, true)`, which itself checks roots. On rebuild failure it restores the pre-disconnect state and returns ENGINE_POISONED, which `DisconnectTip` callers turn into `EmitFatalError`.
   - `GetConfirmedBridgeWitnessByHash` (3693-3730): `SnapshotBlobFor(hash)` for the requested block, then `BridgeReplayMatchesParentCommit` against the parent's root. It falls back to a genesis replay that is checked the same way.

   No other consumer exists. **Holds.**
4. *Invalidation and abandoned branches.*
   - `RestoreTo` pops every entry newer than the restored one (bridge_state.cpp:324-326).
   - `Reset` (in every `RebuildBridgeTo`, including startup reconcile 829 → 916-918) clears the deque.
   - The ring is RAM-only and starts empty at process start.
   - Entries for abandoned blocks may survive. One example: after re-connecting X over an earlier X' branch, the in-place replacement leaves X's entry older than X''s. Such entries remain per-hash-correct and are reachable only by their own hash.
   - Ring order can make a *needed* entry be popped or trimmed early. An ancestor's entry pushed after a descendant's replaced-in-place entry is popped when the descendant is restored. The consequence is a fallback rebuild, which is correct but slower (failure mode 202 is realized only as a performance effect).

   **Holds** for state consistency.
5. *Generation shortcut interaction.* `RestoreTo` skips decoding when `entry.state_gen == m_state_gen`. `Decode` ends in `InvalidateAll` (bridge_state.cpp:536), and `m_gen_counter` is monotonic, so a generation identifies exactly one encoded state. Soundness of that shortcut is the sibling item and was not argued in full here.
6. *Startup consumption of the bound file.* `bridge.dat` is accepted only if `(height, hash)` equal the committed tip, its root matches the tip header's bridgeRoot (with the tip's op digest) and the registration words are complete (node_context.cpp:802-835). Otherwise it is rebuilt from the chain, and startup refuses if that rebuild fails. **Holds.**

**Failure-mode cross-check.**
- FM 53: removal on failure is present.
- FM 57: keyed by full hash.
- FM 60: the verifier is wired in production. The unwired-default concern is the existing issue `commit-sink-unwired-admission-and-bridge-root-verifiers-default-permissive`.
- FM 61: depth 64 with a verified rebuild fallback.
- FM 85: priming is bound pre-apply and checked against the parent root.
- FM 199: the hash binds the parent.
- FM 201/202: as discussed in step 4.

**Confirming tests.** These would extend `node_context_tests`/`chain_persistence_graft_tests`:
1. Connect P→X→Y, reorg to P→X'→Y', reorg back, then disconnect Y and X. Assert `m_bridge_rebuild_count` is unchanged and the roots equal a fresh replay. This exercises the replace-in-place ordering.
2. Use `ReplaceBridgeSnapshotForTest` to plant a branch-X' blob under X's hash. Assert that disconnecting X detects the mismatch through the verifier and rebuilds.

---

**Issues filed**: none. The relevant gaps are covered by `shim-best-header-stale-after-invalidate-reconsider` (A) and `shim-header-acceptance-bypasses-fatal-latch` (B), which are referenced here and not re-filed.

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- PeerManager `m_best_height`/`m_best_block_time` are never seeded at start, and tip events dispatched before `SetSignalSink` (peer_stack.cpp:266, after `connman->Start`) are dropped. Effects: version messages advertise height -1 until the first tip change, and `ApproximateBestBlockDepth` is inflated. P2P cosmetics and heuristics only.
- `PeerStack::Impl::OnBlockConnected`/`OnBlockDisconnected` re-read every connected or disconnected body from disk under cs_main (peer_stack.cpp:103-112). The result goes only to no-op handlers and read failures are ignored. This is wasted IO under cs_main during deep reorgs and IBD (liveness).
- `SubmitBlock` returns CONNECTED (VALID, `new_block=true`) for a body-holding block that activation did not connect, for example a lower-work side branch or a block parked for BODY_MISMATCH (node_context.cpp:2993-3006). It also returns INVALID for a block that was marked failed only because an ancestor failed in the same activation, which blames the child's sender. Both affect peer scoring and eviction only.
- Any peer can force a full `NodeContext::ActivateBestChain` pass by sending `getdata` for a body-holding, not-SCRIPTS-valid block (net_processing.cpp:1813-1828). Activation is idempotent, so this is a liveness matter.
- `PeerStack::Stop` nulls the sink without cs_main while another thread may be inside `DispatchNotifications` with the old sink pointer, and the `Impl` is destroyed right after. Threads that can still activate at that point need checking (shutdown-quiescence and liveness scope).

**Items to add to enumeration lists**:
- **To `security-properties.md`**, under "Shim views track the live manager": `Shell copies seeded at stack start and refreshed on every live best-header change (not only tip change)`. This would give the variant triggers above their own label.
- **To `failure-modes.md`**:
  - `A live mutator outside the shim (RPC submit/mint, coverage or aggregate-driven activation, failed reorg returning to the entry tip) changes the best header without moving the tip, so no UpdatedBlockTip fires and the shim copy names a FAILED or lower header` (variant of FM 195).
  - `Snapshot ring ordering broken by replace-in-place: a needed ancestor entry is popped when a descendant replaced in place is restored, forcing a rebuild` (performance; correctness rests on the rebuild).
- **To `code-locations.md`**:
  - `node/src/p2p/shim/node/txdownloadman_shim.cpp:73-75` (no-op block-event handlers; establishes that signal consumers carry no state).
  - `node/src/chainstate/chainstate_manager.cpp:429, 448, 401-417` (early returns that drop pending notifications; all fatal-latched).
  - `node/src/node/init.cpp:557-583` (producer kicked before the PeerStack is constructed and started; window before sink registration).
  - `node/src/chainstate/coin_state_commit_sink_graft.cpp:277-297, 320-337` (OnConnect parent-root precheck and snapshot insertion and removal).
- **To `spec-statements.md`**: none needed. The arguments rest on node code; `node/specs/REORG-EFFECTS` and `CSM-STATE-MACHINE` were not needed for these four items.

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- A as worded ("equal ... whenever the shell acts on them") is violated for heuristic-only copies (`m_best_header`, `m_best_height`) with no derived-state consequence. I treated violations that feed no chain-derived state as Info at most, and filed nothing new. The coordinator may want the property tightened to copies whose consumption can affect derived state, or a variant sweep on the existing best-header issue.
- Lock discipline for the shim's `ActiveChain()`/`m_best_header` reads is upheld by convention only, because the shim drops upstream thread-safety annotations. I checked the read sites listed above, not every line of net_processing.

## Coordinator note (audit-execute, 2026-12-19)

Ticked A, B, C and D in `security-properties.md` (readback labels and descriptions matched the dispatch). Per the operator's instructions for this run, the proposed list additions above were not applied; they are recorded here only. Missing from targets: none.
