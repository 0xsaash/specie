# Sub-property Audit Run: startup per-store reconciliation (bridge, history archive, trailing instances, RAM-only state)

**Batch**: `security-properties.md#startup-recovery/per-store-reconciliation/{bridge-state-reconcile-or-rebuild, history-archive-recovery, trailing-state-instances-reopen, ram-only-state-reconstructed}`

**Items audited**:
- A (Bridge state reconcile or rebuild): the argument closes. `BridgeState::LoadBound` does a whole-file self-check. `NodeContext::Startup` (802-835) then compares the binding's height and hash with the recovered `ActiveTip()` (the committed pointer `P`), compares `BridgeRoot(bd_tip)` with the tip header's `bridgeRoot`, and requires complete registration words; anything else goes to `RebuildBridgeTo`, which root-checks the replay, or startup is refused. No new gap. The `bridge.dat`-at-parent ordering is already filed.
- B (History archive recovery): the argument closes, and more strongly than claimed. Receipts are built only from the header-rebuilt RAM archive (`HistoryAccumulator::Recover` moves `auth` into `m_archive`). The store is checked node by node at every level (`StoredPrefixMatches`) and rewritten on mismatch. `HistoryService` serves nothing until a successful drive sets `m_has_tip`. No new gap. The self-referential receipt check is already filed.
- C (Trailing state instances reopen): the argument closes for reconciliation. Frontier: `Reconcile` is anchored to the header `stateRoot` and the active block hash, or rebuilds. Producer: `BuildProducerEnv` probes the root at the pointer height and otherwise wipes and rebuilds. One new Info gap: the frontier's "serve nothing while unreconciled" rests on init ordering, not on its own gate. The `FailedOpen` and revert-root gaps are already filed.
- D (RAM-only state reconstructed): the argument closes. The candidate set and best header are reseeded from the rebuilt tree, and the coverage latch is reseeded from the recovered active chain. The side-band sets, admission memo, pending payloads and mempool start empty because their owners are constructed fresh inside `Startup`. The bridge snapshot cache is empty after `LoadBound` and after a non-priming rebuild. Residual gaps are already filed: leaf-only candidate seeding (interior blocks) and the session-latch restart asymmetry, which reduces to an existing coverage issue.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified** (argued individually below; candidates for the tree):
- Inside A: *loaded bridge state self-consistent and whole* (`LoadBound`/`Decode` all-or-nothing, root equals the embedded root, registration words complete): closes.
- Inside A: *binding anchored to the committed tip and its header `bridgeRoot`*: closes.
- Inside A: *rebuild replays only the target's ancestry and is root-checked at the target*: closes.
- Inside A: *off-root bridge data (registration words, nullifier key index) bound on reload*: closes. `RegParamsChainId` hashes all six fields, and the chain id is a registry leaf.
- Inside B: *every stored node authenticated, not just the root or last leaf*: closes.
- Inside B: *served archive never sourced from the store*: closes.
- Inside B: *no serving before the first successful drive, and none after a failed or partial drive*: closes.
- Inside C: *frontier reconcile anchored to header root plus active hash, else rebuild*: closes.
- Inside C: *producer reconcile anchored to the header root at the pointer height, else wipe*: closes for the root. It ignores `FailedOpen` (filed).
- Inside C: *no consumer reads a trailing instance before its reconcile*: holds today only through ordering. **Gap filed (Info).**
- Inside C: *reverts after reconcile root-checked*: gap, already filed.
- Inside D: *CSM side-band sets and memos empty at restart*: closes.
- Inside D: *candidate set complete after reseed*: gap, already filed (leaf-only).
- Inside D: *coverage latch reseeded identically to the running node*: asymmetry for abandoned branches; reduces to an existing issue.
- Inside D: *mempool and bridge snapshot cache start empty and are repopulated only by live paths*: closes.

**Context loaded**:
- Specs:
  - `node/specs/RESTART-RECOVERY.md` (whole; rows for bridge, frontier and history; the RAM-state paragraph).
  - `NODE-ORCHESTRATION.md` §2-3 (startup steps 1-10).
  - `CSM-STATE-MACHINE.md` §1b (side-band table) and §6 (restart recovery: side-band sets empty, bridge reconstructable, reseed).
  - `DURABLE-WRITE-ORDERING.md` via the filed bridge issue.
- Code:
  - `node/node_context.cpp`: `Startup` 416-914, `RebuildBridgeFromChain`, `BridgeMatchesCommittedRoot`, `RebuildBridgeTo` 940-1033, `FrontierRootOfAncestry`/`FrontierRootAt` 1137-1190, `BuildMempool`, `GetConfirmedStateRoot`, `BuildProducerEnv` 4018-4050, `DriveProducer`, `SignalProducerReorg`, `ProducerThreadLoop`, `NotifyHistory`, `DriveHistoryOnce`, `DriveFrontier` 4752-4788, `CBlockIndexAncestry`, `UpdateForReorg` 5066-5175.
  - `chainstate/bridge_state.{hpp,cpp}`: ctor, `Reset`, `Encode`, `SnapshotFor`, `RestoreTo`, `Persist`, `LoadBound`, `Decode`, `HasCompleteRegWords`, `BridgeStateRoot`, `BridgeRoot`.
  - `tx/transaction.cpp` `RegParamsChainId`.
  - `node/history_accumulator.hpp` (whole), `node/history_service.hpp` (whole).
  - `node/frontier_follower.cpp` (whole), `node/frontier_state.hpp` (whole), `node/node_durable_blocks.hpp`, `node/producer_trailing.hpp` (whole), `node/producer_pointer.hpp` (whole), `node/node_producer_env.hpp` (grep).
  - `chainstate/chainstate_manager.cpp`: `SeedCandidatesAfterRecovery`, `PassesCoverageGate`, `AddTipCandidate`, side-band set mutation sites.
  - `node/init.cpp` 500-620; `rpc/node_rpc.cpp` frontier RPCs.
- Failure modes: the "Startup recovery accepts or produces a state that is not replay-equivalent" subtree (103, 110-133), deep-reorg/rebuild faithfulness (82-87), history partial mutation (42), auxiliary record treated as authoritative (103).
- Prior research: run log `startup-reconcile-recovery-discipline-fault-poisoning-verdicts.md` (parent-level composition; not taken as settling these children), `coverage-cursor-gate-producer-keying.md`, `validity-marking-disposition-authority-binding-invalidate.md`. Related issues: `bridge-dat-persisted-at-parent…`, `history-receipt-root-check-is-self-referential…`, `history-store-rewrite-generation-completeness…`, `producer-trailing-replica-ignores-failedopen…`, `trailing-replica-revert-not-checked…`, `interior-blocks-not-reoffered…`, `adopted-aggregate-above-tip-or-on-side-branch…`.

## Argument summary

### A: Bridge state reconcile or rebuild

**Claim (strongest reading).** After any crash, before the bridge state is used by connect, disconnect, release admission, template assembly or serving, the in-RAM bridge state (registry tree, nullifier tree, registration words, derived nullifier key index) equals the replay of the active chain to the committed tip `P`. Otherwise it has been rebuilt from `P`'s ancestry and root-checked, or startup has been refused. The adversary is the environment: a crash at any point, a torn or corrupt `bridge.dat`, a `bridge.dat` left bound to a parent or to a block on an abandoned branch, or a missing file.

**Argument.**
1. *Load is all or nothing.* The `BridgeState(dir)` constructor calls `LoadBound` (`bridge_state.cpp:94-98`).
   - `LoadBound` (388-437) refuses a short header or a wrong file magic or version, returning `present=false`.
   - `Decode` (439-541) parses into the locals `reg`, `nul` and `rw`. It enforces `n == H`, unique and in-range indices, the zero sentinel leaf, canonical field limbs, `RegParamsChainId(p) == key` for every registration word, each registration word's chain id present in the registry, and exact EOF. Only then does it commit to members. A failed decode therefore leaves the default empty state.
   - After decoding, `BridgeStateRoot() != embedded root || !HasCompleteRegWords()` → `Reset()` and `present=false`.
   - Write side: `Persist` is temp, fsync, rename, then directory fsync (334-386), so a crash leaves the old file or the new one, never a torn file.
2. *The binding is anchored to authoritative values.* `Startup` 802-835 runs after `RebuildBlockTreeFromSubstrate`, which binds the reloaded tip row to `P.height` and `P.root` (prior run log; `chain_persistence_graft.cpp`). It also runs before `SetNotifications`, activation (841), frontier, history, release admission (861) and the RPC and P2P start (`init.cpp` 538 vs. 591+).
   - At a non-genesis tip, it requires `b.height == tip->nHeight`, `b.block_hash == tip->GetBlockHash()` (this is the active tip, so a file bound to an abandoned-branch block at the same height fails), `BridgeRoot(bd_tip) == tip->bridgeRoot`, and `HasCompleteRegWords()`.
   - `bridgeRoot` is a header field, and the index row is bound to its key hash. `BridgeRoot` = `bridge_root(registry root, nullifier root, op digest)` (`bridge_state.cpp:142-144`), so a root match pins every leaf field (balances, anchor state, `next_index`/`next_value`), up to collision.
   - At genesis it requires `!b.present`. A present binding triggers a rebuild, which resets to empty and checks the genesis `bridgeRoot`.
3. *Off-root data is bound.* Registration words are not in the root, but `Decode` requires `RegParamsChainId(p) == key`. `tx/transaction.cpp:147-160` hashes all six fields (four words, plus `envelope_version` and `staleness_window` packed into `cfg`), and each key must be a registry leaf (`reg.index_of`), which the header root commits. `m_nullifier_keys` is rebuilt from the tree (`RebuildNullifierKeyIndex`). So an equal root plus a successful decode means equal off-root data.
4. *Rebuild is faithful or refuses.* `RebuildBridgeTo(tip)` (940-1033) walks `target→pprev` (only the target's ancestry), calls `Reset()`, and replays each body with that block's `baseFee` and height.
   - The root is checked at every bridge-touching block and at the target. Blocks without bridge ops cannot move the registry or nullifier trees. Even if they could, the final target check binds the whole state (failure mode 84 does not apply, per step 3).
   - A missing body, an apply failure or a root mismatch makes it return false, and `Startup` refuses at 829-833.
   - A failed `Persist` is only logged. The RAM state is correct and the next restart rebuilds, so this is not a reliance on an unwritten record.
5. *Post-reconcile changes go through checked paths.* If startup activation rolls a failed tip back or re-adopts a heavier branch, `OnDisconnect` → `RestoreTo` misses, because the snapshot cache is empty. That falls back to `RebuildBridgeTo(parent, true)`, which is root-checked; the snapshots primed there are keyed by block hash and hold the pre-block state.

**Prior checked** (operator: "compares height/hash but not that the hash is on the active chain after a reorg-time crash"): the comparison is with `ActiveTip()`, which equals `P` after the rebuild, and `bridgeRoot` is checked too. A reorg-time crash leaves `bridge.dat` bound to the old tip, its parent, or a sibling, and all of these fail the hash equality.

**Failure-mode cross-check.**
- 60 (restore without verification): the sink's bridge-root verifier is wired at 491.
- 82-86 (rebuild faithfulness, check only at touching blocks, primed snapshot binding, persist binding): all close.
- 95 (cross-store crash window): closes by the hash binding.
- 103 (auxiliary record trusted): not trusted.
- 113 (corrupt read as absent): a corrupt or unopenable `bridge.dat` reads as absent, but absent leads to a rebuild, which is safe.

**Confirming tests and injections.**
- `bridge_restart_reconcile_tests`.
- Crash points `bridge_persist_pre_rename` and `bridge_persist_post_rename` (`bridge_state.cpp:374,378`) combined with a disconnect, then a restart, asserting a rebuild and a matching root.
- A `bridge.dat` whose registration-word `staleness_window` has one byte flipped must be refused on reopen (`Decode` hash binding).

### B: History archive recovery

**Claim.** Before any history receipt or history-derived root is served after a restart, the archive used to build it equals the history MMR over the recovered active chain's block ids. The stored archive is fully re-authenticated against the header ancestry and rewritten on mismatch.

**Argument.**
1. *Nothing serves before the first successful drive.*
   - `HistoryService` starts with `m_has_tip=false`. `ServeProof`, `ServeProofAtTip` and `RootAtCount` return `nullopt` while `m_degraded || !m_has_tip` (`history_service.hpp:95-96, 123-124, 151-152`).
   - `m_has_tip` is set only in `RunDriveLocked` after `fn()` returns true (230-236).
   - The first `Drive` takes the `Recover` branch (`!m_has_tip`, line 50-51).
   - The worker thread starts at `node_context.cpp:615`, but `DriveHistoryOnce` returns immediately while `m_history_target` is null. The target is first set by `NotifyHistory` at 853 (activation's `UpdateForReorg` → `DriveFrontier`) or 859, after the chain is rebuilt.
2. *Recover rebuilds from headers and serves the rebuild.* `HistoryAccumulator::Recover` (`history_accumulator.hpp:43-75`) builds `auth` by hashing `id_at(h)` for `h in [0, header_count)`. The ids come from `CBlockIndexAncestry`, which walks `GetAncestor` from one captured target, so it is a single ancestry (invariant 1 in the service header). It then sets `m_archive = std::move(auth)`.
   - The store's contents never enter `m_archive`. `Load()` is read only to decide whether a rewrite is needed. A grep finds no other `HistoryStore::Load` caller.
3. *Every stored node is authenticated.* `StoredPrefixMatches` (235-260) requires:
   - status `Loaded`;
   - `L.count ≤ auth.Count()`;
   - the stored root equals the root of `auth.FrontierAt(L.count)`;
   - **every node at every level** equals `auth.Node(l, idx)`;
   - the level shape is exact.
   Any mismatch triggers `PersistRewriteFrom(auth)`. So the operator's prior ("checks only the last leaf or the root") does not apply, and even if it did, step 2 makes it irrelevant to serving.
4. *Failure handling never serves partial state.*
   - `Recover` sets `m_ready=false` first. A persist failure returns false before `m_archive` is assigned, which leads to `m_degraded` (`!Ready()`) and no serving.
   - Exceptions from `Load` or persist are caught in `RunDriveLocked` and set `m_degraded`.
   - Later `OnConnect`/`OnReorg` drop `m_ready` before mutating, so a partial mutation is degraded and re-`Recover`ed on the next drive (failure mode 42 closes).
5. *Other history consumers.* `FrontierRootOfAncestry` (`node_context.cpp:1137-1182`) uses `RootAtCount`, which matches the last leaf against the target's hash and returns a root from the header-rebuilt archive. Before the service is ready, it falls back to a fresh replay of `GetAncestor` ids. Both sides are header-derived, so the startup WS-checkpoint check (742), which runs before the first drive, is also header-anchored.

**Residual.** Receipt correctness depends on `m_archive` being one ancestry, which only `Drive` keeps true. That is already filed (`history-receipt-root-check-is-self-referential-archive-ancestry-invariant-unchecked`). Store durability on log rotation is filed as well (`history-store-rewrite-generation-completeness…`); it is fail-safe because of step 3.

**Confirming tests and injections.**
- `history_service_tests::recover_then_serve_bound_to_the_actual_tip`.
- Inject: corrupt one level-2 node in the active generation and restart; assert a rewrite and identical receipts.
- Call `ServeProof` from `SetDriveMidHookForTest` during the first `Recover`; assert `nullopt` (it is under `m_mtx` via `try_to_lock`).

### C: Trailing state instances reopen

**Claim.** After a restart, each extra coin-state replica either reconciles to the recovered active chain (its engine root equals the header `stateRoot` at its claimed height, and its cursor names the active block there) or is rebuilt. Until then it serves no membership proof, status root or witness. The replicas are the membership frontier follower (`frontierstate/`) and the fold producer's trailing replica (`producerstate/`).

**Frontier follower.**
1. *Open.* The constructor (`frontier_follower.cpp:87-110`) reads the sidecar `(height, hash)` (malformed → height 0, null hash), opens the engine, and marks `m_unavailable` on `FailedOpen()`. An unavailable follower never drives and never serves (`DriveGuarded` returns early, and the serve calls check `m_unavailable`). That is fail-closed. It also never rebuilds, which contradicts the inventory's "or rebuilds it", but that is liveness only (see out-of-scope).
2. *Reconcile is anchored* (`frontier_state.hpp` `Reconcile` 168-199):
   - `m_height > TipHeight` → rebuild.
   - Engine root equal to the header `stateRoot` at `m_height`, and the active hash at `m_height` equal to the checkpoint hash (or the hash adopted when the checkpoint hash is null) → done.
   - Otherwise a forward probe of up to 16 heights for a header root equal to the engine root. This covers the crash window where the engine checkpoints before the sidecar is written (`OnTipAdvanced` 109-115).
   - Otherwise rebuild: `Rebuild()` wipes the directory, reopens, and replays from 0 with a root check per `ApplyOne`.
   - `GetStateRoot` reads `ActiveTip`'s ancestry (`node_context.cpp:570-580`). `GetBlockHash` reads `ActiveBlockId` (`node_durable_blocks.hpp:34`). Both are authoritative.
3. *Crash windows.* The sidecar is written after the engine checkpoint, so it is never ahead.
   - Engine ahead by k ≤ 16: the probe finds it.
   - Engine ahead by more than 16, or a crash after a revert's checkpoint with the sidecar still naming the higher old height: rebuild.
   - A downtime reorg below `m_height`: the root mismatches and the probe fails, so it rebuilds.
   Failure mode 133 (adopting a wrong position): adoption requires root equality with an active-chain header, which pins the tree. Membership proofs read only the tree, and every later `ApplyOne` is root-checked, so a different off-root allocator would stall rather than diverge.
4. *When reconcile runs.* The first `DriveFrontier` is at `Startup` 856, or 853 through `UpdateForReorg` if activation moved the tip. `OnTipAdvanced` and `OnReorg` both call `EnsureReconciled()` first. **Gap:** `CanServe()` (`frontier_state.hpp:72`) is `Ok && !m_reconcile_deferred` and does not check `m_reconciled`, so it is true between construction (593) and the first drive. Serving is blocked only because the sole consumers are RPCs (`node_rpc.cpp` 3230-3241, 3478-3486), and the RPC server starts after `Startup` (`init.cpp:538` vs. after 591). The previous run noted this but did not file it; filed now at Info as a verification gap.

**Producer trailing replica.**
1. `BuildProducerEnv` (`node_context.cpp:4018-4050`) is called from `init.cpp:551` (or `EnableMockProducer`) after `Startup`. It reads the 40-byte pointer (malformed → `(0, null)`) and opens the store.
   - It requires `GetConfirmedStateRoot(start_height)` (active chain, 3318-3329) to equal `Root()`, else wipe and rebuild from 0.
   - The pointer is written after the checkpoint, so it is never ahead. A lagging or stale pointer fails the probe and the replica rebuilds.
2. *Nothing is consumed before the probe.* `DriveProducer` returns early without `m_fold_client`, which is set after `BuildProducerEnv` (`init.cpp:552`). `ProducerThreadLoop` requires `m_producer_env`.
   - The pending reorg LCA recorded by startup activation (`SignalProducerReorg`) is applied after the probe (`node_context.cpp:4888`). The replica was probed against the post-activation chain, so this only reverts and re-applies active blocks. That is harmless.
   - Witnesses are built only after `CatchUpTo` returns true, which re-checks the root by hash (`producer_trailing.hpp:91-97`) and first reverts any off-active position by hash (66-69).
3. *Residuals, already filed.*
   - `FailedOpen()` is ignored (`producer-trailing-replica-ignores-failedopen-reuses-unrecovered-allocator`).
   - The reverted root is not checked against the parent header (`trailing-replica-revert-not-checked-against-parent-header-root`).
   - The probe does not compare `start_hash` with the active hash at `start_height`. That is benign: `CatchUpTo` reverts by hash, and root equality pins the tree.

**Confirming tests and injections.**
- `frontier_follower_tests::rebuilds_when_a_downtime_reorg_abandons_the_engine_branch` and `::reverts_a_checkpointed_frontier_block_after_a_restart`.
- New: construct a follower over a stale store and call `ServeMembership` before `OnConnect` (expected `Stalled`; today `Ok`).
- Producer: kill between `Checkpoint()` and `WriteProducerPointer` (there is no `MaybeKill` seam there; one would need to be added) and assert the wipe and rebuild.

### D: RAM-only state reconstructed

**Claim.** At startup, every RAM-only structure that affects selection, admission or serving is either rebuilt from durable state by the same rules the live path uses, or starts empty where CSM §1b/§6 says so. None is carried over or assumed. The structures named are the candidate set (with best header), the side-band sets, the mempool and the bridge snapshot cache.

**Argument.**
1. *Fresh owners.* `Startup` constructs `ChainstateManager` (549), `CoinStateCommitSink` (486, with pending payloads), the mempool (`BuildMempool` 617 → a new `Mempool`; no `mempool.dat` reader exists in non-shell code) and the follower and history service, all inside the process. So `m_reconstruct_failed`, `m_coverage_stalled`, `m_blocks_unlinked`, `m_counted_bodyless_strand`, `m_admission_matched`, the pending payloads and the mempool start empty, as CSM §6 requires.
   - `m_reorg_failed_payloads` and `m_bridge_unapp` are `NodeContext` members, empty at construction.
   - P2P reject caches belong to a `PeerStack` constructed after `Startup`.
2. *Candidate set and best header.* `SeedCandidatesAfterRecovery` (`chainstate_manager.cpp:699-716`) clears and re-adds every non-failed leaf of the rebuilt tree, then calls `RecalculateBestHeader()`. Eligibility (body ancestry, coverage, floor, admission) is evaluated at selection time by `FindMostWorkCandidate`, as in a fresh run (CSM §6). The floor is installed at 772, before activation at 841.
   - Gap, already filed: interior bodied blocks below a withheld leaf are not candidates (`interior-blocks-not-reoffered-when-tip-retreats-below-skipped-leaf`, which cites lines 708-714).
3. *Coverage latch.* It is reseeded with the non-failed blocks of the recovered active chain (702-707). These were committed through gated `ConnectTip`, which is the spec's latched-at-connect definition, so failure mode 131 ("coverage latched for the whole recovered chain") is consistent with the design.
   - The running node also keeps latches for abandoned-branch blocks (never erased), and a restart drops them. That asymmetry was argued in `coverage-cursor-gate-producer-keying.md` and reduces to `adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart`. Not refiled.
4. *Bridge snapshot cache.* The constructor leaves `m_snapshots` empty, `Reset()` clears it, and `RebuildBridgeFromChain` uses `prime_full_path=false` (default, `node_context.hpp:544`), so nothing is primed. The first disconnect after restart therefore takes the root-checked rebuild path (A.5).
5. *Repopulation only via live paths.* The startup `UpdateForReorg` (853) refills the mempool and the failed-payload guard from disconnected bodies exactly as a live reorg does.
   - `m_agg_verified_ancestors`/`m_agg_active` (not named in D) are refilled only after `VerifyAggregateForAncestor == 0` (782-800).
   - `m_frontier_root_cache` is keyed by block hash and computed from ancestry, so it is deterministic.

**Confirming tests.**
- CSM §6 itself notes "⚠ No test shows that the four sets start empty". A unit test asserting `DebugStrandSize()==0` and empty `m_reconstruct_failed` and `m_coverage_stalled` after a reopen would close that.
- The existing tests are `chain_persistence_graft_tests::a_valid_heavier_off_main_branch_is_materialized_on_restart` and `node_context_tests::a_valid_heavier_off_main_suffix_is_re_adopted_from_disk_after_restart`.

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/frontier-state-canserve-true-before-first-reconcile-serving-gate-rests-on-init-ordering.md` (Info; C)

Existing issues confirmed relevant and not re-filed:
- A: `bridge-dat-persisted-at-parent-before-disconnect-tip-flip-on-rebuild-path`.
- B: `history-receipt-root-check-is-self-referential-archive-ancestry-invariant-unchecked`, `history-store-rewrite-generation-completeness-relies-on-unsynced-batches-surviving-leveldb-log-rotation`.
- C: `producer-trailing-replica-ignores-failedopen-reuses-unrecovered-allocator`, `trailing-replica-revert-not-checked-against-parent-header-root`.
- D: `interior-blocks-not-reoffered-when-tip-retreats-below-skipped-leaf`, `adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart`.

## Unanchored findings
- None.

## Out-of-scope observations
- `FrontierFollower` with `FailedOpen()` latches `m_unavailable` and never rebuilds, even though `frontierstate/` is a rebuildable derived store and `RESTART-RECOVERY.md` says the follower "reopens and reconciles ... or rebuilds it". Serving is refused, so this is a liveness and operator-UX issue (node-liveness audit).
- `FrontierFollower::Rebuild` and `BuildProducerEnv` ignore the `remove_all` error code. If the wipe fails, the old store reopens at height 0. Both then fail closed (root mismatch → Stalled or rebuild loop). This is liveness only.
- `BridgeState::LoadBound` treats an unopenable `bridge.dat` (EACCES/EIO) as absent. This is safe because absent leads to a root-checked rebuild, but it is a sibling of the "corrupt read as absent" pattern.

## Items to add to enumeration lists
- **To `security-properties.md`**, under "Trailing state instances reopen": "Serving gate local to each instance — each trailing or serving store's own readiness flag starts closed and opens only after its first successful reconcile, independent of init ordering."
- **To `failure-modes.md`**:
  - "Readiness flag starts open: a serving component's gate checks only failure states (stalled, deferred, degraded), not 'reconciled at least once', so correctness before the first drive depends on consumers starting later."
  - "Probe adopts position by root and ignores the cursor's recorded hash (producer pointer, follower checkpoint)." This variant was checked and is benign here, but should be listed.
- **To `code-locations.md`**:
  - `node/src/node/node_durable_blocks.hpp` (`NodeDurableBlocks`: the follower's and producer's chain reads).
  - `node/src/rpc/node_rpc.cpp` `getfrontierinfo`/`getmembershipproof` (3225-3486) as the only follower consumers.
  - `node/src/tx/transaction.cpp` `RegParamsChainId` (147-160) as the binding for off-root registration words.
- **To `spec-statements.md`**:
  - `RESTART-RECOVERY.md` bridge row: "Height/hash binding and `bridgeRoot` are checked. Registration words are not individually committed by that root and need their reopen tests."
  - Frontier row: "Serves no membership proof while unavailable or stalled; root and height are checked against the recovered chain."
  - History row: "Rebuilt header ancestry authenticates stored nodes, not just the stored marker; a mismatch is rebuilt before receipts are served."
  - Closing paragraph: "The mempool, fork-choice candidate set and bridge snapshot cache are RAM state; their restart behavior is reconstruction or re-admission, not a durable-record reload."

## Missing from targets
- None.

## Ambiguities / uncertainties
- D's "starts empty where the design says so" was read against CSM §1b/§6. The coverage latch is reseeded by design rather than emptied, and I judged it against that design.
- C's "serves nothing while unreconciled" was read as covering status reporting (`getfrontierinfo` root and `healthy`) as well as proofs.
- No build tools were available, so every conclusion is from static reading. The tests and injections named per item would confirm them.
