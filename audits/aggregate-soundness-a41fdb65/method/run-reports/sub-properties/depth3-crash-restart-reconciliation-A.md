# Sub-property Audit Run: Crash-consistent restart reconciliation

**Batch**: `security-properties.md` l.166 — Verifier input handling and node acceptance → Node acceptance gating on verified aggregates → Crash-consistent restart reconciliation

**Items audited**:
- A (Crash-consistent restart reconciliation): the argument closes for the ordering clause (reconcile before any verification, coverage or serving) and for the no-genesis-reinit clause, store by store. Code cited: `node_context.cpp::Startup` 416-914, `state_recovery.cpp::RecoverCoinState`, `chain_persistence_graft.cpp::RebuildBlockTreeFromSubstrate`, `bridge_state.cpp::LoadBound/Decode`, `history_accumulator.hpp::Recover`, `frontier_state.hpp::Reconcile`, `aggregate_store.cpp::Write`. The "restores no status it has not re-established" clause has one gap: `SeedCandidatesAfterRecovery` re-seeds the coverage latch. That gap is a duplicate of the already-filed `coverage-latch-restored-at-restart-without-reverification`. Store-presence consumers of possibly unverified post-crash aggregates are duplicates of `aggregate-serving-selects-by-store-presence-not-verification` and `producer-stores-and-folds-on-unverified-aggregates`. One new Info verification-gap issue was filed: `restart-aggregate-reconciliation-has-no-negative-or-crash-evidence`.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified** (each argued below):
- Inside A: `A1 Coin-state ↔ committed tip reconciliation anchored to the tip header's stateRoot` — the argument closes.
- Inside A: `A2 Block-index rebuild authenticated and bound to the tip pointer; body store repaired only past the committed floor` — the argument closes.
- Inside A: `A3 Missing/empty/partial store is never treated as fresh when any other store is committed` — the argument closes.
- Inside A: `A4 Side stores (bridge, history archive, frontier, aggregate store) reconciled by recomputing their committed roots or by re-verification, not by a stored binding` — the argument closes.
- Inside A: `A5 Startup ordering — no verifier consumer, background worker or serving surface observes the chain view before reconciliation, block-index rebuild and re-activation` — the argument closes, but it holds only by code ordering that is unspecified and untested (Info issue).
- Inside A: `A6 No restored validity/coverage/verdict status without re-establishment` — gap (coverage latch, already filed). Everything else re-establishes.

**Context loaded**:
- Specs: `node/specs/RESTART-RECOVERY.md` and `DURABLE-WRITE-ORDERING.md` in full; `NODE-ORCHESTRATION.md` §2-3. List entries used: spec-statements `#rr-*`, `#dwo-*`, `#phs-persisted-cursor-reverify`, `#fpsm-i1`, `#fpsm-i5`, `#fpsm-restart-and-reorg-rederive`, `#csm-sideband-sets-empty-on-restart` and the `m_coverage_latched` contrast.
- Code-locations entries for `node_context.cpp::Startup` (l.499-503, 548-564 of the list), `recovery.*`, `state_recovery.cpp`, `chain_persistence_graft.cpp`, `block_db`, `bridge_state`, `aggregate_store`, `history_store`, `coin_state::OpenDurableInto`, `SeedCandidatesAfterRecovery`, and the CI manifest rows (l.2302, 2322-2325).
- Failure modes: l.460-468 (the whole crash/restart subtree), 421/425 (latch), 430 (cursor adopted without re-verification), 297 (history archive after restart).
- Code read: `node_context.cpp` Startup, `RebuildBridgeFromChain/To`, `BridgeMatchesCommittedRoot`, `FrontierRootOfAncestry`, `NoteAggregateAdopted`, `CoverageForBranch`, `AggproofVerdict`, `DeriveAggVerifyInputs`, `VerifyAggregateForAncestor`, `CoverageHeight`, `ActiveAggregate*`, `VerifyStoreAggImpl`, `CommitAggregate`, `EraseProvablyBadAggregateAt`, `DriveProducer`, `NotifyHistory`, `DriveHistoryOnce`, `DriveFrontier`, `UpdateForReorg`, `BuildMempool`. Also `init.cpp` 470-640 (verifier install vs Startup vs P2P/RPC/producer); `recovery.hpp/.cpp`; `state_recovery.cpp`; `chain_persistence_graft.cpp`; `chainstate_manager.cpp` (SeedCandidatesAfterRecovery, PassesCoverageGate, ConnectTip); `coin_state_commit_sink_graft.cpp` 280-330 (make_entry); `coin_state.cpp` (OpenDurableInto, Checkpoint, CheckConsistency); `bridge_state.cpp` (ctor, Persist, LoadBound, Decode, HasCompleteRegWords); `tx/transaction.cpp::RegParamsChainId`; `history_service.hpp`, `history_accumulator.hpp`; `frontier_follower.cpp`, `frontier_state.hpp`; `aggregate_store.hpp/.cpp`; `rpc/light_serve.cpp` 90-240; `p2p/net_processing.cpp` (BLOCK_VALID_SCRIPTS uses); `storage/crash_inject.hpp`; and the crash-point inventory in `crash_matrix_test.cpp` and `aggproof_retain_tests.cpp:932`.

## Claim (strongest reading)

Adversary: a peer or prover who chooses when to deliver headers, blocks and aggregates relative to node restarts, plus the environment (power loss or SIGKILL at any point between two durable writes to different stores). After such a crash, `Startup` must:
(i) bring block bodies, coin state, block index, bridge state, aggregate state and the history archive into agreement with the single committed tip pointer `P` (or refuse to start);
(ii) do this before any aggregate verification that feeds coverage, any coverage decision, any connect, and any serving (P2P, RPC, light-serve, history receipts, membership);
(iii) never treat a store that belongs to a committed chain as fresh and initialise genesis over it;
(iv) carry no validity, coverage or verdict bit across the restart unless it re-derives it in this process from authoritative inputs (header chain, pinned keys).

Ambiguity flagged: "reconciles the aggregate store to the tip" can mean either binding the store to `P` or making every consumer re-verify. The spec (`RESTART-RECOVERY` "Stored aggregate proofs" row) chooses the latter: the store is auxiliary and hash-keyed. I argued the latter and treated any store-presence consumer as a gap.

## Argument summary

### A1 Coin state ↔ P
1. `Startup` refuses on a failed coin-state open (`node_context.cpp:509-514`). `CoinState::OpenDurableInto` (`coin_state.cpp:436-475`) marks `recovery_failed` on a throw or when there is no metadata over a non-empty tree. An empty tree without metadata is passed on as the genesis root.
2. `RecoverCoinState` (`state_recovery.cpp:64-125`) reads `P` (`BlockDB::ReadTip`).
   - `Re == P.root` gives IN_SYNC.
   - Otherwise it deep-checks consistency first (LAST_RESORT on failure). Then either it replays the tip block's journal forward when `Re` equals the parent header's `stateRoot` (REPAIRED_BEHIND, the d4 window), or it reverts the pending-connect block when the marker is at `P.height+1` (REPAIRED_AHEAD, the c5/engine_commit windows). The result must equal `P.root`.
   - Anything else gives LAST_RESORT, and `Startup` refuses (`:516-521`).
3. Anchoring (AUDIT-GUIDE §8): `P.root` is the store's own record. It is tied to the authoritative value in `RebuildBlockTreeFromSubstrate` (`chain_persistence_graft.cpp:154-159`), which requires `tip_idx->stateRoot == tip.root`. `tip_idx` is a header whose hash equals its key (`:72-74`), and `P.hash` selects it. A mismatch makes `recovered == false` with `tried_rebuild`, and `Startup` refuses (`node_context.cpp:624-629`). So the coin root after recovery equals the PoW-committed header `stateRoot` of the tip. Failure mode l.462 does not apply. The replayed journal itself is not authenticated, but its result is checked against that root. `ApplyPlacedRecordForward` also requires the regenerated journals to match.
4. A torn state behind an equal root (map/allocator state the root does not commit) is caught only by the cheap check unless a repair happened (`:523-546`, failure mode l.468). This affects native ledger behaviour, which is out of scope (supply-integrity). Aggregate verification never reads coin state: its inputs are header, height, cumulative work, genesis root and id (`DeriveAggVerifyInputs`, `VerifyAggregateForAncestor` at `:4363-4400`). It is not a gap for this property.

### A2 Block index and bodies
1. `RepairBodyStore` (`recovery.cpp`) refuses on an incomplete index scan or an undecodable entry, and also when a committed body lies in a file beyond the append cursor. It truncates only positions not referenced by an index entry with `BLOCK_HAVE_DATA`.
2. The rebuild re-adds only entries that hash to their key, parent-before-child from the expected genesis. It refuses an incomplete scan and binds the active tip to `P` (height, hash, root).
3. The committed tip body must be readable (`node_context.cpp:648-660`). Other bodies are read on demand. Their SHA-256 frame is checked by `ReadBody`, and connect/reconstruction checks the `payloadRoot` (`#rr-body-read-no-payload-check`).
4. `BLOCK_VALID_SCRIPTS` is persisted only inside the tip-moving batch (`coin_state_commit_sink_graft.cpp:303-312`). After restart it is used only for `getchaintips` display and P2P block-relay policy (`net_processing.cpp:1395,1818`). Every connect re-executes through the commit sink (`chainstate_manager.cpp:783-820`), so no validity bit skips a check.
5. `nChainWork` is recomputed from header `nBits` on `AddToBlockIndex`. The verifier's cumulative-work input is therefore header-derived after restart, not read from disk.

### A3 Missing, empty or partial stores (never reinitialise a committed store as genesis)
- BlockDB: `CheckFormatVersion` refuses populated-unversioned, malformed, unsupported or unreadable stores (`:436-472`). `RecoverCoinState` returns FRESH only when there is no tip key, no index entry and the coin root is genesis (`state_recovery.cpp:67-77`). A tip key that is present but unreadable gives LAST_RESORT. Genesis init runs only when `!recovered && rec == FRESH` (`node_context.cpp:620-646`), and a non-FRESH result whose rebuild fails is refused (`:624-629`).
- Crash during genesis init: `m_state->Checkpoint()` runs before `CommitConnect`. A crash between them leaves a genesis-root coin state with metadata and no tip or index, which is FRESH again (`crash_matrix_test` `engine_commit_post` at l.1417-1457).
- Coin state missing over a committed blockdb at H ≥ 2 gives LAST_RESORT (the root is neither P.root nor the parent root). At H = 1 the journal replay legitimately rolls forward to `P.root`.
- Bridge: a missing file gives `present=false`. That is correct at genesis, and above genesis it triggers a rebuild from the chain (`:802-835`). `RebuildBridgeTo` resets to genesis only when the target height is 0 and checks the genesis bridgeRoot.
- History: a missing or mismatching store is rewritten from header ancestry (`HistoryAccumulator::Recover`).
- Frontier: `NeedRebuild` wipes and replays from 0 with a root check per block against header `stateRoot` (`frontier_state.hpp::OnTipAdvanced`). This is a rebuild of a derived replica from the authoritative chain, not "genesis over a committed chain".
- Aggregate store: a missing directory gives an empty store. Per spec the store is auxiliary, so absence costs only liveness (coverage must be re-sourced).

### A4 Side stores reconciled against authoritative roots
- Bridge (`node_context.cpp:802-835`): the store is accepted only when (a) its binding names the tip height and hash, (b) `BridgeRoot(bridge-op digest of the tip body)` recomputed over the *loaded* state equals the tip header's `bridgeRoot`, and (c) the registration words are complete. `LoadBound` also recomputes `BridgeStateRoot()` against the stored root and `Reset`s on mismatch, and `Decode` commits all-or-nothing (`bridge_state.cpp:388-536`). The RESTART-RECOVERY concern that "registration words are not individually committed by that root" is closed by `Decode` requiring `RegParamsChainId(p) == key` (`bridge_state.cpp:516`). `RegParamsChainId` hashes all six fields (`tx/transaction.cpp:147-160`), and the chain id is a registry leaf under `bridgeRoot`. So failure mode l.464 ("stored binding rather than recomputing roots") does not apply.
- History archive: served receipts come from `m_archive`, which `Recover` rebuilds from header ancestry (`history_accumulator.hpp:43-74`). The store is reconciled to the rebuilt archive (prefix match over every stored node, or a rewrite), never the other way round. `ServeProof/ServeProofAtTip/RootAtCount` refuse while `!m_has_tip`, and `m_has_tip` is set only by a successful drive. This closes `#rr-history-archive-authenticated` and failure mode l.297.
- Frontier: `Reconcile` requires the trailing engine root to equal the header `stateRoot` at the persisted height (a 16-block forward probe also matches header roots only), else it rebuilds.
- Aggregate store: there is no binding and none is needed. The write is atomic and durable (temp file, `FileCommit`, rename, `DirectoryCommit`; `aggregate_store.cpp:36-81`), so a crash cannot leave a torn file under a committed name. Every gate read either re-verifies under header-derived inputs or relies on `m_agg_verified_ancestors`, which is session-scoped and starts empty (`AggproofVerdict` `:4219-4300`). The restart cursor restore (`:782-800`) re-verifies the newest stored aggregate on the recovered active chain and adopts only `rc == 0`, satisfying `#phs-persisted-cursor-reverify`. The verifier is installed before `Startup` (`init.cpp:499-512` vs `:538`), so the restore never runs under the default `NullVerifier` on a fold build. When re-activation moves the tip, `UpdateForReorg` re-derives `m_agg_active` only from verified ancestors (`:5113-5126`), so failure mode l.466 does not apply.
- `VerifyStoreAggImpl` writes durably before RAM adoption (`:4573-4600`), which satisfies `FOLD-PRODUCER-STATE-MACHINE` I5. A crash in between leaves a verified file that the restart walk re-verifies.

### A5 Ordering: nothing verifies, covers or serves before reconciliation
`Startup` holds `cs_main` throughout (`:417`). The order is: body repair (502), coin-state recovery and torn check (509-547), CSM construction and gate install (549-561, gate only invoked by connect), frontier and history object construction plus history worker start (563-616), block-index rebuild or genesis (619-663), finality floor and weak-subjectivity checks (667-779), commit sink (781), cursor restore (782-800), bridge reconcile (802-835), notifications and re-activation (837-854), frontier and history drive (856-859), release admission worker (861-912).
- The history worker started at 615 is inert until `m_history_target` is set. That member is initialised `nullptr` (`node_context.hpp:858`), and `DriveHistoryOnce` returns immediately for a null target (`:4762-4772`). The first `NotifyHistory` happens only after the rebuild (via notifications set at 837 or `DriveFrontier`/`NotifyHistory` at 857-859). Code-locations l.560's suspicion is therefore **refuted**: the archive is neither driven nor served against an unreconciled view, and serving additionally requires `m_has_tip`.
- The weak-subjectivity check at 742 uses `FrontierRootAt`. `m_history->RootAtCount` is null at that point (`!m_has_tip`), so it falls back to a recomputation from headers (`:1137-1188`).
- `FrontierFollower` has `CanServe()` true before its first `EnsureReconciled`. It is safe only because `DriveFrontier(nullptr)` at 857 runs `OnTipAdvanced` → `EnsureReconciled` before RPC exists, and the membership RPC tells clients to bind the proof to a verified aggregate themselves. This is safe by ordering (noted, not filed: membership proofs are not presented as proven facts).
- Bridge reconcile happens after the cursor restore. That is harmless: aggregate verification inputs never read bridge state.
- P2P, RPC, light-serve and the producer start only after `Startup` returns (`init.cpp:538-600`). `DriveProducer` requires `m_fold_client`, which is set at `init.cpp:552`, so re-activation notifications during `Startup` cannot start the producer. The release-admission worker starts last.
- No mempool or release mempool is persisted (`BuildMempool`; no `mempool.dat`).

### A6 No restored status without re-establishment
Every carried-over status was checked:
- Failed marks: an invalidity bit, so conservative.
- Finality floor: checked against the recovered chain (`:676-696`).
- `BLOCK_VALID_*`: re-executed on connect (A2.4).
- `m_agg_active`: re-verified.
- `m_agg_verified_ancestors`, `m_admission_matched`, side-band sets and memo caches: in-memory, start empty.

**Gap**: `SeedCandidatesAfterRecovery` (`chainstate_manager.cpp:699-707`) inserts every block of the recovered active chain into `m_coverage_latched`. `PassesCoverageGate` (`:739-744`) then skips the live gate for those blocks on any later disconnect and reconnect, including the startup re-activation's own rollback path. This is a coverage status that has not been re-established, possibly under a different verifier key after restart. It is already filed as `coverage-latch-restored-at-restart-without-reverification` (Info), and that issue cites this item (l.166). **Not re-filed.** The spec (`CSM-STATE-MACHINE` §1b, `#csm-sideband-sets-empty-on-restart` contrast) sanctions this seeding, so it is a spec-level choice that conflicts with this sub-property's wording.

**Duplicate**: post-crash unverified aggregate bytes, such as producer `CommitAggregate` output from a kill before the produce-time verify, or an entry the restart walk rejected, stay in the store without being erased. `CoverageHeight` (`:4448-4471`), `ActiveAggregate*`, `/light/aggregate`, `getaggregatebytes`, GETAGGTIP and the producer's `Cov`/`prev_agg` then count, serve or fold them by store presence. This is already filed as `aggregate-serving-selects-by-store-presence-not-verification` and `producer-stores-and-folds-on-unverified-aggregates`, both of which cite the startup restore. **Not re-filed.** The restart-specific aspect: the restore walk logs "did NOT verify on restart" but does not call `EraseProvablyBadAggregateAt` for `rc > 0`, unlike the gate path. The presence-based consumers then keep seeing that entry after restart.

### Crash points that would confirm or rule out each step
- A1/A3: existing `crash_matrix_test` points `c1_mid`, `c1_done`, `c2_journal`, `c2_done`, `engine_commit_pre/post`, `c5_pre/post`, `d4_pre/post`, `recover_repaired`, `markfailed_pre/post`, `bridge_persist_pre/post_rename` (l.2147-2162, 1121-1148, 1417-1457).
- A4/A6 aggregate side: **none exists**. The proposed points are `agg_store_pre_rename` / `agg_store_post_rename` in `AggregateStore::Write`, `producer_commit_pre_verify` between `DriveToTarget`'s `env.Commit` (`producer_driver.cpp:71`) and the `ProduceBundleUpTo` verify, and `agg_adopt_pre` between `m_agg_store->Write` and `m_agg_verified_ancestors.insert` in `VerifyStoreAggImpl`. Also a negative unit test: restart with a rejecting verifier for the newest stored aggregate. `aggproof_retain_tests.cpp:932` uses `AcceptingVerifier` only. These are recorded in the filed Info issue.
- Latch: the test sketched in the existing latch issue (restart, then a reorg away and back, with a rejecting verifier).

## Issues filed
- `restart-aggregate-reconciliation-has-no-negative-or-crash-evidence` (Info, verification gap): the startup cursor restore has no negative test. There are no crash points on aggregate-store and producer-commit writes. The aggregate and history writers are absent from `DURABLE-WRITE-ORDERING` and `ci/durable_write_ops.manifest`, and `NODE-ORCHESTRATION` §2 omits the post-wiring startup steps that the ordering argument (A5) relies on.

Duplicates noted, not re-filed: `coverage-latch-restored-at-restart-without-reverification`, `aggregate-serving-selects-by-store-presence-not-verification`, `producer-stores-and-folds-on-unverified-aggregates`.

## Unanchored findings
None.

## Out-of-scope observations
- The cheap-by-default coin-state consistency check (`node_context.cpp:523-547`) affects native ledger state only (supply-integrity). Aggregate verification does not read coin state.
- Several refusal messages list the derived stores to delete as `{coinstate,blockdb,blocks,bridge,frontierstate}` and omit `aggregates` and `history` (`:503-505`, `:518-519`, `:541-542`, `:625-627`, `:655`), while others include `aggregates`. This is cosmetic, and both stores self-heal (re-verify or rebuild from headers).
- `DriveHistoryOnce` walks a `CBlockIndex*` ancestry without `cs_main` (`:4762-4777`). Concurrency belongs to the sibling "Concurrent-access consistency" item. `CBlockIndex` fields used there (`pprev`, `pskip`, `nHeight`, `phashBlock`) are immutable after insertion.

## Items to add to enumeration lists
- **To `security-properties.md`**: under this item, `Restart-time disposition of non-verifying stored aggregates — an aggregate that fails re-verification at restart is erased or marked so that no presence-based consumer counts, serves or folds it` (the restore walk skips but keeps it).
- **To `failure-modes.md`**: `Startup cursor restore re-verifies but leaves rejected aggregates in the store, so presence-based coverage, serving and producer cursors keep treating them as held`; `Derived replica (frontier, history) reports servable before its first post-restart reconciliation, safe only because startup drives it before serving surfaces start`.
- **To `code-locations.md`**: `node/src/node/frontier_follower.cpp` (ctor: no reconciliation; `ServeMembership` relies on `CanServe`) and `node/src/node/frontier_state.hpp::Reconcile/CanServe` (`CanServe` true before the first reconcile); `node/src/tx/transaction.cpp::RegParamsChainId` (what binds bridge registration words across restart); `node/test/unit/chainstate/aggproof_retain_tests.cpp:932` (only restart-restore evidence, positive-only); `node/src/consensus/fold/producer_driver.cpp:62-77` (crash window between `env.Commit` and verification).
- **To `spec-statements.md`**: `NODE-ORCHESTRATION §2 steps 1-10` (the normative startup order, which stops at sink wiring and does not cover the cursor, bridge, history and frontier steps); `CSM-STATE-MACHINE §6/§7 checkpoint-before-pointer for genesis bootstrap` (NODE-ORCHESTRATION §3 quotes it).

## Missing from targets
None needed. Everything was in `targets/specie/`.

## Ambiguities / uncertainties
- The spec makes the aggregate store auxiliary and unbound to the tip. I read "reconciles … aggregate store" as "every consumer re-verifies". Under that reading the remaining gaps are the presence-based consumers, which are already filed.
- `CSM-STATE-MACHINE` §1b explicitly specifies seeding `m_coverage_latched` at recovery. Under that spec this sub-property's clause (iv) cannot hold. The coordinator or user should decide whether the property or the spec is authoritative here (the existing latch issue is Info).
- All conclusions are static. Nothing was built or run.
