# Sub-property Audit Run: deep-reorg rebuild, invalid/uncovered reorgs, off-root reorg effects, finality floor

**Batch**: `security-properties.md#reorganization-correctness/{deep-reorg-rebuild-fidelity, reorg-across-invalid-or-uncovered-blocks, off-root-reorg-effects-reconciled, finality-floor-bounds-reorgs}`

## Readback

Items audited:
- A (Deep reorg rebuild fidelity): the argument closes. `RebuildBridgeTo` replays bodies by hash along the target's `pprev` ancestry, using the same `BridgeState::ApplyBlock` as forward connect, the header's `baseFee` and the block's own height. Every block that mutates bridge state, and the target, is checked against the committed `bridgeRoot`. Registration words are hash-bound to `chain_id`, which the registry root commits. The result is persisted bound to the target. History rebuild re-derives from the captured header ancestry and fails closed (degraded) on any partial step. No new issue.
- B (Reorg across invalid or uncovered blocks): the argument closes for returned statuses. `FindMostWorkCandidate` walks every candidate's off-chain ancestry and drops it on any failed, body-less, uncovered, parked or stalled ancestor. INVALID mid-reorg marks the block and its subtree durably and re-selects. UNCOVERED mid-reorg stalls and reconnects the prior tip. Restart re-derives failed flags transitively and rolls back a failed tip. Coverage is re-derived from the store. No new issue (the exception and DB-write windows are already filed).
- C (Off-root reorg effects reconciled): the argument closes for mempool, registration words, aggregate cursor, frontier follower and failed-payload guard. Every production activation entry point is followed by `UpdateForReorg`, and tip change is compared by pointer. **There is a gap for the transaction-location index**: it is never rebuilt after a crash, failures are log-only, and its first-write-wins insert lets a stale record hide a confirmed transaction. Filed as `tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx` (Low).
- D (Finality floor bounds reorgs): the argument closes. The floor is read live under `cs_main` in every disconnect path (`ValidateReorg` before any disconnect, the failed-tip rollback, `InvalidateBlock`). Raises are serialized with activation by `cs_main` and are monotone. A refusal happens before any disconnect and removes only the candidate. Startup seeds the floor (max of persisted and checkpoint, with an identity check) before the first activation. No new issue.

Items deferred:
- none.

Items skipped:
- none.

---

**Sub-leaves identified** (argued in this run):
- Inside A: `Rebuild replays only the target's ancestry` — closes. The chain is built by walking `target->pprev` (`node_context.cpp:957-961`), and bodies resolve by hash (`GetBlockBody`, `:3153-3190`).
- Inside A: `Rebuild uses the same transition as connect` — closes. `BridgeState::ApplyBlock` is shared (`block_commit.cpp:156` vs `node_context.cpp:994`). The only difference is verifier=null/require_verify=false, which affects which checks run, not the resulting state. Both take the fee from the header `baseFee` and the block's own height.
- Inside A: `Rebuild checks are sufficient` — closes. Blocks without bridge ops leave the registry and nullifier trees untouched (`bridge_state.cpp:576-756`), so checks at every op block and at the target (plus the primed suffix) cover all mutations (`node_context.cpp:1001-1022`).
- Inside A: `Registration words faithful` — closes. They are written from the body in `ApplyBlock` (`:599`) and bound by `RegParamsChainId(p) == key` in `Decode` (`bridge_state.cpp:516`). `chain_id` is a hash of all reg params (`tx/transaction.cpp:147-160`), and the registry root commits `chain_id`.
- Inside A: `Primed snapshots are verified states keyed by child hash` — closes. `SnapshotFor(hash(idx))` runs before `ApplyBlock(idx)` (`:986-992`). The pre-state is the post-state of idx-1, root-checked when h-1 ≥ prime_from.
- Inside A: `Rebuild persisted bound to target` — closes. It is persisted as `Persist(target height, target hash)` (`:1025`). A failed persist is log-only, but startup reconciles by (height, hash, root, reg-word completeness) and rebuilds (`:802-835`).
- Inside A: `History rewind/rebuild faithful` — closes. `HistoryService::Drive` captures one ancestry and chooses extend, reorg or recover by leaf identity (`history_service.hpp:51-64,178-206`). `OnReorg` truncates to the fork and re-appends. Partial failure leaves the archive not ready, so it is marked degraded and the next drive rebuilds from headers (`history_accumulator.hpp:110-145`, `history_service.hpp:208-244`). `StoredPrefixMatches` checks every stored node.
- Inside B: `Invalid ancestor on candidate branch` — closes (`chainstate_manager.cpp:1286-1332`).
- Inside B: `Failed flags transitive across restart` — closes. `RebuildBlockTreeFromSubstrate` propagates `parent_failed` along the DFS (`chain_persistence_graft.cpp:93-122`). The failed-tip rollback loop runs at the top of activation (`chainstate_manager.cpp:398-420`).
- Inside B: `Uncovered handling identical in activation and restart` — closes. Coverage is latched for the recovered active chain only. Every other block is re-gated through `PassesCoverageGate` → `AggproofVerdict`, which is store- and ancestry-based (`node_context.cpp:4217-4290`).
- Inside C: `All activation entry points run UpdateForReorg` — closes. Call sites: 841/853, 2100-2110, 2349-2384, 2419, 2432-2438, 2447-2450, 2965-2970, 3014-3017, 4563-4566, 4603-4606, 4719-4722, 4942-4945. Peer: shim `Chainstate::ActivateBestChain` → activator → `NodeContext::ActivateBestChain` (`peer_stack.cpp:136`, `validation_shim.cpp:256-263`). Peer blocks go through `m_block_submitter` → `SubmitBlock`. `ChainstateManager::ProcessNewBlockHeader` has no production caller.
- Inside C: `Tip change detected by identity` — closes. Every site compares `CBlockIndex*`. The frontier follower reverts by hash, not height (`frontier_state.hpp:84-91`).
- Inside C: `Tx-location index reconciled` — **gap** (filed).
- Inside D: `Floor read live and serialized with raises` — closes. `m_finality_floor` is `GUARDED_BY(cs_main)`. All raises take `cs_main` (`node_context.cpp:1326,1341`), and activation holds `cs_main` throughout.
- Inside D: `Refusal before any disconnect` — closes. `ValidateReorg` runs before `DisconnectToFork` (`chainstate_manager.cpp:647-656`).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, the property paragraph and the reorg subtree of `security-properties.md`.
- Failure modes: lines 32-39, 60-61, 64-87, 96-102, 110, 131, 151-181, 198-202, 207-218, 220-234, 262, 291 of `failure-modes.md`.
- Spec: REORG-EFFECTS.md (in target, full); `#reorg-effect-*`, `#rr-finality-floor`, RESTART-RECOVERY tx-location row, DURABLE-WRITE-ORDERING tx-location rows, `#csm-inv9-finality-floor`, `#csm-invalidate-disposition`, `#csm-disconnect-bridge-rebuild-to-parent`, `#csm-uncovered-withheld`, `#ds-btcfinality-no-disconnect-below-floor` (tex 1643-1647), `#ph-r9-retain-not-invalidate`.
- Code read: `chainstate/chainstate_manager.cpp` (ActivateBestChain, ValidateReorg, DisconnectToFork, ConnectFromFork, InvalidBlockFound, TrySwitchToNewTip, SeedCandidatesAfterRecovery, ConnectTip, DisconnectTip, ReconsiderCoverage, TryAddBlockIndexCandidate, InvalidateBlock, ReconsiderBlock, FindMostWorkCandidate, PruneCandidates, CheckBlockIndex floor exemption); `chainstate/chainstate_manager.hpp` (floor accessors); `chainstate/bridge_state.cpp` (roots, Reset, RevertTo, Decode reg-words, ApplyBlock, projections); `chainstate/block_commit.cpp:130-175`; `chainstate/coin_state_commit_sink_graft.cpp:395-500`; `chainstate/chain_persistence_graft.cpp:40-170`; `node/node_context.cpp` (startup 520-860, RebuildBridgeTo 915-1030, floor raise 1260-1385, light bridge replay 1810-1845, ConnectAssembledBlock/mint/Invalidate/Reconsider 2015-2455, SubmitBlock 2836-3020, tx-location 3037-3150, agg helpers 4081-4290, background activations 4540-4610/4700-4730/4925-4950, history/frontier drive 4762-4790, UpdateForReorg 5066-5175); `node/history_service.hpp`, `node/history_accumulator.hpp`, `node/frontier_follower.cpp`, `node/frontier_state.hpp`; `p2p/shim/validation_shim.cpp:100-263`; `storage/block_db.cpp:225-266`; `mempool/mempool.cpp:461-490`.
- Prior research: `runs/sub-properties/disconnect-undo-revert-check-reorg-choreography-failed-reorg.md`. I re-read every step myself and did not rely on its verdicts. Its open ambiguity, the four background activation sites, is now closed under C.

---

## Argument summary

### A — Deep reorg rebuild fidelity
**Claim.** Whenever the node rebuilds bridge state (registry, reserves, nullifier set, nullifier-key index, registration words) or the history archive from a snapshot or from genesis, the result equals a forward replay of the active chain up to the rebuild target. If it cannot, the node fails closed before the state is used. Adversary: a miner (shapes bodies and deep reorgs) and the environment (missing snapshots, restart, IO).

1. **Entry points.** `RebuildBridgeTo` has exactly two callers. The sink fallback rebuilds to the parent on a missing or unverified snapshot, with `prime_full_path=true` (`node_context.cpp:490`, `coin_state_commit_sink_graft.cpp:439-466`). The startup reconcile uses `RebuildBridgeFromChain` → `RebuildBridgeTo(ActiveTip)` (`:829,916-918`).
2. **Ancestry binding.** The chain is collected by `pprev` from the target down to height 1 (`:957-961`). Each body is fetched by that block's hash (`GetBlockBody` → RAM cache by hash, then the index position for that hash, then a pending entry for that hash). Bodies are not re-hashed against `payloadRoot` on read. A corrupted body ends in a root mismatch → `false` → `restore_pre_bridge` + ENGINE_POISONED (disconnect) or a refused startup. That is fail-closed, not silent.
3. **Same transition.** `m_bridge->ApplyBlock(bb, BurnedFeeAt(idx->baseFee, h), h)` is the function connect calls (`block_commit.cpp:155-161`), with fee from the PoW-committed header and the block's own height (FM 83 satisfied). The connect-time verifier only gates acceptance and does not alter the state written.
4. **Check coverage.** A root check runs at every block with bridge ops, at the target, and across the primed suffix. A block without ops changes neither tree, so the registry/nullifier roots cannot diverge and reconverge unseen (FM 84). Off-root members: the nullifier-key index is derived in `ApplyBlock` (`:748-751`) and on `Decode`. `i_next` equals the leaf count. Registration words are written from the body and hash-bound to `chain_id` (`bridge_state.cpp:516`, `tx/transaction.cpp:147-160`), so they are effectively root-committed.
5. **Snapshot priming** (FM 85). Snapshots are keyed by `hash(idx)` and taken before `ApplyBlock(idx)`, only for `h > prime_from = max(floor, target-64)`. Each one is the verified post-state of idx-1. `RestoreTo` re-verifies against the parent's `bridgeRoot` anyway (`coin_state_commit_sink_graft.cpp:441`).
6. **Persist binding** (FM 86). `Persist(target->nHeight, target hash)` binds to the target. A failure is log-only, but `bridge.dat` is a cache: startup requires (height, hash, `BridgeRoot(bd_tip)`, `HasCompleteRegWords`) to match the tip or it rebuilds (`:802-835`). In the disconnect fallback, `bridge.dat` is bound to P before the coin disconnect commits. If that commit fails, the node halts and startup rebuilds (already noted in the prior run).
7. **Two rebuild paths for one store** (FM 87). The light-serve replay (`:1820-1840`) uses the same `ApplyBlock` and gates serving on the header root. No divergence.
8. **History.** `DriveHistoryOnce` captures the target `CBlockIndex*` and drives through an immutable `CBlockIndexAncestry` (`:4762-4778`). `Drive` decides extend, reorg or recover by comparing archive leaves with the ancestry's ids (`history_service.hpp:51-64`). `OnReorg` truncates and re-appends. Any failure or cancellation leaves `m_ready=false` → degraded → `Recover`, which rebuilds from headers and validates every stored node (`StoredPrefixMatches`). Receipts are served only from a ready archive bound to the captured tip id.

Confirming tests: `node_context_tests::a_deep_reorg_rebuild_primes_a_bounded_suffix_not_the_full_height` and `a_full_node_reorg_past_bridge_retention_rebuilds_and_keeps_coin_spendable` (existing). Add: (i) a reorg deeper than 64 crossing a registration block, then assert `RegWordsFor(cid)` equals the forward-replay value and that `Encode()` is byte-identical to a fresh node's state at the same tip; (ii) inject `ReadBody` failure at one ancestor during the startup rebuild and expect a refused startup.

### B — Reorg across invalid or uncovered blocks
**Claim.** If a candidate branch contains a failed-marked, invalid-on-connect, body-less or uncovered block, activation never makes it (or a descendant) the tip. The validity flags stay a function of the recorded verdicts. The derived state stays equal to the tip the node actually ends on, both live and after restart.

1. **Selection filter.** `FindMostWorkCandidate` walks from the candidate down to the active chain. On `BLOCK_FAILED_VALID`, missing body, failing coverage gate, `m_reconstruct_failed` or `m_coverage_stalled`, it removes the candidate and the walked blocks from the set and loops (`chainstate_manager.cpp:1286-1332`). Active-chain ancestors are never failed: a failed tip is rolled back first (`:398-420`) and `InvalidateBlock` disconnects (`:1093-1104`).
2. **INVALID mid-reorg.** `InvalidBlockFound` marks the block, marks every indexed descendant `BLOCK_FAILED_VALID`, recalculates the best header and persists the root mark, latching fatal on failure (`:562-591`). It then re-selects. The old tip was a candidate before the disconnect (`:653`).
3. **UNCOVERED.** On a linear extension the chain stops at the last covered block and the candidate is recorded pending (`:521-527`). In a reorg, `m_coverage_stalled` excludes the branch and the retry reconnects the prior tip (CSM inv. 11). Nothing is condemned (PH R9).
4. **Restart.** Failed marks propagate transitively in `RebuildBlockTreeFromSubstrate` (`chain_persistence_graft.cpp:96-117`). `ReloadFailedBlocks` restores orphan marks. `SeedCandidatesAfterRecovery` admits all non-failed leaves without gates (`:700-715`), but selection re-applies every gate in step 1. Coverage is latched only for the recovered active chain, whose blocks passed the gate when they connected. Everything else is re-evaluated from the aggregate store along the block's own ancestry (`node_context.cpp:4239-4285`), which is deterministic given the durable store.
5. **Operator events.** `InvalidateBlock` refuses at or below the floor and persists the mark before any disconnect (`:1070-1090`). Fork candidates are re-admitted through the gated `TryAddBlockIndexCandidate`. `ReconsiderBlock` clears the subtree and ancestors with durable mark removal (fatal on failure) and re-admits through the gate. Both wrappers activate and run `UpdateForReorg` (`node_context.cpp:2425-2451`).

Residual (already filed, not re-filed): an exception mid-reorg (`exception-escaping-connect-disconnect-swallowed-without-fatal-latch`), DB_WRITE_FAIL after the coin checkpoint (`db-write-fail-after-coin-checkpoint-...`), and the memoized deep self-check before condemn (`coin-state-deep-self-check-memoized-...`).
Confirming tests: `csm_coverage_gate_tests::mid_reorg_coverage_abort_does_not_strand_below_oldtip` (existing). Add: crash after `InvalidBlockFound` persists the root mark mid-reorg, restart, then assert every descendant is FAILED, the tip equals the durable tip, and `m_state.Root()` equals the tip's `stateRoot`.

### C — Off-root reorg effects reconciled
**Claim.** After every tip change (including startup re-activation, invalidate, reconsider, coverage retries, aggregate adoption and the producer), each piece of local state not committed by a header root is reversed or reconciled to the new active branch. Live and after a crash, it equals what a replay of the active chain would produce, or the divergence is tolerated only where the reader re-checks against the active chain.

1. **Entry-point coverage.** See the sub-leaf above. Every production caller of `ChainstateManager::ActivateBestChain`, `InvalidateBlock` or `ReconsiderBlock` captures the old tip under the same `cs_main` hold and calls `UpdateForReorg(old, new)` when the pointer differs. On the mint and assembled paths, a linear success instead calls the per-block equivalents (`IndexConfirmedBlock`, `ObserveAggregate`, `DriveProducer`, `DriveFrontier`, `RemoveForBlock`, release mempool). Those paths build on `tip` under `cs_main`, so `nt == pindex` implies a linear extension; a moved-and-back intermediate leaves no net residue (argued in the prior run, re-checked here).
2. **Mempool.** Order: `RemoveForBlock` (new-branch txs/inputs) → `EvictNonLive` → `RevalidateForForkChange` → re-`Accept` of disconnected txs, which validates against the final tip → release mempool `RevalidateAgainstTip` + `SubmitFromReorg`. Crash case: the mempool is RAM, and startup runs `UpdateForReorg(pre, post)` for the failed-tip rollback (`:839-853`).
3. **Registration words.** These live inside the bridge state restored by the snapshot or the rebuild (see A).
4. **Aggregate cursor.** `m_agg_active` and `m_agg_acquiring` are re-pointed when disconnected and off-branch. All coverage decisions use `OnSameBranch` ancestry tests and per-ancestor store reads (`:4081-4127,4217-4290`), so a stale pointer cannot grant coverage to a block it does not attest, which matches `#reorg-effect-agg-cursor`. The producer gets `SignalProducerReorg(fork)`.
5. **Frontier follower.** `DriveFrontier(fork)` → `OnReorg(fork height)` + `OnTipAdvanced`, which also reverts by hash identity and checks the final root against the header (`frontier_state.hpp:79-128`). The unchecked revert is already filed (`trailing-replica-revert-not-checked-against-parent-header-root`).
6. **Failed-payload guard.** It is cleared and repopulated from disconnected `BLOCK_FAILED_VALID` blocks keyed by (parent, payloadRoot) (`:5076-5095`), matching the spec. It is RAM-only, a mining heuristic, and not chain-derived.
7. **Tx-location index. GAP.**
   - Writes and erases happen only in `UpdateForReorg` and the mint paths, after the chain commit. They are unsynced, and failures are only logged.
   - A body-read failure skips the write or erase silently.
   - Nothing rebuilds the index at startup.
   - `WriteTxLocations` is first-write-wins (`block_db.cpp:240-242`).

   So (i) a crash between a connect commit and the index write leaves confirmed transactions permanently unindexed, and (ii) a stale record X→A surviving a reorg blocks X→B when X is re-mined at a same-domain height. `GetConfirmedTx` then reports X absent. The spec's reader filter covers only false positives. Filed: `tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx` (Low).

Confirming tests: the two named in the issue's Reproduction section. For the other effects, add `reorg_effect_matrix` tests that kill after the last `ConnectTip` of a reorg and assert the mempool contains the re-admissible disconnected transactions after restart.

### D — Finality floor bounds reorgs
**Claim.** No code path disconnects a block at height ≤ F, where F is the node's current floor (consensus `rule:btcfinality`, tex 1643-1644). A refused reorg leaves the tip, flags, candidates and derived state exactly as on the retained branch.

1. **Every disconnect path.**
   - `TrySwitchToNewTip` → `ValidateReorg` refuses `fork < F` while the old tip is at or above F (`chainstate_manager.cpp:480-494`). The disconnected heights are then all > fork ≥ F.
   - The failed-tip rollback refuses `tip ≤ F` with a fatal error (`:400-406`).
   - `InvalidateBlock` refuses targets at or below F before marking anything (`:1070-1076`), so its disconnect loop stops at heights > F.
   - `NodeContext::DisconnectTip` (regtest) routes through `InvalidateBlock`.
   - `TestDisconnectToHeightNoReactivate` has no production caller.
   - Mid-reorg retries cannot lower the tip below the first fork, and the floor cannot move during activation.
2. **Live, serialized floor.** `m_finality_floor` is `GUARDED_BY(cs_main)` and is read directly at each check. `SetFinalityFloor` is monotone. Raises (`RaiseFinalityFloorEx`, `...ForBtcAnchorEx`) take `cs_main`, require `height ≤ tip` with the block at H on the active chain, and persist before the RAM update (`node_context.cpp:1270-1319`). Activation holds `cs_main` from entry to `UpdateForReorg`, so no raise can interleave with a reorg.
3. **Startup.** The floor is seeded as max(persisted record, checkpoint) with an identity check against the recovered chain (`:667-777`), before the first activation at `:841`. The failed-tip rollback in that activation is therefore bounded.
4. **Refused reorg leaves state consistent.** The refusal precedes `AddTipCandidate(old)` and `DisconnectToFork`. It only removes the refused candidate and records the RAM-only informational `m_floor_refused_branch`, which no state decision consumes. Nothing else changes.
5. **Tip below a checkpoint floor.** `ValidateReorg` exempts the case old tip < F, which only arises when a configured weak-subjectivity checkpoint is above the synced tip, because anchor raises require `height ≤ tip`. Disconnects below F are then permitted. The checkpoint height is defended by `anchor_checkpoint_gate_` instead, and the case is covered by the test `finality_floor_below_tip_allows_forward_progress`. `InvalidateBlock` and the rollback stay strict in that case, which is conservative. I treat this as intended and record it under Ambiguities.

Confirming tests: `csm_reorg_tests::finality_floor_refuses_subfloor_reorg` and `finality_floor_refusal_still_adopts_the_best_above_floor_chain` (existing). Add: fork exactly at F (expect it to be adopted) and fork at F-1 (expect refusal), with `CheckBlockIndex` on, asserting `bridge.dat` binding, `m_state.Root()` and candidates unchanged after a refusal.

---

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx.md` (Low; C).

Existing issues cited (not re-filed): `exception-escaping-connect-disconnect-swallowed-without-fatal-latch`, `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`, `trailing-replica-revert-not-checked-against-parent-header-root`, `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn`, `commit-sink-unwired-admission-and-bridge-root-verifiers-default-permissive`.

## Unanchored findings
- None.

## Out-of-scope / out-of-batch observations (not filed)
- **CSM wording.** CSM-STATE-MACHINE.md §5 invariant 9 says "fork point **at or below** the floor MUST be refused". The consensus spec (tex 1643) and the code refuse only `fork < F`; a fork at F disconnects nothing at or below F. This is a doc nit; the code matches the normative rule.
- **Mint linear path.** `ConnectAssembledBlock`'s success path does not clear `m_reorg_failed_payloads`, while `UpdateForReorg` does. This is cosmetic: the guard is keyed by parent hash.
- **Readdress `RemoveForBlock` domain.** In `UpdateForReorg`, `RemoveForBlock` computes txids with the domain at the final tip+1 for every intermediate connected block. Removal by spent input still catches them, so there is no impact.
- `SPECIE_SET_FLOOR` in `node_run_main.cpp` raises the floor without Bitcoin evidence, but the binary is regtest-only (`Create("regtest")`). That belongs to the floor-raise-preconditions item.

## Missing from targets
- None.

## Items to add to enumeration lists (proposed only)
- **To `security-properties.md`** under "Off-root reorg effects reconciled": `Tx-location index complete and branch-current — every transaction confirmed on the active chain resolves through the index after any reorg, crash or index write failure (rebuilt or overwritten, not only filtered on read).`
- **To `failure-modes.md`**:
  - `Insert-if-absent on a branch-dependent auxiliary index: a stale record naming an abandoned block blocks the record for the block that now confirms the same key.`
  - `Post-commit auxiliary effect with no restart replay: an effect that runs only after the chain commit (index writes, follower drive) is lost on a crash in between, and startup does not re-derive it because pre-tip equals post-tip.`
- **To `code-locations.md`**:
  - `node/src/storage/block_db.cpp::WriteTxLocations/EraseTxLocations` (229-266)
  - `node/src/node/node_context.cpp::PersistTxLocations/IndexConfirmedBlock/GetConfirmedTx` (3037-3150)
  - `node/src/node/history_service.hpp::Drive/RunDriveLocked`
  - `node/src/node/frontier_state.hpp::OnTipAdvanced/OnReorg`
  - `node/src/p2p/shim/validation_shim.cpp::Chainstate::ActivateBestChain` (256-263)
- **To `spec-statements.md`**:
  - RESTART-RECOVERY.md tx-location row ("`ReadTxLocation` on demand | Reader checks that the named block remains on the active chain").
  - DURABLE-WRITE-ORDERING.md tx-location rows (lines 13, 26).

## Ambiguities / uncertainties
- D: I read "floor" in the sub-property as the anchored floor. The code merges in the weak-subjectivity checkpoint height and exempts reorgs while the tip is below it. If the operator intends the checkpoint to bound reorgs even before the tip reaches it, `ValidateReorg`'s `oldTip->nHeight >= floor` clause would be a gap. I believe it is intended (named test).
- C: the tx-location issue is Low because the index is auxiliary and not consensus-relevant. The sub-property names it, which is why I filed it.
- Everything here is static reading. No toolchain is available, so confirming tests are named per item. The known fold VK / verifier-profile mismatch (23/59/62) was not encountered.
