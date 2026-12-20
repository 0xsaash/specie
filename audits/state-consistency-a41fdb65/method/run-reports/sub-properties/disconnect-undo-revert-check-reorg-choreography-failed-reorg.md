# Sub-property Audit Run: undo availability, post-revert check, reorg choreography, failed-reorg recovery

**Batch**: `security-properties.md#disconnect-exactly-inverts-connect/undo-data-availability`, `#disconnect-exactly-inverts-connect/revert-verified-against-the-parent-commitment`, `#reorganization-correctness/reorg-choreography`, `#reorganization-correctness/failed-reorg-recovery`

## Authoritative readback

Items audited:
- A (Undo data availability): the argument closes. The coin-state revert record is keyed by `(height, hash)` and never pruned. The bridge rewind snapshot is keyed by the child block's hash and taken before that block is applied, and the code falls back to a fail-closed rebuild from genesis when the snapshot is missing (more than 64 deep, after a restart, or trimmed). Block bodies of committed blocks are durable and are never pruned or truncated. No new issue.
- B (Revert verified against the parent commitment): the argument closes for coin state (root compared with `pprev->stateRoot` before `Checkpoint`/`CommitTip`; allocator checked against its own record by the preflight) and for the bridge (`BridgeMatchesCommittedRoot(parent)` on the snapshot path, per-block and target root checks on the rebuild path, both before `BlockCommit::Disconnect`). The trailing replicas are not checked against the parent; that gap is already filed (`trailing-replica-revert-not-checked-against-parent-header-root`). History and the coinbase ring are not reverted at disconnect, so this item does not apply to them (see Ambiguities). No new issue.
- C (Reorg choreography): the argument closes for every returned-status path. `TrySwitchToNewTip` computes the fork with `LastCommonAncestor`. `DisconnectToFork` steps `DisconnectTip` until tip == fork, and `ConnectFromFork` steps `ConnectTip` from fork+1. Each step is one synced commit (index entry plus tip pointer) followed by the in-RAM `SetActiveTip`. The exception path is already filed (`exception-escaping-connect-disconnect-swallowed-without-fatal-latch`). No new issue.
- D (Failed reorg recovery): the argument closes for returned statuses:
  - INVALID (block marked failed, durably) and BODY_MISMATCH (block parked) leave the tip on a committed valid prefix. The old tip was re-added as a candidate before any disconnect, so the next retry reconnects it.
  - UNCOVERED in a reorg marks the branch coverage-stalled and reconnects the old tip.
  - FATAL leaves a committed consistent tip and latches a halt. Restart re-seeds the old tip as a candidate.
  - Off-root effects are reconciled by the wrapper's `UpdateForReorg(old_tip, final_tip)`.

  The exception and DB_WRITE_FAIL windows are already filed. No new issue.

Items deferred:
- none.

Items skipped:
- none.

---

**Sub-leaves identified** (argued in this run; candidates for the property tree):
- Inside A: `Coin journal keyed by (height, hash) and never pruned`. Closes: `block_db.cpp:115-121,194-210`, `block_db.hpp:8-10`, a single writer (`block_commit.cpp:256`).
- Inside A: `Bridge rewind snapshot binds the parent state to the child's hash`. Closes: `SnapshotFor(bh)` runs before `Connect` (`coin_state_commit_sink_graft.cpp:323-324`) and is removed on a non-OK connect (`:336-337`). Rebuild priming snapshots before `ApplyBlock(idx)` (`node_context.cpp:986-994`). A hash fixes its parent through `hashPrevBlock`.
- Inside A: `Snapshot horizon falls back to a rebuild that needs only retained bodies`. Closes: `RebuildBridgeTo` replays bodies from genesis along `pprev` (`node_context.cpp:957-1023`). No body-pruning path exists. `RepairBodyStore` truncates only past the highest committed position in the active file (`recovery.cpp:23-55`).
- Inside B: `Coin-state root check before checkpoint and tip` — closes (`block_commit.cpp:306-320`).
- Inside B: `Bridge restore verified before the coin-state disconnect` — closes (`coin_state_commit_sink_graft.cpp:439-468`).
- Inside B: `Off-root bridge state (reg words, nullifier key index, i_next) after restore`. Holds, but only by construction. `Decode` enforces binding and density but not reg-word completeness. Startup checks `HasCompleteRegWords()` (`node_context.cpp:823`); the disconnect restore does not. If reg words were missing, the outcome is fail-closed: `LocalStateMissing` → `RELEASE_VERIFY_UNAVAILABLE` → `ENGINE_POISONED`. Not filed (see Notes).
- Inside C: `Fork point exact and floor-consistent` — closes. The fork comes from `LastCommonAncestor`. The `fork < floor` refusal (`chainstate_manager.cpp:480`) agrees with the failed-tip rollback's `<= floor` (`:400`) and with `InvalidateBlock`'s `<= floor` (`:1070`), because each of those refuses exactly when the resulting tip would be below the floor.
- Inside D: `Old tip re-admitted before the first disconnect` — closes (`chainstate_manager.cpp:653`).
- Inside D: `Moved-and-back failed reorg (T→…→T) leaves no residue`. Closes: `UpdateForReorg` is skipped because old == new. Every mutation made by the intermediate steps is either exactly inverted (coin state, bridge) or a block-intrinsic fact (`BLOCK_VALID_SCRIPTS`, coverage latch, admission memo). Pending payloads for the new branch are consumed, and T-branch blocks reconnect from durable bodies (`#no-invariant-r1`).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, `security-properties.md` (property paragraph and the two subtrees).
- Code read:
  - `chainstate/chainstate_manager.cpp`: `ActivateBestChain`, `ValidateReorg`, `DisconnectToFork`, `ConnectFromFork`, `InvalidBlockFound`, `TrySwitchToNewTip`, `ConnectTip`, `DisconnectTip`, `InvalidateBlock`, `ReconsiderBlock`, `FindMostWorkCandidate`, `PruneCandidates`, `DispatchNotifications`, `IsNetworkExpired`, and the test-only helpers (not reachable from production; grep confirmed).
  - `chainstate/coin_state_commit_sink_graft.cpp` (all).
  - `chainstate/block_commit.cpp` (all).
  - `chainstate/bridge_state.cpp` (`SnapshotFor`, `RemoveSnapshot`, `RestoreTo`, `Reset`, generation counter in `bridge_state.hpp`).
  - `chainstate/recovery.cpp`; `chainstate/block_transition.cpp` (`ComputeBridgeOpDigest`, `BridgeOpDigestFromBody`).
  - `node/node_context.cpp`: sink wiring 473-500; startup bridge reconcile 802-835; `BridgeMatchesCommittedRoot` 921-938; `RebuildBridgeTo` 940-1030; `FrontierRootOfAncestry`; `SubmitBlock` 2840-3007; `ActivateBestChain` wrapper 3009-3019; `GetBlockBody` and the body cache 3080-3190; `UpdateForReorg` 5066-5175.
  - `node/node_durable_blocks.hpp`; `storage/block_db.hpp` header.
- Spec: `#csm-7-disconnect-reverse`, `#csm-disconnect-bridge-rebuild-to-parent`, `#dwo-disconnect-order`, `#ds-reorg-exact-inversion`, `#no-reorg-choreography`, `#no-invariant-r1`, `#no-fatal-error-halt`; CSM-STATE-MACHINE.md §5 invariants 1-11 and §6a items 2-3 (read in the target).
- Failure modes (as checklist): `failure-modes.md` lines 52-53, 56-63 (disconnect inverse), 64-71 (reorg choreography), 85, 97, 101, 108, 198-202 (bridge snapshot), 232-234 (floor on every disconnect path), 260-262 (trailing replicas).
- Prior run logs (research only): `disconnect-inverse-coinstate-bridge-history-ring.md`, `per-block-lifecycle-connect-failedconnect-disconnect-reorg.md`. I re-read the code myself for every step and did not rely on their verdicts.

---

## Argument summary

### A — Undo data availability

**Claim (strongest reading).** For every block B on the active chain above the finality floor, with parent P, the node can obtain the following when it disconnects B: (i) B's coin-state revert record; (ii) a bridge state equal to the replay state at P, or the inputs to rebuild it; (iii) every block body those inputs need. Each of these must be the one belonging to B on B's branch, never a sibling's at the same height. The adversary is a miner (sibling blocks at the same height, deep reorgs) or the environment (restart, IO error).

1. **Coin journal, binding.** The only writer is `BlockCommit::Connect` (`block_commit.cpp:256`, grep over `node/src`). It writes `WriteJournal(height, block_hash32, placed_record)` after the root check, synced (`block_db.cpp:197`, `Write(..., true)`). The only production readers are `BlockCommit::Disconnect` (`:291`), `state_recovery.cpp:50` and `NodeDurableBlocks::GetRevertJournal`. Each passes the `(height, hash)` of the block being reverted. The key is `'j' || be64(height) || hash32` (`block_db.cpp:115-121`), so a sibling at the same height has a different key. `OnDisconnect` takes the height and hash from the `CBlockIndex` being disconnected (`coin_state_commit_sink_graft.cpp:400-405`).
2. **Coin journal, retention.** No delete or prune call exists for journal keys (grep `DeleteJournal|EraseJournal|JournalKey`: only the writer and reader). `block_db.hpp:8-10` states journals are never pruned, and CSM §6a item 3 says "no depth-D pruning path or reorg-depth cap". A reconnect of the same block overwrites the record with the record of its newest connect, which is the record matching the current forward transition. A missing record is JOURNAL_MISSING and a read fault is DB_READ_FAIL. Both become ENGINE_POISONED and then a fatal halt, before any mutation (`block_commit.cpp:290-304`, `coin_state_commit_sink_graft.cpp:482-484`, `chainstate_manager.cpp:502-506`).
3. **Bridge snapshot, binding.** `OnConnect` calls `SnapshotFor(hash(B))` before `m_commit.Connect`, while the live bridge is still P's state (`coin_state_commit_sink_graft.cpp:323-324`), and removes it if B's connect does not commit (`:336-337`). `RebuildBridgeTo` primes `SnapshotFor(hash(idx))` before `ApplyBlock(idx)` (`node_context.cpp:986-994`). Both store the pre-state of the block named by the key. `RestoreTo` matches the hash exactly (`bridge_state.cpp:314-332`). The generation shortcut is sound: the counter is monotone and never reset, and `Reset` clears the ring (`bridge_state.hpp:239-261`, `bridge_state.cpp:184-194`).
4. **Bridge snapshot, retention.** The ring is RAM-only and capped at 64 (`bridge_state.hpp:176`). A snapshot can be missing (deeper reorg, restart, cap eviction). The `SnapshotFor` in-place update can also put an entry out of chain order, so the cap evicts a recent entry; that affects performance only. When the snapshot is missing, `OnDisconnect` calls `RebuildBridgeTo(parent)` (`coin_state_commit_sink_graft.cpp:447-465`). That function rebuilds from genesis along `pprev`, so it needs only (iii). This matches `#csm-disconnect-bridge-rebuild-to-parent`.
5. **Bodies.**
   - Every committed block's body is durable before its commit. Either `Connect` writes it (`block_commit.cpp:235`; `WriteBody` fsyncs), or it was written earlier by `SubmitBlock` (`node_context.cpp:2946`), and its position goes into the same `CommitConnect` batch as the tip (`:266`, through `make_entry`).
   - Nothing prunes `blk*.dat` (`getblockchaininfo` reports `pruned=false`, `node_rpc.cpp:1794`).
   - `RepairBodyStore` refuses to run on an incomplete index and truncates only past the committed positions of the active file (`recovery.cpp:23-55`).
   - `GetBlockBody` resolves by hash: RAM cache of connected bodies, then the index position for that hash, then the pending entry for that hash (`node_context.cpp:3153-3190`).
6. **Height-only lookups.** None on the disconnect path. `ActiveBlockId(height)` is used only by the trailing producer replica (`node_durable_blocks.hpp:34`). That replica's revert check is a separate item (already filed).

Failure-mode cross-check: FM 57 (undo bound to the wrong block) does not occur: the key is height plus hash, and snapshots are keyed by child hash. FM 61 (undo data unavailable) does not occur: there is no prune, and the snapshot horizon has a rebuild fallback. FM 62 (a corrupt undo record treated as absent) does not occur: decode failure gives MALFORMED → COINSTATE_ERR → poisoned, and `Decode` failure leads to a rebuild that is itself fail-closed. FM 63 (genesis): `DisconnectTip` asserts `pprev`, and the fork is never below genesis. FM 199/201/202 (snapshot binding, abandoned branch, trim): covered by steps 3-4.

Confirming tests (not run, since this container has no toolchain):
- A reorg of depth 65 or more on regtest that asserts a single `m_bridge_rebuild_count` increment and a correct parent `bridgeRoot`. The existing `node_context_tests::a_reorg_after_snapshot_exhaustion_rebuilds_the_bridge_once_not_per_block` covers this.
- A sibling-at-same-height test: connect B, disconnect it, connect sibling B', disconnect B'. Assert that the B' journal was read and that B's key still exists.
- Fault injection: make `ReadBody` fail for one ancestor during the rebuild fallback. Expect ENGINE_POISONED and a fatal halt, not a silent continue.

### B — Revert verified against the parent commitment

**Claim.** After `OnDisconnect(B)` and before the coin-state checkpoint and the tip pointer move to P, every store that the disconnect reverted must have been compared with P's header commitments, and every off-root component with its own record. The adversary is the environment (a corrupt or wrong snapshot or record) or a miner whose blocks shape the records.

1. **Bridge first** (`coin_state_commit_sink_graft.cpp:439-466`).
   - On the snapshot path, `RestoreTo(hash(B))` then `m_verify_bridge_root(*parent)`. In production that is wired to `BridgeMatchesCommittedRoot` (`node_context.cpp:491-492`). It reads P's body by hash, derives P's bridge-op digest with the same `BuildBridgeOps` + `ComputeBridgeOpDigest` that connect used (`block_transition.cpp:271-281` — sibling parity confirmed), and requires `BridgeRoot(bd) == parent->bridgeRoot` (`:921-938`). Genesis uses `bd = 0`, which matches `ComputeBridgeOpDigest({}) = 0`.
   - If the check fails, or there is no snapshot, `RebuildBridgeTo(parent)` compares the replayed root with the committed `bridgeRoot`: in the primed suffix, at every bridge-op block, and at the target (`:1010-1022`). Any failure leads to `restore_pre_bridge` and ENGINE_POISONED.
   - All of this happens before `m_commit.Disconnect` (`:468`), so before any coin-state checkpoint or tip write.
2. **Coin state.** `BlockCommit::Disconnect` → `RevertPlaced(record)`. The off-root allocator is checked against its own record by `validate_placed_undo` (journal regeneration equality; argued in the earlier disconnect-inverse run and re-confirmed at the call site). Then `RootEq(computed, parent_state_root32)`, where `parent_state_root32 = pprev->stateRoot` (PoW-committed header), at `block_commit.cpp:309-310`. Only then `Checkpoint()` (`:312`) and `CommitTip(P)` (`:320`). This satisfies `#csm-7-disconnect-reverse`.
3. **Failure handling.** If the coin-state disconnect fails after the bridge was restored, `restore_pre_bridge` runs and the result is ENGINE_POISONED → `RecoverCoinState()` → `Reopen` for COINSTATE_ERR and STATE_MISMATCH → fatal (`:469-497`).
4. **Off-root bridge state.**
   - The nullifier key index is rebuilt in `Decode`.
   - `i_next` (`H`) equals the leaf count, which `Decode` enforces.
   - Reg words are bound to their chain_id by `RegParamsChainId` in `Decode`. `Decode` does not check completeness. Startup reconciliation does (`HasCompleteRegWords()`, `node_context.cpp:823`); the disconnect restore does not (sibling comparison, AUDIT-GUIDE §10). The snapshot blob is an encode of the live P state, and P's reg words were complete by induction, because `RegisterChain` writes reg words in the same apply. A missing entry would fail closed at the next release for that chain. Recorded as a fragility, not filed.
5. **Stores the disconnect does not revert.** The history archive is driven afterwards from the captured tip ancestry and has no header commitment; served roots are bound to a named tip by leaf identity. The coinbase ring is stateless. Trailing replicas (frontier follower, producer trailing) revert through the same journal but do not compare the result with the parent root; that is already filed (`trailing-replica-revert-not-checked-against-parent-header-root`), so this run adds no new issue for it.
6. **Ordering note.** On the rebuild fallback, `RebuildBridgeTo` persists `bridge.dat` bound to P (`node_context.cpp:1026`) before the coin-state disconnect commits. The root check precedes that write, so B's ordering claim holds. If the coin-state disconnect then fails, the node halts and startup reconciles `bridge.dat` by (height, hash, root) (`:802-835`). This was already observed in the earlier run; it belongs to durable ordering.

Failure-mode cross-check: FM 58 (reverted state not checked) is covered for coin state and bridge, and is a filed gap for the trailing replicas. FM 60 (snapshot accepted unverified when no verifier is wired) is wired in production; the default-permissive behaviour when unwired is already filed (`commit-sink-unwired-admission-and-bridge-root-verifiers-default-permissive`). FM 52 (revert after mismatch partial) → `Reopen`.

Confirming tests: `ReplaceSnapshotForTest` with a blob of a different but internally valid bridge state for hash(B), then disconnect B. Expect the verifier to reject it, `m_bridge_rebuild_count` to increase by one, and the final root to equal P's. A variant blob that drops one reg-word entry: expect it to pass today (shows the completeness gap) and the next release for that chain to fail closed.

### C — Reorg choreography

**Claim.** When the most-work candidate N is not a descendant of tip T, the tip moves through T → … → F (the exact last common ancestor) → … → N one block at a time. Every step is a durable commit whose coin state equals that tip's `stateRoot` and whose bridge equals that tip's `bridgeRoot`, and no step disconnects at or below the floor.

1. **Selection.** `ActivateBestChain` first rolls back any FAILED committed tip, refusing at `<= floor` (`chainstate_manager.cpp:398-420`). It then loops `FindMostWorkCandidate` → `TrySwitchToNewTip` (`:423-448`). `TrySwitchToNewTip` returns OK without moving if candidate work ≤ tip work (`:641`).
2. **Fork point.** `pindexFork = LastCommonAncestor(pindexOldTip, pindexMostWork)` (`:646`). A null fork with a non-null old tip is a fatal SYSTEM_ERROR (`:471-476`). `ValidateReorg` refuses when `fork->nHeight < floor` and the old tip is at or above the floor (`:480-494`). Every disconnected block is therefore at height ≥ fork+1 > floor, which agrees with the `<= floor` refusals at `:400` and `:1070`.
3. **Disconnect leg.** `DisconnectToFork` loops `while tip != fork` (`:500-508`), and each `DisconnectTip` disconnects exactly the current tip (`:832-855`). F is an ancestor of T, so the loop stops exactly at F. Any failure → `EmitFatalError` → SYSTEM_ERROR. Genesis is never disconnected (asserts at `:833-834`).
4. **Connect leg.** `ConnectFromFork` builds the path from N down to F (exclusive) and connects it oldest-first (`:515-541`). `ConnectTip` asserts `pindexNew->pprev == tip` (`:757`). It checks the coin-state root against the parent's `stateRoot` (`coin_state_commit_sink_graft.cpp:272-295`) and compares the post-block coin and bridge roots with the header before the durable `CommitConnect` (`block_commit.cpp:193-196,248-266`).
5. **Every intermediate tip is committed and consistent.** For each step, the sink returns COMMITTED only after one synced batch writes the index entry and tip pointer, and the bridge has been checked. RAM `SetActiveTip` follows (`chainstate_manager.cpp:814,853`). Everything runs under `cs_main`, which `NodeContext::ActivateBestChain` takes for the whole activation (`node_context.cpp:3010`). Readers that take `cs_main` see only the final tip. A crash between steps leaves a durable tip at an intermediate block. Restart reloads it, `RecoverCoinState` reconciles ±1, bridge reconciliation rebuilds if the binding disagrees, and `SeedCandidatesAfterRecovery` re-adds every unfailed leaf, including T.
6. **Off-root effects** run once, after activation, from `(old_tip, final_tip)` (`node_context.cpp:3013-3017,5066-5175`). They are not per-step, which is correct because nothing outside `cs_main` observes the intermediate steps. That reconciliation is the sibling item "Off-root reorg effects reconciled" and is not argued here.

Failure-mode cross-check: FM 66 (fork wrong) does not occur: it uses `LastCommonAncestor` (vendored; `pskip` integrity is checked only by the opt-in `CheckBlockIndex`, which I note but do not treat as a gap). FM 69 (activation entry point that skips reorg effects): every production wrapper calls `UpdateForReorg` (call sites 2100, 2349, 2435, 2447, 2965, 3014). The bare calls at 4563/4603/4719/4942 are in background paths; I did not trace each one (see Ambiguities). FM 70/71 (tip-change detection) are sibling items. FM 232-234 (floor on every disconnect path): consistent across `ValidateReorg`, the failed-tip rollback and `InvalidateBlock`. `TestDisconnectToHeightNoReactivate` bypasses the floor but has no production caller (grep).

Confirming tests: the existing `reorg_sim_tests::chaos_random_reorg_sequences_hold_the_invariants` with `CheckBlockIndex` on, extended to assert after each `DisconnectTip`/`ConnectTip` that the durable tip, `m_state.Root()` and `BridgeRoot(bd_tip)` match the new tip's header fields. The crash matrix run at each reorg step boundary.

### D — Failed reorg recovery

**Claim.** If `ConnectTip` on new-branch block N_{j+1} fails after T was disconnected to F and N_1..N_j were connected, the node ends on a committed tip that is either T (old branch restored) or a valid prefix of either branch, and its coin, bridge and validity state matches that tip. The off-root effects must also be reconciled to that tip.

1. **The old tip is a candidate before any disconnect** (`chainstate_manager.cpp:653`).
2. **Per outcome** (`ConnectFromFork`, `:518-541`):
   - **INVALID**: `InvalidBlockFound(N_{j+1})` marks it and its descendants failed, removes them from the candidates, adds N_j (the current tip) as a candidate, and persists the mark atomically. A persist failure latches fatal (`:581-606`). Then INVALID_RETRY → `FindMostWorkCandidate`. That returns T if T has the most work (T's blocks are coverage-latched and bodied), and `TrySwitchToNewTip(T)` reorgs N_j → F → T with the same exact choreography as C. The floor check cannot newly refuse, because the floor only changes under `cs_main` outside activation and F already passed it.
   - **BODY_MISMATCH**: N_{j+1} is parked in `m_reconstruct_failed`, which `FindMostWorkCandidate` excludes (`:1303`), and the retry proceeds as above.
   - **ABORT_UNCOVERED in a reorg**: N_{j+1} and N go into `m_coverage_stalled` (excluded at `:1304`), and the retry reconnects T. This matches CSM invariant 11 ("a coverage flip encountered mid-reorg reconnects the prior tip").
   - **FATAL**: the coin state is `Reopen`ed to the durable checkpoint (= N_j) and the bridge guard has reverted (`block_commit.cpp:90-98`). The fatal latch is set and activation returns false. The wrapper still runs `UpdateForReorg(T, N_j)`, because it is unconditional on `ok` (`node_context.cpp:3014-3017`). Restart resumes at N_j with T seeded as a candidate.
3. **Termination.** Each retry removes at least one candidate or marks a block failed, stalled or parked, so the loop terminates.
4. **Coin and bridge state match the final tip.** This follows from C.5, applied at whichever step the loop stops.
5. **The moved-and-back case** (T → F → N_j → F → T, net no move). See the sub-leaf above: there is no residue that a replay would not have.
6. **Disconnect-leg failure** (not connect, but the same spirit): fatal, with the tip left on a committed point of the old branch, and restart resumes there.

Gaps found and their status:
- An exception thrown mid-reorg (allocation failure inside `RestoreTo`, `Decode`, `m_verify_bridge_root`, `EncodeDiskIndex`, or `m_coverage_latched.insert` after the durable commit but before `SetActiveTip`) skips both `UpdateForReorg` and the RAM tip move, and the p2p loop swallows it without latching fatal. Already filed as `exception-escaping-connect-disconnect-swallowed-without-fatal-latch`. This run confirms it applies at every intermediate reorg step. In particular, an exception at `chainstate_manager.cpp:810` after `OnConnect` COMMITTED leaves the durable tip at N_{j+1} while the RAM tip is still N_j. That is a variant of the filed issue, not a new one.
- A `CommitConnect` failure after the coin checkpoint on N_{j+1} reopens the coin state at N_{j+1} while the tip is N_j, and it is served before the halt. Already filed as `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`; in a reorg it fires the same way.
- The `OurStateProvenSoundBeforeCondemn` memo is not reset on disconnect, only on `Reopen`. A REJECT_INVALID mid-reorg can therefore condemn N_{j+1} on the strength of a deep check that ran against an earlier state. Variant of the filed `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn`.

Confirming tests: the existing `csm_coverage_gate_tests::mid_reorg_coverage_abort_does_not_strand_below_oldtip`, `reorg_sim_tests::a_torn_body_read_is_our_fault_not_a_condemnation`, and `state_mismatch_poisoned_tests::disconnect_state_mismatch_recovers_coin_state_before_the_halt`. Two new ones:
- An INVALID-at-N_{j+1} test asserting, after activation, tip == T; durable tip pointer == T; `m_state.Root() == T.stateRoot`; bridge root == T.bridgeRoot; `bridge.dat` binding == T; and N_{j+1} FAILED durably after restart.
- A fault-injection test throwing `bad_alloc` at `m_coverage_latched.insert` (allocation-failure seam) to demonstrate the filed exception variant.

---

## Issues filed
- None. Every gap I found is already covered:
  - `audits/state-consistency/issues/plausible/exception-escaping-connect-disconnect-swallowed-without-fatal-latch.md` (mid-reorg exception; the post-commit/pre-`SetActiveTip` variant is noted above);
  - `audits/state-consistency/issues/plausible/db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt.md` (mid-reorg DB_WRITE_FAIL);
  - `audits/state-consistency/issues/plausible/trailing-replica-revert-not-checked-against-parent-header-root.md` (B for trailing replicas);
  - `audits/state-consistency/issues/plausible/commit-sink-unwired-admission-and-bridge-root-verifiers-default-permissive.md` (B when the verifier is unwired);
  - `audits/state-consistency/issues/plausible/coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn.md` (memo not reset across disconnect).

## Unanchored findings
- None.

## Out-of-batch findings (not filed)
- **CSM spec wording versus code order.** CSM-STATE-MACHINE.md §6a item 3 describes the disconnect crash as "the tip pointer moved but the coin-state checkpoint did not". The code (`block_commit.cpp:312-320`) and DURABLE-WRITE-ORDERING (`#dwo-disconnect-order`: "Coin-state checkpoint → BlockDB tip batch") write the checkpoint first, so the real window is "checkpoint moved to P, tip still B". That is the coin state one behind the tip, which the recovery's roll-forward handles. This is a doc inconsistency for the durable-ordering auditors.
- **Stale comment.** `node/node_durable_blocks.hpp:8-9` says "BlockDB keeps abandoned-branch blocks and journals within the reorg-depth window; beyond it reads return false". That contradicts `block_db.hpp:8-10` (never pruned, no depth window). It is a comment only.
- **Bodies re-read without re-hashing.** Bodies read back for the bridge verifier and rebuild (`GetBlockBody` → `ReadBody`) are not re-hashed against `payloadRoot`. On-disk corruption ends in a fail-closed halt (root mismatch → rebuild mismatch → ENGINE_POISONED), not divergence. Related to the filed `receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies`.
- **Silent skip in `UpdateForReorg`.** It skips `PersistTxLocations(..., remove)` without a log when `GetBlockBody` fails for a disconnected block (`node_context.cpp:5088`). The stale durable tx-location is filtered by `ActiveChain().Contains` in `GetConfirmedTx`, so it is stale but harmless. This is an off-root reorg-effects sibling.
- **Early return in `ActivateBestChain`.** `if (IsNetworkExpired()) return false;` (`chainstate_manager.cpp:450`) returns after the tip may have moved and before `DispatchNotifications`. Expiry latches fatal, so this is not divergence.

## Missing from targets
- None.

## Items to add to enumeration lists (proposed only; not applied)
- **To `security-properties.md`**:
  - under "Revert verified against the parent commitment": `Off-root bridge state completeness after restore — a disconnect snapshot restore enforces the same reg-word completeness (HasCompleteRegWords) as startup reconciliation, so the rewound off-root state is checked against its own record, not only by construction.`
  - under "Failed reorg recovery": `Durable/RAM tip agreement at every step — no step leaves the durable tip pointer at a block the RAM active chain does not end at (post-commit RAM updates are non-throwing).`
- **To `failure-modes.md`**:
  - `Startup and disconnect restore apply different acceptance checks to the same bridge blob (e.g. completeness of off-root reg words checked only at startup).`
  - `Post-commit RAM bookkeeping (validity raise, coverage latch, SetActiveTip) can throw after the durable tip commit, leaving the durable and RAM tips on different blocks.`
- **To `code-locations.md`**:
  - `node/src/chainstate/chainstate_manager.cpp::ValidateReorg/DisconnectToFork/ConnectFromFork/TrySwitchToNewTip` (468-672)
  - `FindMostWorkCandidate` (1282-1334)
  - `node/src/chainstate/bridge_state.cpp::SnapshotFor/RestoreTo/Reset` (184-332)
  - `node/src/chainstate/recovery.cpp::RepairBodyStore`
  - `node/src/node/node_context.cpp` startup bridge reconcile (802-835)
- **To `spec-statements.md`**:
  - CSM-STATE-MACHINE.md §5 invariant 11's mid-reorg clause ("a coverage flip encountered mid-reorg reconnects the prior tip (equal or greater work) rather than dropping to a lighter chain").
  - §6a item 3 ("The node keeps all block bodies and mutation journals; it has no depth-D pruning path or reorg-depth cap. A missing journal is a local fault").

## Ambiguities / uncertainties
- B says "every reverted store". I read that as the stores the disconnect itself reverts: coin state and bridge. History and the ring are not reverted at disconnect: history is re-driven asynchronously and has no header root, and the ring is stateless. Trailing replicas revert on their own schedule and are covered by a filed issue.
- D says "valid prefix of the new one". The code can also end on F, or on a prefix of the old branch if T's branch is deferred by `AdmissionVerdictFor` ≠ MATCH or loses data. I counted any committed valid prefix as satisfying "consistent tip". Whether the node then picks the best tip is the fork-choice invariant (CSM invariant 2), not this item.
- I did not trace the four bare `m_chainstate->ActivateBestChain(nullptr)` calls at `node_context.cpp:4563, 4603, 4719, 4942` to confirm that their callers run `UpdateForReorg`. The earlier lifecycle run reports that every production wrapper does. This belongs to "Off-root reorg effects reconciled" and should be checked in that item's dispatch.
- Everything above is static reading; nothing was compiled or run (no toolchain in the container). Confirming tests and fault injections are named per item.
- The known fold VK / verifier-profile mismatch (23/59/62) was not encountered on this path and was not pursued.

## Notes
- I did not file the reg-word completeness asymmetry. Its only consequence is a fail-closed halt (`LocalStateMissing` → ENGINE_POISONED), and the snapshot blob is an encode of live state, so the property holds by construction. A validator or extractor may promote it to an Info hint.
