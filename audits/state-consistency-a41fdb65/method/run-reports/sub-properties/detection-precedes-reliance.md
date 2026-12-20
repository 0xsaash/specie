# Sub-property Audit Run: Detection precedes reliance

**Batch**: `security-properties.md#fail-closed-detection-default-config/detection-precedes-reliance`

**Items audited**:
- A (Detection precedes reliance: post-repair deep checks, reloaded-store authentication and root comparisons complete before the checked state feeds tip selection, a later block, a persisted record or a served answer): the argument closes for ordering. Every check named in the item runs before its first consumer. Startup authenticates every reloaded store before activation, and before P2P and RPC start. Every connect-time root comparison comes before the dependent durable writes. Two gaps remain. The coin-state repair checkpoint is written before the post-repair deep check, which is already filed. A startup aggregate re-verification failure is detected but not applied to the serving, counting or replacement paths; filed at Info as `startup-aggregate-reverify-failure-not-acted-on-bad-copy-stays-served-and-blocks-replacement`.

**Items deferred**: none.

**Items skipped**: none.

**Sub-leaves identified**:
- Inside A: `A1 Startup authentication precedes first consumer`: each reloaded store (coin state, block index and failed marks, floor and anchor records, bridge, aggregates, history archive, follower trailing state) is authenticated before activation, the first connect, serving, or a dependent write. Outcome: holds. The one gap is a crash in the window between the coin-state repair checkpoint and the deep check, already filed.
- Inside A: `A2 Connect/disconnect root comparisons precede dependent durable writes`: bridge-root and state-root comparisons come before body, journal, marker, checkpoint, tip, `bridge.dat` and tx-location writes. Outcome: holds on the main path. On the snapshot-miss disconnect path, `bridge.dat` is persisted before the tip flip (already filed). The trailing replicas checkpoint before their root check after reverts (already filed).
- Inside A: `A3 Negative verdicts reach every consumer`: when a reload or background check finds a store record bad, every consumer that reads that store (serving, presence-based counters, replacement-from-peer logic) sees the verdict, not just the code path that ran the check. Outcome: gap for aggregates (issue filed). It holds for the bridge (in-RAM state rebuilt), coin state (startup refused) and history (`m_has_tip`/`m_degraded` gate every reader).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, the property paragraph and full tree.
- Specs: `node/specs/RESTART-RECOVERY.md` (whole), `DURABLE-WRITE-ORDERING.md` (whole), `NODE-ORCHESTRATION.md` §1–§4.
- Code: `node/node_context.cpp` (`Startup` 416-914, `RebuildBridgeTo`, `BridgeMatchesCommittedRoot`, `FrontierRootOfAncestry`, `SubmitBlock`, `DeriveCheckedEffects`, `VerifyBlockRootsForAdmission`, `ReconstructConnectPayload`, aggregate restore/serve/verify/erase/commit, `CoverageHeight`, `DriveHistoryOnce`, `DriveFrontier`, the producer loop); `node/init.cpp` (`AppInitMain` 400-640); `chainstate/block_commit.cpp` (whole); `chainstate/coin_state_commit_sink_graft.cpp` (whole); `chainstate/state_recovery.cpp` (whole); `chainstate/chain_persistence_graft.cpp` (tip check 120-132); `chainstate/bridge_state.cpp` (ctor, `LoadBound`, cached roots); `chainstate/aggregate_store.cpp` (`Read`/`Has`/`Erase`); `node/history_service.hpp` (whole); `node/history_accumulator.hpp` (Recover/AuthenticatedRootAt headers); `node/frontier_follower.cpp` (whole); `node/frontier_state.hpp` (whole); `node/producer_trailing.hpp` (whole); `ledger/coin_state.cpp` `prove`; `p2p/net_processing.cpp` GETAGGTIP; `rpc/node_rpc.cpp` `getaggregatebytes`, `getmembershipproof`.
- Failure modes: "Detection after reliance", "Verified data re-read before use", "Startup ordering violated", "Torn-state check skipped", "Lying or reordering storage ... in-sync by root", "Restored cursor at startup trusted without re-verification".
- Existing issues read as research: interrupted-recovery deep-check window, detected-tear-not-remembered, deep-audit opt-in, db-write-fail ahead-of-tip, `bridge.dat` before disconnect tip flip, trailing-replica revert unchecked, producer-commit unverified aggregate, adopted-aggregate restart coverage.

## Argument summary

### Claim (strongest reading)
For every check the fail-closed argument relies on (C1–C12 below), and every adversary in the property paragraph (miner, peer, environment faults at any point, operator events), the check finishes, and a failure is acted on, before the checked state is (a) read by fork choice or activation, (b) used as the parent of a connected block, (c) written durably as an authoritative record, or (d) returned to a peer, RPC caller or light client. "Acted on" means the failure either refuses or halts, or is visible to every consumer of the store. The second reading (sub-leaf A3) is the strongest reasonable one. I flag it as an interpretation, because the item text says only "complete before".

### Startup sequence as implemented (`node_context.cpp:Startup`, under `cs_main` throughout)
1. Body store open (421); aggregate store and NullVerifier (431-434); BlockDB format gate (436-472).
2. `CoinState` constructed (473); commit path and sink wired with the bridge verifier, rebuilder, payload reconstructor, pending and admission verifiers (474-500).
3. `RepairBodyStore` (502); `m_state->FailedOpen()` (509).
4. **C1** `RecoverCoinState` (516): root vs tip pointer; deep check before any replay (state_recovery.cpp:87-95); replay result root vs `P.root` **before** `Checkpoint()` (ApplyJournalIs 55-58). LAST_RESORT refuses.
5. **C2** cheap or deep `CheckConsistency` (523-547); deep after a ±1 repair. Non-Ok refuses.
6. CSM built (549); coverage gate installed (553); follower constructed (592); history service constructed and its worker started (595-616; the worker is a no-op while `m_history_target` is null); mempool (617).
7. **C3** `RebuildBlockTreeFromSubstrate` (623): tip pointer bound to index (`chain_persistence_graft.cpp:131`). Refuses. Tip body readable (650-660); `ReloadFailedBlocks`, then `SeedCandidatesAfterRecovery` (661-662). Seeding does not activate.
8. **C4** floor record readable and bound to the recovered active chain (667-696); anchor conflicts; SPV restore; **C5** weak-subjectivity root (739-758) from header replay (the history archive is not yet driven, so `RootAtCount` returns nullopt because of `!m_has_tip`); floor installed (772) before any activation.
9. `SetCommitSink` (781). **C6** aggregate restore and re-verify (782-800).
10. **C7** bridge reconcile (802-835): binding height and hash, `BridgeRoot` recomputed from decoded content (`bridge_state.cpp:100-143`, `LoadBound` 430), `HasCompleteRegWords`; rebuild otherwise. `RebuildBridgeTo` compares roots before `Persist` (1018-1031).
11. `SetNotifications` (837). Startup activation (839-854): the first consumer that connects blocks. Every input it reads (coin state, block index, floor, bridge, coverage) was authenticated in steps 4–10.
12. **C8** follower reconcile (`DriveFrontier` 856-857 → `EnsureReconciled`); **C9** history drive (`NotifyHistory` 859 → worker `Recover` rebuilds from headers and authenticates the stored prefix).
13. Release admission started (909-911).
14. `Startup` returns, and only then do P2P (`init.cpp:591`) and RPC/light (`:609`) start; the producer is built after it (`:550-563`, `KickProducerToTip`).

This matches NODE-ORCHESTRATION §2 (steps 2, 4, 5, 6 before 7, 9 and 10; "MUST NOT begin serving" on failure) and RESTART-RECOVERY's "Check before use" column for every row.

### Per-check argument

- **C1 coin-state reconcile**: holds. Root vs `P.root` comes before checkpoint on both the ahead and behind paths. The deep check runs before replay. `P` itself is authenticated against the index only later, in step 7. If `P` were inconsistent, startup would refuse there, after recovery may already have checkpointed. Reaching that needs an internally inconsistent synced batch (`CommitConnect` writes index and tip together), so I record it under ambiguities and did not file it.
- **C2 post-repair deep check**: runs before every consumer in this process. **Gap (already filed, not re-filed):** the repaired state is checkpointed (a persisted record) before the deep check. A crash in that window makes the next start classify it IN_SYNC and skip the deep check (`interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check`). The fact that the in-sync path runs only a cheap check is the opt-in sibling's issue (`coin-state-deep-audit-opt-in-on-clean-start...`).
- **C3 block index and failed marks**: run before seeding and activation. Holds.
- **C4/C5 floor and weak-subjectivity**: both run before `SetFinalityFloor` and activation, so the floor guards startup activation. Holds. The bare-record persistence is a separate filed issue.
- **C6 aggregates**: re-verification runs before activation and serving, and the cursor is set only from a verified copy. **Gap (filed, Info):** a definite failure is logged but the file is kept. `ActiveAggregate` (GETAGGTIP), `ActiveAggregateBytes`/`CoverageHeight` (RPC and light) walk the store by presence from the same tip, so they serve and count exactly the file that failed. `VerifyStoreAggImpl` then refuses a valid peer copy as `AGG_ALREADY_HELD`. The sibling `AggproofVerdict` erases on the same verdict. The coverage gate itself stays sound because it re-verifies.
- **C7 bridge**: runs before activation and before any connect-time bridge use. Between `SetCommitSink` (781) and the reconcile (802) nothing connects. Holds.
- **C8 follower**: `CanServe()` is true at construction even before `EnsureReconciled` has run. Serving is reachable only after `Startup` returns, though, and `DriveFrontier` reconciles before that. Every drive path calls `EnsureReconciled` before apply or revert. Holds for ordering. The open revert-path gap is filed (`trailing-replica-revert-not-checked-against-parent-header-root`: checkpoint before the root check).
- **C9 history**: `RootAtCount`, `ServeProof` and `ServeProofAtTip` all require `m_has_tip && !m_degraded`, and these are set only by a successful drive whose `Recover` rebuilds from headers. `FrontierRootOfAncestry` falls back to header replay while the archive is not ready. Holds.
- **C10 connect root comparisons** (`block_commit.cpp:Connect`): live coin root vs parent `stateRoot` comes before apply (sink 272-295). The bridge root comparison (193-196) comes before body write (235). The state root comparison (248-253) comes before journal, marker, checkpoint and tip (255-266). `bridge.dat` is persisted only after OK (sink 346-348). Tx-location updates come after activation (`SubmitBlock` 2968-2971). Self-checks precede condemnation (`OurStateProvenSoundBeforeCondemn` and `OurBridgeProvenSoundBeforeCondemn` before `REJECT_INVALID`). Holds. The process-lifetime memo of the self-check is filed separately.
- **C11 disconnect** (`OnDisconnect`/`BlockCommit::Disconnect`): the restored bridge is verified against the parent before the coin revert. The coin revert root is compared before checkpoint and tip. On the rebuild path, `bridge.dat` is persisted before the tip flip, which is already filed.
- **C12 receipt-time bindings** (`SubmitBlock`): `payloadRoot` is checked before `WriteBody` and before the index entry. Ring, exec and baseFee bindings are checked before `AcceptBlockHeader`. Holds.

### Failure-mode cross-check
- "Detection after reliance" (asynchronous, after activation, after serving, after checkpoint): asynchronous only for history and follower, both gated. None runs after serving. After-checkpoint cases: C2 (filed), trailing replicas (filed), `bridge.dat` on the rebuild path (filed).
- "Verified data re-read before use": `ActiveAggregateBytes` re-reads the store at `CoverageHeight` by presence. This is covered by the filed issue and by the producer-commit issue.
- "Startup ordering violated": not found. The history worker thread starts before the block-tree rebuild but does nothing until it is notified.

## Issues filed
- `startup-aggregate-reverify-failure-not-acted-on-bad-copy-stays-served-and-blocks-replacement` (Info)

## Out-of-batch findings (not filed)
- `FrontierState::Reconcile` (frontier_state.hpp:180-221) identifies the follower position by root equality alone. Its probe picks the first H in (m_height, m_height+16] with an equal root and checkpoints it. When `m_cur_hash` is null (a missing or malformed hash in `frontier_height`), it adopts the active hash by root. Blocks that leave the root unchanged make this ambiguous for off-root state. This is the follower analog of the unticked "Position identified by block identity". `ReadCheckpoint` also maps a malformed file to height 0, which is fresh-vs-lost.
- The follower's trailing `CoinState` gets no consistency check (cheap or deep) on reopen or after the probe repair. The main engine gets the cheap check by default. `prove` detects map/tree mismatch at serve time for present commitments. An absent answer (`present:false`) is unauthenticated by design.
- `OnConnect`'s `make_entry` sets RAM `BLOCK_HAVE_DATA` and the body position (`coin_state_commit_sink_graft.cpp:305-314`, called at `block_commit.cpp:238`) before the state-root comparison. On `STATE_MISMATCH` that RAM entry, and the failed mark persisted from it, reference a body written for a rejected transition. This looks harmless (the body is the block's own payload-bound body), so I am noting it only.

## Unanchored findings
- None.

## Out-of-scope observations
- A peer that receives a non-verifying `AGGPROOF` from this node may penalize it. That is liveness, not state consistency.

## Missing from targets
- None.

## Items to add to enumeration lists
- **To `security-properties.md`** (children of A): A1 "Startup authentication precedes first consumer"; A2 "Root comparisons precede dependent durable writes on connect, disconnect and replica paths"; A3 "Negative verdicts reach every consumer: a reload or background check that finds a stored record bad removes it or marks it so that serving, presence-based counters and peer-replacement logic stop relying on it".
- **To `failure-modes.md`**: "Detected-bad record left in place: a startup or background re-verification finds a stored record invalid but only logs it; presence-based serving and counters still use it, and a valid replacement is refused because the slot is already held."
- **To `code-locations.md`**: `node/src/node/node_context.cpp::ActiveAggregate` (P2P GETAGGTIP serve), `::ActiveAggregateBytes`, `::HeldAggregateForBlockHex`, `::CoverageHeight`; `node/src/p2p/net_processing.cpp` GETAGGTIP handler; `node/src/chainstate/aggregate_store.cpp::Read` (size-only check, no checksum).
- **To `spec-statements.md`**: RESTART-RECOVERY row "Stored aggregate proofs ... `Read` checks file shape and size; acceptance paths verify the proof against derived inputs. An absent or unreadable copy can be re-sourced." NODE-ORCHESTRATION §2 step 6 "A non-`Ok` verdict MUST abort startup, so the node never serves a possibly torn root" and the closing "Startup MUST return failure and the node MUST NOT begin serving".

## Ambiguities / uncertainties
- Reading of "complete before": I took it to include "and its negative verdict is applied to every consumer" (A3). Under the narrow reading the aggregate finding is a coverage/serving issue rather than an ordering one. I anchored it to A and cross-listed the coverage and light-client sub-properties.
- `RecoverCoinState` relies on the tip pointer `P` before `RebuildBlockTreeFromSubstrate` authenticates it against the index entry. That ordering does not matter unless one synced `CommitConnect` batch is internally inconsistent. Not filed. A fault-injection test that flips `P.root` alone would confirm that startup refuses, and would show what recovery has already checkpointed by then.
- Fold verifying keys, profile and fixtures predate the recursion-profile raise (23/59/62). This is known and was not pursued. It is one more way restart re-verification can fail for every stored aggregate, which would make the filed issue fire on upgrade.
