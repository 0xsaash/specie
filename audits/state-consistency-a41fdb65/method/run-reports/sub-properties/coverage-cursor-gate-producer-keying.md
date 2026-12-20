# Sub-property Audit Run: coverage cursor durability, gate consistency, fold-producer inputs, aggregate keying

**Batch**: `security-properties.md#coverage-cursors-and-aggregate-storage`: four children (A–D). Each was argued on its own terms from the code, without relying on the parent's ticked verdict.

**Items audited**:
- A (Cursor durability and monotonicity): the argument closes for the persisted form. No cursor is persisted; `m_agg_active` is re-derived at startup by re-verifying stored bytes, and it is re-derived or branch-checked after a reorg. It also closes for ordering on the peer path (write, then adopt). One gap was filed: `AggregateStore::Write` returns success without a confirmed directory fsync, so I5's "durable before advance" is not guaranteed (Info, `aggregate-store-write-reports-durable-before-directory-entry-is-committed`). A monotonicity nuance, where `CommitAggregate` retracts the cursor before writing and does not restore it on write failure, is recorded as self-healing and not filed.
- B (Coverage gate consistency): the argument closes. The gate evaluates `coverage(branch of B)` through branch-checked RAM pointers plus an ancestor-only store scan. It is consulted identically by admission, selection and connect, all under cs_main. Shared-prefix blocks are never re-gated because they stay connected or latched. The session-scoped latch on abandoned-branch blocks causes a restart asymmetry that reduces to the existing `adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart`. No new issue.
- C (Fold producer inputs): the argument closes for branch and staleness. Every input is read by the single captured anchor hash and its immutable ancestry, the anchor is re-checked, and the bundle is refused unless the trailing replica's root equals the parent's committed `stateRoot`. The restart pointer is reconciled by root. One gap was filed: `prev_agg` is taken from the store without any verified-ness check, so a bad parent copy halts or stalls the producer permanently (Info, `producer-folds-on-unverified-prev-aggregate-read-from-store`).
- D (Aggregate identity keying): the argument closes. The store is keyed by the attested block's hash on both the peer and producer paths. Every consumer looks up by `CBlockIndex::GetBlockHash()` of a branch-relevant index, and the verifier binds the aggregate's `id_latest` to `pow_hash(header)`, its height to `A->nHeight` and its cumulative work to `A->nChainWork - genesis`, where all three come from the index entry named by the key. A file under the wrong key therefore cannot verify.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `the store write that gates a cursor advance reports success only after the directory entry is durable`. Gap (filed, Info).
- Inside A: `no path regresses agg_active without a store change or reorg (CommitAggregate retract-before-write)`. Gap, self-healing through the gate's store scan. Not filed (see Argument A.4).
- Inside A: `the cursor is never persisted; every restart value is re-derived by verification`. Holds.
- Inside B: `latched coverage is limited to blocks that were connected under the gate in this session or are on the recovered active chain`. Holds. Restart asymmetry for abandoned branches reduces to the existing issue.
- Inside B: `the gate has no per-block memo; m_coverage_pending is re-offered on coverage change`. Holds, except the existing `store-scan-coverage-without-cursor-advance-not-reconsidered`.
- Inside C: `prev_agg is a verified aggregate` (FOLD-PRODUCER §1b, §4). Gap (filed, Info).
- Inside C: `every assembly input is read by the captured anchor hash, never by height after capture`. Holds.
- Inside C: `the trailing view used for witnesses is at R_{H-1} by root check, and the restart pointer is reconciled before use`. Holds, by root not by hash (see C.3).
- Inside D: `the producer's commit key equals the anchored block's hash`. Holds.

**Context loaded**:
- Code:
  - `chainstate/aggregate_store.{hpp,cpp}` (full).
  - `bitcoin_shell/util/fs_helpers.cpp` (`FileCommit`, `DirectoryCommit`).
  - `chainstate/chainstate_manager.cpp`: `ActivateBestChain`, `ConnectFromFork`, `TrySwitchToNewTip`, `SeedCandidatesAfterRecovery`, `PassesCoverageGate`, `ConnectTip`, `DisconnectTip`, `ReconsiderCoverage`, `TryAddBlockIndexCandidate`, `Initialize`, `FindMostWorkCandidate`, `PruneCandidates`.
  - `node/node_context.cpp`:
    - Startup 415-440, 549-561, 600-700, 770-800.
    - `SetAggregateVerifier`, `BuildProducerEnv`, `ParentHashOf`, `GetConfirmedStateRootByHash`, `DeriveV9Transition`, `GetConfirmed*ByHash` (effects, placed, ring, bridge), `ActiveBlockId`, `BlockWireByHash`.
    - Coverage block 4081-4480: `OnSameBranch`, `NoteAggregateAdopted`, `CoverageForBranch`, `BranchCoverage`, `AggPullTarget`, `RefreshAggEpisode`, `ClassifyAggCoverage`, `AggproofVerdict`, serving accessors, `DeriveAggVerifyInputs`, `VerifyAggregateForAncestor`, `ActiveAggregate`, `CoverageHeight`.
    - `VerifyStoreAggImpl`, `EraseProvablyBadAggregateAt`, `CommitAggregate`, the producer thread, `ProduceBundleUpTo`, `NoteProducerCoveredIfActive`, `UpdateForReorg` (to 5130).
  - `node/node_producer_env.hpp` (full), `node/producer_trailing.hpp` (full), `consensus/fold/producer_driver.cpp` (full), `consensus/fold/stateless_fold.hpp`, `consensus/fold/aggregate_verifier.hpp`, `consensus/fold/witness_emitter.cpp` (`BuildStateWitnesses` head, `AssembleWitnessBundle`).
  - `node/init.cpp` (enforcement and verifier install order).
  - `prover/fold/specie-fold/src/abi.rs` (`verify_aggregate_impl`, `specie_fold_prove`, `specie_fold_prove_bundle`) and `fold_core.rs` 686-720.
- Spec:
  - PROOF-HANDLING-SPEC §1: single retained aggregate, coverage(X), gate, shared prefix, persistence, restored cursor verified, cursor monotonicity, branch-currency, R9, §4.4.
  - FOLD-PRODUCER-STATE-MACHINE §1 (no mutable scalar, hash-keyed store), §1a (`cov(B)`), §1b (verified only), §3 (commit before covered), §4 (`prev_agg` from store, bundle against `R_{H-1}`), §5 transitions, §6 I1/I5/I7/I8, §7b (pinned view, `bundle_stale`).
  - CSM §1b latch rows and invariants 2, 7, 11.
  - RESTART-RECOVERY aggregate-store row.
- Failure modes: the "Coverage cursors and aggregate storage diverge" subtree (all three groups), plus "Log-only write failure", "Auxiliary record treated as authoritative after a crash", "Trailing replicas drift", "multi-part answer from separate lock acquisitions", "Identity checked by one key and used by another" and "Verified data re-read before use".
- Prior material: `runs/sub-properties/selection-shell-bridge-coverage.md` and `bridge-uncommitted-genshortcut-coverage-store-verified.md`, plus the existing plausible issues on coverage (adopted-above-tip restart, producer-commit unverified, store-scan not reconsidered).

## Argument summary

### A. Cursor durability and monotonicity

**Claim (strongest reading).** Let the cursor be `m_agg_active`, together with the producer-side counters `Cov()` and `m_producer_cursor_height`.
- (i) The cursor never names an aggregate whose bytes are not durably in the store.
- (ii) The cursor moves only forward on the active branch, except across a reorg (re-derived) or an acquired switch.
- (iii) After a restart or reorg, no persisted cursor value is trusted. The value is re-derived from the store against the active branch, with verification.
- The adversaries are a crash at any point, IO error, full disk, and a peer that supplies aggregates.

**A.1 No persisted cursor (iii).**
- `m_agg_active`, `m_agg_acquiring` and `m_agg_verified_ancestors` are RAM-only members. No code path writes them to disk (grep over `node/`).
- At startup (node_context.cpp:782-797, under the `LOCK(cs_main)` taken at the top of `Startup`), the node walks `ActiveTip()` back at most `kServeWalkLimit` = 256 steps. For each block that has a stored file it calls `VerifyAggregateForAncestor(idx, bytes)` with inputs derived from that index entry, and adopts the first block with rc==0.
- A non-verifying file (any rc≠0, including transient) is skipped. The fault direction is coverage regression, never trust.
- This satisfies PROOF-HANDLING "a cursor restored from disk MUST be verified before it is trusted", vacuously, since nothing is restored. It also satisfies FOLD-PRODUCER I1 for `m_agg_active`.
- The producer's `Cov()` is re-derived by walking active-block ids and checking store `Has()`, memoized per (tip hash, gap epoch). No producer cursor is persisted.
- The producer *pointer* (`producerstate/`) is the trailing replica's position, not a coverage cursor. It is reconciled by root in `BuildProducerEnv` (see C.4).
- Known limitation (existing issue): the restart walk sees only ancestors of the tip, so a descendant or side-branch `m_agg_active`/`m_agg_acquiring` is not reproduced.

**A.2 Reorg re-derivation (iii).**
- `UpdateForReorg` (5113-5125): if any block was disconnected and `m_agg_active` is not on the new tip's branch, the cursor becomes `m_agg_acquiring` (if it is on the new branch) or else the nearest member of `m_agg_verified_ancestors` on the new tip's ancestry. That set contains only blocks verified this session.
- No arithmetic of the form `min(cov, fork_h)` is used (FOLD-PRODUCER §1a).
- Independently of `UpdateForReorg`, every read of `m_agg_active` is branch-checked: `CoverageForBranch` and `NoteAggregateAdopted` use `OnSameBranch`. So a tip change through any activation path cannot make a stale cursor count. All uses were enumerated: 791, 4096-4122, 4644-4648, 5113-5121, plus the test accessor.
- `CoverageHeight` and `ActiveAggregate` are store-derived walks memoized on (tip hash, store epoch), so they are re-derived on every tip change.

**A.3 Durable before advance (i).**
- Peer path, `VerifyStoreAggImpl` (4579-4606): verify off-lock; then under cs_main, `Write`; on `false` return `AGG_STORAGE_ERROR` without adopting; only after that `NoteAggregateAdopted` → `ReconsiderCoverage` → `ActivateBestChain`.
- Producer path:
  - `CommitAggregate` → `Write`.
  - `Cov()` counts `Has()`, so it advances only after the rename.
  - `m_agg_active` advances in `ProduceBundleUpTo` only after `Read` plus verify of the top folded aggregate.
  - `NoteProducerCoveredIfActive` runs after `Commit`'s write.
- Gate-scan adoption (`AggproofVerdict` 4251-4266) adopts only a file it just read and verified (or that was verified this session and still `Has()`).
- `AggregateStore::Write`: tmp write → `FileCommit` (fdatasync, checked) → rename (checked) → `DirectoryCommit` (**unchecked**, `void`).
- **Gap:** the final step's failure is invisible, so `Write`'s `true` does not imply "durable", and I5's "confirmed durable" is not established. Filed as Info. Impact is bounded: the cursor is not persisted, so a lost entry means coverage regresses at restart. The connected tip does not retreat, because the recovered chain is latched.
- Crash between `Write` and adoption: the store has the file and the RAM cursor did not advance. Restart re-derives the cursor and adopts the file. No desync.

**A.4 Monotonicity (ii).**
- `NoteAggregateAdopted` (4088-4114) replaces `m_agg_active` only when the new A is on the tip's branch and either the current cursor is null or off-branch, or A is strictly higher. This matches PROOF-HANDLING "Cursor monotonicity".
- `m_agg_acquiring` is analogous, per branch, with a preference for the blocking branch.
- Regressions outside reorg:
  - (a) `CommitAggregate` (4641-4655) erases idx's verified mark and steps `m_agg_active` back to the nearest verified ancestor **before** `Write`, and does not restore either on `Write` failure. The old verified bytes are still in the store, so the cursor regresses with no store change. This is self-healing: the gate's store scan for any block within 6 above idx re-reads and re-verifies the file and re-adopts it. With a successful write of good bytes, the top-of-drive verify re-adopts. The bad-bytes case is the existing `producer-commit-stores-unverified-aggregate-counted-as-coverage`. Not filed separately.
  - (b) `EraseProvablyBadAggregateAt` does not touch `m_agg_active`. That is safe, because `m_agg_active` only ever names a block in the verified set, and erase is reached only for blocks not in that set. The one exception is `SetAggregateVerifier` clearing the set while leaving `m_agg_active`, which runs only before `Startup` (init.cpp 499/503/526/532 precede 524-535's `Startup`), so it is unreachable at runtime.
- **Confirm/rule-out:**
  - An LD_PRELOAD `fsync`→EIO shim on the aggregates dir fd while feeding `VerifyAndStoreAggregate`. Expect rc 0 and the cursor advancing (confirms the filed gap).
  - A `crash_matrix_test` point between rename and `DirectoryCommit` followed by deleting the entry, then restart. Expect the cursor re-derived lower and the tip unchanged.
  - A unit test with a failing `Write` in `CommitAggregate` (read-only dir) asserting `AggActiveHeightForTest()` before and after (case a).

### B. Coverage gate consistency

**Claim.**
- (i) For any block B on any branch X, the gate's verdict equals "coverage(X) ≥ N−AGG_LAG" (or N ≤ AGG_LAG), computed from aggregates verified against B's own ancestry or same-branch descendants.
- (ii) The same predicate is applied at candidate admission, at selection and at connect.
- (iii) A withheld block is retained (never condemned), and its verdict is never memoized per block.
- (iv) Blocks on a shared prefix are not re-gated across a reorg.
- (v) A latched pass is granted only to blocks that actually connected under the gate.

**B.1 Predicate.**
- `PassesCoverageGate` (chainstate_manager.cpp:739-744): no gate means pass; a latched block passes; otherwise `coverage_gate_`. The node installs the gate at Startup (549-561). It returns `AggproofVerdict(&index, erase_bad=true)` when `m_aggproof_enforce` is set, and enforcement is set at init.cpp:363 before `Startup` (524).
- `AggproofVerdict` (4217-4294) does the following:
  - Exempts N ≤ AGG_LAG before computing the floor, which matches PROOF-HANDLING's base case.
  - Treats `CoverageForBranch(block) ≥ N−AGG_LAG` as covered. Both RAM pointers are filtered by `OnSameBranch(ptr, block)`, which accepts ancestors and descendants of B and so implements "lie on branch X".
  - Otherwise scans B's own ancestors at N−1..N−AGG_LAG. For each it uses the session-verified mark plus `Has`, or reads and verifies with inputs derived from that ancestor's index entry.
- So every positive verdict rests on a verification bound to a block on B's branch, which gives (i).
- `OnSameBranch` uses `GetAncestor`, which follows `pprev` skip pointers, so it is exact.

**B.2 Same predicate everywhere (ii).**
- `TryAddBlockIndexCandidate` (879), `FindMostWorkCandidate` (1302, for every block from the candidate down to the active chain) and `ConnectTip` (773) all call `PassesCoverageGate`.
- Every caller holds cs_main, and every store writer and cursor mutator takes cs_main: `VerifyStoreAggImpl`'s write block, `CommitAggregate`, `EraseProvablyBadAggregateAt` via the gate, `ProduceBundleUpTo` adoption, `UpdateForReorg`. So within one activation the inputs to the predicate change only through the gate's own side effects. Those side effects are erase-on-bad, which only lowers coverage and is handled as `ABORT_UNCOVERED` → retry, and adopt, which only raises it.
- `-checkblockindex` also calls the gate, including its adopt/erase side effects. This is opt-in and only accelerates discoveries that selection makes anyway (noted below).

**B.3 Retained and not memoized (iii).**
- Uncovered blocks go to `m_coverage_pending` (admission, selection, linear `ABORT_UNCOVERED`) or `m_coverage_stalled` (mid-reorg). They are never marked failed. `ConnectTip` returns `ABORT_UNCOVERED`, not `INVALID`.
- `ReconsiderCoverage` re-offers both sets, and the gate is re-evaluated each time.
- `m_coverage_stalled` is cleared once per activation (395-396), as CSM §4 requires.
- The existing issue `store-scan-coverage-without-cursor-advance-not-reconsidered` already records that `ReconsiderCoverage` is not triggered when coverage appears through the store scan without a cursor advance. It was not re-filed.

**B.4 Shared prefix (iv).**
- `TrySwitchToNewTip` disconnects only down to `LastCommonAncestor` and connects only the path above it (`ConnectFromFork` 512-542). Blocks at or below the fork are never passed to `ConnectTip`.
- Selection walks only while `!ActiveChain().Contains(pindexTest)`, so prefix blocks are never evaluated by `FindMostWorkCandidate` either.
- Across restart, `SeedCandidatesAfterRecovery` latches every non-failed block of the recovered active chain (702-707). That chain was committed only through `ConnectTip`'s gated path; the only `SetActiveTip` callers are `ConnectTip`, `DisconnectTip`, and `RebuildBlockTreeFromSubstrate`'s reload of the committed tip pointer.

**B.5 Latch scope (v) and abandoned branches.**
- `m_coverage_latched` receives blocks only at `ConnectTip` after COMMITTED (810), in recovery seeding (706), and genesis at `Initialize` (956). Pointers are stable because block-index entries are never erased (no erase site in `block_manager`/chainstate).
- A block on an abandoned branch stays latched for the session. This is by design (CSM §1b, invariant 2 "latched at connect"): it was covered by a verified aggregate when it connected, and aggregates attest validity via IVC, so a latched pass cannot admit a block that was never covered.
- The only divergence is the restart asymmetry: after restart, abandoned-branch blocks are re-gated. If their original coverage came from a descendant aggregate (RAM pointer only), it is not rediscovered. That is exactly the existing `adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart`. If it came from an ancestor aggregate, the store scan finds it again because there is no pruning.
- A regtest config change (`-aggproof=0` run followed by `-aggproof=1`) latches an ungated recovered chain. This is regtest-only, since value-bearing networks refuse `-aggproof=0` at init.cpp:355-357.

**Confirm/rule-out:**
- `csm_coverage_gate_tests`: connect branch X under coverage via a descendant aggregate, reorg to heavier A, restart, then extend X to outwork A. Before restart, X re-activates; after restart, it is withheld (this exercises the existing issue).
- A `reorg_sim_tests` chaos run with the gate wired to a mock verifier that flips availability, asserting no prefix block ever reaches `ConnectTip`.

### C. Fold producer inputs

**Claim.** Every input to `FOLD(H)` belongs to one block, the active block at H when assembly started, and its fixed ancestry:
- `prev_agg = agg(parent)`, verified, from the store.
- `block_wire` of that block.
- A witness bundle extracted from a CoinState whose root equals the parent's committed `stateRoot`.
- Ring and bridge witnesses from that ancestry.

A reorg during assembly, or a restart, cannot produce a mixed or stale input set.

**C.1 Single anchor.**
- `Assemble` (node_producer_env.hpp:82-155) runs `CatchUpTo(H-1)`, captures `anchor = ActiveBlockId(H)` once (93), and from then on reads only by hash:
  - `ParentHashOf(anchor)`.
  - `GetConfirmedStateRootByHash(parent)`, which is the PoW-committed header field.
  - `store->Read(parent_hash)`.
  - `GetConfirmedPlacedEffectsByHash(anchor)` and `GetConfirmedRingWitnessByHash(anchor)`. Both call `DeriveV9Transition`/`ComputeRingTransition` on `idx->pprev`, so placement comes from the body and the ring from ancestor bodies by hash.
  - `BlockWireByHash(anchor)`.
  - `GetConfirmedBridgeWitnessByHash(anchor)`. This uses a hash-keyed snapshot or an ancestry replay, and either way checks against the parent's committed `bridgeRoot` (`BridgeReplayMatchesParentCommit`).
- It then re-checks `ActiveBlockId(H) == anchor` (139-141).
- A by-hash read is immutable under reorg. The re-check rejects a gather that straddled a reorg (it does not need to, since all reads are by hash, but it keeps the fold on active blocks).

**C.2 Pinned trailing view.**
- `AssembleWitnessBundle` (witness_emitter.cpp:372-386) returns `BundleStale` unless `trailing_view.Root() == parent_state_root`. That is FOLD-PRODUCER §7b's "pinned view MUST be R_{H-1}", anchored to the header's committed root, which is authoritative.
- The trailing engine is mutated only on the producer thread (`CatchUpTo`/`OnReorg` from `ProduceBundleUpTo`), so it cannot move between the check and witness emission.
- `CatchUpTo` itself:
  - Reverts while `(m_height, m_cur_hash)` is off the active chain.
  - Applies only when the next block's parent hash equals `m_cur_hash`.
  - Latches `Stalled` on any applied-root mismatch.

**C.3 Root versus hash.**
- The pin is by root, not by the parent's hash. If the replica were at a different block with an equal state root, witnesses would come from that replica.
- The SMT content is bound by the root. The allocator used by `BuildStateWitnesses` (`PeekCreates` for `i_first`/`i_last`) is off-root.
- This matches the spec's wording, which pins by root, and needs two distinct histories with equal roots at H−1. It is not filed; it is proposed as a failure-mode variant below.

**C.4 Restart.**
- `BuildProducerEnv` (4018-4050) reads the pointer (h, hash) and opens the trailing CoinState. It requires `trailing.Root() == active header stateRoot at h`; otherwise it wipes and rebuilds from genesis.
- A pointer that lags the CoinState (crash between `Checkpoint` and `WriteProducerPointer`) or names an abandoned block with a different root falls into the rebuild.
- An abandoned block with an equal root is then reverted by `CatchUpTo`'s off-chain loop, using the `(height, hash)`-keyed journal.
- `prev_agg` is always re-read from the store by hash, and no in-memory fold context survives a restart.

**C.5 `prev_agg` verified.**
- **Gap:** `(void)store->Read(parent_hash, prev_agg)` (112) does not check `m_agg_verified_ancestors` or verify the bytes, and the store holds the producer's unverified `CommitAggregate` output (every intermediate height of a drive) and possibly corrupted files.
- A bad parent leads to BundleDecode → `Reconcile` → `Stalled`, or to a positive rc → `Halted`, and is never erased or re-sourced. A peer's valid copy is refused by `VerifyStoreAggImpl`'s held-bytes path.
- Branch correctness is unaffected: the fold welds `prev.R_latest` to the replica root and `prev.id_latest` to `header.hashPrev` (abi.rs `specie_fold_prove` 466-480; `fold_core.rs` 690-715).
- Filed as Info.
- An empty `prev_agg` for H>1 (missing parent file) is refused by the driver (producer_driver.cpp:47-51), as FOLD-PRODUCER §4 requires.

**Confirm/rule-out:**
- Under regtest `-provemock`, corrupt `<hash(H-1)>.agg` and mine. Expect a persistent `m_producer_failed_height == H`.
- Use `SetAssembleInterleaveHookForTest` to trigger a reorg between `CatchUpTo` and anchor capture. Expect `BundleStale` (existing hook; a test should assert that no FOLD is issued).
- `crash_matrix_test` between trailing `Checkpoint` and `WriteProducerPointer`. Expect a rebuild from genesis and identical subsequent aggregates.

### D. Aggregate identity keying

**Claim.** The store maps `hash(B) → agg` where agg attests the chain `0..B`. Every lookup uses the hash of the block whose coverage is being asked about. An entry cannot be found for, or verify as, a different block, branch or height.

**D.1 Writers.**
- Peer: `VerifyStoreAggImpl(ancestor, agg)` derives inputs from `LookupBlockIndex(ancestor)` and writes under the same `ancestor`.
- Producer: `NodeProducerEnv::Commit` derives `id = CBlockHeader::Deserialize(block_wire[0..292]).GetHash()`, where `block_wire` is `BlockWireByHash(anchor)` = `idx->GetBlockHeader().Serialize()` plus the body. So `id == anchor`, the block the fold attested.
- `CommitAggregate(id)` writes under `id`. No writer keys by height.

**D.2 Readers.**
- `AggproofVerdict` (`cand->GetBlockHash()` of B's ancestors), `Startup` restore, `CoverageHeight`, `ActiveAggregate`, `LatestAggregateTip`, `Cov()` (active ids by height, then by hash), `Assemble` (`parent_hash`), and `ProduceBundleUpTo` top verify (`ActiveBlockId(new_cov)` → hash) all look up by the hash of the index entry in question.
- The verified-set is keyed by `CBlockIndex*`, which maps one-to-one to a hash.

**D.3 Verification binds the key.**
- `verify_aggregate_impl` (abi.rs:104-203) checks:
  - `pis[id_latest] == pow_hash(header)`.
  - `pis[height] == height`.
  - `pis[cum] == cum_work`.
  - `pis[state] == header.state_root`.
  - Genesis root, genesis id, and network.
- The node passes `A->GetBlockHeader().Serialize()`, `A->nHeight` and `A->nChainWork − genesis` for the index entry named by the key (`DeriveAggVerifyInputs`/`VerifyAggregateForAncestor`).
- An aggregate for a sibling, or for a different height on another branch, stored under hash(B), therefore fails verification and is erased by the gate. An unverified entry is never counted by the gate. The presence-only counters are the existing issue.

**D.4 Notes.** The key's hex is produced by one function (`uint256::GetHex`) on every path. The duplicate `CBlockHeader::GetHash` definitions (existing ODR issue) could in principle make the producer's `hdr.GetHash()` and the index's hash differ. This is unobserved, and if it happened, `Commit` would store under a key nobody reads, which tests would catch immediately.

**Confirm/rule-out:**
- A mock-verifier test that feeds `VerifyAndStoreAggregate(hash(B'), agg(B))` for siblings B, B'. Expect rc≠0 and no file.
- A producer test asserting `Commit`'s `id == ActiveBlockId(H)`.

## Issues filed
- `issues/plausible/aggregate-store-write-reports-durable-before-directory-entry-is-committed.md` (Info). Violates `#coverage-cursors-and-aggregate-storage/cursor-durability-and-monotonicity`.
- `issues/plausible/producer-folds-on-unverified-prev-aggregate-read-from-store.md` (Info). Violates `#coverage-cursors-and-aggregate-storage/fold-producer-inputs`.

## Unanchored findings
- None.

## Out-of-scope observations (liveness; not filed)
- `NodeProducerEnv::Cov()` takes the tip and each `ActiveBlockId(h)` under separate cs_main acquisitions and memoizes against the tip read at entry. A reorg during the walk, followed by a flip back to the original tip, leaves a memo whose value was computed on the other branch. The producer then folds H whose parent lacks an aggregate, yields on empty `prev_agg`, and stays stuck until the tip or gap epoch changes. This is liveness only.
- `Cov()` is "contiguous from genesis" (FOLD-PRODUCER §1a), so a new producer that adopted only peer aggregates at height k re-folds 1..k. When it reaches k it overwrites the peer-verified `agg(k)` with unverified bytes (the overwrite is covered by the existing issue). This conflicts with I8 "adopt, don't re-fold" (see Ambiguities).
- `VerifyStoreAggImpl`'s already-held path re-verifies the held bytes and returns `AGG_ALREADY_HELD` on failure without considering the incoming verified bytes. A corrupt held file therefore blocks re-sourcing until the gate erases it.
- On a transient rc for the newest candidate, `AggproofVerdict` returns immediately without trying older in-window candidates that might verify.

## Items to add to enumeration lists
- **To `security-properties.md`**:
  - Under "Fold producer inputs": "`prev_agg` passed to FOLD is a verified aggregate; a non-verifying parent copy is erased and re-sourced rather than halting the producer".
  - Under "Cursor durability and monotonicity": "a store write that gates a cursor advance reports success only after the directory entry is durable".
  - Under "Cursor durability and monotonicity": "`agg_active` is not regressed by a producer overwrite unless the overwrite succeeds and its bytes fail verification".
- **To `failure-modes.md`**:
  - "Atomic-replace writer treats rename as durable: directory fsync failure ignored, so a caller that advances a cursor on `true` relies on a non-durable entry".
  - "Trailing view pinned by state root only: off-root engine state (allocator) used for witnesses can come from a different history with an equal root".
  - "Memoized branch walk keyed by a tip read before the walk, while the walk's per-height reads take separate locks, so the memo can hold a value computed on another branch".
  - "Held-copy-wins intake: a store that keeps an existing (possibly corrupt or unverified) entry over a newly verified one blocks re-sourcing".
- **To `code-locations.md`**:
  - `node/src/bitcoin_shell/util/fs_helpers.cpp::DirectoryCommit` (void, errors dropped) as a dependency of every atomic-replace writer.
  - `prover/fold/specie-fold/src/abi.rs::specie_fold_prove_bundle` (prev decode → BundleDecode rc; panic → `ProveFailedDeterministic`), which classifies node-supplied `prev_agg` faults.
  - The existing entry for `AggregateStore::Write` cites lines 87-133, which are combined-listing numbers; the actual lines are `aggregate_store.cpp` 36-82.
- **To `spec-statements.md`**: none (the FOLD-PRODUCER §1b/§4, I5 and PROOF-HANDLING monotonicity statements used here are already extracted).

## Missing from targets
- None.

## Ambiguities / uncertainties
- FOLD-PRODUCER §1a defines `cov(B)` as contiguous from B's base, while I8 forbids re-folding heights "the store already covers" and IVC says agg(k) covers 0..k. The code follows §1a. It is unclear whether a producer starting after adopting peer aggregates is meant to refold history. Operator question: should `Cov()` start at the highest verified stored aggregate on the active branch?
- PROOF-HANDLING §1 "Persistence" says the cursor MUST survive restart. The implementation persists only the bytes and re-derives the cursor (ancestors only, ≤256). For the "rederived rather than trusted" reading of A this is correct; for the "survive restart" reading, it is the existing above-tip/side-branch issue.
- The DirectoryCommit gap was noted without filing by three earlier runs (durability family). It is filed here because label A's claim is exactly I5. The validator may merge it into a single cross-store DirectoryCommit finding.
- Known, not pursued: the checked-in fold VK, verifier profile and fixtures predate the recursion-profile raise (23/59/62). Recorded once.
