# Sub-property Audit Run: header acceptance, candidate completeness, fork choice, engine tracks tip

**Batch**: `security-properties.md#block-index-validity-flags/header-acceptance-does-not-condemn` plus `security-properties.md#active-tip-and-best-header-selection/{candidate-set-completeness, fork-choice-rule, engine-tracks-tip}`

Items audited:
- A (Header acceptance does not condemn): audited. The argument closes for the receive-header path: no header-only path sets a failed flag, and `bad-prevblk` derives only from `IdxFailed(parent)`. Every remaining gap where a parent is "failed but not genuinely" is an already-filed root cause (receipt-time condemnation on unauthenticated ancestor bodies; arrival-order-dependent condemnation; reconsider leaving sibling subtrees failed in RAM). Referenced, not re-filed.
- B (Candidate set completeness): audited. Gap filed: `interior-blocks-not-reoffered-when-tip-retreats-below-skipped-leaf` (Low). Eligible interior blocks are never re-offered when the tip retreats below them (leaf-only restart seeding, old-tip-only reorg re-add), so a TORN/DEFER/uncovered leaf hides them. The "no failed block in the set" half closes. The "no unconnectable block in the set" half is deliberately relaxed by the spec (§1c bypasses), and selection withholds such blocks.
- C (Fork-choice rule): audited. Strictly-greater work and equal-work stickiness close (`TrySwitchToNewTip` `<=` refusal). Work is maximised over connectable prefixes only up to the B gap (same root cause, same issue file). Arrival-order independence holds for distinct work. For equal work it is first-seen by spec, and after restart the tie-break becomes hash-order (recorded under Ambiguities, not filed).
- D (Engine tracks tip): audited. The argument closes. The RAM tip moves only after the sink returns COMMITTED, the sink checks live root == parent `stateRoot` before every apply, the bridge is snapshot/restore-verified, every non-COMMITTED outcome halts or parks without mutation, and every node-level activation site is followed by `UpdateForReorg` → `DriveFrontier` → `NotifyHistory`. Residual gaps are already filed (exception escape; recovery classification). History follows the tip asynchronously by design.

Items deferred:
- None.

Items skipped:
- None.

**Sub-leaves identified**:
- Inside B: `re-offer on tip retreat` — every block that becomes eligible because the tip moved *down* (failed reorg, restart, FAILED-tip rollback) is re-offered, not only the old tip or the leaves. Gap (filed).
- Inside B: `strand relink completeness` — when `FindMostWorkCandidate` drops a branch for missing data, every block between the blocker and the candidate is recorded in a re-add structure. The code records only blocks whose parent is uncounted or unconnectable. With a `CountedBodyless` blocker, only its immediate child goes to `m_counted_bodyless_strand`, and higher counted, bodied descendants are recorded nowhere (upstream inserts every `(pprev, pindexFailed)` pair). A `CountedBodyless` block with bodied descendants is not reachable in production as far as I can trace (it arises only from an expired mint pending payload on a block that was never tip, so nothing builds on it). Holds by unreachability; noted, not filed.
- Inside C: `equal-work tie-break reproducible across restart` — sequence ids are reassigned at restart in block-hash map order (`SeedCandidatesAfterRecovery`, `ActiveTipCandidates::Add`). The tip itself is stable (stickiness). A later invalidation that leaves two equal-work alternatives may choose differently than a node that did not restart. Spec inv 10/11 exempt equal-work ties, so this was not filed (see Ambiguities).
- Inside D: `history target published at every tip move` — holds. All wrappers call `DriveFrontier`/`NotifyHistory`; the worker reads an immutable `CBlockIndex*` target.

**Context loaded**:
- Code: `chainstate/chainstate_manager.{cpp,hpp}` (full); `chainstate/chain.h` (comparator, sequence ids); `chainstate/chain_persistence_graft.cpp` (`RebuildBlockTreeFromSubstrate`, `ReloadFailedBlocks`); `chainstate/coin_state_commit_sink_graft.cpp` (pending payloads, `ClassifyBody`, `OnConnect`, `OnInvalidBlock`, `OnReconsiderBlock`); `p2p/shim/validation_shim.cpp` (`ProcessNewBlockHeaders`, `ProcessNewBlock`, `ActivateBestChain`); `node/node_context.cpp` (Startup 590-860, mint/generate paths 2010-2120 and 2300-2400, InvalidateBlock/ReconsiderBlock wrappers, `SubmitBlock` 2783-3007, `ActivateBestChain` 3009, `GetBlockBody`, `IndexConfirmedBlock`/window, `VerifyBlockRootsForAdmission`, coverage gate lambda, `AggproofVerdict`, aggregate activation sites, `NotifyHistory`/`DriveHistoryOnce`/`DriveFrontier`, `UpdateForReorg`).
- Spec: CSM-STATE-MACHINE.md §1a-§1c, §2, §3, §4a (receive header steps 1-7, receive body, invalidate, reconsider), §5 invariants 1-11, §6; consensus `rule:forkchoice` (lines 1581-1594); PROOF-HANDLING-SPEC.md §1 fork choice / connectable prefix.
- Failure modes: the fork-choice, vendored-graft, validity-flag and side-band sections (used as a checklist).
- Prior runs/issues read as research: `selection-shell-bridge-coverage.md`, plus the related plausible issues listed below.

## Argument summary

### A. Header acceptance does not condemn

**Claim.** On every receive-header path (peer `headers`/compact announcements through the shim; the header step inside `SubmitBlock`; the mint/generate paths), a rejected header produces no `BLOCK_FAILED_*` mark, durable or RAM. Failure of a newly arriving descendant is derived only from a parent that is itself genuinely failed (block-intrinsic verdict or operator invalidation). Adversary: any peer or miner sending headers in any order.

**Argument.**
1. `AcceptBlockHeader` (`chainstate_manager.cpp:78-171`) has no call to `IdxMarkFailed`, `InvalidBlockFound` or `RememberPreIndexReject`. Each reject sets `state.Invalid(...)` and returns `nullptr` before `AddToBlockIndex` (line 156), so no index entry exists to mark. Order: null id (87), duplicate/failed short-circuit (91-100), pre-index cache (102), PoW (108), genesis (114-123), unknown parent (125-131), failed parent (133-138), contextual (142-148, TIME_FUTURE classified non-verdict in `consensus_graft.cpp`), full header (150). This matches CSM §4a steps 1-7.
2. The shim `ProcessNewBlockHeaders` (`validation_shim.cpp:113-158`) maps reject classes to Bitcoin results only (CONSENSUS → `BLOCK_INVALID_HEADER`, STORAGE → UNSET). A grep of `p2p/`, `rpc/` and the shim for `InvalidateBlock`, `BLOCK_FAILED`, `MarkHeaderFailed` and `RaiseValidity` finds no shell-side marking. Peer punishment is the only consequence.
3. Descendant failure: `bad-prevblk` uses `IdxFailed(pindexPrev)` (133). The parent's failed bit comes from `InvalidBlockFound` (connect INVALID, checkpoint gate, SubmitBlock structural/parent-relative reject), from `InvalidateBlock` (operator), or from reload (`RebuildBlockTreeFromSubstrate` 111-115 derives a child's FAILED from the parent's status while walking DFS from genesis; `ReloadFailedBlocks` loads orphan F-marked rows with their own row status). `OnReconsiderBlock` writes the cleared row before removing the `F` mark, and `ReloadFailedBlocks` skips hashes already loaded, so a crash between those two writes cannot re-fail a cleared block.
4. Gaps where "genuinely failed" does not hold. All are already filed and share a root cause, so they are referenced, not duplicated:
   - `receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies`. `SubmitBlock`'s ring/exec/baseFee check reads ancestor bodies without re-binding. Its condemnation (or pre-index cache entry) then makes `AcceptBlockHeader` refuse the block's honest descendants as `bad-prevblk` / CACHED_INVALID.
   - `parent-relative-root-failure-condemned-at-receipt-but-only-dropped-out-of-order`. Arrival order decides whether the parent is FAILED, and therefore whether child headers are admitted.
   - `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it`. RAM-failed siblings whose only failed ancestor was reconsidered keep refusing child headers until restart.
   - `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`. The inverse: a genuine operator failure is not re-derived.
5. The pre-index reject cache (`m_preindex_rejects`) is filled only by `MarkHeaderFailedOnStructuralReject` on an unindexed hash, after `SubmitBlock` has bound the body to `payloadRoot` (2866-2870). It is RAM-only and bounded, so it cannot outlive a restart.

**Verdict.** The argument closes for the receive-header layer. The condemnations it inherits come from the receive-*body* layer and are already filed.

**Confirm/rule-out.**
- `csm_header_reject_tests` already pins steps 1-7.
- To confirm item 4's propagation: submit a body whose parent's stored body was swapped (crash_inject or a test seam overwriting `blocks/`), then send a child header and check `bad-prevblk` plus the child's absence after restart.

### B. Candidate set completeness

**Claim.** At every quiescent point: (i) every block that is fully connectable, available (covered, not reconstruct-parked, not stalled), not below the floor, and sorting at or above the tip is in `active_tip_candidates_`; (ii) no `IdxFailed` block is in it. On (iii) "no unconnectable block": the spec (§1c) deliberately allows body-less blocks to enter through bypasses and relies on selection to withhold them, so (iii) is read as "never selected", not "never present".

**Argument for (ii).** Every insert either checks `IdxValidTree` (door, line 874) or adds a block known non-failed:
- old tip (653): a tip is never failed outside the crash window that the 398-420 rollback handles;
- rollback parent (419): a failed parent is removed on the next iteration;
- `InvalidateBlock` loop parents (1106): removed at 1114/1121;
- seeding (712): explicitly non-failed;
- genesis.

Every marking site removes: `InvalidBlockFound` (584, 591), `InvalidateBlock` (1105, 1114, 1121), `PruneCandidates` (1339-1342), and the `fFailedChain` arm of `FindMostWorkCandidate`. This closes.

**Argument for (i), forward direction.**
- Each bodied block is offered when its body arrives (`ReceivedBlockTransactions` 899-924, through the `m_blocks_unlinked`/strand walk).
- Coverage-withheld blocks go to `m_coverage_pending` and are re-offered by `ReconsiderCoverage`.
- Stalled blocks are re-offered at the top of every activation (395).
- Admission non-MATCH is a pass-local skip (1306-1310), as §1c requires.
- Reconstruct-parked blocks are re-offered only by `ReconsiderBlock`, by design.
- `InvalidateBlock` re-offers all fork candidates with work at least `pprev`'s through the door.

**Gap (filed): retreat direction.** When the tip moves down, only the old tip (653), the current tip (595) or leaves (seeding 708-714) are re-offered. Interior blocks pruned earlier by `RemoveWorseThan` stay out. If the leaf above them is TORN or DEFER (a skip that hides everything below it) or uncovered (only the leaf goes to pending), they are never selected, although invariant 1 requires them in the set. The `CheckBlockIndex` stall assertion would flag it, but it is vacuous on live nodes (already filed) and off by default. See `interior-blocks-not-reoffered-when-tip-retreats-below-skipped-leaf`.

The prior run's argument for B ("after restart, m_blocks_unlinked is not rebuilt; harmless") remains correct for missing-data blockers *below* a leaf. It did not consider a blocker *at* the leaf.

**Strand relink (sub-leaf, not filed).** Lines 1315-1321 relink `(pprev, pindexFailed)` only when `pprev` is uncounted or not connectable. With a `CountedBodyless` blocker at depth k, only the first child is stranded, and counted, bodied grandchildren are recorded nowhere. When the blocker's body is re-supplied, `ReceivedBlockTransactions` re-offers the blocker and its first child only. Reachability: `CountedBodyless` arises only when a mint pending payload expires (`PruneExpiredPendingPayloads`, capacity eviction in `SetPendingPayload`) on a block that never became tip. Every block-producing path mines on the current tip, and `SubmitBlock` always writes the body, so no bodied descendants can exist. Admission DEFER within the maturity window would also retain such candidates. Holds by unreachability. To rule out completely: a `csm_findmostwork_tests` case with a `CountedBodyless` parent and two or more bodied descendants beyond `nCoinbaseMaturity`.

**Confirm.** The reproduction in the filed issue: a stub sink with TORN on the recovered tip `Y` and REJECT_INVALID on `B1`, then assert the tip ends at `X`. The current code ends at `F`.

### C. Fork-choice rule

**Claim.** The selected tip is the maximum-work block (by `nChainWork`, derived from the parent in `AddToBlockIndex`) among blocks whose path from the active chain is connectable, covered, not failed, MATCH, and not below the floor. A switch requires strictly greater work (`rule:forkchoice`: "changes its active chain only to a prefix with strictly greater cumulative work"). Ties keep the current tip. The settled tip does not depend on arrival order when works are distinct.

**Argument.**
1. Ordering: `CBlockIndexWorkComparator` (`chain.h:237-248`): work, then lower `nSequenceId`, then address. `FindMostWorkCandidate` iterates heaviest first (`rbegin`) and walks to the active chain checking all five blockers plus admission (1296-1330). A failing branch is dropped or skipped, then the next candidate is tried.
2. Strictness and stickiness: `TrySwitchToNewTip` returns OK without a switch when `pindexMostWork->nChainWork <= pindexOldTip->nChainWork` (641-644). `ActivateBestChain` breaks on OK (447). An equal-work candidate that sorts above the tip because it has a lower sequence id is returned, refused and ends the loop. A heavier candidate always sorts above it, so nothing heavier is skipped.
3. The carve-out (CSM inv 11) when the tip becomes ineligible: `InvalidateBlock` disconnects first, then the wrapper activates. The FAILED-tip rollback (398-420) handles restart. Both allow lower-work moves only below a failed tip.
4. Finality floor: `ValidateReorg` (468-496) returns FLOOR_REFUSED for `fork < floor` when the old tip is at or above the floor, and the candidate is removed (442-446). This matches `rule:btcfinality`.
5. Partial connect: a non-reorg `ABORT_UNCOVERED` leaves the node on the covered prefix and returns OK, which ends selection for this activation. This is reachable only if the gate flips between selection and connect inside one cs_main hold. `AggproofVerdict` can change mid-activation, because the store scan calls `NoteAggregateAdopted`, transient `rc < 0` is possible, and `OnSameBranch` is evaluated against a moving `active_tip`. The flip direction from an adoption is toward more coverage. The transient direction arms `ArmCoverageRetry`. So this is at most a transient sub-optimal tip until the next activation. Not filed. Confirm with a gate stub that returns covered at select and uncovered at connect for a mid-path block while a second branch heavier than the prefix exists; the tip should stay on the prefix until the next `ActivateBestChain`.
6. Order independence for distinct work: the result is the maximum over an arrival-independent eligible set, provided candidate completeness holds. The B gap is a retreat-direction exception and depends on history (failed reorg, restart), not only on arrival order. Recorded under the B issue.
7. Equal work: by spec (inv 10/11) the tie resolves first-seen. Sequence ids are stamped lazily on the first `Add` (`chainstate_manager.hpp:66-70`). No block is ever set to `SEQ_ID_BEST_CHAIN_FROM_DISK`. After restart, `SeedCandidatesAfterRecovery` stamps leaves in `std::map<uint256,...>` (hash) order. The reloaded tip stays put (strictness). A later invalidate or crash-mid-invalidate that leaves two equal-work alternatives picks by hash order, where a non-restarted node picks by first-seen. See Ambiguities.

**Verdict.** Closes for strictness, stickiness, the floor and distinct-work order independence. The connectable-prefix maximisation has the B gap (same issue).

### D. Engine tracks tip

**Claim.** At every quiescent point (after any activation returns, after invalidate/reconsider wrappers, after startup activation, after a failed activation), the coin-state engine's root equals `tip->stateRoot`, the bridge state equals the replay bridge state at the tip (root equals `tip->bridgeRoot`, registration words complete), and the history service has been handed the active tip as its target. Alternatively the node has latched fatal and serves nothing.

**Argument.**
1. RAM tip moves are only `ConnectTip` (814, after `OnConnect` returns COMMITTED, exhaustive switch 786-808) and `DisconnectTip` (853, after `OnDisconnect` COMMITTED).
   - BODY_MISMATCH is decided before any mutation (`OnConnect` payload switch 261-268, and `BridgeOpDigestFromBody` before `SnapshotFor`).
   - REJECT_INVALID unwinding is covered by earlier atomicity runs.
   - ENGINE_POISONED, any disconnect failure and SYSTEM_ERROR lead to `EmitFatalError` → latch and halt.
2. Engine/tip binding is re-checked at every connect. `OnConnect` compares `m_state.Root()` with `index.pprev->stateRoot` before apply and returns ENGINE_POISONED on mismatch (270-293). A lagging or leading engine cannot be extended silently. `BlockCommit::Connect` compares post-roots (coin and bridge) with the header. `OnDisconnect` restores the bridge snapshot and verifies it against the parent's `bridgeRoot`, falling back to a rebuild.
3. Startup:
   - recovery reconciles the coin state to the committed pointer;
   - `RebuildBlockTreeFromSubstrate` checks that the tip row's `stateRoot` equals the pointer root (128-132);
   - the bridge is checked against the tip's (height, hash, bridgeRoot, reg-words) and rebuilt otherwise (800-835);
   - then startup `ActivateBestChain` runs (rollback of a FAILED tip, re-selection), followed by `UpdateForReorg` if the tip moved (838-853) and `NotifyHistory` (859).
4. Node-level wrappers: every production `ActivateBestChain` call site (2100, 2349, 2435, 2447, 2965, 3014, 4563, 4603, 4719, 4942, and the shim activator through `NodeContext::ActivateBestChain`) is followed by `UpdateForReorg` on a tip change. The mint fast paths call `DriveFrontier(nullptr)` directly when the new tip is exactly the mined child. `UpdateForReorg` → `DriveFrontier` → `NotifyHistory(ActiveTip())`. `ProcessNewBlockHeader` (a live-manager self-activation without the wrapper) has no production caller.
5. History is an asynchronous worker. Its target is a stable `CBlockIndex*` set under cs_main, and it rebuilds and authenticates from the target's ancestry. "At exactly the tip" therefore holds for the published target, not for the archive at every instant. That is the design: receipts are served only for heights the archive has authenticated.

**Gaps (already filed, referenced).**
- `exception-escaping-connect-disconnect-swallowed-without-fatal-latch`: an exception between `CommitConnect` and `SetActiveTip`, or inside `OnDisconnect`, leaves the RAM tip and the engine out of step without a latch.
- `coin-state-recovery-classifies-behind-by-root-before-consulting-marker`, `detected-coin-state-tear-not-remembered-restart-resumes-on-torn-store`, `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`: recovery-side divergence at the startup quiescent point.

No new gap found.

**Confirm.**
- `reorg_sim_tests::chaos_random_reorg_sequences_hold_the_invariants` checks invariant 3 after each step.
- A fault-injection test that throws from `m_coverage_latched.insert` (allocation) inside `ConnectTip` would show the filed exception gap.

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/interior-blocks-not-reoffered-when-tip-retreats-below-skipped-leaf.md` (Low): violates `#active-tip-and-best-header-selection/candidate-set-completeness`, also `/fork-choice-rule`.

## Unanchored findings
- None.

## Out-of-batch findings (not filed)
- `rule:forkchoice` says a block above `HIST_MAX_HEIGHT` (2^24-2) "cannot activate under this rules version". No native check exists in `AcceptBlockHeader`, `TryAddBlockIndexCandidate` or `ConnectTip` (grep finds the cap only in history code and the weak-subjectivity floor check). On aggproof-enforced networks the aggregate cannot cover such a block, so the gate withholds it. On `-aggproof=0` (regtest only) a native node would activate it. Unreachable on production networks for decades. Candidate for `#state-bearing-arithmetic-and-capacity-boundaries/capacity-exhaustion-handled-uniformly`.
- `SubmitBlock` runs its parent-relative (baseFee/ring/exec) checks and possible `MarkHeaderFailedOnStructuralReject` before `AcceptBlockHeader`'s `bad-prevblk` check. A child of a failed parent can therefore enter the RAM pre-index reject cache for a parent-relative mismatch computed over a failed parent. Harmless, because the child is refused anyway.
- A test-only setter `SetSuppressActivationForTest` is compiled into production `NodeContext`, but no production caller exists.

## Out-of-scope observations
- None beyond the above.

## Items to add to enumeration lists
- **To `security-properties.md`** (under Active tip and best-header selection / Candidate set completeness): "Re-offer on tip retreat: when the tip moves below previously pruned blocks (failed reorg, restart seeding, FAILED-tip rollback), every newly eligible block is re-offered, so a skipped or withheld leaf cannot hide its eligible ancestors." Under Fork-choice rule: "Equal-work tie-break reproducible across restart: the tie order used when the tip becomes ineligible is the same before and after restart (or is a recorded function of the chain)."
- **To `failure-modes.md`**: "A pass-local skip at the top of a branch hides eligible ancestors that are not themselves in the candidate set (leaf-only seeding or old-tip-only re-add), so the tip settles below the eligible maximum." Also: "Lazy first-seen sequence ids reassigned in hash order at restart change equal-work tie resolution."
- **To `code-locations.md`**: `node/src/node/node_context.cpp::GetBlockBody` (3153-3190: the RAM `m_blockindex` cache, then the body store, then the pending payload; its source decides TORN vs MATCH); `NodeContext::IndexConfirmedBlock` / `IndexWindow` / `TrackIndexed` (3076-3109); `chainstate/coin_state_commit_sink_graft.cpp::PruneExpiredPendingPayloads` / `SetPendingPayload` (102-151, the source of `CountedBodyless`); `chainstate/chainstate_manager.hpp::ActiveTipCandidates::Add` (lazy sequence-id stamping).
- **To `spec-statements.md`**: CSM-STATE-MACHINE.md §6 sentence "candidate re-seeding scans every non-failed leaf of the reconstructed tree, and `select` (`FindMostWorkCandidate`) independently withholds any candidate whose ancestry still lacks a durable body"; `rule:forkchoice` sentences "Fork choice compares cumulative work only across connectable prefixes whose activation respects Rule btcfinality. A node changes its active chain only to a prefix with strictly greater cumulative work." and "a higher block [than HIST_MAX_HEIGHT] cannot activate under this rules version".

## Missing from targets
- None needed beyond what is already recorded (upstream Bitcoin Core v32.1, used to compare `LoadBlockIndex` candidate seeding verbatim; the comparison here is from knowledge of upstream).

## Ambiguities / uncertainties
- B's wording "no ... unconnectable block is [in the set]" conflicts with CSM §1c, which allows body-less blocks via bypasses. I audited it as "never selected".
- The property paragraph requires non-chain-input-dependent state (operator invalidations) to be "identical across restart" and not to depend on "unrecorded arrival timing". CSM inv 10/11 make equal-work ties first-seen, and the restart reassignment of sequence ids makes post-invalidation tie choices differ across restart. Two equal-work alternatives that have both been connected once (only those survive restart as rows) are rare. I did not file; the user should decide whether the property or the spec governs.
- The severity of the filed issue depends on how readily a TORN/DEFER verdict arises on a recovered-chain leaf. I assumed environment faults (bit rot, misdirected writes) are in scope per the property paragraph.
