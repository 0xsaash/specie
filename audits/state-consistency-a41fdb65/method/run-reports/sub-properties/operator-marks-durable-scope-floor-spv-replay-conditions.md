# Sub-property Audit Run: operator marks durable, reconsider scope, floor bound, SPV replay conditions

**Batch**: `security-properties.md#block-index-validity-flags-and-invalidity-marking/invalidate-and-reconsider` children (A-C) and `#consumption-of-the-anchoring-finality-floor/bitcoin-spv-view-consistency-across-restart/replay-under-recorded-acceptance-conditions` (D)

Items audited:
- A (Operator marks durable and restart-reproducible): **does not fully close**.
  - What holds:
    - Invalidate records its event atomically (row + `F` in one synced batch) before any candidate or tip change.
    - A crash at any later point restarts through rebuild re-derivation and the startup FAILED-tip rollback to the tip the mark implies.
    - Reconsider persists each block before re-admitting it.
  - Gaps:
    - (i) Reconsider writes each cleared block separately in hash order with no batch, so a crash can leave a partial reconsideration. Filed (Info): `reconsider-persists-per-block-clears-separately-crash-leaves-partial-reconsider`.
    - (ii) Invalidation of a block whose parent has no row is lost on restart. Existing Medium issue `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`, re-verified and cited.
    - (iii) Sibling subtrees stay failed in RAM only. Existing Low issue `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it`, re-verified and cited.
- B (Reconsider scope exact): **closes except for existing issues**.
  - The scope matches CSM §4a and upstream `ResetBlockFailureFlags`: target, subtree and failed ancestors are cleared; `m_reconstruct_failed` is erased for the subtree and ancestry; the target's pre-index reject is forgotten. No side-band set holds failed blocks, so nothing stale survives.
  - Too narrow for sibling subtrees under a cleared ancestor (existing Low issue, cited).
  - The shim's `m_best_header` copy is not refreshed (existing Info `shim-best-header-stale-after-invalidate-reconsider`, cited).
  - `m_coverage_latched` is retained by design (session-scoped per CSM §1 table; noted, not filed).
- C (Operator marks bounded by the floor): **closes for invalidation; the claim is literally false for reconsideration, without breaking the main property**.
  - Invalidation: both entry points that reach `ChainstateManager::InvalidateBlock` are refused for genesis and at or below the floor:
    - the RPC `invalidateblock` → `NodeContext::InvalidateBlock`;
    - the regtest-only `NodeContext::DisconnectTip`.
    - The check sits inside the manager, so it covers every caller. The floor is installed (`node_context.cpp:772`) before any activation or RPC, and is raised under the same `cs_main` that Invalidate holds.
  - Reconsideration: `ReconsiderBlock` has no floor or genesis refusal, and the spec does not require one. Its effects at or below the floor are confined to side-branch flags, because a side block at height ≤ F forks from the active chain strictly below F, and activation's `ValidateReorg` refuses any branch whose fork is below F (`chainstate_manager.cpp:479-494`). The effects are persisted identically for restart. Not filed; proposed as a wording correction.
- D (Replay under recorded acceptance conditions): **does not close**.
  - Holds: only `Accepted` headers are persisted, and the replay re-adds them parent-first through the same `AddHeader`. Restart therefore cannot *add* headers. Bitcoin PoW parameters are fixed off regtest (`init.cpp:262-268`).
  - Headers can be *dropped* in two ways:
    - (i) A wall clock moved back past the 2-hour drift rejects stored headers as `BadTime` and orphans their descendants. This is covered in the existing Info issue `spv-header-reload-order-changes-equal-work-tip-across-restart`, cited.
    - (ii) A changed checkpoint (operator `-btcanchorcheckpoint` or a new release default) silently skips or orphans stored headers, because the checkpoint they were accepted under is not recorded. Filed (Info): `spv-persisted-headers-not-bound-to-checkpoint-silently-dropped-when-checkpoint-changes`.

Items deferred: none.

Items skipped: none.

**Sub-leaves identified**:
- Inside A: `Invalidate mark durable before any tip/candidate change`. Holds: `IdxMarkFailed` (RAM) → `OnInvalidBlock` → `MarkFailedAtomic` (one synced batch) → disconnect loop. A failed write latches fatal before any disconnect.
- Inside A: `Crash between invalidate mark and completed re-activation restarts to the implied tip`. Holds via rebuild re-derivation plus the startup FAILED-tip rollback (`chainstate_manager.cpp:398-420`). Equal-work alternatives are the residual (see Ambiguities).
- Inside A: `Multi-entry reconsider is atomic across crash`. Does not hold (filed, Info).
- Inside A: `Per-entry reconsider pair (row then mark removal) resolves at restart`. Holds: indexed blocks take their status from the row, and `ReloadFailedBlocks` skips hashes already indexed.
- Inside B: `Reconsider clears every side-band set that can hold a failed block`. Holds:
  - `m_coverage_pending`, `m_coverage_stalled`, `m_blocks_unlinked` and `m_counted_bodyless_strand` are populated only when `!fFailedChain` (`chainstate_manager.cpp:1310-1326`);
  - `m_reconstruct_failed` is erased;
  - the pre-index reject cache only ever holds intrinsically invalid, unindexed hashes;
  - `m_admission_matched` holds only MATCH.
- Inside C: `Genesis and floor refusal on every invalidate entry point`. Holds.
- Inside C: `Reconsider refused at/below floor and for genesis`. Does not hold, but has no main-property impact (reasoning below).
- Inside D: `Restart cannot add SPV headers`. Holds.
- Inside D: `Restart cannot drop SPV headers under a changed clock`. Does not hold (existing issue).
- Inside D: `Restart cannot drop SPV headers under a changed checkpoint`. Does not hold (filed).

**Context loaded**:
- Docs: AUDIT-GUIDE, SECURITY-ISSUE-TEMPLATE, AUDIT-PROCESS (head), AVOIDING-FALSE-POSITIVES (head); `context/specie/TARGET.md`; property paragraph and the relevant subtrees of `security-properties.md`.
- spec-statements: `#dwo-invalidateblock-order`, `#dwo-reconsider-order`, `#dwo-reconsiderblock-no-tip-move`, `#csm-invalidate-disposition`, `#csm-reconsider-disposition`, the CSM §1 side-band table (`m_reconstruct_failed`, `m_coverage_latched`), the CSM §6 FAILED-tip rollback, `#code-spv-chain-tracker-rules`, `#code-spv-chain-params-wallclock`, `#code-spv-chain-depth-and-persistence`, and the spec floor rule (MUST NOT disconnect a block at height ≤ F).
- failure-modes: lines 102, 113, 151, 159-170 (invalidate/reconsider cluster), 175, 225, 233, 237-243 (SPV replay), 283.
- Prior research read: run logs `validity-marking-disposition-authority-binding-invalidate.md`, `anchoring-spv-evidence-order-operator-inputs.md`, and the tie-break notes in `header-accept-candidates-forkchoice-engine-tip.md`. Existing issues on unconnected-branch invalidation, sibling-subtree reconsider, the stale shim best header, SPV reload order/clock, SPV iterator errors, SPV persist failure, SPV MTP truncation, and floor min-confs.
- Code read:
  - `chainstate/chainstate_manager.cpp`: AcceptBlockHeader 78-130; ActivateBestChain 384-466; pre-index reject cache 544-578; InvalidBlockFound / InvalidChainFound 581-631; TrySwitchToNewTip 634-680; RecalculateBestHeader / SeedCandidatesAfterRecovery 690-717; InvalidateBlock 1052-1136; test hooks 1138-1159; ReconsiderBlock 1161-1225; FindMostWorkCandidate 1290-1330.
  - `chainstate_manager.hpp` (ActiveTipCandidates, SetFinalityFloor); `chain.h` comparator.
  - `coin_state_commit_sink_graft.cpp` 500-529; `block_commit.cpp` 337-350.
  - `storage/block_db.cpp`: keys, WriteIndexSync, MarkFailedAtomic / Add / Remove / ReadFailedMarks, Write / ReadBtcSpvHeaders.
  - `chain_persistence_graft.cpp` 60-181.
  - `node/node_context.cpp`: Startup 700-720; UpdateFloorBackingLocked; RestorePersistedBtcSpvLocked; ConfigureBtcAnchorChain; SubmitBtcHeaders; BtcAnchor accessors; wrappers 2405-2452.
  - `node/init.cpp` 246-271 and 374-417; `rpc/node_rpc.cpp` invalidateblock / reconsiderblock / BuildWarnings; `anchor/spv_chain.cpp` 1-200; `chainparams.cpp` 154-156.

## Argument summary

### A. Operator marks durable and restart-reproducible

**Claim (strongest reading).** For `invalidateblock` and `reconsiderblock`, the durable record of the event is written before any candidate-set, best-header or tip change that depends on it. A crash or write fault at any instruction during the event (including the following activation) restarts to the flags, candidates and tip that the recorded event implies: either the pre-event state or the full post-event state, never a mix.

**Invalidate.**
1. *Single entry into the manager.* `NodeContext::InvalidateBlock` (`node_context.cpp:2423-2440`) and the regtest `DisconnectTip` (2405-2421) are the only production callers. Both hold `cs_main` throughout.
2. *Durable before acting.* `InvalidateBlock` (1052-1136):
   - gathers `fork_candidates` (read-only);
   - sets FAILED in RAM;
   - calls `OnInvalidBlock` → `MarkFailedAtomic`, which writes the row (encoded from the now-FAILED RAM entry) and `F`+hash in one synced `CDBBatch` (`block_db.cpp:597-606`).
   - On failure it latches fatal and returns before any disconnect. The RAM bit stays set, but `ActivateBestChain`, `InvalidateBlock` and `ReconsiderBlock` all refuse after the latch, and the node halts.
   - Holds.
3. *Disconnects.* Each `DisconnectTip` is its own committed tip move. A crash after k of n disconnects leaves the durable tip inside the subtree.
4. *Restart.* `RebuildBlockTreeFromSubstrate` walks rows from genesis. The target's row carries FAILED, and every reachable descendant is re-marked (`parent_failed`, lines 111-115). Startup `ActivateBestChain` disconnects a FAILED tip down to the first non-failed ancestor (398-420); it refuses (fatal) only if that tip is at or below the floor, which step 2 of C excludes. `SeedCandidatesAfterRecovery` seeds the non-failed leaves, and activation proceeds to the most-work eligible one. Holds for connected targets.
5. *Descendant equivalence.* Live, every indexed descendant is marked. At restart, connected descendants are re-derived. Header-only descendants have no row and are not reloaded; when re-announced they fail `IdxFailed(pindexPrev)` in `AcceptBlockHeader`. The effect is the same.
6. **Gap (existing Medium issue, re-verified).** The target's row is unreachable when its parent has no row. `ReloadFailedBlocks` also requires the parent to be indexed (line 162), so the mark is dropped. Cited: `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`.
7. *Post-activation tip.* The live wrapper runs `ActivateBestChain(nullptr, old_tip)` over the fork candidates that passed the door. Restart runs it over the seeded leaves. For distinct work these agree on the connected-block set. Two residuals:
   - Unconnected side-branch candidates do not survive restart (rows issue above).
   - Equal-work alternatives are tie-broken first-seen live but by hash-order seeding after restart (Ambiguities).

**Reconsider.**
8. *Durable before acting.* For each affected block, `ReconsiderBlock` (1161-1225):
   - clears the RAM bit;
   - calls `OnReconsiderBlock`, which does `WriteIndexSync(row)` then `RemoveFailedMark`, both synced;
   - only then calls `TryAddBlockIndexCandidate`.

   `RecalculateBestHeader` runs at the end. The tip moves only in the wrapper's later `ActivateBestChain`. Holds per block.
9. *Per-entry pair.* If the mark removal is lost, the row wins: an indexed block takes its status from the row, and `ReloadFailedBlocks` skips indexed hashes. This matches `#dwo-reconsider-order`. Holds.
10. **Gap (filed, Info).** Across entries there is no batch:
    - Ancestors are cleared bottom-up. This is safe, because the topmost failed ancestor goes last and re-derivation flows downward.
    - The subtree is cleared in `std::map` hash order. When the target is the topmost failed block and the subtree contains another independently failed block that sorts after it, a crash or IO error between the two restarts with the target cleared and the other block still failed.
11. **Gap (existing Low issue, re-verified).** Siblings of the reconsidered lineage under a cleared ancestor stay FAILED in RAM, but their durable status is re-derived from the now-cleared parent, so a restart un-fails them. Cited.

**Conclusion.** A closes for the invalidate ordering and its crash windows on connected targets. It does not close for unconnected-parent targets, sibling subtrees or multi-entry reconsider atomicity.

### B. Reconsider scope exact

**Claim.** `reconsiderblock X` clears exactly the set the spec names: the FAILED bit on X, on X's subtree and on X's failed ancestors (CSM §4a; upstream `ResetBlockFailureFlags`). It also clears every side-band structure whose contents are tied to that lineage's failure (`m_reconstruct_failed`, memoized verdicts, reject caches, best-header and best-invalid trackers). Nothing else changes.

1. *Index flags.* Loop 1 clears FAILED on every block with `GetAncestor(nHeight) == pindex`, including pindex itself. Loop 2 clears failed ancestors. This exactly matches the spec, including clearing intrinsically invalid subtree members, which upstream also does; a retried connect re-condemns them through `ConnectTip`. Holds.
2. *Too narrow: sibling subtrees.* Existing Low issue. Upstream avoids this because `BLOCK_FAILED_CHILD` is persisted per block; Specie re-derives at restart. The live set and the restart set disagree.
3. *Side-band sets.*
   - `m_reconstruct_failed`: erased for the subtree and ancestry, then re-admitted, with the subtree of the shallowest unparked block re-offered (1201-1218). Matches CSM §1 and §4a.
   - Pre-index reject cache: `ForgetPreIndexReject(hash)` for the target only. The cache is filled only by `MarkHeaderFailedOnStructuralReject` for unindexed hashes (566-576), which are intrinsic rejects with no indexed subtree. Nothing tied to a lineage remains.
   - `m_coverage_pending`, `m_coverage_stalled`, `m_blocks_unlinked` and `m_counted_bodyless_strand`: populated in `FindMostWorkCandidate` only on the `!fFailedChain` arm (1310-1326). A failed block never enters them because of its failure. A stale pre-failure entry is re-admitted only through the door, which refuses failed blocks.
   - `m_admission_matched`: MATCH only, a function of header-bound bodies, so it is correctly retained.
   - `m_state_self_checked`: process-lifetime memo (existing issue `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn`).
   - `m_coverage_latched`: not erased on invalidate or reconsider. CSM §1 makes it session-scoped and seeded from the active chain at restart, so a reconsidered once-connected branch can pass the gate in-session but not after restart. Spec-sanctioned. Belongs to the coverage subtree; noted, not filed.
4. *Trackers.*
   - `RecalculateBestHeader` runs, so the live best header is correct. The shim copy is stale (existing Info issue).
   - `m_best_invalid` is nulled when cleared but not recomputed, while restart recomputes it from failed blocks. It feeds only the large-invalid-fork warning (out of scope; see below).
5. *"Nothing else."* Loop 3 sends every subtree block through `TryAddBlockIndexCandidate`, which re-applies the body, coverage and work gates, so no ineligible block enters. Rows are rewritten only for blocks that were FAILED in RAM. Holds.

**Conclusion.** B closes apart from the two existing issues.

### C. Operator marks bounded by the floor

**Claim.** Every entry point that can mark or un-mark a block refuses genesis and any block at height ≤ F (the finality floor in force at that moment), so no operator event can disconnect, condemn or reopen anchor-final history.

1. *Entry-point enumeration.* A grep over `node/src` (excluding tests and LevelDB) finds:
   - `ChainstateManager::InvalidateBlock`, called from `NodeContext::InvalidateBlock` (RPC) and from `NodeContext::DisconnectTip`. The latter is regtest-gated (`GetChainType() != REGTEST → false`) and has no RPC on value-bearing networks.
   - `ChainstateManager::ReconsiderBlock`, called from `NodeContext::ReconsiderBlock` (RPC).
   - `TestPersistFailedNoDisconnect` and `TestDisconnectToHeightNoReactivate`, which have no production caller (covered by the ticked "compile-time exclusion" item).
   - No shim, p2p, startup-option or CLI path. `vendored_chainstate.cpp` has no production caller.
2. *Invalidate.* The genesis check `pindex->nHeight == 0` is in both the wrapper and the manager. The floor check `m_finality_floor > 0 && nHeight <= m_finality_floor` is in the manager (1070-1076), before any mutation. Floor timing:
   - `SetFinalityFloor` is max-only (hpp:136-139);
   - at startup it is called at `node_context.cpp:772`, before activation;
   - live raises call it under `cs_main` (1310), and `InvalidateBlock` runs entirely under `cs_main`.

   A raise therefore cannot interleave with an invalidation. The boundary (≤) matches the spec's "MUST NOT disconnect a block at height at most F": invalidating an active block at F+1 disconnects down to F, which is allowed. Holds.
3. *Reconsider.* There is no floor or genesis check. `reconsiderblock <genesis>` clears every failed block in the index, which is the upstream subtree semantics. Why this does not violate the main property:
   - Active-chain blocks at or below F are never FAILED. Invalidate refuses them, and connect-condemnation applies only to blocks not yet connected.
   - Reconsideration at or below F can therefore only un-fail side-branch blocks whose fork with the active chain lies at or below F.
   - Such a branch forks strictly below F, so activation refuses it through `ValidateReorg`'s check `fork->nHeight < m_finality_floor` (479-494; recorded as `m_floor_refused_branch`). A fork at F itself disconnects nothing at or below F, consistent with the spec.
   - The cleared flags are persisted, so restart reproduces them.
   - The remaining effects are the best header and the "FLOOR STRANDED" warning, which are consistent live and after restart.

   Not filed under scope discipline. The sub-property's wording is stronger than the spec (CSM §4a imposes the floor refusal on invalidate only).

**Conclusion.** C closes for invalidation on every entry point. For reconsideration the claim is false as worded but harmless to the main property. A wording change is proposed.

### D. Replay under recorded acceptance conditions

**Claim.** The set of SPV headers in the tracker after restart equals the set durably recorded as accepted (and therefore the tip, up to the separately filed tie rule). Wall-clock time, SPV parameters and the checkpoint at restart can neither add nor drop headers.

1. *What is recorded.* `SubmitBtcHeaders` persists exactly the `Accepted` headers. It records height and hash in the key and the 80-byte header as the value, in one synced batch per call; a write failure is only logged (existing issue `spv-header-persist-failure-only-logged-ram-chain-ahead-of-durable-record`). Nothing records the acceptance conditions: clock, parameters or checkpoint.
2. *Replay mechanics.* `Startup` (707-717) → `RestorePersistedBtcSpvLocked`. Records are read in (height, hash) order, so parents come before children, and each is re-added via `AddHeader(*hdr, now)`. Iterator errors are swallowed (existing issue `btc-spv-header-reload-swallows-iterator-errors`).
3. *Cannot add.* Only headers accepted once are in the store, and every acceptance check is a function of ancestry plus parameters plus clock. Restart therefore cannot admit a header that was rejected live. Holds.
4. *Parameters.* `-btcanchorpowlimit`, `-btcanchorretarget` and `-btcanchornoretarget` are refused off regtest (`init.cpp:262-268`), so on value-bearing networks `SpvChainParams` is constant (mainnet limit, 2016, retargeting, min version 4, 2h drift). Holds off regtest. On regtest the flags can change between runs and change replay; this is test-network only.
5. *Clock: gap (existing).* `AddHeader` re-applies `h_time > now + max_future_drift` at replay (`spv_chain.cpp:109-113`). A clock set back by more than 2h relative to a stored header's time rejects it as `BadTime`, and its descendants return `NoParent`. All of these are skipped silently. Cited: `spv-header-reload-order-changes-equal-work-tip-across-restart`, which describes this and recommends dropping the drift check on replay.
6. *Checkpoint: gap (filed, Info).* The tracker root comes from the current configuration (`init.cpp:375-417`; release default `chainparams.cpp:154-156`). The store does not record which checkpoint its headers were accepted under. With a different checkpoint:
   - records at or below the new height are skipped (`rec.height <= CheckpointHeight()`);
   - records off the new root's chain are orphaned;
   - a moved MTP window (truncated at the checkpoint) can reject the first stored header above it.

   All of this happens silently. Consequences:
   - the floor-backing anchor block can leave the tracker, giving a spurious `FINALITY FLOOR UNBACKED`;
   - future raises and latches see a shorter view until re-fed.

   The floor and latches themselves come from their own records and do not change.
7. *Consumers.* `UpdateFloorBackingLocked` (a warning only) and `submitanchor` depth (future raises and latches). Neither lowers the floor or changes an already-latched conflict. Severity is therefore Info for both gaps.

**Conclusion.** D does not close. Restart can drop headers because of the clock (existing issue) or a checkpoint change (filed).

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/reconsider-persists-per-block-clears-separately-crash-leaves-partial-reconsider.md` (Info; A)
- `/workspace/audits/state-consistency/issues/plausible/spv-persisted-headers-not-bound-to-checkpoint-silently-dropped-when-checkpoint-changes.md` (Info; D)

Existing issues cited (not re-filed):
- `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart` (A)
- `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it` (A, B)
- `shim-best-header-stale-after-invalidate-reconsider` (B)
- `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn` (B)
- `spv-header-reload-order-changes-equal-work-tip-across-restart` (D, clock)
- `btc-spv-header-reload-swallows-iterator-errors` (D)
- `spv-header-persist-failure-only-logged-ram-chain-ahead-of-durable-record` (D)
- `spv-median-time-past-truncated-at-checkpoint-not-bitcoin-exact` (D, mechanism reused)
- `floor-btc-backing-min-confs-not-persisted-backing-status-differs-across-restart` (D, adjacent)

## Unanchored findings
None.

## Out-of-batch / out-of-scope observations
- `m_best_invalid` is nulled on reconsider but not recomputed to the next-heaviest failed block, while restart recomputes it. It feeds only `HasLargeWorkInvalidFork` and log warnings. Out of scope, not filed.
- `m_coverage_latched` survives invalidate and reconsider in-session but is reseeded from the active chain only at restart. This is spec-sanctioned (CSM §1). It belongs to the coverage subtree, which earlier runs already noted.
- With `-btcanchorcheckpoint=none`, `m_btc_spv` is null and `UpdateFloorBackingLocked` returns early, leaving `m_floor_unbacked=false` ("backed") for a BTC-anchored floor. This is a warning-only, configuration-dependent status. Noted.
- `ReconsiderBlock` calls `ForgetPreIndexReject(hash)` before the lookup, so `reconsiderblock` on an unindexed, structurally rejected hash returns "Block not found" but still clears the cache entry. Harmless: the block is re-rejected on receipt.

## Missing from targets
None.

## Items to add to enumeration lists (proposed only; not applied)
- **To `security-properties.md`**:
  - Under "Invalidate and reconsider": `Operator event atomic across its entries — every durable write of one invalidate or reconsider call lands in one batch, or is ordered so that any prefix re-derives to the pre-event state`.
  - Under "Bitcoin SPV view consistency across restart": `SPV store bound to its trust root — persisted SPV headers record the checkpoint they were accepted under, and a changed checkpoint refuses or re-roots explicitly rather than silently dropping headers`.
  - Reword C: "Operator invalidations are refused at or below the finality floor and for genesis on every entry point; reconsideration at or below the floor cannot make a branch forking below F activatable". This matches the spec and the code.
- **To `failure-modes.md`**:
  - `Multi-entry operator event persisted entry by entry in an arbitrary (hash) order, so a crash leaves a flag set that is neither the pre- nor post-event state`.
  - `Persisted external-input log replayed against a trust root (checkpoint) taken from current configuration, with records that no longer link dropped silently`.
- **To `code-locations.md`**:
  - `node/src/chainstate/block_manager.hpp:37` (`GetMutableBlockIndex` is a `std::map`, so whole-index loops run in hash order);
  - `node/src/chainstate/chainparams.cpp:154-156` (shipped SPV checkpoint);
  - `node/src/rpc/node_rpc.cpp::BuildWarnings` (3550-3580, consumer of `IsFloorUnbacked`).
- **To `spec-statements.md`**: CSM-STATE-MACHINE.md §1 side-band table row for `m_coverage_latched` ("in-memory, session-scoped: populated on `ConnectTip` and seeded from the recovered active chain"), if not already extracted.

## Ambiguities / uncertainties
- **Equal-work tie after invalidation (A).** When an invalidation leaves two equal-work, previously connected alternatives, the live node picks the first-seen one (lazy `nSequenceId`). After a restart (including a crash inside the invalidate window), sequence ids are reseeded in hash order (`SeedCandidatesAfterRecovery`, `ActiveTipCandidates::Add`), so the tip can differ. CSM invariants 10/11 sanction first-seen ties, and the prior run `header-accept-candidates-forkchoice-engine-tip.md` recorded the same point without filing. I did not file either. The user should decide whether the property's "not on unrecorded arrival timing" overrides the spec here. Test: connect F1, then F3, as alternatives at equal work beside F2; invalidate F2 with and without an intervening restart, and compare the tips.
- **D severity.** Checkpoint change is an operator action on a trust root. A reviewer may consider re-rooting a deliberate reset. The filed issue argues that the silent drop, rather than the change itself, is the defect.
- No build or test was run (no toolchain). Each filed issue names the test that would confirm it.
- The known fold VK/profile rebake (23/59/62) was not relevant to this batch.
