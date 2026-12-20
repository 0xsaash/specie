# Sub-property Audit Run: coin-state position identity, and block-index rebuild rows / validity / ancestry

**Batch**: `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/per-store-reconciliation-at-startup/{coin-state-roll-to-committed-tip/position-identified-by-block-identity, block-index-rebuild/side-branch-and-unconnected-block-rows, block-index-rebuild/validity-levels-neither-gained-nor-lost, block-index-rebuild/ancestor-links-rebuilt-for-loaded-entries}`

**Items audited**:
- A (Position identified by block identity): **the wording does not hold, but the consequence does.** `RecoverCoinState` picks in-sync and behind by root equality before it reads the marker, so the cases are *not* identified by block identity. That gap is already filed as Info: `coin-state-recovery-classifies-behind-by-root-before-consulting-marker`. The consequence the leaf protects does hold. No root-preserving block can make recovery skip a needed off-root (allocator) replay. Across one block, root equality implies full coin-store equality. The one cross-case (ahead, with the surplus block's root equal to the grandparent's) either replays exactly or ends in LAST_RESORT, because of the allocator-journal equality check. No new issue.
- B (Side-branch and unconnected block rows): **the safety clause holds; the survival clause contradicts the design.** Every persisted row that has `BLOCK_HAVE_DATA` references a body that was fsynced before the row was written. This covers the three row writers: CommitConnect, MarkFailedAtomic and the reconsider `WriteIndexSync`. The only exception is the existing new-file directory-entry issue. The design deliberately gives headers and receipt-time bodies of unconnected blocks no row (CSM §6 / §6a case 1). The one consequence that touches the main property is a lost operator invalidation, which is already filed. No new issue. The tree wording should be changed (see Ambiguities).
- C (Validity levels neither gained nor lost): **closes.** Reload copies `nStatus` verbatim. Every row writer encodes either the level the block earned at commit (SCRIPTS, written in the C5 batch) or the live RAM entry. Descendant failure is re-derived transitively during the parent-before-child walk. The "fallback-loaded rows" clause is met only vacuously: `ReloadFailedBlocks` can never add a row the walk missed. If it ever did, it would not re-derive descendant failure (noted as fragility, not filed). Residual gaps are existing issues (reconsider sibling subtree; reconsider clears not atomic).
- D (Ancestor links rebuilt for loaded entries): **closes.** Every loaded entry, from the walk or the fallback, goes through `BlockManager::AddToBlockIndex`. That function computes `pprev`, `nHeight`, `nChainWork = pprev + GetBlockProof`, `nTimeMax` and `BuildSkip()`, and it requires the parent to be present first. Startup holds `cs_main` throughout. No step that reads the RAM index (tip check, bridge reconcile, candidate seeding, activation, history target) runs before the rebuild returns.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: *Root equality across one block implies full coin-store equality.* Closes. Empty-effect block → allocator unchanged. Non-empty effect → non-empty disjoint leaf diff → root changes. The zero commitment is rejected.
- Inside A: *Cross-case misclassification is caught by journal equality.* Closes. If ahead state(C) is taken as behind, `forward_placed` plus `AllocJournalEq` give either the exact state(P) or CORRUPT → LAST_RESORT.
- Inside A: *Ahead-case marker names a child of P.* Closes by protocol. The marker is written for the block being connected, before its checkpoint. CommitConnect erases it atomically.
- Inside B: *Rows reference only durable bodies.* Closes, apart from the existing directory-entry issue.
- Inside B: *Unconnected headers and bodies survive restart.* Does not hold, by design. Only the operator-invalidation consequence matters, and it is already filed.
- Inside C: *Fallback loader re-derives descendant failure.* Vacuous, because the fallback set is provably empty. Fragility noted.

**Context loaded**:
- Specs: `node/specs/CSM-STATE-MACHINE.md` §6, §6a (via spec-statements `#csm-6a-*`, `#csm-restart-reseed-activate`, statement at spec-statements.md:533 on side-band sets and header-only blocks not surviving restart), invariants 10–11 (restart convergence / stickiness).
- Code:
  - Recovery and coin state:
    - `chainstate/state_recovery.cpp` (whole);
    - `ledger/i_coin_state.hpp`;
    - `ledger/coin_state.cpp` (`RevertPlaced`, `ApplyPlacedRecordForward`, `forward_placed`);
    - `consensus/indexed_ledger.hpp` (`LedgerAllocator`);
    - `consensus/indexed_engine_inc.hpp` (`spend_at_placed`, `create_at_placed`, `apply_block_placed`, `validate_placed_undo`, `finish_block`, `commit`, `reopen`);
    - `consensus/indexed_tree.hpp`;
    - `consensus/state_engine.hpp` key writers.
  - Index rebuild and row writers:
    - `chainstate/chain_persistence_graft.cpp` (whole);
    - `chainstate/block_manager.cpp`;
    - `chainstate/block_commit.cpp` (`Connect` ordering, `MarkFailed*`);
    - `chainstate/coin_state_commit_sink_graft.cpp` (`make_entry`, `OnInvalidBlock`, `OnReconsiderBlock`, `ClassifyBody`);
    - `storage/block_db.cpp` (`CommitConnect`, `WriteIndexSync`, `MarkFailedAtomic`, `ReadAllIndexEntries`);
    - `chainstate/body_store.cpp` (`WriteBody`).
  - Chainstate manager:
    - `chainstate/chainstate_manager.cpp` (`AcceptBlockHeader`, `Initialize`, `InvalidBlockFound`, `MarkHeaderFailedOnStructuralReject`, `ReconsiderBlock`, `SeedCandidatesAfterRecovery`, `RecalculateBestHeader`, `ReceivedBlockTransactions`, `TrySwitchToNewTip`, `IdxRaise*`);
    - `chainstate/chainstate_manager.hpp` (`ActiveTipCandidates`);
    - `chainstate/chain.h` (status bits, comparator);
    - `chainstate/vendor/vendored_chainstate.cpp`.
  - Node: `node/node_context.cpp` (`Startup` 416–880, `SubmitBlock` 2895–2975, `DriveHistoryOnce`).
- Failure modes: failure-modes.md:17 (root equality as proof of full-state equality), :93 (in-sync by root but torn), and the recovery-position / block-index reload items cited in the prior run.
- Research: prior run `relied-writes-coinroll-bodytail-indexrebuild.md` (it argued these grandchildren unlabeled). I re-derived every step from code rather than relying on it. Existing issues read: `coin-state-recovery-classifies-behind-by-root-before-consulting-marker`, `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`.

## Argument summary

### A — Position identified by block identity

**Claim (strongest reading).** For every durable crash state `(coin store, tip P, marker, journals)` the write protocol can produce, recovery puts the coin store in exactly the replay state at P, or fails closed. This must hold even when a block on either side of P leaves the coin-state root unchanged. Ambiguity between the cases must never lead to accepting a state whose off-root content (allocator `h`, free set, holes, pending, commitment map) differs from state(P).

**Literal wording.** It does not hold. `state_recovery.cpp:81` returns IN_SYNC on `Re == P.root`. Lines 102–111 choose "behind" on `Re == parent(P).stateRoot`. Both run before the marker is read (114–116). This is the existing Info issue. I argue the consequence instead.

1. **Reachable durable states.**
   - Connect (`block_commit.cpp:233–266`): body → `ApplyPlaced` (RAM) → root check → `WriteJournal` → `WritePendingConnect` → `Checkpoint` → `CommitConnect` (index + tip + marker erase, one synced batch, `block_db.cpp:215–227`).
   - Disconnect: `Checkpoint` → `CommitTip`.
   - Coin-store writes are staged until `Checkpoint`.
   - So the reachable `(coin, P)` pairs are `(P,P)`, `(C,P)` with the marker naming C, and `(parent(P),P)` with no marker. A marker may also coexist with `(P,P)` after a crash before C4.
2. **The coin store holds only tree + allocator + map.** Writers are `nkey` nodes, `mapkey`, `freekey`, `holekey` and `"H"` (`indexed_engine_inc.hpp:40–139, 435`). The coinbase ring has no durable store; it is derived from chain history (`coinbase_ring.hpp` header comment). The bridge is a separate store with its own (height, hash, root) binding.
3. **Root equality across one block implies full coin-store equality.**
   - `apply_block_placed` (`indexed_engine_inc.hpp:311–335`) asserts `pending.empty()` on entry and ends with `finish_block` (`commit_frees`). So pending never survives a block.
   - *Empty coin effect* (no matured inserts, no inputs or outputs): no allocator primitive runs, so the allocator and the tree are unchanged.
   - *Non-empty effect:* spends clear occupied leaves; creates set leaves that are empty and not consumed in the block (`create_at_placed` rejects `consumed.count(i)`, `spend_at_placed` rejects `created.count(i)`). The changed-leaf set is therefore non-empty, and each changed leaf goes empty↔non-zero (the zero commitment is rejected at `indexed_engine_inc.hpp:293`). The index-keyed sparse tree root changes unless Poseidon2 collides.
   - Hence `root(C)==root(P)` implies state(C)==state(P), and `root(P)==root(parent(P))` implies state(P)==state(parent(P)).
4. **Cases that root equality might make ambiguous.**
   - (a) Ahead by a root-preserving C → IN_SYNC; state(C)==state(P) exactly by (3). Clearing the marker is correct: C is not connected and re-connects on activation.
   - (b) Behind with a root-preserving P → IN_SYNC; exact by (3).
   - (c) Ahead, with `root(C)==root(parent(P))` → the behind branch applies `journal(P)` forward onto state(C). `ApplyPlacedRecordForward` (`coin_state.cpp:568–596`) re-runs `create_at_placed`/`spend_at_placed` and requires both the placed journal and the regenerated allocator journal to equal the recorded ones.
     - Tree(C)==tree(pp) means the occupied set is equal. If `h(C) > h(pp)`, then either P raised `h` (so its journal has `SetH h(pp)`, while state(C) regenerates `FreeErase`/hole ops, a mismatch), or C did (impossible: C's fresh slot would still be occupied, contradicting tree equality).
     - With `h` equal, the allocators can differ only in the free-versus-hole status of an empty slot. A hole becomes free only through create-then-spend. If P created at a former hole, the recorded `HoleErase/HoleIns` differs from the regenerated `FreeErase`, a mismatch. Free never returns to hole outside `rebuild_from`, which is reindex-only.
     - So a matching journal implies alloc(C)==alloc(pp), and the result is exactly state(P); a mismatch gives CORRUPT → LAST_RESORT.
   - (d) Ahead revert: `validate_placed_undo` (`indexed_engine_inc.hpp:338–398`) checks that forward-applying the journal from the undone scratch regenerates the current allocator bit for bit. The post-revert root must equal `P.root` (`state_recovery.cpp:58`).
   - (e) Anything else → LAST_RESORT (`:123–126`), which `Startup` refuses (`node_context.cpp:516–521`).
5. **Anchoring.** `P.root` comes from the C5 batch. `RebuildBlockTreeFromSubstrate` later requires that the tip row hashes to its key and that `stateRoot == P.root` (`chain_persistence_graft.cpp:72, 126–132`). That ties the recovered root to the header committed for P's hash. The behind branch compares against `hParent.stateRoot`, read from P's own hash-keyed row; this is header-committed, not peer-supplied.

**Gap.** Only the existing Info issue (misclassification, fail-closed). The argument rests on an engine invariant that is not documented as recovery-critical: pending frees are promoted inside the block that freed them, so an empty block is a no-op on the allocator. That makes it fragile (see failure-mode proposal). A change that defers promotion to the *next* block's start would let an empty surplus block change the allocator with no root change. IN_SYNC would then silently keep it, and no deep check runs on IN_SYNC.

**Would confirm.** A `crash_matrix_test` kill at `c5_pre` after (i) an empty pre-maturity block, asserting IN_SYNC and `TestAllocatorSnapshot` equal to a fresh replay; and (ii) the issue's P/C pair, asserting LAST_RESORT, not a silent result.

### B — Side-branch and unconnected block rows

**Claim.** (i) Index rows for unconnected blocks carry body positions and `HAVE_DATA` only for bodies that are durable. (ii) Such blocks survive restart.

1. **Row writers** (exhaustive grep): `BlockDB::CommitConnect` (C5 and genesis bootstrap), `MarkFailedAtomic` (`OnInvalidBlock`), and `WriteIndexSync` (`OnReconsiderBlock`, through `BlockCommit::MarkFailed`). The latter two encode the live RAM entry (`coin_state_commit_sink_graft.cpp:500–527`).
2. **`HAVE_DATA` setters in RAM.**
   - `SubmitBlock` (`node_context.cpp:2945–2957`) sets the flag only after `BodyStore::WriteBody` returns a non-null position. `WriteBody` (`body_store.cpp:78–135`) returns a position only after `fwrite` + `fflush` + `fsync` + `fclose` + `m_seq.Flush`.
   - `make_entry` (`coin_state_commit_sink_graft.cpp:305–314`) runs after the body write in `BlockCommit::Connect` (`block_commit.cpp:233–236`).
   - No other setter exists (grep). So every row carrying `HAVE_DATA`/`nDataPos` references an fsynced record. The exception is the directory entry for a newly rotated blk file, which is the existing issue `body-store-new-blk-file-directory-entry-not-checked-before-index-commit`.
   - Pending payloads (`m_pending`) never set `HAVE_DATA`, so their rows lack it. Body-first orphans are returned as ORPHAN before any write (`node_context.cpp:2902`).
3. **Reload of existing rows.** Unconnected rows (failed, reconsidered, reorged-out) are restored verbatim when reachable. `RepairBodyStore` protects every `HAVE_DATA` row's position.
4. **Survival (ii).** This contradicts the design. CSM §6 (spec-statements.md:533) says header-only blocks and pending payloads "MUST NOT be assumed to survive". §6a case 1 makes receipt-time fork bodies inert and unreferenced. After restart the index is a subset: active chain, reorged-out connected rows and reachable failed/reconsidered rows. That is still replay-consistent, because a replay of the active chain knows no side branches either. The cost is re-download (liveness).
   - The one main-property consequence is a lost recorded operator invalidation whose parent has no row. That is filed: `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`.
   - Consensus failures of such blocks are re-derived on re-receipt.

**Would confirm.** A `node_context_tests` case: submit a side-branch body, invalidate it, restart, and assert both the row's `HAVE_DATA` position and that `RepairBodyStore` keeps it. The existing issue covers the unreachable-parent case.

### C — Validity levels neither gained nor lost

**Claim.** For every reloaded entry, `nStatus` after reload equals the `nStatus` that RAM held for it under the last durable record, and every loaded descendant of a failed row is failed.

1. **Reload copies verbatim** (`chain_persistence_graft.cpp:85, 108`; `ReloadFailedBlocks` :168). `AddToBlockIndex` does not raise validity (`block_manager.cpp:33–57`), and neither do `SeedCandidatesAfterRecovery` and `RecalculateBestHeader`.
2. **Not gained.**
   - The C5 row writes `(live & ~VALID_MASK) | VALID_SCRIPTS | HAVE_DATA` in the same synced batch as the tip (`block_db.cpp:221–226`), so it becomes durable only if the commit does. RAM is raised to SCRIPTS only after COMMITTED (`chainstate_manager.cpp:809`).
   - Failed and reconsider rows encode live RAM. RAM levels come only from `IdxRaiseTree` (at header accept), `ReceivedBlockTransactions` and `IdxRaiseFullyValid` (after commit).
   - Validity levels are consumed only for serving and getchaintips (`net_processing.cpp:1395`, `chainstate_manager.cpp:1017`), never to skip connect-time validation. A wrongly high level could therefore not import state anyway.
3. **Not lost.**
   - Disconnect never rewrites rows. A SCRIPTS row for a reorged-out block keeps SCRIPTS, and so does RAM.
   - Genesis row: written after `Initialize` (`IdxRaiseTree`) with `nTx=1` (`node_context.cpp:631–646`), so reload gives TREE and `nTx=1`, the same as first boot. This also satisfies the `IdxValidTree(pindexPrev)` assertion in `AcceptBlockHeader`.
4. **Descendant failure.**
   - The walk pushes a child only after setting its status and applying `parent_failed`. When it pops the child, it re-reads `parent->nStatus`, which already includes the propagated bit, so propagation is transitive.
   - `BLOCK_FAILED_CHILD` is never set anywhere in Specie (grep: only cleared at `chainstate_manager.cpp:1179, 1191` and read in `IdxFailed`), so testing only `FAILED_VALID` is complete.
   - RAM `InvalidBlockFound` (`:588–594`) marks every descendant `FAILED_VALID`, and the reload matches that.
5. **Fallback-loaded rows.** `ReloadFailedBlocks` adds a row only if its parent is already loaded, it decodes, and its key matches. Any such row whose parent was loaded by the walk is already in `children[parent]` and was loaded by the walk. Induction over fallback parents shows the fallback set is empty.
   - The only possible exception is a row with a null `hashPrevBlock`, accepted at line 162, which `AcceptBlockHeader` can never produce for a non-genesis block. It is reachable only by store corruption, and is related to the existing null-sentinel issue.
   - So the clause holds vacuously. The fallback loop itself neither applies `parent_failed` nor loads descendants. That is fragility only.

**Residual gaps (existing).** `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it`; `reconsider-persists-per-block-clears-separately-crash-leaves-partial-reconsider`; `block-index-rebuild-silently-skips-mis-keyed-rows-…`.

**Would confirm.** `chain_persistence_graft_tests`: persist a failed root with connected-row descendants, reload, and assert every descendant is `FAILED_VALID` and that levels match a pre-restart snapshot. `ci/chainindex_fuzz.sh` with restarts.

### D — Ancestor links rebuilt for loaded entries

**Claim.** Every RAM entry created at startup has `pprev`, `pskip`, `nHeight`, `nChainWork` and `nTimeMax` equal to the values a fresh header-by-header acceptance would compute, before any consumer reads them.

1. **Single constructor.** Every entry is created by `BlockManager::AddToBlockIndex`: genesis through `Initialize`, walk entries at graft :105, fallback entries at :165. It returns null unless `pprev` is present or the header is genesis-shaped. It sets `nHeight = pprev+1`, `nChainWork = pprev->nChainWork + GetBlockProof(*pindex)` (`GetBitsProof(nBits)`, `chain.h:253`), `nTimeMax`, and `BuildSkip()`. Runtime `AcceptBlockHeader` uses the same function (`chainstate_manager.cpp:156`), so reload and runtime work are computed identically.
2. **Order.** The DFS adds a node only after its parent is in the index. `BuildSkip` → `pprev->GetAncestor` therefore walks only finished entries.
3. **No early consumer.**
   - `Startup` holds `LOCK(::cs_main)` from line 417.
   - Coin recovery (line 516) reads hash-keyed DB rows, not the RAM index.
   - The tip check (:126–133), `SetActiveTip`, the tip-body read (:648), `SeedCandidatesAfterRecovery` (:662), the floor match (:678), bridge reconcile (:803–829) and activation (:841) all run after the rebuild returns.
   - The history worker started at :597 acts only on `m_history_target`, which stays null until `NotifyHistory` (:859).
4. **No other per-entry derived cache.** The header no longer carries an MMR root (`block.hpp:68–72`), and per-entry fields are those in `chain.h:62–99`. `nSequenceId` is left at `SEQ_ID_INIT_FROM_DISK` and stamped by `ActiveTipCandidates::Add`. Restart stickiness does not depend on it, because `TrySwitchToNewTip` refuses `<=` work (`:641`).

**Would confirm.** `chain_persistence_graft_tests`: rebuild a forked tree, then compare `pskip`/`nChainWork`/`nHeight` of every entry against a fresh `AcceptBlockHeader` replay; `CheckBlockIndex` (regtest default) asserts `nChainWork` consistency (`chainstate_manager.cpp:303`).

## Issues filed
- None new. Existing issues covering the gaps: `coin-state-recovery-classifies-behind-by-root-before-consulting-marker` (A), `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart` (B), `body-store-new-blk-file-directory-entry-not-checked-before-index-commit` (B), `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it` and `reconsider-persists-per-block-clears-separately-crash-leaves-partial-reconsider` (C), `block-index-reload-accepts-null-id-sentinel-as-row-key-and-inserts-unchecked-header` (related to C.5).

## Unanchored findings
- None.

## Out-of-scope / out-of-batch observations
- `SeedCandidatesAfterRecovery` seeds only non-failed *leaves*. A reconsider can leave a header-only row (no `HAVE_DATA`) as the leaf above a bodied side-branch block. `FindMostWorkCandidate` then removes the leaf for missing data but does not re-add its bodied parent as a candidate. Before restart, that parent was a candidate in RAM. The tip could differ only if the parent had more work than the tip, which activation before the restart would normally already have acted on. This belongs to "Candidate set completeness" / "RAM-only state reconstructed"; not pursued (also noted by the prior run).
- The vendored `VendoredChainstate::FindMostWorkChain` asserts `HaveNumChainTxs()` on candidates and would abort on a seeded header-only leaf. `ChainstateManager` uses its own selection loop, so this is not reached in this flow; not pursued.

## Items to add to enumeration lists
- **To `failure-modes.md`**: "Recovery in-sync verdict depends on a per-block engine invariant: root equality is taken as proof that a surplus or missing block had no coin-store effect. This holds only because deferred frees are promoted within the freeing block and because zero commitments are rejected. A change to either lets an empty or self-cancelling block alter off-root allocator state with an unchanged root, and IN_SYNC runs no deep check."
- **To `failure-modes.md`**: "Defence-in-depth loader that is unreachable by construction (a fallback that reloads rows the primary walk always loads first) and that, if reached, would skip the primary loader's derived-state steps (descendant-failure propagation, child loading)."
- **To `security-properties.md`**: reword B as "Rows for unconnected blocks reference only durable bodies — any index row written for a not-yet-connected block (failed, reconsidered, reorged-out) carries body positions and data flags only for fsynced bodies. Headers and receipt-time bodies with no row are not expected to survive restart (CSM §6) and must not carry recorded external inputs." Recorded operator marks on such blocks are covered by the operator-marks leaf.
- **To `security-properties.md`** (inside A): "Root equality across one block implies full coin-store equality — every coin-store effect of a block changes the tree root, so in-sync and behind verdicts by root cannot hide an allocator difference."

## Missing from targets
- None.

## Ambiguities / uncertainties
- A: the leaf's wording ("not by root equality alone") is not met literally, and I mark it audited on the consequence. If the coordinator reads the wording strictly, the existing Info issue is the finding. No second issue was filed.
- B: the survival half of the leaf conflicts with the normative CSM §6 text. I recommend the rewording above rather than treating the design as a violation.
- I did not run any test (no toolchain). Every claim is from static reading; the "would confirm" items name the tests.
