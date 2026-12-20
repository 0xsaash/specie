# Sub-property Audit Run: durable ordering, startup recovery, storage faults, validity flags

**Batch**: `security-properties.md` top-level internal nodes "Durable write ordering across stores", "Startup recovery restores a replay-equivalent state or fails closed", "Storage fault handling (the `StorageError` contract)", "Block index validity flags and invalidity marking". Each is argued as a parent over its subtree.

**Items audited** (aviation-style readback):
- A (Durable write ordering across stores): the argument closes for the consensus stores. C1 body (fsync) → apply → journal (sync) → marker (sync) → coin-state checkpoint (synced LevelDB batch, separate DB) → C5 one synced batch {row@SCRIPTS, tip, erase marker}. Disconnect is checkpoint → synced tip flip. Bridge/history/aggregates/tx-locations come after the tip and are re-bound or re-verified at startup. Gaps: a failed mark is durable but not restart-reachable when the block's parent has no row (filed, Medium); the genesis checkpoint result is ignored (filed, Info).
- B (Startup recovery restores a replay-equivalent state or fails closed): the argument closes for coin state (±1 roll with marker/journal and root check, deep check after repair), body tail, block-index rebuild (complete-scan refusal, key binding, tip binding), bridge (binding + root + reg-words, else rebuild), floor (malformed → refuse), and re-activation (failed-tip rollback honoured). Gaps: operator marks on row-less ancestry are not reloaded (same Medium issue); SPV-header reload swallows iterator errors (filed, Low); recovery tests "behind" by root before consulting the marker (filed, Info; fail-closed).
- C (Storage fault handling): the argument closes for every returned fault. LdbBackend poisons on any LevelDB error, ApplyPlaced/Revert/Forward poison on unexpected exceptions, and every CommitResult maps exhaustively to REJECT_INVALID only for intrinsic causes and to ENGINE_POISONED → FATAL halt otherwise. The fatal latch blocks every mutation entry. Gaps: receipt-time root derivation condemns on ancestor bodies that are not re-bound to their headers (filed, Low). Exceptional exits are covered by the earlier issue `exception-escaping-connect-disconnect-swallowed-without-fatal-latch`, not re-filed.
- D (Block index validity flags and invalidity marking): the argument closes for the lattice (only TREE/SCRIPTS stamped; SCRIPTS only at C5 or after commit), connect polarity (sink and ConnectTip switches exhaustive; BODY_MISMATCH parks; poison halts), failed-mark atomicity (`MarkFailedAtomic`), reconsider ordering (row then mark; a stale mark is ignored on reload), and the floor/genesis bounds on invalidate. Gaps: invalidation of a block with an unconnected parent is lost on restart (Medium); receipt-path condemnation on unauthenticated ancestor bodies (Low).

**Items deferred**:
- A's child "Shutdown quiescence and ordering": I did not trace the shutdown sequence (signal → RequestShutdown → thread stops → store close). I only confirmed that the fatal latch blocks every mutation entry and that serving paths do not consult it. Suggest a narrow re-dispatch on `specied` main/init shutdown order versus the producer, history worker, frontier, release-admission and validation-signal threads.
- C's child "Fatal latch and halt discipline", serving leg: RPC and light-client serving do not check `HadFatalError()`, and I did not measure the latch-to-shutdown window. See Notes.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A/D: `Failed-mark reachability`. Every durably failed or invalidated row must be loadable at restart, either because its ancestry rows exist or because the mark is consulted independently of the tree. Outcome: gap, filed (Medium).
- Inside B: `Marker precedence in recovery`. When a pending-connect marker for P.height+1 exists, the ahead case must take precedence over root-based "behind" inference. Outcome: gap, filed (Info).
- Inside C/D: `Receipt-time derivation polarity`. Every path that can condemn on a derived-root mismatch must first authenticate each consumed ancestor body against its header. Outcome: gap, filed (Low).
- Inside B: `Startup scans report incompleteness`. Every startup BlockDB scan must report incomplete reads. Outcome: holds for index rows, failed marks and the format marker; gap for SPV headers (filed, Low).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (patterns), SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; `security-properties.md` (full); `failure-modes.md` sections "Durable write ordering broken across stores", "Startup recovery accepts ... not replay-equivalent", "StorageError contract violated", "Validity flags or invalidity marks diverge", "Invalidate and reconsider leave chain, flags and state out of step"; the prior run log `per-block-lifecycle-...` and its issue.
- Specs: `node/specs/DURABLE-WRITE-ORDERING.md`, `RESTART-RECOVERY.md`, `REORG-EFFECTS.md`, `NODE-ORCHESTRATION.md` (full), `CSM-STATE-MACHINE.md` §§1-3, 4a (receive body, disconnect, invalidate, reconsider), 5, 6, 6a, 7, 8.
- Code read: `chainstate/block_commit.cpp` (full), `storage/block_db.{hpp,cpp}` (full), `chainstate/state_recovery.cpp` (full), `chainstate/recovery.cpp`, `chainstate/chain_persistence_graft.cpp` (full), `chainstate/coin_state_commit_sink_graft.cpp` (full), `ledger/coin_state.cpp` (engine impls, Apply/Revert/Forward/Checkpoint/Reopen/OpenDurableInto), `consensus/state_engine.hpp` (LdbBackend poison/commit/open), `chainstate/body_store.cpp` (WriteBody, RepairTail), `chainstate/chainstate_manager.cpp` (AcceptBlockHeader, ActivateBestChain, ValidateReorg, DisconnectToFork/ConnectFromFork, InvalidBlockFound, MarkHeaderFailedOnStructuralReject, SeedCandidatesAfterRecovery, ConnectTip, DisconnectTip, ReceivedBlockTransactions, InvalidateBlock, ReconsiderBlock), `node/node_context.cpp` (Startup in full, RebuildBridgeTo, BridgeMatchesCommittedRoot, FrontierRootOfAncestry, SubmitBlock, ComputeRingTransition, DeriveV9Transition, GetBlockBody, DeriveCheckedEffects, VerifyBlockRootsForAdmission, RestorePersistedBtcSpvLocked, UpdateFloorBackingLocked, DriveHistoryOnce), `bridge_state.cpp` (Persist/LoadBound head), `storage/history_store.cpp` (write sync flags), `aggregate_store.cpp` (write durability), `bitcoin_shell/dbwrapper.{h,cpp}` (Read/TryRead/HandleError/iterator), `ledger/ledger_abi.cpp` (oracle error), `chainstate/kernel_notifications.cpp`, `vendor/block_manager_adapter.hpp` (dirty-blockindex note), `node/test/unit/ledger/state_recovery_tests.cpp` (case list).

## Argument summary

### A. Durable write ordering across stores

Claim (strongest reading): for every crash point in connect, disconnect, invalidate, reconsider, reorg and genesis bootstrap, and against power loss with honest fsync, the durable stores are in a state that startup can reconcile to the committed tip (or that startup refuses). No durable record describes an event that did not commit.

1. **Linearization point.** `BlockDB::CommitConnect` (block_db.cpp:215-227) writes the row (status forced to SCRIPTS|HAVE_DATA by `make_entry`, coin_state_commit_sink_graft.cpp `OnConnect`), the tip and the marker erase in one `WriteBatch(sync=true)`. `CommitTip` (268-274) is one synced batch. Recovery and rebuild treat only `ReadTip` as authoritative (`RebuildBlockTreeFromSubstrate` checks the tip row's height and stateRoot against the pointer, lines 126-133). Holds.
2. **Body before commit.** `WriteBody` writes, `fflush`/`fsync`es, closes and flushes the file sequence before returning a position; any failure returns null → BODY_WRITE_FAIL → ENGINE_POISONED (body_store.cpp:78-135). The receipt path (`SubmitBlock`) writes the body before setting RAM HAVE_DATA and halts on failure. Rows carrying HAVE_DATA are only written after that. Directory fsync on a new blk file is missing, but a lost file is caught by `RepairBodyStore` (`max_committed_file > active_file` → refuse). Holds (fail-closed).
3. **Coin-state checkpoint atomicity.** `LdbBackend::commit` stages nodes, meta, aux and kv ops into one LevelDB batch with `sync=true`; on error it sets `write_fault` and poisons (state_engine.hpp:440-480). Holds.
4. **Marker and journal.** `WriteJournal` and `WritePendingConnect` are synced single writes before `Checkpoint`. The marker is erased only inside the C5 batch or by recovery after a durable repair (`ApplyJournalIs` checkpoints before `ClearPendingConnect`). The journal key is (height, hash), so the marker identifies exactly one journal. Holds. On the recovery side see B.
5. **Bridge snapshot.** `Persist` writes tmp, `FileCommit`, rename, then `DirectoryCommit` (return ignored). It runs only after the tip batch, best effort and log-only. Startup does not rely on it: it compares the binding (height, hash) to the committed tip, recomputes the root with the tip's bridge-op digest, checks reg-words completeness, and otherwise rebuilds (node_context.cpp:801-831). A stale or lost file is safe. Holds.
6. **History.** Rewrite writes unsynced node batches, then a synced marker, then a synced pointer flip. A LevelDB sync write makes earlier log records durable, so the order holds. GC runs after the flip. Startup re-authenticates against header ancestry (per spec; prior run). Holds.
7. **Validity status durability.** SCRIPTS is persisted only at C5. FAILED is persisted with its `F` mark atomically. Reconsider writes the cleared row first, then removes the mark, and on reload the row wins (`ReloadFailedBlocks` only adds missing blocks). **Gap:** the durable record exists, but restart can only reach it through persisted ancestor rows, and rows exist only for blocks that were connected, failed or reconsidered. An invalidation of a block whose parent was never connected is therefore durable but unreachable → `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart` (Medium).
8. **Auxiliary after tip.** Tx-locations are an unsynced batch with failure caught, and the reader filters by active chain. Aggregates are tmp+rename and verified on restore (`Startup` walks back from the tip, verifying each). The aggregate cursor is not persisted but re-derived. Holds.
9. **Composition (crash-window enumeration).** Connect: before C2 → IN_SYNC (orphan body inert, stray journal keyed by hash). C2→C4 → IN_SYNC and the marker is cleared. C4→C5 → ahead, rolled back by the marker. After C5 → in sync, and the bridge is rebuilt if its persist was lost. Disconnect: C4→tip → behind, rolled forward with the tip block's journal. Invalidate: mark durable, then the disconnect loop. A crash leaves the tip in a failed subtree, and startup `ActivateBestChain` rolls it back (chainstate_manager.cpp:398-421). Reorg: every step is a committed tip, and startup resumes fork choice. Genesis: the checkpoint result is ignored → `genesis-bootstrap-ignores-coin-state-checkpoint-failure` (Info, fail-closed).
10. **Paired records.** Row+mark: atomic. Checkpoint+tip: reconciled by recovery. Aggregate+cursor: cursor re-derived. Floor and backing metadata: one record. Reconsider row+mark: resolved by the row-wins rule. Holds.

Conclusion: closes except item 7 (filed).

### B. Startup recovery restores a replay-equivalent state or fails closed

Claim: after any crash, `Startup` either brings every store to the committed tip (or rebuilds it), or returns false before anything is served.

1. **Order** (node_context.cpp:416-905):
   1. body-store open refuses on a stat error;
   2. format marker (only Ok/Stamped proceed);
   3. engine open (`FailedOpen` → refuse);
   4. `RepairBodyStore` (refuses on incomplete or undecodable rows);
   5. `RecoverCoinState` (LAST_RESORT → refuse);
   6. torn-state check (deep after a repair, cheap otherwise; non-Ok → refuse);
   7. CSM build;
   8. rebuild the tree (refuse if a recovered tip cannot be rebuilt; never re-genesis);
   9. tip body readable;
   10. failed marks reloaded, candidates seeded;
   11. floor record (malformed → refuse; identity checked against the active chain);
   12. checkpoint gate;
   13. sink wired;
   14. aggregate cursor re-verified;
   15. bridge reconciled or rebuilt;
   16. notifications;
   17. re-activation, with a latched fatal → refuse;
   18. frontier/history driven;
   19. release admission started.

   This matches NODE-ORCHESTRATION §2 and CSM §6. The history worker thread starts early, but it idles until `NotifyHistory` sets a target at the end.
2. **Coin state** (state_recovery.cpp):
   - FRESH requires no tip key, no index row and the genesis root;
   - IN_SYNC by root (exact for root-unchanged blocks: an empty block changes neither the tree nor the allocator);
   - behind by root equality with the parent header's stateRoot, then forward replay with journal-equality check (`ApplyPlacedRecordForward` compares regenerated placed and alloc journals), then root equality with P.root, then checkpoint;
   - ahead by marker `(P.h+1, hash)`, then revert with `validate_placed_undo`, then root check, then checkpoint;
   - otherwise LAST_RESORT.

   The deep check runs before any replay. **Gap (Info):** behind is tested before the marker, so a miner-constructible root collision turns a C4→C5 crash into LAST_RESORT. The fall-through clears an untrusted marker on LAST_RESORT (tested by design: `a_pending_marker_not_exactly_one_above_the_tip_is_not_replayed`). That conflicts with the wording of the leaf "Fail-closed outcomes preserve recovery evidence"; see Ambiguities.
3. **Block-index rebuild:**
   - the scan must be complete;
   - undecodable rows are refused earlier by `RepairBodyStore` (the rebuild itself would skip them, so this safety depends on the earlier check);
   - mis-keyed rows are skipped;
   - descendant failure is re-derived along reachable rows (`parent_failed`);
   - nStatus is restored verbatim, so no validity is gained;
   - the tip is bound by hash, height and root.

   **Gap:** unconnected side-branch blocks have no rows by design. They vanish on restart, which is acceptable for derived state (the active-chain replay does not contain them). Operator marks on them are lost (Medium issue).
4. **Bridge:** binding, root and reg-words agreement with the committed tip, else `RebuildBridgeTo`, which checks every bridge-touching block's root against its header and refuses on failure. Holds.
5. **Floor:** a present-but-malformed record refuses startup. The identity is checked against the active chain at the floor height. The startup floor is the maximum of persisted and configured. Holds.
6. **Fresh vs lost:** tip (`HasTipKey`), floor (`HasFinalityFloorKey`), format marker, index (`AnyIndexEntry`) and failed marks (complete flag, warn) are handled. Anchor conflicts: a malformed value reads as "no conflicts"; this is only reachable by a writer bug, since LevelDB checksums cover random corruption, so it is not filed. **SPV headers: iterator errors and malformed values are silently skipped → filed (Low).**
7. **Re-activation:** the startup `ActivateBestChain` rolls back a failed committed tip (completing an interrupted invalidate). A fatal latch or a floor-bounded refusal makes startup fail. Holds.

Conclusion: closes except the filed gaps.

### C. Storage fault handling

Claim: any IO error, corruption, full disk or allocation failure during apply, revert, checkpoint, commit or recovery ends in either a full rollback or a halt, and never in a block-invalid verdict.

1. **Engine poisoning:** every LevelDB status error goes through `fault()`/`corrupt()` → poison → throw. `begin_reopen` refuses after a write fault on the same handle. `CoinState::ApplyPlaced/RevertPlaced/ApplyPlacedRecordForward` catch `StorageError` (→ IO_ERROR/CORRUPT) and any other `std::exception`/`...` (→ explicit `poison_io`). `Checkpoint` catches everything and returns non-OK.
2. **Mapping:**
   - `BlockCommit::Connect` wraps journal, marker, checkpoint and C5 in try → DB_WRITE_FAIL. The sink maps COINSTATE_ERR/DB_WRITE_FAIL/STATE_MISMATCH_POISONED → `RecoverCoinState()` (reopen from the durable checkpoint) → ENGINE_POISONED. `ConnectTip` maps ENGINE_POISONED → FATAL → `ConnectFromFork` `EmitFatalError` → latch + `RequestShutdown`.
   - Disconnect: every non-OK → ENGINE_POISONED (`restore_pre_bridge`), and `DisconnectTip` false → `EmitFatalError` in every caller (DisconnectToFork, InvalidateBlock, the startup rollback).
   - The oracle error code (-2) → COINSTATE_ERR, never VALUE_FAIL (ledger_abi.cpp:64-88).
   - Condemnation (REJECT_INVALID) for VALUE_FAIL, STATE_MISMATCH and COINSTATE_REJECTED is gated by the deep-check memo, and for BRIDGE_MISMATCH by the bridge-root self-check. The memo residual is acknowledged by the spec.
3. **Latch:** `ActivateBestChain`, `ConnectTip`, `DisconnectTip`, `InvalidateBlock`, `ReconsiderBlock`, `MarkHeaderFailedOnStructuralReject` and `SubmitBlock` refuse after a latch. Nothing clears it in production code (only `TestSetFatal`).
4. **Auxiliary stores:** history faults → degraded/retry; tx-location write failures are caught; aggregate read failure → re-source. A sticky LevelDB background error in BlockDB surfaces at the next journal write → DB_WRITE_FAIL → halt, never as a verdict.
5. **Gap:** a sibling path that does not authenticate its inputs: receipt-time `SubmitBlock` → `DeriveV9Transition` reads ancestor bodies without `payloadRoot` re-binding and condemns on mismatch, unlike `VerifyBlockRootsForAdmission` (TORN) and `DeriveCheckedEffects` (park) → filed (Low).
6. **Exceptional exits:** covered by the existing issue; not re-argued.

### D. Block index validity flags and invalidity marking

1. **Lattice:** `IdxRaiseTree` (header accept), `IdxRaiseFullyValid` (after COMMITTED only) and `make_entry` (row only, RAM restored) are the only validity writers. TRANSACTIONS/CHAIN are never stamped. FAILED_CHILD is never set by Specie, but it is honoured by `IdxFailed`.
2. **Polarity:** see C.2. BODY_MISMATCH parks (`m_reconstruct_failed`), ABORT_UNCOVERED withholds, admission non-MATCH skips, and the weak-subjectivity gate is a pure header-ancestry function of a chain parameter.
3. **Marks:** `InvalidBlockFound` and `InvalidateBlock` set RAM FAILED, then persist; a failed persist latches fatal before any tip move. Descendants are RAM-only and re-derived on reload. `ReconsiderBlock` clears and persists per block (row then mark) before re-admitting. A crash mid-reconsider can leave a partially reconsidered lineage (see Ambiguities).
4. **Floor/genesis:** `InvalidateBlock` refuses genesis and heights ≤ floor. `ReconsiderBlock` has no floor check, but reconsidering at or below the floor cannot move the tip below the floor (reorg refusal), so I did not pursue it.
5. **Gaps:** the Medium and Low issues above.

**Issues filed**:
- `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart` (Medium)
- `receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies` (Low)
- `btc-spv-header-reload-swallows-iterator-errors` (Low)
- `coin-state-recovery-classifies-behind-by-root-before-consulting-marker` (Info)
- `genesis-bootstrap-ignores-coin-state-checkpoint-failure` (Info)

**Unanchored findings**: none.

**Out-of-scope observations**:
- `WriteAnchorConflicts` silently truncates to 256 entries (block_db.cpp:459). This belongs to the anchoring batch.
- `RestorePersistedBtcSpvLocked` re-admits headers using the current wall clock (`now`). This belongs to the anchoring child "Replay under recorded acceptance conditions"; not pursued.
- `net_processing.cpp` uses `IsValid(BLOCK_VALID_TRANSACTIONS/CHAIN)` (lines 2271, 3874), which in Specie is satisfied only at SCRIPTS. This belongs to the shell-integration batch.

**Notes** (related, unlabeled):
- Fatal-latch serving leg: after `DB_WRITE_FAIL` following a successful checkpoint, `RecoverCoinState()` reopens the engine at the possibly-landed child checkpoint while the RAM tip is still the parent. RPC and light-client serving do not check `HadFatalError()`, so membership reads could answer from the child state until shutdown completes. This is transient and during shutdown; suggest including it in the shutdown-quiescence re-dispatch. Test to confirm: inject a `CommitConnect` failure after `engine_commit_post` and issue a membership RPC before shutdown.
- The parent "Startup ordering" safety for undecodable index rows depends on `RepairBodyStore` running before `RebuildBlockTreeFromSubstrate`. The rebuild itself would silently skip them.

**Items to add to enumeration lists**:
- **To `security-properties.md`**: under "Block index validity flags ...": "Failed-mark reachability — every durably failed or invalidated block is re-marked at restart regardless of whether its ancestors were ever connected, or the durable failed set is consulted at header acceptance." Under "Startup recovery ... / Coin-state roll": "Marker precedence — an existing pending-connect marker for tip+1 selects the ahead case before any root-based behind inference."
- **To `failure-modes.md`**: "Durable record unreachable at reload: a record is written durably but the reload path reaches it only through other records that are never persisted (failed mark under a row-less parent), so it is silently ignored." "Sibling derivation paths with different input authentication: one path re-binds ancestor bodies to their headers before judging, while another condemns without doing so." "Startup scan without an incompleteness signal (SPV headers): iterator errors end the scan silently."
- **To `code-locations.md`**: `node/src/chainstate/vendor/block_manager_adapter.hpp` (`m_dirty_blockindex` note: no header rows persisted); `node/src/storage/block_db.cpp::ReadBtcSpvHeaders`; `node/src/node/node_context.cpp::SubmitBlock` receipt-time `DeriveV9Transition`/`MarkHeaderFailedOnStructuralReject` branch.
- **To `spec-statements.md`**: CSM-STATE-MACHINE.md §1c "the verdict re-checks each maturity-window ancestor body's `payloadRoot` against its own header, so a present-but-wrong ancestor yields TORN/DEFER (our fault) and can never mis-condemn an honest child as LIE"; NODE-ORCHESTRATION.md §3 "Genesis carries no state, but its engine checkpoint MUST be written so the committed tip has a well-formed durable state".

**Missing from targets**: none needed beyond what is recorded (upstream Bitcoin Core for the shell diff is already in `missing.md`).

**Ambiguities / uncertainties**:
- The leaf "Fail-closed outcomes preserve recovery evidence" says markers are retained on refusal. The code and its test deliberately clear an *untrusted* marker (wrong height) on the fall-through LAST_RESORT, while retaining it on the two repair-failure LAST_RESORT paths. The user should decide whether the leaf or the design governs. Not filed.
- A crash mid-`ReconsiderBlock` (several persisted-failed rows in one lineage) restarts to a partially reconsidered set, a state between the pre- and post-event marks. Derived state stays consistent with whatever flags reload, and re-running reconsider converges. Not filed; it may deserve an Info issue if the user reads the "restart-reproducible" leaf strictly.
- Medium severity for the invalidation issue assumes operators invalidate hostile branches before they are adopted. If operator invalidation is only expected on already-connected blocks, Low is more appropriate.
- I did not verify that the ledger accepts re-creating a previously spent commitment (required for the Info recovery issue to be reachable).

## Coordinator notes (audit-execute, 2026-12-19)

- Ticked by readback label: A, B, C, D (the four top-level parents only). No children ticked; the children deferred above stay unticked.
- Per operator scope for this run, the "Items to add to enumeration lists" above were NOT applied to the list files; they are recorded here only as proposed additions.
- Auditor questions left open for the operator: (1) whether the leaf "Fail-closed outcomes preserve recovery evidence" or the code/test (which clears a wrong-height marker before refusing) governs; (2) whether the invalidation issue should be Medium or Low depending on expected operator use of `invalidateblock` on unconnected side branches.
- Missing from targets: nothing new.
