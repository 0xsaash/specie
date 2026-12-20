# Sub-property Audit Run: fault classes, auxiliary-store faults, fatal latch, validity flag lattice

**Batch**: `security-properties.md#storage-fault-handling/{fault-class-handling, auxiliary-store-faults-degrade-service-only, fatal-latch-and-halt-discipline}` and `security-properties.md#block-index-validity-flags-and-invalidity-marking/validity-flag-lattice`

**Items audited** (aviation-style readback):
- A (Fault class handling): the argument closes for halting. Every IO, corruption, full-disk and allocation fault raised in apply, revert, checkpoint, commit or recovery ends in a halt or refusal, never in a verdict or continuation, including the write paths with ignorable returns. Gap: the class-specific path for durable corruption ("refuse root, reindex") is not implemented. A deep-check corruption verdict is forgotten at exit, so a restart resumes on the torn store. Filed `detected-coin-state-tear-not-remembered-restart-resumes-on-torn-store` (Low).
- B (Auxiliary-store faults degrade service only): the argument closes. Faults in the history, aggregate, frontier, tx-location and light-serving stores degrade, retry or refuse serving. Consensus consumers either never read these stores or re-authenticate (the history root comes from the header-rebuilt RAM archive; aggregates are re-verified; coverage gaps withhold rather than condemn). No new issue.
- C (Fatal latch and halt discipline): partial. Nothing clears the latch (only test hooks). Every chain-mutation entry checks it. No shutdown path flushes RAM state. Gaps: RPC serving and the anchor/SPV durable writers never consult the latch. Filed `fatal-latch-not-consulted-by-anchor-spv-rpc-durable-writes` (Info). The serving leg and the shim header path are already filed. There is also an exit status of 0 after a runtime fatal (folded into the A issue).
- D (Validity flag lattice): partial. The ladder UNKNOWN→TREE→SCRIPTS holds, with SCRIPTS only at C5 or after COMMITTED and restored verbatim. TRANSACTIONS/CHAIN/FAILED_CHILD/HAVE_UNDO/OPT_WITNESS/STATUS_RESERVED are never written. Shell assertions on flags are unreachable in production or hold. Gap: because failed-child is collapsed into FAILED_VALID and only fork roots are persisted, a reconsider of one branch leaves sibling branches failed in RAM only, and restart un-fails them. Filed `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it` (Low).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Corruption verdicts are durable`: once the node has proved its durable state corrupt (deep-check failure, `LdbCorruptError`), that verdict survives the halt and gates the next start. Gap, filed (Low).
- Inside A: `Class preserved through re-poison`: `EnginePoisoned(Cause::Corrupt)` is reported as `IO_ERROR` by `StorageFaultStatus` (coin_state.cpp:430-432), and `validate_placed_undo` maps any `std::exception` (including `bad_alloc`) to `CORRUPT` (coin_state.cpp:545-548). Holds only because no commit-path consumer distinguishes the classes (all lead to `ENGINE_POISONED` → FATAL, or LAST_RESORT in recovery). Not filed; see the Notes.
- Inside A: `Ignorable-return write paths are followed by a halt`: the sink's `RecoverCoinState` ignores `Reopen()`'s result (sink:184-187), but every caller returns `ENGINE_POISONED`, so the outcome is FATAL. The genesis checkpoint return is ignored (already filed). `DirectoryCommit` in bridge `Persist` is ignored, but bridge.dat is re-bound at startup. Holds apart from the filed genesis case.
- Inside C: `Post-fatal process exit is distinguishable`: after a runtime fatal, `main` returns 0 (init.cpp:741-757). Gap, recorded in the A issue.
- Inside C: `Anchoring writers refuse after the latch`: gap, filed (Info).
- Inside D: `Inherited failure is reproducible`: every block that RAM holds failed either has a failed ancestor that is durable-reachable or its own durable F mark. Gap after a partial reconsider, filed (Low).

**Context loaded**:
- Docs: AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (head), SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; `security-properties.md` (main paragraph, scope, the two parent subtrees); `spec-statements.md` grep slices (csm-failed-valid-subtree, csm-valid-scripts-meaning, csm-scripts-persist-not-raised, csm-restart-scripts-level, code-storageerror-classes, §6a recovery statements, the connect table); prior run log `durable-ordering-recovery-storage-faults-validity-flags.md` and the headers of all 30 plausible issues (to avoid re-filing).
- Specs: `node/specs/CSM-STATE-MACHINE.md` §1, §1a, §1b, §4 table, §4a (disconnect, invalidate, reconsider), §5, §6; `NODE-ORCHESTRATION.md` §7.
- Code: `ledger/coin_state.cpp` (Impl, Apply/Revert/Forward/Checkpoint/Reopen/OpenDurableInto), `consensus/state_engine.hpp` (StorageError classes, LdbBackend poison/fault/bcommit/bopen), `consensus/indexed_engine_inc.hpp` (cheap vs deep check), `chainstate/block_commit.cpp` (Connect/Disconnect/marks), `chainstate/coin_state_commit_sink_graft.cpp` (PersistBridgeBestEffort, RecoverCoinState, self-checks, OnConnect, OnDisconnect, OnInvalidBlock, OnReconsiderBlock), `chainstate/state_recovery.cpp`, `chainstate/recovery.cpp`, `chainstate/chain_persistence_graft.cpp`, `chainstate/chainstate_manager.cpp` (Idx helpers, CheckBlockIndex, EmitFatalError, InvalidBlockFound, ConnectTip, InvalidateBlock, ReconsiderBlock, ReceivedBlockTransactions, Initialize), `chainstate/chain.h` (IsValid), `chainstate/vendor/vendored_chainstate.cpp` (test-only use confirmed), `chainstate/kernel_notifications.{hpp,cpp}`, `storage/block_db.cpp` (writes/reads), `bitcoin_shell/dbwrapper.{h,cpp}` (Read/HandleError), `node/node_context.cpp` (HadFatalError/EmitFatalError, Startup gate and tail, SubmitBlock, floor raise, anchor-conflict, FrontierRootOfAncestry, DriveHistoryOnce, AggproofVerdict, producer loop, ~NodeContext), `node/history_service.hpp`, `node/history_accumulator.hpp`, `node/history_worker.hpp`, `node/frontier_follower.cpp`, `node/init.cpp` (Shutdown, AppInitMain wiring, main), `p2p/shim/validation_shim.cpp`, `p2p/net_processing.cpp` (BlockRequestAllowed, IsValid uses), `rpc/node_rpc.cpp` submitanchor, `rpc/light_serve.cpp`.

## Argument summary

### A. Fault class handling

Claim (strongest reading). Each fault class takes its documented path:
- `LdbIoError` (transient): halt, then retry on restart.
- `LdbCorruptError` (durable): refuse the root and reindex from blocks.
- Allocation failure: fail closed.

This holds on every mutation path, including writes whose return value can be dropped, and no fault class is absorbed as success or as a verdict.

1. **Classification at the source.** Every LevelDB status in `LdbBackend` goes through `fault()`: `IsCorruption` gives poison(Corrupt) and throws `LdbCorruptError`; anything else gives poison(Io) and throws `LdbIoError` (state_engine.hpp:248-260). Deserializer canonical-form failures give `LdbCorruptError` (147-167, and `bget` re-poisons at 433-435). A `bcommit` write failure sets the sticky `write_fault`, so the same handle cannot `begin_reopen` (263-269, 474-478). This holds.
2. **Engine entry points.** `ApplyPlaced`, `RevertPlaced` and `ApplyPlacedRecordForward`:
   - catch `StorageError` and map it by class (`StorageFaultStatus`);
   - catch other `std::exception` / `...` (including `bad_alloc`) and map them to `IO_ERROR` after an explicit `poison_io`.

   The exception is `RevertPlaced`'s pre-validation, which maps `std::exception` to `CORRUPT` without poisoning. It is read-only, so no partial mutation is possible. `Checkpoint` catches everything and returns non-OK. For non-`StorageError` exceptions it does not poison, but every caller then discards the RAM engine (`RecoverCoinState` → `Reopen`) or refuses (recovery LAST_RESORT). The genesis caller ignores the result (already filed). This holds.
3. **Commit-path mapping.**
   - `BlockCommit::Connect` wraps C2/C4/C5 in try/catch → `DB_WRITE_FAIL`. A body-write null → `BODY_WRITE_FAIL`. Apply errors → `COINSTATE_ERR`. A revert failure after a mismatch → `STATE_MISMATCH_POISONED`.
   - `Disconnect`: journal read throw → `DB_READ_FAIL`; revert or checkpoint error → `COINSTATE_ERR`; tip flip → `DB_WRITE_FAIL`.
   - The sink maps every local-fault result to `ENGINE_POISONED`, reopening first where RAM may be ahead. The switch is exhaustive (no default; `-Wswitch`). `ConnectTip`/`DisconnectTip` → FATAL → `EmitFatalError` (latch plus `RequestShutdown`).
   - Allocation failures that escape *outside* these try blocks (e.g. `SetActiveTip`/`events.push_back` after `COMMITTED`) are covered by the filed `exception-escaping-connect-disconnect-swallowed-without-fatal-latch` (its location includes ConnectTip 809-814). Not re-filed.
4. **BlockDB reads.** `CDBWrapper::Read` throws on a database error and returns false on a deserialization error. So a malformed value reads as absent. Every runtime reader turns absence into a halt or a refusal:
   - `ReadJournal` → `JOURNAL_MISSING`;
   - `ReadTip` → `HasTipKey` → LAST_RESORT;
   - `ReadPendingConnect` absent in the ahead state → LAST_RESORT;
   - floor → `HasFinalityFloorKey` → refuse;
   - index rows: incomplete scan → refuse.

   Anchor conflicts are the exception (already filed). This holds.
5. **Ignorable-return writes.**
   - The sink's `m_state.Reopen()` result is ignored, but every call is followed by `return ENGINE_POISONED` → FATAL.
   - `PersistBridgeBestEffort` is log-only and re-bound at startup.
   - `PersistTxLocations` catches everything (auxiliary).
   - `[[nodiscard]]` floor/anchor/SPV writes: the floor is checked; anchor and SPV are already filed as log-only.
   - The genesis `Checkpoint()` result is ignored (filed).
   - `TestPersistFailedNoDisconnect` discards `OnInvalidBlock`, but it is test-only.

   This holds apart from the filed cases.
6. **Gap: the class distinction is never acted on.** No commit-path consumer distinguishes `CORRUPT` from `IO_ERROR`. Both halt, and after a `ProjectPlacedStateRoot` both reopen (filed). The documented corrupt path ("refuse the root and reindex") exists only as a log message. When the corruption is detected by the deep self-check (the only runtime detector for checksum-preserving tears), the verdict is kept in RAM only. The process exits with status 0 (init.cpp:757). The next start classifies the store `IN_SYNC` and runs only the cheap check, which cannot see `BadNodeHash`/`TreeLeafMismatch`/`MapTreeMismatch`/`MapCountMismatch`/`LiveSlotMarkedEmpty`, and it resumes serving and mining on the store it had declared torn. Filed `detected-coin-state-tear-not-remembered-restart-resumes-on-torn-store` (Low). This is distinct from the opt-in-deep-audit issue: that issue's "unclean shutdown" fix does not cover a fatal halt, which is a clean shutdown.

   Confirmation test: plant a well-formed wrong internal node, trigger the deep check through a peer block, then restart without `-checkstatedb` and observe `[cheap]` success.

Conclusion: no fault class continues on partly applied state, but the durable-corruption class degrades to halt-and-retry rather than refuse-and-reindex.

### B. Auxiliary-store faults degrade service only

Claim: faults in the history, aggregate, frontier, tx-location and light-serving stores result only in degraded serving, retry or re-sourcing. They never alter coin state, bridge, block-index flags, tip or floor, and never feed a verdict.

1. **History.** `HistoryService::RunDriveLocked` turns any exception into `m_degraded` plus a retry. `HistoryWorker::Loop` catches `...` → RecoveryFault, which triggers a cooldown. Serving (`ServeProof*`, `RootAtCount`) refuses while degraded or not ready. The served root is `AuthenticatedRootAt`, which is computed from the RAM archive rebuilt from the header ancestry (`RebuildFromHeaders`). The store is only a persistence cache checked by `StoredPrefixMatches`. The consensus-adjacent consumer `FrontierRootOfAncestry` (anchor verification → floor) binds the archive's leaf at H to the target block hash and otherwise recomputes from headers. A history store fault therefore cannot change an anchor verdict, only force the recompute path. This holds.
2. **Aggregates.** `AggproofVerdict`:
   - a store read failure is treated as absent (`continue`) → uncovered → `ABORT_UNCOVERED` (withhold);
   - a verification failure erases the stored aggregate (`EraseProvablyBadAggregateAt`) and withholds.

   Neither path marks the block FAILED. Connected blocks keep `m_coverage_latched`, so a fault cannot retreat the tip. The producer loop catches all exceptions and backs off. Store writes check their `bool` result. This holds. Coverage withholding means a local aggregate-store fault can delay a tip advance. The spec defines that as availability, not a verdict (CSM invariant 7; PROOF-HANDLING "coverage-dependent fork choice").
3. **Frontier follower / producer trailing.** `DriveGuarded` catches → `m_unavailable` (stops serving). A trailing `Checkpoint` failure stalls. Neither touches the live engine (isolation parent, already argued). This holds.
4. **Tx-location index.** Write/erase exceptions are caught and logged. The reader is the RPC-only `GetConfirmedTx`, which re-checks the active chain. No consensus reader exists (grep: only `node_rpc.cpp:697`). The stale-record problem is filed separately. This holds.
5. **Light serving.** `light_serve.cpp` catches → HTTP 400 and forwards to the RPC handlers. It is read-only. This holds.

Conclusion: closes. No new issue.

### C. Fatal latch and halt discipline

Claim: after the latch:
- (i) no thread, RPC, peer path or startup step mutates or serves state;
- (ii) nothing clears the latch;
- (iii) RAM state ahead of disk is not persisted during shutdown.

1. **Latch wiring.** `NodeContext::EmitFatalError` sets the chainstate latch and calls `KernelNotifications::fatalError` (flag plus `RequestShutdown`). `ChainstateManager::EmitFatalError` latches and notifies through `m_notifications`, which is set at Startup:837 before the first startup activation. Bare `LatchFatalError()` calls (InvalidBlockFound, InvalidateBlock, ReconsiderBlock persist failures) always come after the sink's `EmitFatalError` through `m_fatal`, so shutdown is requested. This holds.
2. **(ii) Never cleared.** The only clearing calls are `KernelNotifications::TestSetFatal` and `NodeContext::SetFatalForTest`, with no production caller (grep). The chainstate latch has no clear. This holds.
3. **(i) Chain mutation.** `ActivateBestChain`, `ConnectTip`, `DisconnectTip`, `InvalidateBlock`, `ReconsiderBlock`, `MarkHeaderFailedOnStructuralReject`, `SubmitBlock` (two checks, both under `cs_main`), `GenerateBlock`, `ConnectAssembledBlock`, `GetBlockTemplate` and `AssembleTemplateBlockBytesWithReleases` all check the latch. P2P blocks go through `SubmitBlock`. P2P activation goes through `NodeContext::ActivateBestChain` → CSM (checked). Shim `ProcessNewBlockHeaders` bypasses the latch (filed, Info). Startup refuses on a latched fatal after re-activation (842-849); the network-expiry exception is a deliberate halt-at-tip.
4. **(i) Gaps.**
   - No RPC handler checks the latch, so serving continues until RPC stops. The coin-state-ahead case is filed (Info).
   - The disconnect mirror is not filed separately: a `DB_WRITE_FAIL` at `CommitTip` after the checkpoint leaves the RAM engine and the checkpoint at the parent while the tip is the child, and `getcoin` and mempool liveness answer from the parent state until shutdown. It is the same "served before halt" root cause. See the Notes.
   - The anchoring writers (`RaiseFinalityFloorLocked`, `RecordAnchorConflict*`, `ClearAnchorConflict`, `SubmitBtcHeaders`) make durable writes after the latch, and the floor raise does not check `IdxFailed` on the pinned block. Filed `fatal-latch-not-consulted-by-anchor-spv-rpc-durable-writes` (Info).
   - Background writers (history worker, frontier follower, producer and aggregate store) keep writing auxiliary, re-authenticated state until stopped. These writes are derived from the committed chain, so they are not a violation of B, but they do break the letter of C.
5. **(iii) No shutdown persistence.** `Shutdown()` stops RPC → producer → P2P, then `node.reset()`. `~NodeContext` only stops release admission, the history worker and the producer. No member destructor writes (`~BlockDB`, `~HistoryStore`, `~FrontierFollower`, `~CoinState` are defaulted). The bridge is persisted only after a committed connect or disconnect. No coin-state checkpoint is written at shutdown. This holds.
6. **Exit status.** After a runtime fatal, `main` returns 0. Supervisors cannot tell a fatal from a clean stop. This is recorded in the A issue.

Conclusion: (ii) and (iii) hold. (i) holds for chain mutation and fails for RPC serving and for the anchoring writers.

### D. Validity flag lattice

Claim: the ladder is exactly UNKNOWN→TREE→SCRIPTS. SCRIPTS means connected at least once and is persisted only at C5. Reserved levels (TRANSACTIONS, CHAIN), FAILED_CHILD, HAVE_UNDO, OPT_WITNESS and STATUS_RESERVED are never stamped. FAILED_VALID covers the condemned block and every descendant, both in RAM and across restart. No flag combination that a shell assertion or shell decision assumes impossible can arise.

1. **Writers** (grep of every `nStatus` write in `node/src`):
   - `IdxRaiseTree` (AcceptBlockHeader, genesis Initialize);
   - `IdxRaiseFullyValid` (ConnectTip after `COMMITTED` only);
   - `make_entry`, which stamps SCRIPTS only into the encoded C5 row, then restores RAM and adds HAVE_DATA after a durable body;
   - SubmitBlock HAVE_DATA, only after `WriteBody` returns a non-null (fsynced) position;
   - `IdxMarkFailed` and the InvalidBlockFound descendant loop (FAILED_VALID);
   - ReconsiderBlock clearing FAILED_VALID|FAILED_CHILD;
   - rebuild and ReloadFailedBlocks, which restore the persisted status verbatim (plus inherited FAILED_VALID).

   No code writes TRANSACTIONS, CHAIN, FAILED_CHILD, HAVE_UNDO, OPT_WITNESS or STATUS_RESERVED. This holds.
2. **SCRIPTS meaning.** It is reached only through C5 (row) or after the sink returns COMMITTED (RAM). Recovery never raises status, and reconsider rows encode the RAM status, so a never-connected block stays at TREE. This holds (`recovery_keeps_a_reconsidered_never_connected_block_below_scripts`).
3. **HAVE_DATA ⇒ nTx>0** (asserted by `CheckBlockIndex`). In SubmitBlock HAVE_DATA and `ReceivedBlockTransactions` are set under one `cs_main` hold with no early return in between (2944-2964). Self-mined paths call `ReceivedBlockTransactions`. Rows encode nTx. `RepairBodyStore` counts every HAVE_DATA row (including reconsider and failed rows) as committed, so their bodies are never truncated. This holds.
4. **Shell decisions on flags.**
   - `BlockRequestAllowed` uses `IsValid(SCRIPTS)` for off-chain serving and gives the correct meaning.
   - The net_processing `IsValid(TRANSACTIONS/CHAIN)` uses (2271, 3874) are satisfied only at SCRIPTS. Upstream meant "body checked", so these change compact-block choice and in-flight removal. That is liveness only (noted by the earlier run).
   - The `HaveNumChainTxs && !IsValid(SCRIPTS) && IsValid(TREE)` trigger (1818) only re-runs activation.
   - The vendored `FindMostWorkChain` with its `HaveNumChainTxs` assert is compiled but used only by `csm_vendor_differential_tests`.
   - `IsValid` checks only FAILED_VALID. That is safe because FAILED_CHILD is never written.
   - `CumulativeCountIsConsistent` / `ArrivingCountIsUnsetOrCorrect` (production asserts): the rebuild derives `m_chain_tx_count` consistently.

   This holds.
5. **Failed-subtree propagation.** In RAM, every indexed descendant gets FAILED_VALID at condemnation. Later headers are refused by the `IdxFailed` parent gate. At restart descendants are re-derived from the persisted fork root. **Gap:** inherited failure is indistinguishable from intrinsic failure, and only fork roots are durable. `ReconsiderBlock(X)` clears X's subtree and failed ancestors but leaves sibling subtrees under a cleared ancestor failed in RAM, while restart re-derives them as not failed. RAM and restart then disagree, and the tip can switch on restart. Filed `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it` (Low). Confirmation test: two branches under A, invalidate A, reconsider the lighter branch's leaf, restart, and observe the heavier branch unfailed and adopted.
6. **Genesis.** Genesis stays at TREE, without HAVE_DATA, with nTx=1. It is never connected. The shell treats it as on-chain (`BlockRequestAllowed` checks active-chain membership first). This holds. The `CheckBlockIndex` vacuity this causes is already filed.

Conclusion: the lattice holds except the restart reproducibility of inherited failure (filed).

**Issues filed**:
- `audits/state-consistency/issues/plausible/detected-coin-state-tear-not-remembered-restart-resumes-on-torn-store.md` (Low)
- `audits/state-consistency/issues/plausible/reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it.md` (Low)
- `audits/state-consistency/issues/plausible/fatal-latch-not-consulted-by-anchor-spv-rpc-durable-writes.md` (Info)

**Unanchored findings**: none.

**Out-of-scope observations**:
- `CoinState::Contains` and `Prove` propagate `EnginePoisoned` to the RPC layer as exceptions, which become RPC errors. This is liveness only.
- After a fatal latch, the history worker and producer keep running until `~NodeContext`. Their writes are auxiliary (see C.4). This is liveness and resource use.

**Notes** (related, unlabeled):
- Disconnect mirror of the filed `db-write-fail-after-coin-checkpoint-...-served-before-halt`. `BlockCommit::Disconnect` → `CommitTip` throws after `Checkpoint` succeeded → `DB_WRITE_FAIL` → `OnDisconnect` returns `ENGINE_POISONED` without `RecoverCoinState`. The RAM engine (at the parent) equals the checkpoint, which matches CSM §4a "halt after recovering durable state to its last checkpoint". But the RAM tip is still the child, so served coin state is one block behind the tip until shutdown. A validator of the filed issue should treat this as a sibling.
- `StorageFaultStatus` reports `EnginePoisoned(Cause::Corrupt)` as `IO_ERROR`, and `RevertPlaced` pre-validation maps `bad_alloc` to `CORRUPT`. Harmless today because no consumer distinguishes the classes. It becomes load-bearing if the A issue's fix keys a corruption marker on `CORRUPT`. The fix should key on `LdbCorruptError`/`Cause::Corrupt` and the deep-check verdict, not on the mapped status.
- The parent "Operator marks durable and restart-reproducible" (unlabeled here) is also affected by the D issue.

**Items to add to enumeration lists** (proposed only; not applied):
- **To `security-properties.md`**:
  - under Storage fault handling / Fault class handling: "Corruption verdicts are durable — a corruption verdict (deep-check failure or `LdbCorruptError`) is recorded durably before the halt and gates the next startup until the store is rebuilt"; and "A fatal halt is distinguishable from a clean stop (non-zero exit status, durable record)".
  - under Fatal latch: "Anchoring writers refuse after the latch — floor raise, anchor-conflict record/clear and SPV header persist refuse once the fatal latch is set".
  - under Validity flag lattice: "Inherited failure is restart-reproducible — every block RAM holds as failed has either its own durable failed mark or a durably failed ancestor, before and after reconsider".
- **To `failure-modes.md`**:
  - "Detection verdict kept only in RAM: a check proves the durable state corrupt, the node halts cleanly, and the next start runs a weaker check that passes";
  - "Collapsed status bits: merging an inherited flag (FAILED_CHILD) into an intrinsic one (FAILED_VALID) while persisting only roots makes a partial clear (reconsider of one branch) unreproducible at restart";
  - "Irreversible durable writes (finality floor) gated on RAM views that the fatal latch has declared untrustworthy".
- **To `code-locations.md`**:
  - `node/src/node/init.cpp` main (exit status after fatal, lines 741-757) and `Shutdown()` (300-312);
  - `node/src/chainstate/kernel_notifications.{hpp,cpp}` (latch and test clear);
  - `node/src/node/history_service.hpp::RunDriveLocked/RootAtCount`;
  - `node/src/node/node_context.cpp::RaiseFinalityFloorLocked` (no latch or IdxFailed check).
- **To `spec-statements.md`**:
  - `state_engine.hpp:40-47` class comments are already extracted as `#code-storageerror-classes`; add NODE-ORCHESTRATION §7 "The node halts rather than continue on damaged state";
  - CSM §4a reconsider "un-fails the whole failed lineage, matching upstream's `ResetBlockFailureFlags`";
  - CSM §4a disconnect "`DisconnectTip` returning failure MUST raise a fatal error and halt after recovering durable state to its last checkpoint".

**Missing from targets**: none new (upstream Bitcoin Core for diffing `ResetBlockFailureFlags` persistence semantics is already in `missing.md`).

**Ambiguities / uncertainties**:
- D issue: the spec says reconsider matches upstream. Upstream keeps sibling branches failed and persists them (dirty block index), so the non-conforming half is probably the restart re-derivation, but the intended semantics should be confirmed with the user.
- A issue severity assumes an operator or supervisor restarts after a fatal without resyncing. Exit status 0 makes `Restart=on-failure` *not* restart, so automated restart needs `Restart=always` or a manual restart.
- C (i) wording "no ... RPC ... serves state" is stricter than the spec, which says only "halts rather than continue on damaged state". I took the property's wording.
