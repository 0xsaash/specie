# Sub-property Audit Run: startup reconciliation, recovery discipline, fault poisoning, faults-are-never-verdicts

**Batch**: `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/{per-store-reconciliation-at-startup, recovery-procedure-discipline}` + `security-properties.md#storage-fault-handling/{fault-propagation-and-engine-poisoning, faults-are-never-verdicts}`

**Items audited** (aviation-style readback):
- A (Per-store reconciliation at startup — each durable store and RAM structure is brought to the committed tip, rebuilt from the chain, or refused): the composition argument closes for the default startup order. Every store the recovery inventory lists has a reconcile, rebuild or refuse step wired in `NodeContext::Startup` or immediately after it (the producer is reconciled in `BuildProducerEnv`, called from init). The gaps are at child level. One is already filed (tip body framed but not payloadRoot-bound; root-based position ambiguity; tx-location index never rebuilt). Two are new and Info (the anchor-conflict record, filed under B's child; producer trailing `FailedOpen` ignored, observation only).
- B (Recovery procedure discipline — recovery runs in the required order, converges when interrupted and re-run, and refuses stores it cannot trust): the order and refusal parts close. Convergence holds for root and position, but two gaps were filed as Info: an interrupted repair re-runs as IN_SYNC and skips the mandated deep check, and the catch-all LAST_RESORT erases the marker. A third Info, on the fresh-versus-lost child, was filed for the anchor-conflict record.
- C (Fault propagation and engine poisoning — a fault partway through apply, revert, checkpoint or recovery poisons the affected engine so every later call fails, and the node halts or rolls back rather than continuing): closes on the connect, disconnect, checkpoint and recovery paths, modulo the already-filed exception-escape and Reopen-ahead issues. Gap filed (Info): the template/mint projection on the live engine absorbs apply and revert faults (including CORRUPT and a broken revert) via `Reopen` with no latch and no memo reset.
- D (Faults are never verdicts — a local fault is never mapped to a block-invalid verdict, and every result-to-status mapping is exhaustive so no fault class falls through as success or invalid): closes for the connect, disconnect, checkpoint and recovery mappings. Every switch is exhaustive under `-Werror=switch` and falls through to POISONED or FATAL, never to INVALID. The residual verdict-on-fault channels are already filed (receipt-time ancestor bodies; the memoized self-check) plus the new projection-memo interaction (filed under C, cross-referenced to D).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified** (none new to add as checkboxes; the tree already has the right children for A and B. These are the C and D sub-leaves I argued individually):
- Inside C: *coin-state engine poisoning is sticky inside one handle* — closes (`LdbBackend::fault/corrupt/poison`, `write_fault`, `CoinState::ApplyPlaced/RevertPlaced/ApplyPlacedRecordForward` catch-all poison).
- Inside C: *every fault-absorbing path that re-opens the engine also latches fatal or resets the soundness memo* — **gap** (projection path; filed).
- Inside C: *bridge engine unwinds on any non-OK, and a failure to unwind terminates* — closes (`BridgeUnwindGuard`, `restore_pre_bridge`; a throw in the guard destructor calls `std::terminate`).
- Inside C: *recovery-time faults refuse startup* — closes (`RecoverCoinState` catch → LAST_RESORT; uncaught `dbwrapper_error` escapes `Startup` → `InitError`).
- Inside D: *ABI result-code spaces keep local faults negative and verdicts positive* — closes for the ledger value gate (`-1/-2` → COINSTATE_ERR) and the release accept screen (`-1/-2/-3/-100` → VerifierUnavailable → poison; positive → BadReleaseProof, after the node pre-screens block-supplied words for canonicity). Hint: the ledger ABI's `-1` returns encode block-intrinsic malformations (version > 0xFF, mint_selector ≥ P) as local faults. They are unreachable today because the body decoder rejects both first.
- Inside D: *payload-outcome mapping never condemns* — closes (`LocalIoFault` → POISONED, `Mismatch/Unavailable` → park).

**Context loaded**:
- Specs: `node/specs/RESTART-RECOVERY.md`, `DURABLE-WRITE-ORDERING.md`, `NODE-ORCHESTRATION.md` (§§1-8), `CSM-STATE-MACHINE.md` §§3, 4, 6, 6a, 7.
- Code:
  - `node/src/node/node_context.cpp`: `Startup`, `RebuildBridgeFromChain`, `BuildProducerEnv`, `DriveHistoryOnce`, `DriveFrontier`, `SubmitBlock`, `DeriveV9Transition`, `ComputeRingTransition`, `GetBlockBody`, `DeriveCheckedEffects`, `VerifyBlockRootsForAdmission`, `ReconstructConnectPayload`, `VerifyPendingPayload`, `RequiredBaseFee`, `ProjectPlacedStateRoot`, `RecordAnchorConflict`/`Clear…`, `EmitFatalError`.
  - Recovery and index: `chainstate/state_recovery.cpp`, `recovery.cpp`, `chain_persistence_graft.cpp`.
  - Commit path: `block_commit.{hpp,cpp}`, `coin_state_commit_sink_graft.cpp`, `chainstate_manager.cpp` (`ActivateBestChain`, `ConnectTip`, `DisconnectTip`, `ConnectFromFork`, `InvalidBlockFound`, `SeedCandidatesAfterRecovery`), `kernel_notifications.cpp`, `payload_outcome.h`.
  - Bridge: `bridge_state.cpp` (`LoadBound`, `Decode`, `ApplyBlock` release mapping, `HasCompleteRegWords`).
  - Storage and engine: `body_store.cpp` (`RepairTail`), `storage/block_db.{hpp,cpp}`, `ledger/coin_state.cpp`, `ledger/i_coin_state.hpp`, `ledger/ledger_abi.cpp`, `consensus/state_engine.hpp` (poison machinery), `consensus/indexed_engine_inc.hpp` (`reopen`, `commit`, `apply_block_placed`, `create_at_placed`).
  - Trailing instances and history: `node/frontier_follower.cpp`, `node/frontier_state.hpp` (ctor, `CanServe`), `node/producer_pointer.hpp`, `node/producer_trailing.hpp` (grep), `node/history_service.hpp`.
  - Fold and init: `consensus/fold/release_verifier{.hpp,_fold.cpp}`, `prover/fold/specie-fold/src/abi.rs` (`specie_accept_batch_release_stateless`), `screen.rs` codes, `node/init.cpp` (Startup/RPC order), `bitcoin_shell/dbwrapper.{h,cpp}` (`Read` semantics).
  - Test: `test/integration/crash_matrix_test.cpp` double-fault cases.
- Failure modes: the "Startup recovery accepts or produces a state that is not replay-equivalent" subtree, the "StorageError contract violated" subtree, the cross-store crash window, log-only write failure, and corrupt-record-read-as-absent.
- Prior issues: read as research to avoid duplicates (26 files in `issues/plausible/`).

## Argument summary

### A — Per-store reconciliation at startup (internal node; composition judged)

Claim, strongest reading. After any crash, before the node serves or connects, each derived store listed in RESTART-RECOVERY.md (plus the trailing instances and the RAM sets) ends in one of three states: equal to the replay value at the committed tip pointer `P`, rebuilt from the chain, or startup refused. This must hold in the default configuration.

Linearization anchor: `P` (BlockDB key `P`, written only in the synced `CommitConnect`/`CommitTip` batches). Everything below is tied back to `P`.

| Store | Step in default startup (`node_context.cpp`) | Anchored to | Verdict |
|---|---|---|---|
| Body store | `BodyStore` ctor refuses on enumeration error (422); `RepairBodyStore` (502) refuses on incomplete or undecodable index scan, or on committed file > cursor; `RepairTail` refuses on committed positions with a missing file; tip body re-read (650-659) | committed index rows | closes; tip body is frame-checked only (filed: `receipt-time-root-check…` recommendation) |
| BlockDB format | `CheckFormatVersion` switch, exhaustive, every non-Ok refuses (440-471) | marker key | closes |
| Coin state | `FailedOpen` refuse (509) → `RecoverCoinState` (516): IN_SYNC by root; else pre-replay deep check; behind (parent root) → forward journal, root must equal `P.root`; ahead (marker `P.h+1`) → revert journal, root must equal `P.root`; else LAST_RESORT → refuse; then cheap or deep `CheckConsistency` (523-547) | `P.root`, later bound to the tip index row's `stateRoot` in `RebuildBlockTreeFromSubstrate` | closes for root; position by root (filed: `coin-state-recovery-classifies-behind-by-root…`); deep check skipped on re-run (filed now) |
| Block index | `RebuildBlockTreeFromSubstrate` (621): incomplete scan → refuse; rows bound to key; reachable from genesis; descendants of FAILED re-marked; tip row must match `P.height` and `P.root` | `P` | closes for tip and main chain; mis-keyed or unreachable off-main rows are silently skipped (child-level; undecodable rows were already refused by `RepairBodyStore`) |
| Failed marks | carried in index rows (`MarkFailedAtomic` writes both); `ReloadFailedBlocks` warns on an incomplete F scan and its return is ignored | index rows | closes (marks are redundant with rows; the reload is effectively dead code) |
| Journals / marker | consumed by `RecoverCoinState`; cleared on success | `P` | closes (marker erasure on refusal filed now) |
| Finality floor | malformed + key present → refuse; identity must match the recovered chain (667-696) | active chain | closes |
| Anchor conflicts | `ReadAnchorConflicts` false → silently empty (697-706) | none | **gap** (filed now, Info) |
| SPV headers | `RestorePersistedBtcSpvLocked` | — | filed previously (`btc-spv-header-reload-swallows…`) |
| Bridge | `LoadBound` in ctor (magic, version, root vs embedded, reg-word completeness, chain-id = H(params)); `Startup` 802-835 checks height, hash, `BridgeRoot(bd_tip)` vs `tip->bridgeRoot`, complete reg words, else `RebuildBridgeFromChain`, else refuse | tip header `bridgeRoot` | closes |
| Aggregate cursor | 782-800: walk ≤ 256 from tip, adopt only `VerifyAggregateForAncestor == 0` | header-derived inputs | closes for the cursor (stored-aggregate issues filed previously) |
| Frontier follower | ctor checks `FailedOpen` → unavailable; `DriveFrontier` after activation; RPC starts only after `Startup` (init.cpp 538 vs 599) | header roots at height | closes; note `CanServe()` is true before the first `EnsureReconciled` (defence-in-depth only, since nothing can call it before `DriveFrontier`) |
| History archive | worker started at 615 but idle until `NotifyHistory`; `HistoryService` serves nothing until `m_has_tip`; `Recover` authenticates against ancestry | header ancestry | closes |
| Producer trailing | `BuildProducerEnv` (init.cpp after Startup): probe `(pointer height, header root)` → resume or wipe and rebuild | header root at height | closes for root; `FailedOpen` is not consulted (sibling divergence from the frontier). Two consequences: (a) a poisoned trailing engine makes `Root()` throw out of init (liveness); (b) a torn-metadata store with a matching root is reused with an unrecovered allocator. Off-root only, and the producer never reads the allocator; **observation, not filed** |
| Tx-location index | read on demand with an active-chain check | — | filed previously (`tx-location-index-first-write-wins…`) |
| RAM sets | `SeedCandidatesAfterRecovery` rebuilds candidates and best header from the tree and latches coverage for the recovered active chain only; side-band sets, pending payloads, session cache, mempool and pre-index rejects start empty; startup `ActivateBestChain` rolls back a FAILED tip (floor-checked) and re-selects; `UpdateForReorg` runs on a tip change | — | closes |

Composition: the order is coin state → body repair (actually body repair first, then coin state; both run before anything reads bodies) → index → floor → sink wiring → aggregate cursor → bridge → activation → frontier and history → release admission. Each consumer runs after the store it reads has been reconciled. Activation runs after the bridge reconcile, so the failed-tip rollback's disconnects rewind a bridge already bound to `P`, through `RebuildBridgeTo` since the RAM snapshot cache is empty. A closes at the parent level. Its residual gaps are child-level and filed (or noted for the producer).

### B — Recovery procedure discipline (internal node; composition judged)

1. **Order** (NODE-ORCHESTRATION §2 steps 1-10) matches the code. Step 2 (engine) at 473, step 3 (commit and sink) at 474-500, step 4 (body repair) at 502, step 5 at 516, step 6 at 523-547 (skipped on FRESH, as specified), step 7 at 549, step 9 at 619-663, step 10 at 781. The genesis branch writes the checkpoint before `CommitConnect` (return value ignored: filed previously). The history worker thread starts before step 9 but cannot act until `NotifyHistory`, and the RPC server starts after `Startup`. **Closes.**
2. **Refusal of untrusted stores.** Every refusal path returns `false` from `Startup` before any serving step. Exceptions from BlockDB reads and writes inside `RecoverCoinState`/`Startup` propagate to `AppInitMain` → `InitError`, which also fails closed. Unversioned stores: the coin-state store has no marker (filed previously). The frontier and producer stores have no marker either; they rely on root probes, which is fine because they are rebuildable. **Closes**, apart from the anchor-conflict sibling divergence (filed).
3. **Convergence when interrupted and re-run.**
   - Body repair: re-running finds the same or a shorter torn tail; idempotent.
   - Coin-state repair: a crash after the repair checkpoint gives the same root on the re-run (IN_SYNC) and the marker is cleared. Root and position converge (`crash_matrix_test` `RunDoubleFault`/`RunDoubleFaultBehind`). **But** the re-run's result loses the "a repair happened" fact, so §6a's mandatory post-repair deep check never runs. **Gap → filed** (`interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check`).
   - Bridge rebuild: temp-then-rename, re-checked on the next start; converges.
   - Failed-tip rollback: each disconnect commits its own tip move, and a re-run continues from the new tip; converges.
   - Genesis bootstrap: a crash between checkpoint and `CommitConnect` re-classifies as FRESH; converges.
4. **Evidence retention on refusal.** The three explicit LAST_RESORT returns keep the marker. The catch-all erases it. **Gap → filed** (`last-resort-recovery-clears-pending-connect-marker`).
5. **Fresh versus lost.**
   - FRESH requires no tip key, no index entry (iterator errors count as "entries"), and a genesis coin root. The BlockDB stamp runs before this. The body store refuses on enumeration error.
   - Residual (noted, not filed): FRESH does not consult whether the coin store has metadata, nor the other stores. A lost `blockdb` beside a populated pre-maturity `coinstate` is re-bootstrapped. That is state-equivalent today, because no allocation happens before maturity; the other stores rebuild.
   - The anchor-conflict reader conflates malformed with absent (filed).
6. **Operator repair procedures.** The 20 reset messages name `{coinstate,blockdb,blocks,bridge,frontierstate}` (two also name `aggregates`). None name `history` or `producerstate`. I checked each omitted store's startup path: the history archive is re-authenticated and rebuilt, the producer state is probed and wiped, and aggregates are keyed by hash and verified on adoption. A partially reset datadir therefore reconciles. Deleting `blockdb` also discards the floor, conflicts and SPV headers, which the anchor-conflict runbook explicitly intends ("The finality floor then rebuilds correctly on the right history"). **Closes; not filed.** The inconsistency between messages is recorded under out-of-scope observations.

### C — Fault propagation and engine poisoning (leaf)

Claim. For each of apply, revert, checkpoint and recovery on the coin-state engine (and the bridge engine), a fault raised partway through leaves the affected engine unusable, or reloaded to its last checkpoint, and the node then halts or rolls back. It never continues on partly applied state.

Positive argument:
1. **Poison at the source.** `LdbBackend::fault()` and `corrupt()` poison the backend before throwing. `bget` deserialization errors poison. `bcommit` failures set `write_fault`, which blocks in-handle reopen. Every entry point calls `check_poison()` through `Store::guard()`.
2. **Poison at the wrapper.** `CoinState::ApplyPlaced/RevertPlaced/ApplyPlacedRecordForward` catch `StorageError`, where the backend is already poisoned, and map it to IO_ERROR or CORRUPT. Any other `std::exception` or `...` calls `poison_io`. `apply_block_placed` rolls back internally on a consensus reject. `Checkpoint` maps every throw to a non-OK status.
3. **Mapping to halt.** In `BlockCommit::Connect`:
   - `ApplyPlaced` non-OK → COINSTATE_ERR;
   - revert failure after mismatch → STATE_MISMATCH_POISONED;
   - checkpoint non-OK → COINSTATE_ERR;
   - durable-write throw → DB_WRITE_FAIL.
   The sink maps each of these to `RecoverCoinState()` (reopen to checkpoint, memo reset) + `ENGINE_POISONED`; `ConnectTip` maps that to `FATAL`; `ConnectFromFork` calls `EmitFatalError`, which runs `LatchFatalError` and `KernelNotifications::fatalError` → `RequestShutdown`. Disconnect is symmetric: `DisconnectTip` returns false and every caller (`DisconnectToFork`, failed-tip rollback) calls `EmitFatalError`. `HadFatalError()` gates `ActivateBestChain`, `ConnectTip`, `DisconnectTip`, `ProcessNewBlockHeader`, `MarkHeaderFailedOnStructuralReject` and `SubmitBlock`.
4. **Bridge.** `BridgeUnwindGuard` reverts on every non-OK return of `Connect`. `OnDisconnect` restores the pre-disconnect blob on failure. A throw from the guard's revert during a normal return calls `std::terminate`, which is fail-closed.
5. **Recovery.** `RecoverCoinState` maps a deep-check throw, a replay failure or a checkpoint failure to LAST_RESORT, which refuses startup. Uncaught BlockDB exceptions fail init.

Failure-mode cross-check:
- "Exception class not covered": covered at the `CoinState` layer. Outside that layer, filed previously (`exception-escaping-connect-disconnect…`).
- "Poisoning not sticky / reopen after an indeterminate write": the sink's `RecoverCoinState` after DB_WRITE_FAIL, or after a COINSTATE_ERR from `Checkpoint`, reopens a possibly-ahead checkpoint. That is filed previously (`db-write-fail-after-coin-checkpoint-reopens…`); the Checkpoint-failure variant is the same root cause and was not refiled.
- **New gap:** `ProjectPlacedStateRoot` applies to the live engine and, on IO_ERROR/CORRUPT or on a failed or mismatched revert, calls `Reopen()` and continues with no latch. On the commit path the same evidence ("revert cannot fail unless the engine is broken"; LdbCorruptError is "durable … reindex") halts. The sink's soundness memo is also not reset, which links the gap to D. **Filed** (`template-projection-absorbs-coin-state-faults-via-reopen-without-latch`, Info).

Confirming tests or injections: `CoinState::TestFailNextApplyWithBadAlloc` on the projection path, asserting `HadFatalError()`; a `leveldb::Env` returning `Corruption` for one node key during `AssembleTemplateBlockBytes`.

### D — Faults are never verdicts (leaf)

Claim. Along every path from a local fault to a block-status decision (connect, disconnect, checkpoint, recovery, and the receipt-time checks that durably mark failed), local faults reach SYSTEM_ERROR, POISONED, FATAL or park, never INVALID or FAILED_VALID. Every mapping is exhaustive with a non-verdict fall-through.

Mappings enumerated:
1. `PayloadOutcome` → sink: LocalIoFault → POISONED; Mismatch/Unavailable → BODY_MISMATCH (park). Exhaustive.
2. `Prescreen`, `ApplyError` → `CommitResult`. Both exhaustive under `-Werror=switch` (`node/CMakeLists.txt:156`). The `Prescreen` fall-through is STRUCTURE_FAIL, but it is unreachable because the enum is exhaustive.
3. Value gate: `ClassifyValueGateResult` maps negative → COINSTATE_ERR and positive → VALUE_FAIL. `LedgerIsLive` maps a throw to `-2`, and `ValidateAssembled` propagates `-2`.
4. Release verifier: negative codes (−1, −2, −3 panic, −100 unavailable) → VerifierUnavailable → RELEASE_VERIFY_UNAVAILABLE → POISONED. Positive → BadReleaseProof → VALUE_FAIL. Block-supplied words are pre-screened for canonicity in `BridgeState::ApplyBlock`, so a block cannot reach the negative codes. Local registration words cannot silently skew a positive verdict, because `Decode` enforces `RegParamsChainId(p) == chain_id` and the chain id is committed in the registry tree.
5. `CommitResult` → sink `Result`: exhaustive. VALUE_FAIL, STATE_MISMATCH and COINSTATE_REJECTED are gated by `OurStateProvenSoundBeforeCondemn`; BRIDGE_MISMATCH by `OurBridgeProvenSoundBeforeCondemn` (after the guard has reverted the bridge, so the parent state is what gets checked). The checks fault to POISONED on throw. STRUCTURE, SIGNATURE and EXPIRED depend only on the body, the height and the network id.
6. `Result` → `ConnectStatus`: exhaustive, with a post-switch FATAL. `ConnectStatus` → action: anything unlisted → FATAL.
7. Disconnect: any non-COMMITTED → false → fatal. No disconnect result is a verdict.
8. Receipt path (`SubmitBlock`): ancestor body unreadable → `io_err` → SYSTEM_ERROR; `RequiredBaseFee` re-binds the parent `payloadRoot` and reports a mismatch as `io_err`. Ring ancestors are not re-bound (filed previously: `receipt-time-root-check-condemns…`).
9. Startup activation: fatal → refuse.

Residual verdict-on-fault channels: the memoized self-check (filed previously) and the projection-observed corruption that does not reset that memo (filed under C). **D closes otherwise.**

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check.md` (Info) — B / recovery-idempotence
- `/workspace/audits/state-consistency/issues/plausible/last-resort-recovery-clears-pending-connect-marker.md` (Info) — B / fail-closed-outcomes-preserve-recovery-evidence
- `/workspace/audits/state-consistency/issues/plausible/malformed-anchor-conflict-record-silently-dropped-at-startup.md` (Info) — B / fresh-versus-lost-store-distinction
- `/workspace/audits/state-consistency/issues/plausible/template-projection-absorbs-coin-state-faults-via-reopen-without-latch.md` (Info) — C (also D, fault-class-handling)

## Unanchored findings
- None.

## Out-of-batch findings / Out-of-scope observations
- `BuildProducerEnv` never consults `m_producer_trailing->FailedOpen()`, while its sibling `FrontierFollower` does. If the store failed to open, `Root()` throws `EnginePoisoned` out of `AppInitMain`, so a rebuildable derived store blocks node start (liveness, out of scope). A torn-metadata store with a matching root is reused with an unrecovered allocator. The producer reads only `Root()` from it, so there is no state-consistency impact.
- The reset messages name different store sets. Two of the 20 include `aggregates`; none include `history` or `producerstate`. Every omitted store reconciles at startup, so this is operator-UX only.
- `FrontierState::CanServe()` is true before the first `EnsureReconciled()`. It cannot be reached today because the RPC server starts after `Startup` and `DriveFrontier` runs within it. It is a defence-in-depth gap only.
- `ledger_abi.cpp` encodes block-intrinsic malformations (`tv.version > 0xFF`, v2 `mint_selector ≥ P`) as `-1`, which maps to COINSTATE_ERR → halt. They are unreachable because `DeserializeBlockBody` rejects both first, but a future decoder relaxation would turn a bad block into a node halt rather than a reject ("verdict mapped to a fault").
- `ReloadFailedBlocks`' return value and incomplete-scan flag are only logged, and the function cannot add anything the rebuild skipped (same decode, key and parent conditions). It is dead defence.

## Items to add to enumeration lists
- **To `failure-modes.md`**:
  - "Fault-absorbing side path: a non-commit caller of the live engine (projection, template, scratch-on-live) handles an apply or revert fault by reopening and continuing, without the fatal latch, fault-class escalation or memo reset that the commit path applies to the same evidence."
  - "Recovery re-run loses 'a repair happened': an interrupted repair is re-classified as in-sync, so post-repair obligations (deep check, logging, marker-based diagnosis) never run."
  - "Sibling readers disagree on malformed-versus-absent: two records in the same store (floor vs anchor conflicts) handle a present-but-undecodable value differently."
- **To `security-properties.md`**: under "Fault propagation and engine poisoning", consider the child "Every path that observes a coin-state fault and continues running (rather than halting) resets the pre-condemn soundness memo and escalates durable corruption."
- **To `code-locations.md`**:
  - `node/src/node/node_context.cpp` `ProjectPlacedStateRoot` (5515-5587) as a fault-handling site.
  - `node/src/node/producer_pointer.hpp` and `BuildProducerEnv` (4018-4050) as the producer reconcile step.
  - `node/src/node/frontier_state.hpp` `CanServe`/`EnsureReconciled`.
  - `prover/fold/specie-fold/src/abi.rs` `specie_accept_batch_release_stateless` (the result-code space).
  - `node/test/integration/crash_matrix_test.cpp` `RunDoubleFault*` (evidence).
- **To `spec-statements.md`**: CSM §4 "A well-formed revert of the journal Apply just emitted cannot fail unless the engine itself is broken … fast-path engine-fault signal"; `state_engine.hpp` fault-class doc comments (LdbIoError transient → halt and retry; LdbCorruptError durable → refuse root, reindex); NODE-ORCHESTRATION §2 step 6 "skipped when recovery reports a fresh datadir"; the anchor-conflict runbook "The finality floor then rebuilds correctly on the right history" (reset intentionally drops the floor).

## Missing from targets
- None needed. The Rust fold ABI was present in-tree.

## Ambiguities / uncertainties
- C's wording "poisons the affected engine so every later call fails" conflicts with the design, which deliberately reopens to the checkpoint before halting. I read C as "either every later call fails, or the engine is restored to its checkpoint **and** the node halts or latches". Under that reading the projection path is a gap because it does not latch. A reader who accepts "reopen and continue" as a valid "roll back" would downgrade that issue to a fault-class-handling and memo concern.
- I did not trace whether the fold producer's witness uses any allocator-dependent data beyond `Root()`; a grep of `producer_trailing.hpp`/`node_producer_env.hpp` found none. If it does, the producer `FailedOpen` observation becomes a liveness or fold-failure issue (still not a divergence, since proofs are verified).
- The batch shape was fine. A and B share the startup code, and C and D share the commit-path mappings. The C/D half benefited from having A/B's recovery code loaded, because the recovery-time fault mapping sits there.
