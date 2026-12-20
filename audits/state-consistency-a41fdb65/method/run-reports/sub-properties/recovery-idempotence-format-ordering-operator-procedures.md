# Sub-property Audit Run: recovery idempotence, store format and torn-state detection, startup ordering, operator repair procedures

**Batch**: `security-properties.md` → "Startup recovery restores a replay-equivalent state or fails closed" → "Recovery procedure discipline" → four sibling internal nodes (each argued on its own claim; children not audited).

Items audited:
- A (Recovery idempotence — recovery interrupted by another crash and re-run converges to the same state, and the pending-connect marker is cleared only after the repair is durable): the argument closes for the durable *position*. Every startup repair step converges when re-run after a crash at any point, and in both repair branches the marker is cleared only after the synced repair checkpoint. Two gaps remain, both already filed: the re-run loses the "a repair happened" fact, so the mandatory deep check is skipped; and the catch-all LAST_RESORT erases the marker. One conditional gap is also already covered: IN_SYNC by root can clear a marker whose block still needs reverting if that block leaves the commitment-keyed root unchanged. No new issue.
- B (Store format and torn-state detection — format markers, torn-state consistency checks and post-repair consistency checks refuse unversioned, malformed or torn stores instead of proceeding on them): the argument closes for BlockDB's format gate, which is exhaustive and fail-closed, for the body-store tail, and for the bridge file, which carries magic and version and is rebuilt on mismatch. Every other store is either authenticated against header-derived values or rebuilt. Gaps, all already filed: the coin-state store has no format marker; the deep torn-state check is opt-in on an in-sync start; and a torn verdict is not sticky across restart. That last gap has a new trigger, recorded below under the existing issue: a post-repair deep-check refusal followed by a supervisor restart. No new issue.
- C (Startup ordering — recovery steps run in the order the design requires (state engine, body repair, reconcile, torn-state check, chainstate, then sinks and serving), and no consumer acts on a store before it is reconciled): the argument closes. The code order matches NODE-ORCHESTRATION §2 steps 1-10. Every background thread started inside `Startup` (the history worker) is idle until it is notified after reconcile. The producer, P2P and RPC start only after `Startup` returns. The one fragility (follower `CanServe` before first reconcile) is already filed.
- D (Operator repair procedures — every reset, resync, acknowledge or reconsider procedure the node instructs (fail-closed log messages, runbooks, `clearanchoralert`) names the complete and consistent set of stores to remove or keep, and every datadir those procedures can produce starts in a replay-equivalent state or refuses): **gap → filed** (`reset-instructions-name-inconsistent-store-sets-and-silently-discard-recorded-external-inputs`, Info). The messages name two different store sets, and none names `history` or `producerstate`. Every local-fault reset deletes `blockdb`, which silently discards the floor, the anchor-conflict latch, the SPV headers and operator invalidations. The datadirs produced do reconcile or refuse today. `clearanchoralert` scope is already filed.

Items deferred:
- None.

Items skipped:
- None. The children of A, C and D (fail-closed-outcomes-preserve-recovery-evidence, fresh-versus-lost-store-distinction, startup-re-activation, complete-store-sets-in-repair-instructions, partial-or-mixed-datadirs-detected) were read only as context for how they compose under their parents. They are **not** reported as audited.

**Sub-leaves identified** (argued here as part of the parent's claim; proposals only):
- Inside A: *Non-coin-state startup repairs converge when re-run after a crash at any point* (body tail truncation, genesis bootstrap, bridge rebuild, failed-tip rollback, follower/producer wipe-and-rebuild, checkpoint-floor persist). Closes.
- Inside A: *The recovery outcome is a pure function of the durable datadir: an in-sync pass or a refusal neither destroys evidence nor discards a repair-owed obligation.* Gap (filed twice: interrupted-repair deep check, LAST_RESORT marker erase).
- Inside B: *Every derived store is either version-gated at open or authenticated against header-derived values before use.* Closes except for the coin-state store (filed).
- Inside B: *A torn-state verdict reached at startup or at runtime is sticky across restart.* Gap (filed variants, extended below).
- Inside C: *No thread started during `Startup` acts on a store before that store's reconcile step.* Closes.
- Inside D: *Reset instructions preserve recorded external inputs, or explicitly surrender them.* Gap (filed now).

**Context loaded**:
- Process docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (skimmed), SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`.
- `security-properties.md`: full.
- `spec-statements.md`: `#rr-*` (RESTART-RECOVERY table), `#no-startup-*`, `#no-genesis-bootstrap-checkpoint`, `#no-handoff-postcondition`, `#csm-6a-*`, `#csm-restart-*`, `#dwo-recovercoinstate`, `#dwo-startup-fresh-store`, `#acr-*` (anchor-conflict runbook), `#code-blockdb-format-status`, `#code-icoinstate-allocator-off-root`, `#code-body-store-torn-tail`. Also read `node/specs/NODE-ORCHESTRATION.md` §2-§3 and `docs/security/anchor-conflict-runbook.md` directly.
- `code-locations.md`: `state_recovery.*`, `recovery.*`, `storage/block_db.*`, `storage/history_store.*`, `node/node_context.cpp` (`Startup`, `BuildProducerEnv`, `DriveHistoryOnce`, `DriveFrontier`, `DriveProducer`, `StartProducerThread`), `node/init.cpp`.
- Code read directly: `chainstate/state_recovery.cpp` (whole); `chainstate/recovery.cpp` (whole); `chainstate/body_store.cpp` (ctor, `WriteBody`, `ScanValidLength`, `RepairTail`); `storage/block_db.cpp` (key bands, `CheckFormatVersion`, journal, `CommitConnect`, pending marker); `node/node_context.cpp` 398-912, 4018-4050, 4684-4800; `node/init.cpp` 286-345, 520-640, 700-761; `chainstate/bridge_state.cpp` (ctor, `Persist`, `LoadBound`, `Decode`); `node/frontier_follower.cpp` 80-190; `node/frontier_state.hpp` (ctor, `OnTipAdvanced`, `Reconcile`, `EnsureReconciled`); `node/history_service.hpp` (`RootAtCount` guard); `node/producer_pointer.hpp`; `ledger/coin_state.cpp` `OpenDurableInto`; `consensus/state_tree.hpp` header (commitment-keyed leaves); all reset strings in `coin_state_commit_sink_graft.cpp` and `node_context.cpp`.
- `failure-modes.md`: the "Startup recovery accepts or produces a state that is not replay-equivalent" subtree (all of it), "Unversioned persisted format", "Pending-connect marker … cleared before the repair it guards is durable", and "Lying or reordering storage".
- Prior research (not relied on for verdicts): `runs/sub-properties/startup-reconcile-recovery-discipline-fault-poisoning-verdicts.md`; ten related plausible issues (listed under each item).

## Argument summary

### A — Recovery idempotence

**Claim (strongest reading).** For every recovery step `Startup` performs (not only the coin-state roll), take any crash point inside it and run startup again on the resulting datadir. The result must be the same reconciled state that an uninterrupted run would have produced, or the same refusal. The pending-connect marker (`PC`) is erased only after the coin-state repair it describes is durably checkpointed. Adversary: the environment (crash or power loss at any point, including during recovery).

**Positive argument, coin state** (`state_recovery.cpp:65-127`):
1. Classification reads only durable inputs: `Re = eng.Root()` of the reopened checkpoint (the engine constructor reloads the last synced checkpoint, NODE-ORCHESTRATION §2 step 2), the tip `P` (`ReadTip`), index rows by hash, and the marker. In-RAM state from a previous run cannot leak, because a crash discards it.
2. `ApplyJournalIs` (lines 43-61) performs revert or forward replay, root check against `P.root`, then `Checkpoint()`. The checkpoint is one atomic synced LevelDB batch (`#code-coinstate-checkpoint-atomic`). A crash before it leaves the durable checkpoint unchanged, so the re-run classifies identically. A crash after it leaves `Re == P.root`, so the re-run goes IN_SYNC.
3. Marker ordering: in both repair branches `ClearPendingConnect()` (synced erase, `block_db.cpp:375-377`) is called only after `ApplyJournalIs` returned true, which includes a successful `Checkpoint()` (lines 105-108, 117-120). This is the A clause "marker cleared only after the repair is durable". It holds on both repair branches.
4. IN_SYNC clears a leftover marker (line 82). This is sound when `Re == P.root` really means "at P", because CSM §6a says a stale marker must be cleared once quiescent (`#csm-6a-clear-marker`).
5. Clearing exceptions (`dbwrapper_error` on IO) escape `RecoverCoinState` → `Startup` → `NodeMain` catch → exit 1. The marker is still present, and the re-run classifies the same way. Fail-closed and convergent.

**Positive argument, other startup repair steps:**
- Body tail (`body_store.cpp:235-…`): `RepairTail` recomputes `ScanValidLength` from the file each time. It truncates only a magic-prefixed torn tail beyond every committed end in the active file, and refuses if a committed record lies beyond `valid`. A crash mid-truncate leaves a prefix of the same tail, and the re-run makes the same decision. Converges.
- Genesis bootstrap (`node_context.cpp:631-646`): the format stamp, then the coin checkpoint, then `CommitConnect`. A crash before `CommitConnect` leaves no `P` and no `b` rows, with the coin root at genesis. The re-run is FRESH and repeats the bootstrap. Converges. The ignored checkpoint status is already filed: `genesis-bootstrap-ignores-coin-state-checkpoint-failure`.
- Bridge rebuild (`RebuildBridgeTo` → `Persist`: temp file, `FileCommit`, rename, `DirectoryCommit`; `bridge_state.cpp:340-385`): a crash before the rename leaves the stale `bridge.dat`, and the re-run sees the binding mismatch and rebuilds again. A crash after the rename leaves a binding that equals the tip, which is accepted. Converges.
- Failed-tip rollback (startup `ActivateBestChain`): each disconnect is an ordinary disconnect commit. A crash between steps leaves a ±1 state that `RecoverCoinState` handles, and the re-run continues the rollback from the new tip. Converges.
- Follower/producer wipe-and-rebuild (`FrontierFollower::Rebuild`, `BuildProducerEnv`): a crash mid-`remove_all` leaves either a partial LevelDB or a stray checkpoint/pointer file. For the follower: `Reconcile` sees a height whose header root does not match the empty engine, probing fails, so it takes NeedRebuild and wipes again; a LevelDB that cannot open leads to `FailedOpen` and unavailable, which is fail-closed. For the producer: the root probe fails, so it wipes again. The unopenable-store case throws out of init, which is liveness only and already filed: `producer-trailing-replica-ignores-failedopen…`. Converges or fails closed.
- Checkpoint-raised floor persist (`node_context.cpp:767-775`): idempotent max. The dropped backing metadata is already filed: `startup-checkpoint-floor-raise-persists-bare-record…`.

**Failure-mode cross-check.**
- "Recovery not idempotent: a crash during recovery … leaves a state the next run misclassifies": position is not misclassified. However, the *obligation* to deep-check is lost. → **Gap, already filed**: `interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check.md`.
- "Recovery-path information discarded on failure": the catch-all `ClearPendingConnect()` at line 125 runs before LAST_RESORT. → **Gap, already filed** (child): `last-resort-recovery-clears-pending-connect-marker.md`.
- "Pending-connect marker … cleared before the repair it guards is durable": holds on both repair branches. Conditional exception: the coin tree is keyed by commitment (`consensus/state_tree.hpp:3-5`, "Leaves are keyed by commitment and a spend deletes the leaf"), so slot assignments are off-root. Suppose a surplus block `C` at `P.height+1` left the commitment set unchanged but moved the allocator (spend `a` and re-create an identical commitment). Then a C4→C5 crash gives `Re == P.root`, IN_SYNC clears `C`'s marker, and the needed revert of `C`'s off-root allocator effects never runs. This belongs to the "position identified by block identity" leaf. Its reachability question (whether the ledger lets a transaction re-create a commitment it just spent) is already open in `coin-state-recovery-classifies-behind-by-root-before-consulting-marker.md`. **Not refiled.** A test that settles it: craft a regtest block spending coin `a` and outputting the same commitment, kill at `c5_pre`, restart, then compare `CheckConsistency(true)` and the allocator journal against a fresh replay.

**Verdict:** the argument closes on durable position. The two filed gaps (deep-check obligation, marker evidence) are the places where it fails. Confirming tests: `crash_matrix_test` `RunDoubleFault`/`RunDoubleFaultBehind` extended to run through `NodeContext::Startup`, counting `CheckConsistency(true)` calls; and a kill at each of `recover_repaired`, `bridge_persist_pre_rename`/`post_rename`, and mid-`remove_all` of `frontierstate` (new seam), with the re-run compared against a clean replay.

### B — Store format and torn-state detection

**Claim.** At startup, before any store is used:
- (i) every store whose layout could be misread by a different build is version-gated, or is authenticated against header-derived values and rebuilt;
- (ii) a malformed or unversioned store is refused rather than proceeded on;
- (iii) the torn-state check runs on every path that needs it (always after a ±1 repair), and a non-Ok verdict refuses startup;
- (iv) all of this happens in the default configuration.

**Positive argument:**
1. BlockDB gate (`block_db.cpp:128-192`, `node_context.cpp:436-471`). Keys are CompactSize-length-prefixed, so they order by length first (static_assert at `block_db.cpp:64-66`). The scan visits every key that sorts before the 22-byte marker and breaks at the first key past it. Outcomes:
   - marker present and well-formed with the right version: Ok;
   - marker present with any other shape: MalformedMarker;
   - marker present with another version: UnsupportedVersion;
   - any application key and no marker: UnversionedData;
   - iterator or key-decode error: StorageError;
   - empty DB: synced stamp, or StampFailed.

   The `Startup` switch is exhaustive, and every non-Ok/Stamped status returns false before the engine is built. Anchored to `kFormatVersion` (a constant). **Closes.**
2. Body store. Frames carry magic, length and SHA-256 (`body_store.cpp:185-232`). `RepairBodyStore` refuses on an incomplete or undecodable index scan, on a committed file beyond the cursor, or on a committed record beyond `valid`. Bodies in earlier files are checked on each read, and an unreadable own or ancestor body maps to `LocalIoFault` plus fatal. The tip body is re-read at startup (650-659). **Closes** for framing. The payloadRoot binding of the tip body is outside B.
3. Bridge file: magic and version for both the file and the blob, embedded root against recomputed root, reg-word completeness, strict EOF (`bridge_state.cpp:388-530`). Any failure means not present, so `Startup` rebuilds from the chain (799-830). CSM §6 explicitly allows rebuild rather than refusal here (`#csm-restart-bridge-reconstructable`). **Closes.**
4. Coin-state store. `OpenDurableInto` refuses (`recovery_failed`) on an open throw or on missing metadata over a non-empty tree. `Startup` refuses on `FailedOpen()` (509-515). `RecoverCoinState` runs a *deep* check before any replay (lines 86-95). After a ±1 repair, `Startup` runs `CheckConsistency(deep=true)`, and any non-Ok verdict refuses (521-547, exhaustive name table with static_assert). Exceptions escape to `InitError`. **Closes on the repair path.**
   Gaps (all already filed):
   - no format marker on `coinstate/`, and its aux blob accepts several encodings: `coin-state-store-unversioned-aux-blob-accepts-non-canonical-forms.md`;
   - the deep check is opt-in on an in-sync start (`-checkstatedb` / `SPECIE_CHECKSTATEDB`): `coin-state-deep-audit-opt-in-on-clean-start-self-mined-blocks-commit-torn-root.md`;
   - a runtime-detected tear is not remembered: `detected-coin-state-tear-not-remembered-restart-resumes-on-torn-store.md`;
   - the interrupted-repair obligation is lost: `interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check.md`.

   **New trigger for the last one (recorded here, not refiled; same root cause and same fix).** The post-repair deep check refuses startup with a non-zero exit (`InitError` → `g_init_error` → `return 1`, `init.cpp:757`), and by then the repair checkpoint is durable and the marker cleared (`state_recovery.cpp:105-108`/`117-120`). A supervisor with `Restart=on-failure`, or an operator, restarts the node. The re-run is IN_SYNC with only the cheap check, and the node starts on the store it had just declared torn. No second crash is needed. Reachability is bounded: the pre-replay deep check (line 90) already deep-checked the pre-repair state, so a post-repair failure needs damage introduced between the two checks (an engine replay defect, or device degradation in that window). That is why I am not treating it as an independent, higher-severity finding. Confirming test: inject a `TreeLeafMismatch` into the engine after `ApplyJournalIs` (test seam), confirm the first start refuses, and confirm that a second plain start succeeds.
5. History store: no version, but stored nodes are authenticated against the rebuilt header ancestry before serving, and `RootAtCount` returns nothing until `m_has_tip` (`history_service.hpp:148-153`). Aggregates: shape and size check, and re-verification on adoption. Follower and producer stores: root probe against the header plus rebuild. **Closes**, apart from the filed presence-only coverage issue.

**Failure-mode cross-check.**
- "Unversioned persisted format": filed for coin state. The other stores are authenticated.
- "Torn-state check skipped on a path that needed it": in-sync after an unclean shutdown (filed, documented residual) and the re-run after an interrupted or refused repair (filed).
- "Lying or reordering storage … in-sync by root comparison but internally torn": same filed pair.
- "Corrupt record read as absent": outside B's own claim (fresh-versus-lost child). The anchor-conflict variant is already filed.

### C — Startup ordering

**Claim.** The code runs NODE-ORCHESTRATION §2 steps 1-10 in order (`#no-startup-ordering-is-correctness`). Steps 2, 4, 6 and 10 are hard dependencies. No consumer (bridge-consuming sink, history serving, frontier follower, fold producer, mempool, release admission, P2P, RPC) reads or acts on a store before that store is reconciled.

**Order in code** (`node_context.cpp`, all under `LOCK(::cs_main)` from line 417), with the design step each matches:
1. Step 1: `BodyStore` (421, refuse on enumeration error), `AggregateStore` (431), `BlockDB` plus format gate (435-471).
2. Step 2: `CoinState` (473). The engine constructor reloads the checkpoint.
3. Step 3: `BlockCommit`, `CoinStateCommitSink` and callbacks (474-500). The sink is not yet wired into the chainstate, so nothing can drive it.
4. Step 4: `RepairBodyStore` (502). It runs before `RecoverCoinState`, which reads only journals and index rows, and before any `WriteBody`, which only happens after P2P/RPC start or in the startup `ActivateBestChain`, both later.
5. Step 5: `FailedOpen` refusal and `RecoverCoinState`; LAST_RESORT refuses (509-520).
6. Step 6: `CheckConsistency(deep)`, skipped on FRESH, any non-Ok refuses (521-547).
7. Step 7: `ChainstateManager` and coverage gate (549-559). The frontier follower is constructed (561-594); its constructor does not reconcile, because `EnsureReconciled` is lazy. `HistoryService` is built and the `HistoryWorker` started (595-616); `DriveHistoryOnce` returns immediately while `m_history_target` is null (`node_context.cpp:4762-4770`). `BuildMempool` (617).
8. Step 8: PoW mode is VERIFY by default. `test_skip_pow_checks_` is false unless a test setter is called.
9. Step 9: rebuild from substrate or genesis bootstrap (619-663).
10. Floor read, identity check, anchor conflicts, SPV restore, WS checkpoint check and gate, floor set (666-776). The WS check's `FrontierRootAt` falls back to a genesis replay, because `HistoryService::RootAtCount` refuses while `!m_has_tip`, so the unreconciled history store is not consumed.
11. Step 10: `SetCommitSink` (778), after rebuild or bootstrap. Then the aggregate cursor restore, which re-verifies (779-797), and the bridge reconcile or rebuild (799-830), both before any connect.
12. `SetNotifications` (fatal routing) (832), before activation.
13. Startup `ActivateBestChain` (834-850) runs after bridge, floor, gates and cursor are in place. `UpdateForReorg`, if the tip moved, then:
    - drives the frontier, which first calls `EnsureReconciled` inside `OnReorg`/`OnTipAdvanced` (`frontier_state.hpp:88-91, 137-141`);
    - calls `DriveProducer`, a no-op because `m_fold_client` is not set until after `Startup` (`node_context.cpp:4686-4688`, `init.cpp:546-547`).
14. `DriveFrontier`, `NotifyHistory` (852-855), then release admission start (857-912), last.

`AppInitMain` (`init.cpp:538-600`): `Startup`, then `BuildProducerEnv` (producer trailing reconcile), `SetFoldClient`, `KickProducerToTip`, P2P stack, RPC server. Verifiers are installed before `Startup` (425-523), so the startup aggregate re-verify uses the real verifier.

**Failure-mode cross-check.**
- "Startup ordering violated": none found.
- "Raw pointers to live components bound once at startup … used before the component is reconciled": RPC and P2P shims are bound after `Startup`.
- "Startup activation not run, or run and its failure ignored": activation runs, and a fatal refuses. That belongs to the child (not audited here).

**Fragility (already filed):** `FrontierState::CanServe()` is true before the first reconcile, so the "serves nothing while unreconciled" property rests on init order: `frontier-state-canserve-true-before-first-reconcile-serving-gate-rests-on-init-ordering.md`. **Verdict: closes.** A check that would catch a regression: a functional test that issues `getmembershipproof` and `gethistoryreceipt` from an RPC thread started (test seam) before `Startup` completes, and asserts refusal.

### D — Operator repair procedures

**Claim.** Every procedure the node or its runbooks tell the operator to perform must do two things:
- name one complete and consistent set of derived stores to delete, together with which recorded external inputs (floor, anchor conflicts, SPV headers, operator marks) to keep or knowingly surrender;
- produce a datadir that, on restart, is reconciled to a replay-equivalent state or refused.

The procedures are: reset or resync after a fail-closed message, `clearanchoralert`, reconsider after invalidate, and wipe-and-resync per the anchor runbook.

**Enumeration of instructions** (all strings in production code and docs):
- Set A `{blockdb,blocks,coinstate,bridge,frontierstate,aggregates}`: `node_context.cpp:427, 439`.
- Set B `{coinstate,blockdb,blocks,bridge,frontierstate}`: `node_context.cpp:505, 519, 542, 627, 655, 672, 3859, 3871, 3908, 3963, 3969`; `coin_state_commit_sink_graft.cpp:199, 207, 215, 233, 241, 250, 279`.
- Unspecified: `coin_state.cpp:448, 468`; `node_context.cpp:511-513` (`FailedOpen`), 754 (WS mismatch "Resync from a checkpoint-consistent peer"), 691 (floor mismatch, no instruction at all); `frontier_follower.cpp` ("delete the frontier state dir"); anchor runbook Step 2b ("wipe the diverged local state and resync").
- Stores the node creates: `blocks, blockdb, coinstate, bridge, aggregates, history, frontierstate, producerstate`. `history` and `producerstate` are never named.

**Positive argument for the produced datadirs** (does the "starts replay-equivalent or refuses" half hold?):
- Following Set B or Set A in full: `blockdb` is fresh, so the stamp is written, `RecoverCoinState` returns FRESH (no `P`, no `b`, genesis coin root), and genesis is bootstrapped. The kept stores then reconcile:
  - `history` is not served until it is reconciled against the new ancestry;
  - `producerstate`'s pointer is above the genesis tip, so it is wiped (`node_context.cpp:4028-4041`);
  - `aggregates` are keyed by hash and adopted only after re-verification. Coverage counts presence, which is already filed.
- Partial following, for example `coinstate` only after the unspecified `FailedOpen` message: `P` exists, so `Re` is the genesis root, which matches none of the in-sync, parent-root or marker cases, so LAST_RESORT and refuse. The exception is a chain still inside coinbase maturity, where the genesis root is genuinely correct.
- `blockdb` only: no tip, but `Re` is not the genesis root, so LAST_RESORT.
- `blocks` only: a committed file is missing, so `RepairBodyStore` refuses.

So the second half of D **holds**: every datadir the instructions can produce reconciles or refuses.

**Where the argument fails (first half):**
1. The sets are inconsistent: some messages include `aggregates` and some do not. They are also incomplete: no message names `history` or `producerstate`. Safety comes from per-store reconcile, not from the instructions.
2. Every local-fault instruction deletes `blockdb`, which also holds `AF`, `AC`, `S…` and the operator `F` marks (`block_db.cpp:28-46`). The operator is not told that the finality floor (beyond the shipped checkpoint), unacknowledged anchor-conflict latches, SPV headers and their own `invalidateblock` marks are discarded, and cannot keep them. This contradicts two runbook statements: "Nothing clears it except your explicit ack" and "no RPC or configuration flag to lower the finality floor". Even the malformed-floor message, which refuses specifically to avoid "a silently-lowered floor", instructs deleting the store that holds the floor.

**→ Filed (Info):** `/workspace/audits/state-consistency/issues/plausible/reset-instructions-name-inconsistent-store-sets-and-silently-discard-recorded-external-inputs.md`.

Other D procedures:
- `clearanchoralert` scope: race, and same-height over-clearing. Already filed: `clearanchoralert-can-dismiss-conflicts-the-operator-never-saw.md`.
- Reconsider after invalidate (`invalidateblock` help: "Use reconsiderblock to undo"): its restart reproducibility belongs to the Invalidate/Reconsider subtree. Already filed there: `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it.md` and `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart.md`.
- Restart after a fatal (the implicit "halt and retry on restart" procedure): already filed (`detected-coin-state-tear-not-remembered…`), plus the refused-repair trigger noted under B.

A test that confirms the filed gap is in the issue (a regtest functional test: raise the floor, latch a conflict, invalidate, follow the torn-state message, assert all are gone).

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/reset-instructions-name-inconsistent-store-sets-and-silently-discard-recorded-external-inputs.md` (Info): D, operator-repair-procedures.

Existing issues referenced (not duplicated):
- A: `interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check.md`, `last-resort-recovery-clears-pending-connect-marker.md`, `coin-state-recovery-classifies-behind-by-root-before-consulting-marker.md` (equal-root reachability question), `genesis-bootstrap-ignores-coin-state-checkpoint-failure.md`, `startup-checkpoint-floor-raise-persists-bare-record-dropping-backing-metadata-ram-keeps.md`.
- B: `coin-state-store-unversioned-aux-blob-accepts-non-canonical-forms.md`, `coin-state-deep-audit-opt-in-on-clean-start-self-mined-blocks-commit-torn-root.md`, `detected-coin-state-tear-not-remembered-restart-resumes-on-torn-store.md`, `interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check.md` (new trigger noted above).
- C: `frontier-state-canserve-true-before-first-reconcile-serving-gate-rests-on-init-ordering.md`, `producer-trailing-replica-ignores-failedopen-reuses-unrecovered-allocator.md`.
- D: `clearanchoralert-can-dismiss-conflicts-the-operator-never-saw.md`, `producer-commit-stores-unverified-aggregate-counted-as-coverage.md`, `startup-aggregate-reverify-failure-not-acted-on-bad-copy-stays-served-and-blocks-replacement.md`.

## Unanchored findings
- None.

## Out-of-batch findings / out-of-scope observations
- (Trailing-state-instances-reopen leaf, not in this batch.) `BuildProducerEnv` validates the producer pointer by **root only** at `start_height` on the active chain (`node_context.cpp:4028-4030`) and then adopts the pointer's `start_hash`. Two sibling blocks at one height with identical coin transitions have equal `stateRoot`s, because the tree is commitment-keyed. So after a reorg during downtime with the producer disabled, a pointer to the abandoned sibling passes the probe and carries the abandoned hash. The sibling `FrontierState::Reconcile` also checks the hash (`frontier_state.hpp:167-171`). Consequences are bounded by aggregate verification: the producer stalls or reverts along the wrong hash, and no consensus state changes. Suggest a follow-up dispatch on that leaf. Test: reorg during downtime between equal-root siblings, restart with `-prove`, and check `ProducerTrailingHeightForTest` and the hash used by `TakePendingProducerReorg`.
- The release-admission thread and the P2P/RPC servers start only after `Startup`, so nothing outside `cs_main` observes the startup sequence. Not a finding; recorded for the ordering argument.
- Known and pending (recorded once): fold verifying keys, verifier profile and fixtures predate the 23/59/62 recursion-profile raise. Not pursued.

## Missing from targets
- None needed for these four items. A supervisor unit (systemd `.service`) is not shipped in the tree. I wanted it to settle whether a refused start is auto-restarted by default, which matters for the refused-repair trigger under B. Where it might live: a packaging repo or `contrib/init/` (absent here).

## Items to add to enumeration lists (proposals only)
- **To `security-properties.md`**: under Recovery idempotence, add *"Repair-owed obligations are durable — the fact that a ±1 repair happened (and so a deep check is owed) survives a crash or refusal before that check completes"*. It is distinct from position convergence and from evidence retention. Under Operator repair procedures, add *"Recorded external inputs survive local-fault resets — the floor, anchor-conflict latches, SPV headers and operator marks are stored apart from the derived stores, or the reset instruction surrenders them explicitly"*.
- **To `failure-modes.md`**:
  - "Startup refusal not sticky: a non-Ok post-repair deep check refuses once, but the repair checkpoint and marker clear are already durable, so a supervisor restart reclassifies IN_SYNC and proceeds with the cheap check."
  - "Reset instruction deletes the store that also holds operator invalidation marks, so a resync after an unrelated local fault re-admits a branch the operator invalidated." (Extends the existing "deletes recorded external inputs" item, which lists only floor, latches and SPV headers.)
  - "Trailing-state pointer validated by root only while its hash is adopted (equal-root siblings across a reorg during downtime)."
- **To `code-locations.md`**:
  - `node/src/ledger/coin_state.cpp` `OpenDurableInto()` lines 440-470: the operator messages ("delete the derived stores and resync") with no store list.
  - `docs/security/anchor-conflict-runbook.md` Step 2b, as an operator procedure, not only as spec.
  - `node/src/node/frontier_follower.cpp` constructor message ("delete the frontier state dir and resync").
- **To `spec-statements.md`**: NODE-ORCHESTRATION §2 step 1 ("Open the body store and block DB") and step 8 ("Select the proof-of-work mode … before any block is connected or served"); neither is extracted.

## Ambiguities / uncertainties
- A's phrase "converges to the same state" could be read narrowly (durable root and position) or broadly (including the obligations the first run had incurred, such as the post-repair deep check). I used the broad reading, which is why the filed deep-check issue counts as a gap under A.
- D's "every datadir those procedures can produce starts in a replay-equivalent state" is trivially met after a reset that deletes the external-input records, because replay is defined against the records that remain. I therefore filed only against the first clause (complete, consistent store sets, and inputs to keep). The validator should decide whether silently surrendering latches and operator marks is in scope or an operator-UX matter.

## Coordinator note (2026-12-19)
- Readback labels A–D matched the dispatch; ticked exactly those four nodes in `security-properties.md` (lines 80, 82, 83, 86). No children ticked.
- Per operator instruction for this run, the "Items to add to enumeration lists" proposals above were NOT applied to any list; they are recorded here only.
- "Missing from targets" entry (supervisor/systemd unit) appended to `missing.md`.
- Out-of-batch finding (producer restart pointer validated by state root only, block hash adopted) not filed as an issue; it belongs to the "Trailing state instances reopen" leaf and should get a future dispatch.
