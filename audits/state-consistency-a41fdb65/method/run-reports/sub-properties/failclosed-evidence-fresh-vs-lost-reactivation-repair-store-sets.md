# Sub-property Audit Run: fail-closed evidence, fresh versus lost stores, startup re-activation, complete repair store sets

**Batch**: `security-properties.md` → "Startup recovery restores a replay-equivalent state or fails closed" → "Recovery procedure discipline" → four leaves under Recovery idempotence, Startup ordering and Operator repair procedures. Each leaf was argued on its own claim against the code it names. None was argued by composing it from its parent.

**Items audited** (aviation-style readback):
- A (Fail-closed outcomes preserve recovery evidence): the argument closes on every refusal path except one. The catch-all `LAST_RESORT` in `RecoverCoinState` (`state_recovery.cpp:125`) erases the marker; this is already filed as `last-resort-recovery-clears-pending-connect-marker`. Journals are never pruned. A failed replay touches only RAM, because the engine stages writes and `commit()` is the only durable write. No teardown path flushes. No new issue.
- B (Fresh versus lost store distinction): the argument closes for the tip, the floor, the coin-state store, the block-index rows (refused when incomplete), the body-file sequence, the follower checkpoint and the producer pointer. The last two are read as height 0 when missing, but are then root-authenticated and rebuilt, so they never stand in for a store that was lost. Gaps, all already filed: a malformed `AC` (anchor-conflict) record is read as "no conflicts"; SPV header reload swallows iterator errors; a malformed marker is erased by the catch-all. "Genesis only over a provably empty datadir" holds only in a weaker form: it proves that BlockDB's `P`/`b` bands are empty and that the coin root equals genesis. Safety beyond that rests on per-store reconcile (sub-leaf below). No new issue.
- C (Startup re-activation): the argument closes. `RebuildBlockTreeFromSubstrate` re-marks the whole subtree under a failed row as failed, transitively. `SeedCandidatesAfterRecovery` re-seeds the candidates. The startup `ActivateBestChain` call rolls back a failed committed tip before selecting candidates. Every `false` return latches a fatal error, and `Startup` refuses on it. The "network expired, hold" branch cannot be reached on any network (`nNetworkExpirationInterval = 0` on all three). All of this happens before `DriveFrontier`/`NotifyHistory`, and before P2P and RPC start.
- D (Complete store sets in repair instructions): there is a gap, and it is already filed as `reset-instructions-name-inconsistent-store-sets-and-silently-discard-recorded-external-inputs`. A fresh enumeration confirms it: two different store sets; `history/` and `producerstate/` never named; no instruction says which recorded inputs to keep, and keeping them is impossible because `AF`/`AC`/`S`/`F` live in `blockdb`. One more unspecified instruction is not in the filed issue (`chainstate_manager.cpp:474`, "Delete blockchain data and resync"); it is recorded below. No new issue.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: *A refusal leaves the durable datadir exactly as it found it, apart from idempotent stamps.* Closes, except for the catch-all marker erase (filed). Every other write before a refusal is idempotent: the format stamp on an empty DB, and truncation of a torn tail that is uncommitted and not in valid-length framing.
- Inside A: *A failed replay during recovery does not touch the durable coin state.* Closes. `ApplyJournalIs` mutates the engine. `IncIndexedState` stages every effect in a pending batch, and only `commit()` (`indexed_engine_inc.hpp:430-443`), reached through `CoinState::Checkpoint`, writes it. On refusal, `Startup` returns false, then `Shutdown` → `node.reset()`. `~CoinState` is defaulted and nothing calls `Checkpoint`, so nothing is flushed.
- Inside A: *The post-repair deep-check refusal keeps the "repair happened" evidence.* Gap, already filed as `interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check`: the marker is cleared at `state_recovery.cpp:107/119` before `Startup` runs the deep check at 521-547.
- Inside B: *Genesis bootstrap only over a provably empty datadir.* Partial. FRESH needs: no `P` key, no `b` row (an iterator error counts as present), and coin root == genesis. It does not look at the other BlockDB bands (`PC`, `j`, `F`, `AF`, `AC`, `S`, `t`) or at the other stores. The one realistic path is losing all of `blockdb/` while the coin tree is still empty, which is only the early-chain window before coinbase maturity. That reinitialises genesis over a populated `blocks/`, `bridge/`, `frontierstate/`, `producerstate/`, `history/` and `aggregates/`. Each of those then reconciles: bridge `at_genesis && b.present` rebuilds; the follower's `m_height > TipHeight` triggers NeedRebuild; the producer pointer fails the root probe and is wiped; history is re-authenticated; aggregates are keyed by hash and re-verified. So state stays replay-equivalent, and the recorded external inputs go with the lost `blockdb`. No issue filed; recorded as a fragility.
- Inside B: *A missing coin-state store is never accepted as in-sync.* Closes. A fresh `coinstate/` has root == genesis. When `P.root == genesis` it classifies IN_SYNC, but the cheap check then returns `MissingHighWater`: no `H` key (`indexed_engine_inc.hpp:472-473`). `Startup` refuses on that (`node_context.cpp:523-545`). When `P.root != genesis` the classification reaches the catch-all and returns LAST_RESORT.
- Inside B: *Trailing replicas (follower, producer) treat a missing or malformed pointer as "replay from 0", and that path is safe.* Closes. The caveat is the equal-root-sibling question, already open in `coin-state-recovery-classifies-behind-by-root-before-consulting-marker` and noted as out-of-batch in `recovery-idempotence-format-ordering-operator-procedures`.
- Inside C: *Failed status re-derived for the whole subtree at reload.* Closes. `chain_persistence_graft.cpp:97,114-115`: `parent_failed` is evaluated on the parent after the parent's own re-mark, so it propagates transitively. Every in-RAM failure sets `BLOCK_FAILED_VALID` (`IdxMarkFailed`, `chainstate_manager.cpp:66`).
- Inside C: *Re-activation's failure exits all latch a fatal error.* Closes. Enumeration is in the argument below.
- Inside D: *Instructions preserve recorded external inputs, or surrender them explicitly.* Gap (filed).

**Context loaded**:
- Process docs: AUDIT-GUIDE, SECURITY-ISSUE-TEMPLATE, AVOIDING-FALSE-POSITIVES (first part); `context/specie/TARGET.md`.
- `security-properties.md` header and the Recovery-procedure-discipline subtree.
- `spec-statements.md`: `#dwo-startup-fresh-store`, `#rr-*` (coin-state, body store, format marker, block-index reload, failed marks, journal/marker, frontier follower, finality floor, history, aggregate store, RAM/auxiliary), `#csm-6a-fail-closed-outside-pm1`, `#csm-6a-clear-marker`. Also `docs/security/anchor-conflict-runbook.md` Step 2b and "Why recovery uses wipe-and-resync".
- `failure-modes.md`: "Corrupt, missing or torn stores taken for valid or fresh ones at startup" (lines 112-125), "Operator-directed repair leaves a mixed datadir" (119), "Descendant failure re-derivation incomplete" (125), "Floor lowered across restart" (223), "Scan stops at the first bad record" (310).
- `code-locations.md` entries for `AnyIndexEntry`, `ReadFinalityFloorRecord`, `SeedCandidatesAfterRecovery`, `IsNetworkExpired`, `ReadCheckpoint`, `check_consistency`.
- Code read directly:
  - `chainstate/state_recovery.cpp` (whole);
  - `node/node_context.cpp` `Startup` 416-915, `BuildProducerEnv` 4018-4049, `AggproofVerdict`/`ClassifyAggCoverage`/`AggproofAccept`/`CoverageHeight` (4202-4300, 4440-4475, 4665-4684), `UpdateForReorg` 5066-5126, `ComputeRingTransition` 3191-3240, fatal-message sites 3852-3972;
  - `storage/block_db.cpp` 1-130 and 194-640;
  - `chainstate/chain_persistence_graft.cpp` (whole);
  - `chainstate/chainstate_manager.cpp` 41-66, 170-225, 384-560, 575-720, 1060-1130;
  - `chainstate/coin_state_commit_sink_graft.cpp` 192-280 and 490-530;
  - `chainstate/recovery.cpp` 20-56;
  - `chainstate/body_store.cpp` constructor and `RepairTail` head;
  - `ledger/coin_state.cpp` 420-490 and 530-690;
  - `consensus/indexed_engine_inc.hpp` 430-480;
  - `node/frontier_follower.cpp` 1-200, `node/frontier_state.hpp` 60-292, `node/producer_pointer.hpp`;
  - `chainstate/aggregate_store.cpp`;
  - `node/init.cpp` 300-345, 450-475, 735-760.
- Prior research consulted (not relied on for verdicts): `runs/sub-properties/recovery-idempotence-format-ordering-operator-procedures.md`; issues `last-resort-recovery-clears-pending-connect-marker`, `reset-instructions-name-inconsistent-store-sets-…`, `malformed-anchor-conflict-record-silently-dropped-at-startup`, `btc-spv-header-reload-swallows-iterator-errors`, `startup-aggregate-reverify-failure-not-acted-on-…`, `aggregate-store-write-reports-durable-before-directory-entry-is-committed`.

## Argument summary

### A — Fail-closed outcomes preserve recovery evidence

**Claim (strongest reading).** Take any startup run that ends in a refusal: `Startup` returns false, or init aborts. On every such path, the durable pending-connect marker `PC`, the mutation journals `j…`, the coin-state checkpoint and the other records recovery reads (tip `P`, index rows) are left byte-identical to how the crash left them. The only exceptions are idempotent bookkeeping that does not change what a later run or tool would conclude. Adversary: the environment (crash, power loss, lying storage, IO error) producing a datadir that recovery refuses.

**Positive argument.**
1. *Refusal exits inside `RecoverCoinState`* (`state_recovery.cpp:65-127`):
   - malformed tip (`ReadTip` false, `HasTipKey` true): line 71, returns before any write;
   - non-fresh with no tip: line 76-77, returns before any write;
   - deep-check exception or failure: lines 89-95, before any write (the engine is read-only here);
   - roll-forward replay failure: line 110, marker untouched;
   - roll-back replay failure: line 122, marker untouched;
   - catch-all: line 125, **`db.ClearPendingConnect()` and then LAST_RESORT**. This is the one evidence-destroying exit (filed).
2. *A failed replay does not reach disk.* `ApplyJournalIs` (43-61) calls `RevertPlaced` / `ApplyPlacedRecordForward`, which mutate `IncIndexedState`. Its allocator primitives "stage the durable effect … in the pending write batch" (`indexed_engine_inc.hpp:102`), and only `commit()` (430-443) writes the batch. `commit()` is reached only through `CoinState::Checkpoint` (`coin_state.cpp:636-660`), which `ApplyJournalIs` calls only after the root matches. On refusal, `Startup` returns false, then `InitError`, `Shutdown(state)` (`init.cpp:300-312`) and `node.reset()`. `~CoinState` is defaulted (`coin_state.cpp:492`) and `~NodeContext` only stops threads (391-397). Nothing flushes.
3. *Journals.* No code path erases `j…` keys. The only references to `JournalKey` are the write (197) and the read (205).
4. *Other writes that precede a refusal in `Startup`.*
   - `CheckFormatVersion` stamps only an empty DB. It is idempotent, and it does not change the recovery classification, because FRESH checks `P`/`b`, not the stamp.
   - `RepairBodyStore` (`recovery.cpp:22-55`) runs before `RecoverCoinState`. It truncates only a torn tail beyond the valid framing in the active file, and refuses whenever a committed record would be lost. A complete-but-uncommitted body (the C1 body of the interrupted connect) lies inside the valid length and is kept.
   - Neither write destroys evidence.
5. *Refusals after recovery.*
   - The post-repair deep check (521-547) runs after the marker was cleared by the repair branch. The position evidence is consistent (the repair is durable), but the "repair happened, deep check owed" fact is lost. Filed as `interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check`.
   - Floor mismatch (690-697), malformed floor (668-674), WS checkpoint (722-757), bridge rebuild failure (822-827) and re-activation fatal (841-851) all return before any further write. The exception is the re-activation rollback itself, which is ordinary durable disconnect commits, each recoverable.
6. *Stickiness.* After the catch-all, the next run finds no marker and reaches the same catch-all, so the refusal repeats. The outcome converges; only the evidence is gone.

**Failure-mode cross-check.**
- "Recovery-path information discarded on failure": line 125. **Gap, already filed** (`last-resort-recovery-clears-pending-connect-marker.md`). Spec anchor: `#csm-6a-clear-marker` says clear the marker "once recovery reaches a quiescent state", and LAST_RESORT is not quiescent.

**Verdict.** The argument closes on every refusal exit except the filed catch-all. Tests that would confirm it:
- `state_recovery_tests`: write a marker for `P.height+2`, or a 39-byte marker, with an unrelated coin root; assert LAST_RESORT and that the marker survives (fails today).
- With an injected `RevertPlaced` failure (test seam), assert that the coin-state LevelDB is byte-identical before and after `RecoverCoinState`.

### B — Fresh versus lost store distinction

**Claim.** For each record or store the node reads at startup, a missing, unreadable or malformed value leads to one of two outcomes. Either startup refuses, or the value is re-derived from authenticated chain data (rebuild). It is never taken as an empty or genesis value that the node then acts on. Genesis is initialised only when the datadir holds no chain. Adversary: the environment (lost directory, IO error, torn or foreign-format record).

**Per record / store:**

| Record / store | Reader | Missing | Malformed / unreadable | Verdict |
|---|---|---|---|---|
| Tip `P` | `ReadTip` + `HasTipKey` (`block_db.cpp:276-330`) | FRESH only if no `b` rows and root == genesis, else LAST_RESORT (`state_recovery.cpp:69-78`) | size ≠ 88 → LAST_RESORT (line 71); an IO error throws from `CDBWrapper::Read`/`Exists` and aborts init | Closes |
| Index rows `b` | `AnyIndexEntry` (331-345), `ReadAllIndexEntries` | — | an iterator or key error counts as "present" (so not fresh); an incomplete scan refuses (`chain_persistence_graft.cpp:58-62`, `recovery.cpp:26-30`) | Closes. Undecodable or mis-keyed rows are skipped silently: already filed, `block-index-rebuild-silently-skips-mis-keyed-rows…` |
| Marker `PC` | `ReadPendingConnect` (364-373) | absent | size ≠ 40 → read as absent. IN_SYNC clears it (harmless). Ahead case → catch-all clears it and refuses | Fail-closed; erase filed (A) |
| Floor `AF` | `ReadFinalityFloorRecord` + `HasFinalityFloorKey` (415-454) | floor = max(0, checkpoint) | present but malformed → refuse (`node_context.cpp:668-674`) | Closes. See note on the BTC-height field below |
| Anchor conflicts `AC` | `ReadAnchorConflicts` (485-511) | empty | **read as empty, no log** | Gap, filed: `malformed-anchor-conflict-record-silently-dropped-at-startup` |
| SPV headers `S…` | `ReadBtcSpvHeaders` (571-595) | empty | **bad records skipped, iterator error ignored** | Gap, filed: `btc-spv-header-reload-swallows-iterator-errors` |
| Failed marks `F…` | `ReadFailedMarks` (616-640) | — | incomplete → WARN only (`chain_persistence_graft.cpp:143-145`) | Closes in effect. Tree-reachable failures come from the complete `b` scan. `ReloadFailedBlocks` skips any row whose parent is not indexed (line 162), so it adds almost nothing a missed `F` key could withhold |
| Coin state `coinstate/` | `OpenDurableInto` (`coin_state.cpp:436-475`) | an empty tree with no meta is accepted at open. A non-genesis `P` then reaches the catch-all; a genesis-root `P` is IN_SYNC, but the cheap check gives `MissingHighWater` (no `H`, `indexed_engine_inc.hpp:472-473`) and refuses | a non-empty tree without meta → `recovery_failed` → refuse (509-515) | Closes |
| Bodies `blocks/` | `BodyStore` ctor (`body_store.cpp:56-75`), `RepairBodyStore` | a missing middle file stops discovery at a lower file, then `max_committed_file > active_file` → refuse | a stat error → `FailedOpen` → refuse (421-429) | Closes |
| Bridge `bridge/` | `BindingOnDisk` | rebuild from chain (799-830) | rebuild; a rebuild failure refuses | Closes (spec-permitted rebuild, `#csm-restart-bridge-reconstructable`) |
| Follower `frontier_height` | `ReadCheckpoint` (`frontier_follower.cpp:29-43`) | height 0 / null hash | non-numeric or negative → 0. Bad hex hash → hash null, height kept | Closes by authentication: `Reconcile` (`frontier_state.hpp:155-189`) compares the engine root with the header root at the claimed height or within a 16-block probe, otherwise NeedRebuild (wipe). With a null hash it adopts the active hash only after the roots are equal |
| Producer `pointer` | `ReadProducerPointer` (`producer_pointer.hpp:36-51`) | height 0 | short or negative → 0 | Closes by authentication: `BuildProducerEnv` (`node_context.cpp:4024-4041`) wipes unless `Root() == header_root(height)`. Root-only probe caveat noted out-of-batch earlier |
| History `history/` | `HistoryStore` / `Recover` | rebuilt | authenticated against header ancestry; no serving until `m_has_tip` | Closes (prior run) |
| Aggregates `aggregates/` | `AggregateStore::Read` (85-100) | absent | **unreadable / over-cap reads as absent** (restore loop 786, verdict loop 4260) | Spec-sanctioned (`#rr-aggregate-store`: "An absent or unreadable copy can be re-sourced"; `#rr-ram-state-and-auxiliary`). Coverage only stalls and never condemns (`AggproofAccept` 4665-4684). Not filed; see note |

**Genesis only over an empty datadir.** The FRESH classification (`state_recovery.cpp:69-78`) proves less than "empty datadir". It proves:
- no `P`;
- no readable `b` row (an iterator error counts as non-empty);
- the coin root equals genesis.

The format gate covers the partial-loss cases. A populated BlockDB without the marker is refused (`UnversionedData`), and a LevelDB with missing tables errors on iteration, which makes `AnyIndexEntry` true and leads to LAST_RESORT. The case that remains is losing **all** of `blockdb/` while the coin tree is empty, which is only the window before coinbase maturity (the ring is re-derived from bodies, `ComputeRingTransition` 3191-3240, so the tree really is empty there). In that case genesis is reinitialised over populated sibling stores. Every sibling reconciles, as listed under the sub-leaf above, so derived state stays replay-equivalent with respect to the remaining records. The floor, latches and SPV headers are lost, but they lived in the lost `blockdb`. This is not filed: it is safe by adjacent checks, in a narrow window. It is recorded as a fragility and a proposed failure mode.

**Note on aggregates.** On a read fault, coverage across restart can differ: `m_agg_active` is restored to an older verified aggregate, or to none. `CoverageHeight` (4448-4471) still counts the same unreadable file as present through `Has()`. Both are allowed by the auxiliary-store rule in RESTART-RECOVERY, and consensus validity is unchanged, because coverage only rejects and stalls. The tension with the property paragraph's "coverage derived from received aggregates … identical across restart" is a spec-level question for the user, below. Not filed.

**Note on the floor's BTC-height field.** `ReadFinalityFloorRecord` maps a stored BTC height above INT64_MAX to 0 instead of treating the record as malformed (`block_db.cpp:430-431`). The write path cannot produce such a value (`WriteFinalityFloorRecord` clamps negative heights to 0, and int64 inputs cannot exceed the range). Reaching it takes a foreign write or a checksum-preserving corruption. Recorded only.

**Failure-mode cross-check.**
- 113 "Corrupt record read as absent": AC and SPV are filed. The marker is fail-closed (evidence issue filed). Floor, tip and coin state close. Follower and producer close by authentication.
- 114 "Read API conflates absence with corruption": true for `ReadAnchorConflicts`, `ReadPendingConnect`, `ReadTxLocation`, `AggregateStore::Read`, `ReadCheckpoint` and `ReadProducerPointer`. Only AC is harmful at startup (filed). The rest are either authenticated downstream or spec-sanctioned.
- 115 "Missing store or directory silently treated as fresh": coin state is caught by `MissingHighWater` / LAST_RESORT, bodies by the discovery gap check, blockdb by the format gate plus FRESH, except in the empty-tree window (sub-leaf).
- 116 "Fresh-datadir detection wrong": an iterator error counts as non-empty. A genesis-root coin state with an intact tip is classified IN_SYNC but then refused by `MissingHighWater` if the store was lost.

**Verdict.** The argument closes, except for the two filed gaps (AC, SPV), the filed marker erase, and the weaker-than-stated genesis-emptiness proof, which is safe by reconcile. Tests that would confirm:
- Delete `blockdb/` from a regtest node at height 50 (before maturity, empty tree); restart; assert genesis bootstrap. Then diff `getfinalityinfo`, the conflict alerts and the SPV tip from before and after.
- Delete `coinstate/` at height 50; assert the refusal is "state DB torn (MissingHighWater)".
- Write a garbage `frontier_height` (`"abc"`) and a 10-byte producer `pointer`; assert that the follower and producer rebuild, and that no membership proof is served before `Reconcile`.

### C — Startup re-activation

**Claim.** On every non-fresh startup, after the block tree and failed marks are reloaded and before any consumer is driven or served:
- (i) activation runs;
- (ii) a committed tip that is in a failed subtree (the tip itself or any ancestor failed) is rolled back below the failed block;
- (iii) candidates are re-seeded from durable state and the most-work valid candidate is selected under the floor, the WS checkpoint and the coverage gates;
- (iv) any activation failure refuses startup.

**Positive argument.**
1. *Failed status reaches the tip.* `RebuildBlockTreeFromSubstrate` walks from genesis, parent before child, and sets `BLOCK_FAILED_VALID` on each child of a failed parent (`chain_persistence_graft.cpp:97,114-115`). Since the child is then itself failed when it is popped as a parent, the marking is transitive. Every in-RAM failure path sets `BLOCK_FAILED_VALID` (`IdxMarkFailed`, `chainstate_manager.cpp:66`), and the failure is persisted atomically with the row (`MarkFailedAtomic`, `block_db.cpp:597-606`) before any tip move. `InvalidateBlock` persists before disconnecting (`chainstate_manager.cpp:1085-1091`), and `InvalidBlockFound` persists through `OnInvalidBlock`. So a crash during an invalidation leaves a failed row on the active chain, and the tip inherits the failed status at reload.
2. *Candidates.* `SeedCandidatesAfterRecovery` (`chainstate_manager.cpp:699-716`) clears and rebuilds the candidate set from all non-failed leaves (a block whose children are all failed counts as a leaf), and recomputes the best header. It is called in `Startup` at 661-662, right after `ReloadFailedBlocks`.
3. *Activation runs and rolls back.* `Startup` calls `ActivateBestChain(nullptr)` whenever `recovered` (839-851), which is every non-FRESH start that did not refuse. Inside it, the loop at `chainstate_manager.cpp:398-419` disconnects while `IdxFailed(tip) && tip->pprev`. It refuses with a fatal error if a failed tip is at or below the finality floor (401-406), and also on a disconnect failure (411-416). It then re-adds the parent as a candidate. The candidate loop (421-448) then selects. `TrySwitchToNewTip` enforces the floor (`ValidateReorg`), and `ConnectTip` enforces coverage and validity.
4. *Gates are in place before activation.* Floor (`SetFinalityFloor`, 767-776), WS gate (757-765), coverage gate (552-561), commit sink (778), bridge reconciled to the pre-activation tip (799-830), and fatal routing (`SetNotifications`, 832). All are set before line 839.
5. *Outcome honoured.* `ActivateBestChain` returns false at:
   - 387: fatal already latched;
   - 406, 416: fatal emitted;
   - 429: `SYSTEM_ERROR`, which comes from `ValidateReorg` (fatal at 473), `DisconnectToFork` (fatal at 504) or `ConnectFromFork`. In `ConnectFromFork`, `InvalidBlockFound` false means `OnInvalidBlock` emitted a fatal and `LatchFatalError` ran (581-605); any other connect failure is fatal at 537;
   - 450: network expired, which also emits a fatal (`IsNetworkExpired` 206-212).

   So every `false` coincides with `HadFatalError()`, and `Startup` refuses (842-845). It also refuses when activation returns true but a fatal was latched (846-848). The "hold at committed tip" branch needs `NetworkExpired()`, and `nNetworkExpirationInterval = 0` on mainnet, testnet and regtest (`chainparams.cpp:170,185,211`), so it cannot be reached. Even if it were, the fatal would already have been routed to `fatalError`.
6. *Before serving.* Effects of a moved tip are applied by `UpdateForReorg(pre_tip, post_tip)` (849-850), before `DriveFrontier`/`NotifyHistory` (852-855) and before release admission starts (857-912). P2P and RPC start only after `Startup` returns (`init.cpp:538` onward). The producer is a no-op until `SetFoldClient` runs after `Startup`.

**Failure-mode cross-check.**
- 125 "Descendant failure re-derivation incomplete": transitive for tree-reachable rows. Rows whose parent is missing are skipped by both passes, but such rows cannot be ancestors of the committed tip, because the tip's ancestry is required for `tip_idx` lookup (126-128).
- "Startup activation not run, or run and its failure ignored": runs, and every failure latches a fatal error.
- Related filed issues: `reconsider-persists-per-block-clears-separately-crash-leaves-partial-reconsider`, `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it` (what the failed set is after restart, not whether activation honours it), and `adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart` (the `m_agg_active` restore happens before the rollback; `UpdateForReorg` 5113 keeps it when `OnSameBranch`).

**Verdict.** The argument closes. A test that would confirm it: in `crash_matrix_test` or functionally, run `invalidateblock X` at tip − 3 with a kill after `markfailed_post` and before the first disconnect. Restart, then assert:
- the log line "rolling back a FAILED committed tip" appears three times;
- the tip ends at `X.pprev` or at a heavier valid sibling;
- the frontier and history are driven only after that;
- with the floor at or above `X.height`, startup refuses.

### D — Complete store sets in repair instructions

**Claim.** Every reset or resync instruction the node emits (log, stderr, fatal user-action string) or documents (runbooks) does two things. It names all derived stores: `blocks`, `blockdb`, `coinstate`, `bridge`, `aggregates`, `history`, `frontierstate`, `producerstate` (including its `pointer`). And it states which recorded external inputs (floor `AF`, conflicts `AC`, SPV headers `S`, and operator marks `F`) to keep, or explicitly surrenders them. Following it must not leave a stale store beside a rebuilt one, or lower the floor without saying so.

**Fresh enumeration** (grep of `node/src`, `docs`, `node/specs` for resync/rm -rf/delete/wipe):
- Set A `{blockdb,blocks,coinstate,bridge,frontierstate,aggregates}`: `node_context.cpp:427, 439`.
- Set B `{coinstate,blockdb,blocks,bridge,frontierstate}`: `node_context.cpp:505, 519, 542, 627, 655, 672, 3859, 3871, 3908, 3963, 3969`; `coin_state_commit_sink_graft.cpp:199, 207, 215, 233, 241, 250, 279`.
- Unspecified:
  - `coin_state.cpp:448, 468`;
  - `node_context.cpp:512` (`FailedOpen`);
  - `node_context.cpp:754` (WS mismatch, "Resync from a checkpoint-consistent peer");
  - `frontier_follower.cpp:107` ("delete the frontier state dir and resync");
  - **`chainstate_manager.cpp:474`** ("Node halted. Delete blockchain data and resync."), the no-common-ancestor fatal, not listed in the filed issue;
  - runbook Step 2b ("wipe the diverged local state and resync").
- Stores the node creates: `blocks`, `aggregates`, `blockdb`, `coinstate` (205), `bridge` (206), `frontierstate` (593), `history` (`history_service.hpp:43`), `producerstate` (4022). `banlist`, `debug.log` and `foldcache` are not chain-derived. **No instruction names `history` or `producerstate`; only two name `aggregates`.**
- External inputs: `AF`, `AC`, `S…` and `F…` share the `blockdb` LevelDB (`block_db.cpp:28-51`). Every Set A or Set B instruction deletes them without saying so, and no instruction says what to keep. The malformed-floor message (668-674) refuses "to run with a silently-lowered floor" and then tells the operator to delete the store that holds the floor.

**Do produced datadirs stay consistent?** Yes today, and only because of per-store reconcile:
- `history` is re-authenticated;
- `producerstate` fails the root probe at a pointer above 0 when the tip is genesis, and is wiped;
- `aggregates` are keyed by hash and re-verified on adoption, but counted by presence in `CoverageHeight` (filed elsewhere).

Partial following refuses, as argued in the prior run.

**Verdict.** **Gap, already filed** (`reset-instructions-name-inconsistent-store-sets-and-silently-discard-recorded-external-inputs.md`, Info). The extra unspecified site `chainstate_manager.cpp:474` should be appended to that issue's location list by the validator or coordinator. It is not refiled.

## Issues filed
- None. Every gap found maps to an existing issue:
  - A: `last-resort-recovery-clears-pending-connect-marker.md`; `interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check.md` (post-repair refusal sub-leaf).
  - B: `malformed-anchor-conflict-record-silently-dropped-at-startup.md`; `btc-spv-header-reload-swallows-iterator-errors.md`; `block-index-rebuild-silently-skips-mis-keyed-rows-and-relies-on-body-repair-to-refuse-undecodable-ones.md`; `genesis-bootstrap-ignores-coin-state-checkpoint-failure.md` (FRESH path); `startup-checkpoint-floor-raise-persists-bare-record-dropping-backing-metadata-ram-keeps.md` (a bare `AF` reads as "no identity").
  - C: none needed. Context: `reconsider-*` pair, `adopted-aggregate-above-tip-…`.
  - D: `reset-instructions-name-inconsistent-store-sets-and-silently-discard-recorded-external-inputs.md`.

## Unanchored findings
- None.

## Out-of-scope / out-of-batch observations
- The `IsNetworkExpired` "hold at committed tip" branch in `Startup` (842-849) would let `Startup` return true with a fatal error latched if expiration were ever enabled. The branch is currently unreachable (interval 0 on all networks), and the fatal is already routed to `fatalError`. Fragility only; not filed.
- `ReadFinalityFloorRecord` maps an out-of-range BTC anchor height to 0 instead of reporting the record as malformed (`block_db.cpp:430-431`). It cannot be produced by the write path. Not filed.
- Known and pending (recorded once): the fold verifying keys, verifier profile and fixtures predate the 23/59/62 recursion-profile raise. Not pursued.

## Missing from targets
- None needed for these four items. (The supervisor-unit gap from the prior run still applies to how sticky refusals are under auto-restart; it is already in `missing.md`.)

## Items to add to enumeration lists (proposals only; not applied)
- **To `security-properties.md`**:
  - Under *Fail-closed outcomes preserve recovery evidence*: "A failed recovery replay leaves the durable coin-state checkpoint untouched (engine writes are staged and committed only by a successful checkpoint), and no teardown path flushes after a refusal."
  - Under *Fresh versus lost store distinction*: "A store lost wholesale in the empty-tree window (before coinbase maturity) is reinitialised as genesis only if every sibling store reconciles to the new genesis tip; the recorded external inputs lost with it are reported." This makes the currently implicit dependence explicit.
  - Under *Startup re-activation*: "Every `ActivateBestChain` false return coincides with a latched fatal (no silent hold path reachable in shipped parameters)."
- **To `failure-modes.md`**:
  - "Fresh classification proves only the index bands and the coin root empty, so a wholesale loss of the index store while the coin tree is still empty reinitialises genesis over populated sibling stores and silently drops the recorded external inputs held beside the index."
  - "Spec-sanctioned 'unreadable = absent' for an auxiliary store (aggregates) whose contents feed derived coverage, so coverage after an IO fault differs across restart while a sibling reader (`Has`) still counts the unreadable copy."
  - "Activation failure exit that does not latch a fatal (a 'hold' or 'expired' branch) lets startup proceed after a refused re-activation."
- **To `code-locations.md`**:
  - `node/src/consensus/indexed_engine_inc.hpp` `commit()` lines 430-443 and the staging comment at line 102: the reason a failed recovery replay is not durable.
  - `node/src/chainstate/chainstate_manager.cpp` `ActivateBestChain()` failed-tip rollback loop lines 398-419: the startup rollback of a failed committed tip.
  - `node/src/chainstate/chainstate_manager.cpp:474`: the no-common-ancestor fatal, with an unspecified "Delete blockchain data and resync".
  - `node/src/chainstate/chainparams.cpp:170,185,211`: `nNetworkExpirationInterval = 0`, which makes the startup expiry-hold branch unreachable.
- **To `spec-statements.md`**: none new. `#rr-aggregate-store` and `#rr-ram-state-and-auxiliary` are already extracted and were decisive for not filing the aggregate observation.

## Ambiguities / uncertainties (for the user)
- B and aggregates: the property paragraph lists "received aggregates and the coverage derived from them" among state that must be "identical across restart". RESTART-RECOVERY says "An absent or unreadable copy can be re-sourced" and treats aggregates as auxiliary. I followed the spec and did not file. If the user's intent is that coverage itself must be restart-identical, a read fault on a stored aggregate (`AggregateStore::Read` returning false on EIO, with the startup restore loop at `node_context.cpp:786` continuing to an older aggregate) is a gap worth filing at Info.
- B, "genesis only over a provably empty datadir": I read "provably empty" as "no chain-bearing record anywhere in the datadir". The code proves a weaker condition that is still safe. If the stronger reading is intended, the empty-tree-window case above should become an Info issue.
- D: whether silently surrendering latches and operator marks during a local-fault reset is a state-consistency issue or operator UX was raised in the prior run and is still unresolved. I did not refile.

## Readback

Items audited:
- A (Fail-closed outcomes preserve recovery evidence): the argument closes on every refusal exit except the catch-all marker erase, already filed (`last-resort-recovery-clears-pending-connect-marker`). A failed replay is not durable, journals are never pruned, and teardown never flushes.
- B (Fresh versus lost store distinction): closes for the tip, index, coin state, bodies, floor, bridge, follower checkpoint and producer pointer (the last two through root authentication). Filed gaps: AC, SPV, marker. The genesis-emptiness proof is weaker than stated but safe by per-store reconcile.
- C (Startup re-activation): the argument closes. Subtree failure is re-derived transitively, candidates are re-seeded, the failed tip is rolled back under the floor, every false return latches a fatal error that `Startup` refuses on, and all of it happens before serving.
- D (Complete store sets in repair instructions): gap, already filed (`reset-instructions-name-inconsistent-store-sets-…`). Re-confirmed, plus one more unspecified site at `chainstate_manager.cpp:474`.

Items deferred: none.

Items skipped: none.
