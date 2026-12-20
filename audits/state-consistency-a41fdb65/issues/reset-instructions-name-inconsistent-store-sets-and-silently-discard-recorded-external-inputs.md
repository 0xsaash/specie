# Reset instructions name inconsistent, incomplete store sets and silently discard the recorded floor, anchor-conflict latch, SPV headers and operator invalidations

**Severity**: Info
**Impact**: An operator who follows the node's own instructions after a local storage fault (for example a torn coin state or an unreadable body) also deletes the durable finality floor, latched anchor conflicts, persisted Bitcoin SPV headers and operator `invalidateblock` marks. None of the messages says so, and these records cannot be kept, because they live in the `blockdb` LevelDB the operator is told to delete. Separately, the messages name two different store sets, and none of them names `history/` or `producerstate/`. The datadirs this produces happen to reconcile at startup today, but that is because of per-store reconcile logic, not because the instructions are complete.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (`Startup` messages at lines 422-428, 436-470, 502-507, 512-520, 538-545, 621-629, 650-658, 668-674, 750-757; `DeriveCheckedEffects` 3856-3872; `VerifyBlockRootsForAdmission` around 3908; `ReconstructConnectPayload` 3960-3971); `node/src/chainstate/coin_state_commit_sink_graft.cpp` (lines 196-280); `node/src/ledger/coin_state.cpp` (`OpenDurableInto` 440-470); `node/src/storage/block_db.cpp` (key bands at lines 28-67: `AF` floor, `AC` anchor conflicts, `S` SPV headers, `F` failed marks, all in the same DB as `P`/`b`/`j`); `docs/security/anchor-conflict-runbook.md` (Step 2b, "Why recovery uses wipe-and-resync")
**Found by agent:** sub-property-auditor, batch = `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline` (label D: operator-repair-procedures)
**Violates security property:** `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline/operator-repair-procedures` (also its child `.../complete-store-sets-in-repair-instructions`)
**In scope of audit?** Yes. The scope paragraph lists "the operator procedures the node's log messages and runbooks instruct (reset, resync, acknowledge)" as events derived state must stay consistent across, and names operator invalidations, anchor-conflict latches, the SPV header chain and the floor as recorded external inputs. This is a hint-quality finding: no silent divergence from a replay of the *remaining* records was found.

## Description

The node has about 20 fail-closed messages that tell the operator what to delete. They name two different sets:

- Set A, `{blockdb,blocks,coinstate,bridge,frontierstate,aggregates}`, used by the body-store enumeration failure (`node_context.cpp:422-428`) and the BlockDB format gate (`node_context.cpp:436-439`).
- Set B, `{coinstate,blockdb,blocks,bridge,frontierstate}`, used by every other message: body repair refusal (505), coin-state LAST_RESORT (519), torn-state refusal (542), unreadable index (627), unreadable tip body (655), malformed floor record (672), the ring/baseFee/own-body fatals (3859-3969), and the seven sink "OUR corruption" halts (`coin_state_commit_sink_graft.cpp:199-279`).
- Unspecified ("delete the derived stores and resync" / "resync"): `CoinState::OpenDurableInto` (`coin_state.cpp:448,468`), the `Startup` `FailedOpen` refusal (509-515), the weak-subjectivity mismatch ("Resync from a checkpoint-consistent peer", 754-757), and the anchor-conflict runbook Step 2b ("wipe the diverged local state and resync").

The node creates eight derived stores under the network datadir: `blocks`, `blockdb`, `coinstate`, `bridge`, `aggregates`, `history` (`history_service.hpp:43`), `frontierstate` (`node_context.cpp:593`) and `producerstate` (`node_context.cpp:4022`). No message names `history` or `producerstate`. Only two name `aggregates`.

More importantly, `blockdb` is not just a derived store. Besides the index, tip, journals and pending marker, the same LevelDB holds the node's recorded external inputs (`block_db.cpp:28-67`):
- `AF`: finality floor record, with its Bitcoin anchor backing;
- `AC`: latched anchor conflicts;
- `S…`: persisted Bitcoin SPV headers;
- `F…` plus failed index rows: operator `invalidateblock` marks, which share the failed-mark format with consensus verdicts.

The property paragraph defines replay for non-chain state as "a replay of the active chain together with the external inputs the node has durably recorded". The anchor-conflict runbook says the latch is "durable … Nothing clears it except your explicit ack", and that "There is deliberately no RPC or configuration flag to lower the finality floor."

Every Set A or Set B instruction for a *local* fault deletes `blockdb`, and with it all four record classes. It does not say so. The operator has no way to keep them, because there is no separate store, export or import. For the minority-fork case (runbook Step 2b) dropping them is intended: "the stale alert is gone with the reset state". For a torn coin state or an unreadable body on an honest node, the same instruction:
- lowers the floor to the shipped checkpoint height;
- drops any latched conflict the operator has not yet acknowledged;
- drops the SPV header view that backed the floor;
- forgets the operator's own invalidations.

After the resync the node can adopt a branch the operator had invalidated, or one forking below the old floor, and nothing records that this happened.

## Attack Scenario and Steps

This is an environmental fault followed by an operator procedure. There is no attacker step.

1. An honest node has finality floor `F` (Bitcoin-anchored). It has a latched, unacknowledged anchor conflict at height `H`. The operator has run `invalidateblock X` against a competing branch.
2. A device fault tears the coin state. On restart, `Startup` refuses with "FATAL: state DB torn (…) — … delete the derived stores and resync: <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}" (`node_context.cpp:541-543`).
3. The operator deletes exactly those five directories and restarts. `CheckFormatVersion` stamps a fresh `blockdb`. `RecoverCoinState` returns FRESH, genesis is bootstrapped, and `ReadFinalityFloorRecord`, `ReadAnchorConflicts` and `RestorePersistedBtcSpvLocked` find nothing. The floor becomes `max(0, nAnchorFloorHeight)` (`node_context.cpp:767-775`).
4. The node resyncs from peers with no floor above the checkpoint, no conflict alert and no invalidation of `X`. If the most-work chain it is offered contains `X`, or forks below the old `F`, it adopts that chain. `getfinalityinfo` no longer reports `finality_contested`.
5. The kept stores reconcile on their own: `history` is re-authenticated against the new header ancestry, `producerstate`'s pointer height exceeds the new tip so it is wiped, and `aggregates` are keyed by block hash. So the only lasting effect is the loss of the external-input records. It is silent, because no message mentions it.

**Attack Requirements and Assumptions:**
- An environmental storage fault that triggers a reset message, and an operator who follows the message literally. Both are in the audit's model.
- No adversary is needed to lose the records. An adversary who can offer a heavier branch below the old floor, or the invalidated branch, gains from the loss, but the anchoring and finality consequences belong to the anchoring audit.

## Impact on Users

Derived state after the reset is consistent with the records that remain, because those records were deleted. So this is not a silent divergence in the strict sense. What breaks is the D node's own claim: the instructions neither name a complete, consistent store set nor state which recorded external inputs to keep. Following them therefore silently surrenders inputs the node had acted on (the floor, the latched conflict, operator invalidations) after a fault that had nothing to do with them. Operators lose the invariant that "nothing clears [the latch] except your explicit ack" and that the floor is never lowered, without being told. Severity is Info because recovery from an honest-node local fault is rare and the anchoring sidecar re-raises the floor as the resync passes newly anchored heights. Latched conflicts and operator invalidations are not re-derived, however.

## Technical Details / Code Analysis

`node/src/storage/block_db.cpp:28-46`: the external-input records share the DB with the index:
```cpp
std::string TipKey() { return std::string("P"); }
std::string PendingKey() { return std::string("PC"); }
std::string FailedMarkKey(std::span<const uint8_t> h) { std::string k(1, 'F'); ... }
std::string FinalityFloorKey() { return std::string("AF"); }
std::string AnchorConflictKey() { return std::string("AC"); }
std::string BtcSpvHeaderKey(uint64_t height, std::span<const uint8_t> hash32) { std::string k(1, 'S'); ... }
```

`node/src/node/node_context.cpp:436-439` (Set A) versus `541-543` (Set B):
```cpp
    const char* reset = "Stop the node and delete the derived stores, then restart to resync: "
                        "rm -rf <datadir>/{blockdb,blocks,coinstate,bridge,frontierstate,aggregates}";
...
      LOG_ERROR("FATAL: state DB torn ({}{}) — refusing to serve a possibly-corrupt root; rebuild: delete "
                "the derived stores and resync: <datadir>/{{coinstate,blockdb,blocks,bridge,frontierstate}}.",
```

`node/src/node/node_context.cpp:668-674`: even the malformed-floor message, whose stated purpose is "refusing to run with a silently-lowered floor", tells the operator to delete the `blockdb` that holds the floor:
```cpp
    if (!m_db->ReadFinalityFloorRecord(persisted_rec) && m_db->HasFinalityFloorKey()) {
      LOG_ERROR("FATAL: the finality-floor record is present but unreadable/malformed — refusing to run "
                "with a silently-lowered floor (would accept a below-floor reorg). Delete the derived stores "
                "and resync: <datadir>/{{coinstate,blockdb,blocks,bridge,frontierstate}}.");
```

`node/src/node/node_context.cpp:767-775`: after a reset the floor is only the shipped checkpoint:
```cpp
    const uint64_t floor0 = persisted_floor > ws_floor ? persisted_floor : ws_floor;
    if (floor0 > 0) {
      m_chainstate->SetFinalityFloor(static_cast<int64_t>(floor0));
```

Kept-store reconciliation (why the produced datadir does not refuse or diverge today):
- `producerstate`: `BuildProducerEnv` (`node_context.cpp:4018-4041`) wipes unless `GetConfirmedStateRoot(pointer_height)` matches. After a reset the tip is genesis, so any pointer above 0 fails the probe.
- `history`: `HistoryService` serves nothing until `m_has_tip` (`history_service.hpp:52,152`). Recovery authenticates stored nodes against the rebuilt header ancestry.
- `aggregates`: read by block hash. Adoption re-verifies, but `CoverageHeight` counts presence only, which is already filed as `producer-commit-stores-unverified-aggregate-counted-as-coverage` and `startup-aggregate-reverify-failure-not-acted-on-bad-copy-stays-served-and-blocks-replacement`. Keeping a pre-reset aggregate store carries those exposures across the reset.

## Reproduction

None run (no toolchain in this container). Suggested functional test (`node/test/functional/`, regtest):
1. Raise the floor through `submitanchor`/`submitbtcheaders` with mock SPV parameters, latch a conflict, and `invalidateblock` a side-branch block.
2. Stop the node. Corrupt one coin-state node record, and set `-checkstatedb` or force a ±1 repair so the torn-state refusal fires.
3. Delete exactly the directories the refusal message names and restart.
4. Assert that `getfinalityinfo` no longer shows the floor or the conflict, and that the invalidated block can become the tip when resubmitted. Diff the directory listing against the eight stores the node creates.

## Recommendations

- Keep recorded external inputs (floor record and backing, anchor conflicts, SPV headers, operator marks) in a store separate from the derived index, for example `anchoring/`. Have every local-fault reset instruction tell the operator to keep it. The minority-fork runbook then tells the operator to delete it explicitly.
- Until then, make every reset message name one consistent, complete set of derived stores (including `history`, `producerstate` and `aggregates`). State explicitly that deleting `blockdb` discards the finality floor, latched anchor conflicts, SPV headers and operator invalidations, and point to the runbook.
- Generate all reset strings from one constant so the sets cannot drift.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
