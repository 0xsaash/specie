# A crash after a recovery repair's checkpoint makes the re-run classify the store IN_SYNC, so the mandated post-repair deep check never runs

**Severity**: Info
**Impact**: If a node crashes or loses power again after startup recovery has checkpointed a ±1 repair but before the post-repair deep check finishes, the next start treats the repaired store as an ordinary clean in-sync store. It runs only the cheap check and starts serving, which bypasses the deep coin-state check the spec requires after every repair.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/state_recovery.cpp` (`RecoverCoinState` lines 81-84, 105-108, 117-120), `node/src/node/node_context.cpp` (`Startup` lines 516-547)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline` (with per-store reconciliation, fault propagation, faults-are-never-verdicts)
**Violates security property:** `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline/recovery-idempotence` (also `#fail-closed-detection-default-config/detection-precedes-reliance`)
**In scope of audit?** Yes. Crashes at any point, including during recovery, are in the adversary model. Detection only counts if it runs before the state is used.

## Description

CSM-STATE-MACHINE.md §6a makes two requirements:
- "After a roll-forward or roll-back repair … the implementation MUST run a deep coin-state consistency check before serving; a device-durability tear (a lying fsync) is detected there."
- Recovery "MUST be idempotent … so a crash during recovery is itself recoverable by re-running it."

The code meets each one on its own, but not when they combine:

1. `RecoverCoinState` repairs the store (revert or forward-apply, root check against `P.root`, then `Checkpoint()`), then clears the pending-connect marker, then returns `REPAIRED_AHEAD` or `REPAIRED_BEHIND`.
2. Only after it returns does `Startup` run `CheckConsistency(deep = true)`. That is a full O(live coins) audit and can take a long time on a large state.
3. Suppose the process dies anywhere between the repair `Checkpoint()` and the end of that deep check. This includes the `recover_repaired` crash seam, the marker clear, and the whole deep fsck. The durable coin state is then already at `P.root`. On the next start `RecoverCoinState` takes its first branch, `Eq48(Re, P.root)`: it clears the marker and returns `IN_SYNC`. `Startup` then computes `deep = unclean || m_check_statedb || env`, which is false for `IN_SYNC`, and runs only the cheap check.

So the store written by the repair is never deep-checked, although a repair happened. Nothing durable records that a repair took place:
- For the ahead case, the only trace is a still-present pending-connect marker, and the `IN_SYNC` branch clears it silently.
- For the behind case there is no marker at all.

The crash matrix covers this double fault (`RunDoubleFault`, `RunDoubleFaultBehind`), but it only asserts that the re-run returns `IN_SYNC` with the right chain. It does not check that the deep check runs.

The power loss that interrupts recovery is also the event that exposes a lying-fsync tear in the repair checkpoint. In that case, a tear the spec says "is detected there" is instead served.

## Attack Scenario and Steps

1. A node on hardware whose fsync can lie loses power between C4 and C5 of a connect. It restarts, and recovery takes the ahead-by-one branch: revert, root check, `Checkpoint()`.
2. Power fails again, either before the marker clear or during the long deep check in `Startup`. The repair checkpoint is torn in a checksum-preserving way.
3. On the next start, `RecoverCoinState` sees `Re == P.root` (the root/meta record survived) and returns `IN_SYNC`. The cheap check passes and the node serves and extends a torn coin state. A later honest block's spend or membership may then be judged against wrong leaves. The existing memoized pre-condemn check (see `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn`) would not stop this, because it is per-process and starts fresh with whatever the first check sees.

**Attack Requirements and Assumptions:**
- This is an environmental double fault (crash or power loss during recovery). Nobody controls it, but the spec explicitly makes recovery crash-safe and puts environmental faults in scope.
- The harmful variant needs a device whose writes are not durable when fsync returns. That is the threat the post-repair deep check exists for.

## Impact on Users

A torn coin state can be served and built on without the detection the spec promises after a repair. Restarts that land in sync after an ordinary clean commit already have this residual: it is documented, and only `-checkstatedb` catches it. This finding extends the same residual to an event that is not ordinary, namely an interrupted repair, which the spec explicitly says is deep-checked. The impact is bounded by the need for a lying device, hence Info.

## Technical Details / Code Analysis

`node/src/chainstate/state_recovery.cpp:81-84`: the in-sync branch clears the marker and reports nothing about it.
```cpp
  if (Eq48(Re, P.root.data())) {
    db.ClearPendingConnect();
    return RecoveryResult::IN_SYNC;
  }
```
`state_recovery.cpp:116-120`: in the ahead repair, the checkpoint (inside `ApplyJournalIs`) lands before the marker clear and before any deep check.
```cpp
  if (db.ReadPendingConnect(pc_height, pc_hash) && pc_height == P.height + 1) {
    if (ApplyJournalIs(db, eng, pc_height, pc_hash.data(), P.root.data(), true)) {
      specie::storage::MaybeKill("recover_repaired");
      db.ClearPendingConnect();
      return RecoveryResult::REPAIRED_AHEAD;
```
`node/src/node/node_context.cpp:523-527`: the deep check is chosen from the result of *this* run only.
```cpp
  if (rec != specie::chainstate::RecoveryResult::FRESH) {
    const bool unclean = (rec == specie::chainstate::RecoveryResult::REPAIRED_AHEAD ||
                          rec == specie::chainstate::RecoveryResult::REPAIRED_BEHIND);
    const bool deep = unclean || m_check_statedb || (std::getenv("SPECIE_CHECKSTATEDB") != nullptr);
    const auto cons = m_state->CheckConsistency(deep);
```
`node/test/integration/crash_matrix_test.cpp:1114-1154` (`RecoverThenKill`, `RunDoubleFault`, `RunDoubleFaultBehind`) expects `IN_SYNC` on the re-run and checks only the chain and root.

## Reproduction

None run (no toolchain in this environment). Suggested test: extend `RunDoubleFault` and `RunDoubleFaultBehind` so that, after `RecoverThenKill`, the re-run goes through `NodeContext::Startup`. Count whether `CheckConsistency(true)` was called, for example through an `ICoinState` wrapper or a log probe. Today the count is zero. A variant that corrupts one tree node record of the repair checkpoint before the re-run, keeping the meta root intact, shows the node starting successfully.

## Recommendations

Record durably that a deep check is owed. For example, write a `deep-check-pending` key into BlockDB in the same synced write that precedes the repair checkpoint, and erase it only after `Startup`'s deep check passes. Then make `Startup` run the deep check whenever the key is present. At minimum, have `RecoverCoinState` report "in sync but a pending-connect marker was present", so that the ahead case escalates to a deep check.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
