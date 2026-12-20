# The catch-all LAST_RESORT branch of coin-state recovery erases the pending-connect marker before refusing startup

**Severity**: Info
**Impact**: When startup recovery finds a coin state it cannot place (outside the ±1 crash model), it deletes the durable pending-connect marker in the same step as it refuses to start. The one record that names the block the interrupted commit was working on is lost, which makes later diagnosis or targeted repair harder. No state is served.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/state_recovery.cpp` (`RecoverCoinState` lines 114-126)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline` (with per-store reconciliation, fault propagation, faults-are-never-verdicts)
**Violates security property:** `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline/recovery-idempotence/fail-closed-outcomes-preserve-recovery-evidence`
**In scope of audit?** Yes (crash at any point; recovery must fail closed while keeping its evidence).

## Description

`RecoverCoinState` has three explicit refusal points: a malformed tip, a failed deep check, and a failed replay. Each returns `LAST_RESORT` and leaves the marker and the journals untouched.

The final catch-all branch behaves differently. It is reached when:
- the coin-state root is neither the tip root nor the parent root, and
- the marker is either absent, malformed (`ReadPendingConnect` returns false when the value is not 40 bytes), or names a height other than `P.height + 1`.

That branch calls `db.ClearPendingConnect()` (a synced erase) and only then returns `LAST_RESORT`, after which `Startup` refuses to start.

The protocol never produces a marker for a different height. A connect writes it at C2 and erases it atomically at C5, and the `IN_SYNC` path clears stale ones. So reaching this branch with a marker present means the datadir is in a state the crash model does not explain: device tear, a bug, or operator interference. That marker is exactly the evidence an operator, a later build or a diagnostic tool would need. Erasing it also changes what a second start sees, so recovery outcomes stop being a pure function of the datadir as it was left by the crash.

## Attack Scenario and Steps

1. The node crashes in a state outside the ±1 model. One example is a lying fsync that drops BlockDB writes but keeps a later coin-state checkpoint, leaving a marker for a later height.
2. On restart, `RecoverCoinState` reaches the catch-all branch, erases the marker and returns `LAST_RESORT`. `Startup` logs "coin-state recovery FAILED" without naming any block.
3. The operator, or a support engineer asked to recover the node without a full resync, cannot tell which block the coin state was ahead by. The marker that recorded `(height, hash)` is gone.

**Attack Requirements and Assumptions:** an environmental fault that leaves an unexplained state. No adversary benefit; this is forensics and fail-closed hygiene.

## Impact on Users

None on consensus state: the node refuses to start. The cost is lost recovery evidence and a less informative failure. This contradicts the sub-property that fail-closed outcomes keep the marker and journals.

## Technical Details / Code Analysis

`node/src/chainstate/state_recovery.cpp:114-126`:
```cpp
  uint64_t pc_height = 0;
  std::array<uint8_t, 32> pc_hash{};
  if (db.ReadPendingConnect(pc_height, pc_hash) && pc_height == P.height + 1) {
    if (ApplyJournalIs(db, eng, pc_height, pc_hash.data(), P.root.data(), true)) {
      ...
      return RecoveryResult::REPAIRED_AHEAD;
    }
    return RecoveryResult::LAST_RESORT;          // marker kept
  }

  db.ClearPendingConnect();                        // marker erased on the refusal path
  return RecoveryResult::LAST_RESORT;
```
`node/src/storage/block_db.cpp:364-377`: `ReadPendingConnect` returns false for a malformed (non-40-byte) value, and `ClearPendingConnect` is a synced erase. A malformed marker is therefore also destroyed instead of being reported as corruption.

## Reproduction

None run. Suggested `state_recovery_tests` case: commit a tip at height `h`, write a marker for `h + 2` (or a 39-byte marker value), and leave the coin state at an unrelated root. Call `RecoverCoinState` and assert `LAST_RESORT` and that `ReadPendingConnect` still returns the original record. Today the second assertion fails.

## Recommendations

Remove the `ClearPendingConnect()` before the final `return RecoveryResult::LAST_RESORT;`. On that path, log the marker's raw contents (height, hash, or "malformed, N bytes") so the refusal message names the block.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
