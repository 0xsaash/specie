# A present but malformed anchor-conflict record is read as "no conflicts" at startup, while a malformed floor record refuses startup

**Severity**: Info
**Impact**: If the durable anchor-conflict latch record (`AC`) is present but cannot be decoded, the node starts with an empty conflict list. The "finality CONTESTED" alert, which the operator must clear explicitly, disappears across the restart with no log line. The finality-floor record (`AF`), stored alongside it, refuses startup in the same situation.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (`Startup` lines 667-706), `node/src/storage/block_db.cpp` (`ReadAnchorConflicts` 485-511, `HasFinalityFloorKey` 452-454)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline` (with per-store reconciliation, fault propagation, faults-are-never-verdicts)
**Violates security property:** `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/recovery-procedure-discipline/startup-ordering/fresh-versus-lost-store-distinction` (also `#determinism-and-replay-equivalence/recorded-external-inputs-determine-non-chain-state`)
**In scope of audit?** Yes. The property paragraph lists anchor-conflict latches as state that must be identical across restart, and the sub-property requires a malformed record to be treated as a fault rather than as absent.

## Description

`BlockDB::ReadAnchorConflicts` returns `false` both when the `AC` key is absent and when its value is malformed: shorter than 4 bytes, `count == 0`, `count > 256`, or a size that does not match `4 + count*104`. `Startup` only fills `m_anchor_conflicts` when the read returns `true`, and otherwise silently leaves the list empty.

The finality-floor record in the same database goes through the same kind of reader. There, `Startup` separates the two cases with `HasFinalityFloorKey()` and refuses to start on "present but unreadable/malformed". No `HasAnchorConflictKey()` exists, and the conflict branch has no equivalent check. The two sibling records therefore handle "present but malformed" in opposite ways: one fails closed, the other silently drops state the node had durably latched.

`CDBWrapper::Read` throws on a LevelDB I/O or checksum fault, so a corrupted block fails startup. The silent path is a well-formed LevelDB value whose layout the current reader rejects. Examples:
- a record written by another build or format revision without a BlockDB format bump;
- a partial or legacy write;
- a value restored from another node's backup.

## Attack Scenario and Steps

1. The node latches an anchor conflict at Specie height H. `RecordAnchorConflict` → `WriteAnchorConflicts` persists `AC`. The warning "ANCHOR CONFLICT … finality is CONTESTED" appears in `getblockchaininfo` warnings and `getfinalityinfo`.
2. The `AC` value becomes undecodable by the running build, for example after a binary change that altered `kSingleConflictBytes` or the count encoding without bumping `BlockDB::kFormatVersion`.
3. On restart, `ReadAnchorConflicts` returns `false` and `m_anchor_conflicts` stays empty. The warning is gone and nothing is logged. The operator, who per `docs/security/anchor-conflict-runbook.md` should be coordinating recovery from a possible minority fork, sees a healthy node.

**Attack Requirements and Assumptions:** this needs a malformed `AC` value with a healthy LevelDB. No peer can cause it. It is a fail-closed hygiene gap and a divergence between sibling readers.

## Impact on Users

A contested-finality alert that the design treats as sticky until the operator acknowledges it (`clearanchoralert`) can vanish across a restart. The latch does not change fork choice, so consensus state is unaffected. The impact is on operator safety signalling, hence Info.

## Technical Details / Code Analysis

`node/src/node/node_context.cpp:667-706`. The floor distinguishes malformed from absent; the conflicts do not:
```cpp
    specie::storage::BlockDB::FinalityFloorRecord persisted_rec;
    if (!m_db->ReadFinalityFloorRecord(persisted_rec) && m_db->HasFinalityFloorKey()) {
      LOG_ERROR("FATAL: the finality-floor record is present but unreadable/malformed — refusing ...");
      return false;
    }
    ...
    {
      std::vector<specie::storage::BlockDB::AnchorConflictRecord> stored;
      if (m_db->ReadAnchorConflicts(stored)) {
        std::lock_guard<std::mutex> acl(m_anchor_conflict_mu);
        m_anchor_conflicts.clear();
        for (const auto& rec : stored) { ... }
      }
    }
```
`node/src/storage/block_db.cpp:485-506`. Absent and malformed both return `false`:
```cpp
  if (!m_impl->db.Read(AnchorConflictKey(), v))
    return false;
  ...
  if (v.size() < 4)
    return false;
  ...
  if (count == 0 || count > kMaxPersistedConflicts || v.size() != 4 + size_t(count) * kSingleConflictBytes)
    return false;
```

## Reproduction

None run. Suggested `node_context_tests` case: start a node, write a 5-byte value under key `"AC"` with a raw `CDBWrapper` write (or a new test seam), restart, and assert that `Startup()` returns false or the conflict list is non-empty. Today `Startup()` succeeds and `GetAnchorConflicts()` is empty.

## Recommendations

Add `BlockDB::HasAnchorConflictKey()` (an `Exists` check, as for the floor). In `Startup`, refuse when the key exists but `ReadAnchorConflicts` fails, matching the floor's handling. Consider also returning a tri-state (absent / ok / malformed) from both readers so callers cannot conflate the cases.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
