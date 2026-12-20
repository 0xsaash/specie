# AggregateStore::Write reports success, and the coverage cursor advances, before the directory entry is confirmed durable

**Severity**: Info
**Impact**: When the directory fsync fails or the directory cannot be opened, `Write` still returns true. The node then adopts the aggregate as `agg_active`, re-activates, and can connect up to AGG_LAG blocks on the strength of an aggregate that a power loss can remove. After restart the cursor is re-derived from the store, so it is not torn, but coverage regresses below what the node already acted on. This breaks FOLD-PRODUCER I5 ("advance only after durable") in a fault window that the code does not detect.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/aggregate_store.cpp:36-82` (`AggregateStore::Write`, `DirectoryCommit` at line 80); `node/src/bitcoin_shell/util/fs_helpers.cpp:139-148` (`DirectoryCommit` is `void` and drops both fopen and fsync errors); consumers `node/src/node/node_context.cpp:4579-4606` (`VerifyStoreAggImpl`: write, then `NoteAggregateAdopted`, then `ReconsiderCoverage`/`ActivateBestChain`) and `4637-4663` (`CommitAggregate`)
**Found by agent:** sub-property-auditor, batch = security-properties.md#coverage-cursors-and-aggregate-storage (A: cursor durability and monotonicity)
**Violates security property:** `security-properties.md#coverage-cursors-and-aggregate-storage/cursor-durability-and-monotonicity`
**In scope of audit?** Yes. The scope names "coverage cursors and aggregate storage" and "storage error handling ... IO errors, full disk".

## Description
FOLD-PRODUCER-STATE-MACHINE §6 I5 says: "`cov(B)` MUST advance past `H` only after `agg(H)` is confirmed durable in the store. A failed store write is the node's own fault ... MUST NOT advance the cursor." The sub-property restates this as "the cursor advances only after the aggregate is durable".

`AggregateStore::Write` performs the usual atomic-replace sequence: write `<hex>.agg.tmp`, `FileCommit` (fdatasync) the temp file, `rename` it over the final name, then `DirectoryCommit` the parent directory. Every step's failure is checked except the last:

```cpp
// node/src/chainstate/aggregate_store.cpp:72-81
  std::error_code ec;
  fs::rename(tmp, final, ec);
  if (ec) {
    std::error_code ig;
    fs::remove(tmp, ig);
    return false;
  }
  // The rename is atomic but not durable until the directory entry is committed.
  DirectoryCommit(final.parent_path());
  return true;
```

```cpp
// node/src/bitcoin_shell/util/fs_helpers.cpp:139-148
void DirectoryCommit(const fs::path& dirname)
{
#ifndef WIN32
    FILE* file = fsbridge::fopen(dirname, "r");
    if (file) {
        fsync(fileno(file));
        fclose(file);
    }
#endif
}
```

The comment on line 79 states the dependency: the rename is not durable until the directory entry is committed. `DirectoryCommit` cannot report failure, so `Write` returns true either way.

The peer intake path treats `true` as "durable" and advances the cursor:

```cpp
// node/src/node/node_context.cpp:4583-4606 (VerifyStoreAggImpl, under cs_main)
    if (!HasAggregate(ancestor)) {
      if (!m_agg_store->Write(ancestor, agg)) {
        LOG_WARN("aggproof: FAILED to persist a VERIFIED aggregate ... NOT adopting the coverage cursor; ...");
        return specie::chainstate::AGG_STORAGE_ERROR;
      }
      adopt = true;
    } ...
    const bool advanced = adopt && NoteAggregateAdopted(adopted_idx);
    if (m_chainstate && advanced) {
      ...
      m_chainstate->ReconsiderCoverage();
      m_chainstate->ActivateBestChain(nullptr);
```

The code intends to refuse adoption when the write is not durable (the `AGG_STORAGE_ERROR` branch), but a failed directory fsync never reaches that branch. The producer path (`CommitAggregate` → `Write`, then `Cov()` counting `Has()`) has the same dependency.

## Attack Scenario and Steps
This is an environmental fault, not a remote attack:
1. The node receives a valid aggregate for block A at height k on its active branch. `Write` renames it into place, and the directory `fsync` fails with EIO (or `fopen` of the directory fails with EMFILE/ENFILE under fd pressure). `Write` returns true.
2. `NoteAggregateAdopted(A)` sets `m_agg_active = A`. `ActivateBestChain` connects blocks k+1..k+6, which were previously withheld. Each is latched in `m_coverage_latched`, and their index rows and the tip pointer are committed durably through LevelDB.
3. Power is lost before the directory entry reaches disk. On restart `<A>.agg` is absent.
4. `Startup` (node_context.cpp:782-797) re-derives `m_agg_active` from the store, so the cursor names an older aggregate or none. The recovered active chain (through k+6) is latched by `SeedCandidatesAfterRecovery`, so the tip does not retreat. Coverage is now below k, and the node cannot extend until a peer re-supplies agg(k).

**Attack Requirements and Assumptions:**
- A directory-fsync failure or directory-open failure, followed by a crash or power loss before the kernel writes the directory back. Both are in the audit's environment adversary model, but the combination is rare.
- No remote attacker can trigger it.

## Impact on Users
Small. The cursor is RAM-only and is re-derived from the store at startup, so there is no persisted store/cursor desync, and the consensus gate re-verifies stored bytes. The visible effects are:
- After the crash, coverage regresses below what the node used before it, which is a deferred halt until the aggregate is re-fetched.
- While it ran, the node served and relayed an aggregate (`ActiveAggregate`, relay) that it later does not hold. If it was the network's only holder (the "correlated restart" case PROOF-HANDLING §1 Persistence is written for), that copy is lost even though the node had reported success.

This is filed at Info because it is a gap in the positive argument for I5. Other paths in the same failure class (bridge snapshot `Persist`, producer pointer, follower checkpoint, SPV header file) also ignore `DirectoryCommit`, and earlier runs recorded that as a fragility. This file covers only the aggregate store, where the spec has an explicit "durable before advance" MUST.

## Technical Details / Code Analysis
Why the rest of the "durable before advance" argument holds:
- `FileCommit` (fs_helpers.cpp:108-137) checks `fflush` and `fdatasync`, and failure returns false (aggregate_store.cpp:64-70).
- A rename failure returns false (73-78).
- `VerifyStoreAggImpl` refuses adoption on `false`.
- `CommitAggregate` returns `false` to `ProducerEnv::Commit`, which makes the driver retry and then return `SystemError` (producer_driver.cpp:69-77).

The single unchecked step is the directory fsync. `DirectoryCommit` is vendored from Bitcoin Core, where it is used for best-effort flat-file allocation and not as a durability gate for a cursor.

## Reproduction
None (no compiler in this container). To confirm:
- Run under an `LD_PRELOAD` shim (or a `crash_inject.cpp` seam around `DirectoryCommit`) that makes `fsync` on a directory fd return `EIO`. Feed a peer aggregate with `VerifyAndStoreAggregate` and observe a return of 0 (not `AGG_STORAGE_ERROR`) and `AggActiveHeightForTest()` advancing.
- Then simulate loss of the un-fsynced entry by deleting `<datadir>/aggregates/<A>.agg`, restart, and observe `AggActiveHeightForTest()` lower than before.

## Recommendations
Give the aggregate store a checked directory sync, for example a `bool DirectoryCommitChecked(path)` that returns false when `open(dir, O_RDONLY|O_DIRECTORY)` or `fsync` fails. Return `false` from `Write` when it fails, so `VerifyStoreAggImpl` takes its existing `AGG_STORAGE_ERROR` / no-adopt branch and the producer takes its retry/`SystemError` branch. Consider the same change for the other atomic-replace writers listed above.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
