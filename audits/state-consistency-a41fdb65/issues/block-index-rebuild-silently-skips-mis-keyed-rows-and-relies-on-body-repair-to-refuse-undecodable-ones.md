# Block-index rebuild drops mis-keyed rows without refusing, and refuses undecodable rows only because body-store repair ran first

**Severity**: Info
**Impact**: A persisted block-index row that decodes but does not hash to its key is dropped at restart together with its whole subtree. Nothing is logged and startup is not refused, so an off-main branch, including any durable failed mark or operator invalidation inside it, vanishes from the reloaded index. The rebuild function itself also drops undecodable rows. Startup refuses them only because a different function (`RepairBodyStore`) happened to scan and decode the same rows earlier.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/chain_persistence_graft.cpp` (`RebuildBlockTreeFromSubstrate`, lines 64-76 and 92-124); `node/src/chainstate/recovery.cpp` (`RepairBodyStore`, lines 36-39); `node/src/node/node_context.cpp` (`Startup`, lines 502 and 619-628)
**Found by agent:** sub-property-auditor, batch = security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/per-store-reconciliation-at-startup/block-index-rebuild
**Violates security property:** `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/per-store-reconciliation-at-startup/block-index-rebuild` (the claim: "rebuilt faithfully from persisted rows, and an inconsistent tip or incomplete scan refuses startup")
**In scope of audit?** Yes. Restart reconciliation of the block index and its validity flags is named in scope. The environment (storage faults) is in the adversary set. This is a verification gap and a fragility note; I found no remote trigger.

## Description

`RebuildBlockTreeFromSubstrate` reads every `b` row and handles a complete scan as follows (`chain_persistence_graft.cpp:64-76`):

```cpp
  for (auto& [kh, bytes] : raw) {
    ::CDiskBlockIndex d;
    if (!DecodeDiskIndex(bytes, d))
      continue;                                   // undecodable row: dropped
    ::CBlockHeader h = HeaderFromDisk(d);
    // An entry must hash to its key; a torn or edited record would otherwise fabricate a chain.
    if (ToArr(h.GetHash()) != kh)
      continue;                                   // mis-keyed row: dropped
    children[ToArr(h.hashPrevBlock)].push_back(kh);
    by_hash.emplace(kh, Node{h, d.nStatus, d.nFile, d.nDataPos, d.nTx});
  }
```

The loader then walks from genesis (lines 92-124). A row is loaded only if its parent was loaded, so dropping one row also drops every row beneath it. Descendant failure is re-derived only along this walk (`parent_failed`, lines 97 and 114-115). The function returns `true` as long as the committed tip is reachable with matching height and `stateRoot` (lines 126-134).

The two `continue`s therefore behave differently from the incomplete-scan case, which refuses (lines 58-62: "A truncated index scan could silently drop off-main entries the tip check never covers, so an incomplete enumeration refuses startup"). The comment's own reasoning, that off-main entries are not covered by the tip check, applies equally to a row that is skipped here:
- **Undecodable rows.** Startup still refuses them, but only because `Startup` calls `RepairBodyStore` first (node_context.cpp:502). That function runs its own `ReadAllIndexEntries` scan and returns `false` on any `DecodeDiskIndex` failure (`recovery.cpp:36-39`). The rebuild depends on this adjacent check and states no such dependency. Reordering, a second caller of the rebuild, or a relaxed body repair (for example "skip rows without `BLOCK_HAVE_DATA`") would turn the refusal into a silent drop.
- **Mis-keyed rows** (they decode, but the header hash is not the key). Nothing refuses them. `RepairBodyStore` does not check the key binding. If the row is on the main chain, the tip becomes unreachable and startup refuses, which is fail-closed. If the row is off-main, it and its subtree are silently missing after restart. That includes:
  - a durable `BLOCK_FAILED_VALID` root, so the descendants lose their re-derived failed status;
  - an operator `invalidateblock` mark;
  - a connected-then-disconnected heavier branch that RESTART-RECOVERY.md says is "re-adopted from disk".

`ReloadFailedBlocks` (lines 138-181) cannot restore such a row: it applies the same hash-equals-key check and skips it again.

## Attack Scenario and Steps

There is no remote attacker. The trigger is local state:
1. The node has an off-main branch with persisted rows. For example, the operator ran `invalidateblock X` on a connected block, which wrote X's row with `BLOCK_FAILED_VALID` (`MarkFailedAtomic`) and disconnected it.
2. X's row is persisted so that it decodes but hashes to a different key. This needs a checksum-preserving corruption of the value (lying storage, a firmware or filesystem bug that LevelDB's block CRC does not catch), a software bug in a row writer, or a hand-edited or copied database.
3. Restart: the scan is complete, the row is skipped, X's subtree is not loaded, and the tip check passes. Startup succeeds with no message.
4. A peer re-announces X's branch. The headers are accepted as new because no failed mark exists in RAM. If the branch becomes most-work and covered, the node reorganizes onto the branch the operator invalidated. If X was consensus-invalid, it is re-validated and re-rejected, so only work is lost.

**Attack Requirements and Assumptions:** a local, checksum-preserving corruption or a software bug that misplaces a row. LevelDB checksum verification makes random bit-rot surface as an iterator error, and that path refuses correctly. The undecodable-row half has no current trigger at all. It is a fragility note about a check that holds only because of an adjacent function.

## Impact on Users

Today: an operator invalidation, or a failed mark on an off-main branch, can be lost across restart under rare local corruption, with no detection. The property requires such marks to be restored ("Durable `BLOCK_FAILED_VALID` marks MUST be restored ... so a condemned chain remains condemned across restart", CSM-STATE-MACHINE.md §6). Main-chain state is not affected, because the tip-reachability check fails closed. Going forward: the refusal of undecodable rows is not a property of the rebuild function, so a refactor of the startup order could silently weaken it.

## Technical Details / Code Analysis

Startup order (`node/src/node/node_context.cpp`):

```cpp
502  if (!specie::chainstate::RepairBodyStore(*m_bodies, *m_db)) {
         ... return false; }
...
619  const auto genesis_hash = m_params.GenesisBlock().GetHash();
620  const bool tried_rebuild = (rec != specie::chainstate::RecoveryResult::FRESH);
621  const bool recovered =
622      tried_rebuild &&
623      specie::chainstate::RebuildBlockTreeFromSubstrate(*m_db, m_chainstate->BlockManagerForRecovery(), genesis_hash);
```

`RepairBodyStore` (`node/src/chainstate/recovery.cpp:36-39`) decodes but does not check the key binding:

```cpp
  for (const auto& [hash, raw] : entries) {
    ::CDiskBlockIndex d;
    if (!DecodeDiskIndex(std::span<const uint8_t>(raw.data(), raw.size()), d))
      return false;
```

The rebuild's walk (`chain_persistence_graft.cpp:92-124`) loads a child only through `children[parent_h]`, so a skipped row hides its subtree. Descendant failure is propagated only through `parent_failed` on that walk.

What would confirm it: a `chain_persistence_graft_tests` case that persists a connected chain plus an off-main invalidated block X, overwrites X's row value with a row encoding a different header (still decodable), and asserts that `RebuildBlockTreeFromSubstrate` returns `false`. Today it returns `true` and `LookupBlockIndex(X)` is null. A second case would call `RebuildBlockTreeFromSubstrate` directly on a DB with one undecodable off-main row; today it returns `true`.

## Reproduction

None (no compiler in this container). The test sketches above exercise the real functions.

## Recommendations

Make `RebuildBlockTreeFromSubstrate` refuse on its own (return `false`) when any row fails to decode or does not hash to its key. The policy then no longer depends on `RepairBodyStore` running first. Optionally also refuse when a decodable, correctly keyed row is unreachable from genesis while carrying `BLOCK_FAILED_VALID` or `BLOCK_HAVE_DATA`, at least by logging it. That case is the one tracked in `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
