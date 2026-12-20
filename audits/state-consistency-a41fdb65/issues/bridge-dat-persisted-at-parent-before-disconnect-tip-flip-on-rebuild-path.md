# `bridge.dat` is persisted for the parent before the disconnect's tip flip on the snapshot-miss rebuild path, contrary to the durable-write-ordering spec

**Severity**: Info
**Impact**: On a disconnect where the in-RAM bridge snapshot is missing or does not verify, `bridge.dat` is durably bound to the parent block before the tip pointer moves. If the disconnect then fails or the node crashes, `bridge.dat` describes a block that is not the committed tip. Today only the startup reconcile, which compares the block hash, keeps this from being used, so the bridge stays consistent.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/coin_state_commit_sink_graft.cpp` (`OnDisconnect` 439-475); `node/src/node/node_context.cpp` (`RebuildBridgeTo` 940-1032, start-up bridge reconcile 801-834); `node/specs/DURABLE-WRITE-ORDERING.md` ("Operations composed through helpers")
**Found by agent:** sub-property-auditor, batch = `security-properties.md#durable-write-ordering-across-stores/per-store-write-protocols` (label C)
**Violates security property:** `security-properties.md#durable-write-ordering-across-stores/per-store-write-protocols/bridge-snapshot-write-protocol` (parent: "each store's own durable write is atomic, ordered relative to the tip commit, and bound to the block it describes")
**In scope of audit?** Yes. It concerns write ordering of `bridge.dat` relative to the tip commit. It is reported at Info because the current startup check makes it fail-safe.

## Description
`node/specs/DURABLE-WRITE-ORDERING.md` states for the connect and disconnect bridge hooks:

> "The block's tip batch precedes the `bridge.dat` snapshot. Startup compares the snapshot's block binding and root with the committed chain and rebuilds a stale or invalid snapshot."

On the normal path this holds. `OnDisconnect` calls `PersistBridgeBestEffort(parent)` only after `BlockCommit::Disconnect` returned `OK`, which means after the synced `CommitTip`.

When `RestoreTo(block_hash)` finds no retained snapshot, or the restored snapshot fails `m_verify_bridge_root(*parent)`, `OnDisconnect` calls `m_rebuild_bridge(*parent)`. That is `NodeContext::RebuildBridgeTo(&parent, true)`, which ends with:

```cpp
// node/src/node/node_context.cpp:1025-1026
  const uint256 target_hash = target->GetBlockHash();
  if (!m_bridge->Persist(static_cast<uint64_t>(target->nHeight), std::span<const uint8_t>(target_hash.begin(), 32)))
```

So `bridge.dat` is written atomically and bound to (parent height, parent hash), while the committed tip is still the child. Only after that does `OnDisconnect` run `m_commit.Disconnect(...)` (`coin_state_commit_sink_graft.cpp:468`), whose `CommitTip` is the linearization point. If `Disconnect` fails (`JOURNAL_MISSING`, `DB_READ_FAIL`, `COINSTATE_ERR`, `STATE_MISMATCH`, `DB_WRITE_FAIL`), `restore_pre_bridge()` returns the RAM bridge to the child's state. Nothing re-persists `bridge.dat`, so the durable file stays bound to the parent. A crash between the rebuild's `Persist` and `d4_pre`/`d4_post` has the same effect.

## Attack Scenario and Steps
1. The tip is block B at height h, with a disconnect pending: a reorg deeper than `kSnapshotDepth` = 64, a reorg right after restart (snapshot ring primed only partially), or a snapshot that fails parent-root verification.
2. `OnDisconnect(B)` misses the snapshot and calls `RebuildBridgeTo(parent)`. That writes `bridge.dat` = (h-1, hash(parent), root(parent)).
3. The node crashes before `CommitTip` (crash point `d4_pre`), or `BlockCommit::Disconnect` returns a local fault and the node halts with `ENGINE_POISONED`.
4. At restart the committed tip is B at height h, and `bridge.dat` is bound to the parent.

**Attack Requirements and Assumptions:**
- An environmental fault (crash, IO error, missing journal) in the window between the rebuild's `Persist` and the tip flip. Peers can make deep reorgs, which take the rebuild path, more likely, but they cannot cause the fault.

## Impact on Users
None observed today. The startup reconcile (`node_context.cpp:801-834`) sets `agrees` only if `b.height == tip->nHeight`, `b.block_hash == tip_hash`, the recomputed header bridge root equals `tip->bridgeRoot`, and the registration words are complete. A parent-bound `bridge.dat` fails the height and hash comparison, so the node rebuilds from the chain, or refuses to start if rebuild fails.

The finding is that the spec's stated ordering is not what the code does. The "bound to the block it describes" half of the sub-property holds: the file does describe the parent exactly. The "ordered relative to the tip commit" half holds only because of the startup hash comparison. A reconcile that compared only the height, or only the bridge root, would accept the parent's bridge state for the child tip whenever the child carried no bridge ops (equal roots). That would be silent divergence in the registration words and nullifier set used by the next block.

## Technical Details / Code Analysis
```cpp
// node/src/chainstate/coin_state_commit_sink_graft.cpp:439-475
  if (m_bridge) {
    bool restored = m_bridge->RestoreTo(BlockHashWord(bh));
    if (restored && m_verify_bridge_root && !m_verify_bridge_root(*parent)) {
      ...
      restored = false;
    }
    if (!restored) {
      bool rebuilt = false;
      try {
        rebuilt = m_rebuild_bridge && m_rebuild_bridge(*parent);   // RebuildBridgeTo(parent) -> Persist(parent)
      } ...
      if (!rebuilt) {
        restore_pre_bridge();
        return Result::ENGINE_POISONED;
      }
    }
  }

  const specie::chainstate::CommitResult r = m_commit.Disconnect(height, hash, parent_hash, proot);  // CommitTip inside
  if (r != specie::chainstate::CommitResult::OK)
    restore_pre_bridge();                                       // RAM only; bridge.dat stays at parent
  switch (r) {
  case specie::chainstate::CommitResult::OK:
    PersistBridgeBestEffort(static_cast<uint64_t>(parent->nHeight), parent_hash, "disconnect");
```

`BridgeState::Persist` (`bridge_state.cpp:334-386`) itself is sound: it writes `bridge.dat.tmp`, runs `FileCommit` (fdatasync, checked), renames, and runs `DirectoryCommit` (unchecked). The header carries (height, 32-byte block hash, `BridgeStateRoot`). The defect is the call site's position relative to the tip commit, not the writer.

## Reproduction
None (no build tools here). Use the crash matrix: arm `SPECIE_KILL_AT=d4_pre` in a scenario where the disconnect takes the rebuild path. For example, call `BridgeState::ReplaceSnapshotForTest` with a blob that fails parent-root verification, or reorg deeper than 64 blocks. Restart and check for the log line "bridge: durable state does not describe the tip (bound to a different block) — rebuilding from the chain". Also check that `bridge.dat`'s header names the parent while `ReadTip` names the child.

## Recommendations
Have `RebuildBridgeTo` take a `persist` flag and pass `false` from the disconnect hook. Its only durable write then remains the post-commit `PersistBridgeBestEffort(parent)`. Alternatively, update `DURABLE-WRITE-ORDERING.md` to say that `bridge.dat` may lead the tip on the rebuild path, and that the startup reconcile's block-hash comparison is load-bearing. Keep a regression test that pins that comparison.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
