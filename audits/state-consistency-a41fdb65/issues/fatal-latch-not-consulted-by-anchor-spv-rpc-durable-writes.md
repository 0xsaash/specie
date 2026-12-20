# The fatal latch is not consulted by the anchor/SPV write paths; floor raises, anchor-conflict records and SPV headers are still made durable after a fatal

**Severity**: Info
**Impact**: Between a latched fatal and process exit, `submitanchor`, `submitbtcheaders` and `clearanchoralert` keep making irreversible durable writes: a finality-floor raise, anchor-conflict latch changes and SPV headers. Some of these are derived from RAM chain state that the fatal just declared untrustworthy. This contradicts the halt discipline, and today it holds only because those RAM views usually equal the committed chain.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (`RaiseFinalityFloorLocked` 1270-1320, `RaiseFinalityFloorForBtcAnchorEx` 1334-1377, `RecordAnchorConflict` 1387-1408, `RecordAnchorConflictIfStillConflicting` 1410-, `ClearAnchorConflict` 1455-, `SubmitBtcHeaders` 1559-1596, `HadFatalError` 213-215); `node/src/rpc/node_rpc.cpp` (`submitanchor` handler around 2585-2660); `node/src/node/init.cpp` `Shutdown()` 300-312
**Found by agent:** sub-property-auditor, batch = `security-properties.md#storage-fault-handling/fatal-latch-and-halt-discipline`
**Violates security property:** `security-properties.md#storage-fault-handling/fatal-latch-and-halt-discipline`
**In scope of audit?** Yes

## Description

The latch (`ChainstateManager::m_fatal_error` plus `KernelNotifications::m_fatal`, combined by `NodeContext::HadFatalError`) is checked by every chain-mutation entry point: `ActivateBestChain`, `ConnectTip`, `DisconnectTip`, `InvalidateBlock`, `ReconsiderBlock`, `MarkHeaderFailedOnStructuralReject`, `SubmitBlock`, `GenerateBlock`, `ConnectAssembledBlock` and the template paths. No RPC handler checks it (`grep HadFatalError node/src/rpc` finds nothing), and the anchoring methods on `NodeContext` that the RPC layer calls do not check it either:

- `RaiseFinalityFloorForBtcAnchorEx` and `RaiseFinalityFloorLocked` (1270-1377) read the RAM active chain (`ActiveTip`, `GetBlockAtHeight`, `GetBestHeader`). They then call `WriteFinalityFloorRecord` (a synced write) and `SetFinalityFloor`. The floor is irreversible: it bounds every later disconnect, invalidation and reorg.
- `RecordAnchorConflictIfStillConflicting` / `RecordAnchorConflict` compare an anchor against "our validated block id at that height" from the RAM chain and durably latch a conflict.
- `ClearAnchorConflict` erases durable conflict records.
- `SubmitBtcHeaders` persists SPV headers.

The fatal notification calls `RequestShutdown()`. `Shutdown()` stops RPC first, but the window between the latch and `StopNodeRpcServer()` is unbounded from the RPC side: the main thread must first wake from `WaitForShutdown()`. Any request already in flight, or arriving in that window, completes its durable write.

Today the reads these writers depend on (RAM active chain, block hashes, best header) match the committed chain in almost every fatal case. The tip only moves after a durable C5, and a failed C5 leaves it in place. So no concrete divergence follows, and this is filed as a verification gap. The exceptions are the states the latch exists for:
- an `InvalidateBlock` whose `FAILED` persist failed. The RAM chain still contains a block that RAM marks `BLOCK_FAILED_VALID`, and `RaiseFinalityFloorLocked` does not check `IdxFailed`, so the floor can be durably pinned on or above a block the operator just invalidated. After restart the invalidation is gone (never durable) but the floor blocks a retry ("at/below the Bitcoin-final floor").
- RAM state left inconsistent by an exceptional exit (see `exception-escaping-connect-disconnect-swallowed-without-fatal-latch`, where no latch is set at all).

## Attack Scenario and Steps

1. The operator runs `invalidateblock X` (height h, above the floor). `IdxMarkFailed(X)` is set in RAM, and `MarkFailedAtomic` throws (disk full). `InvalidateBlock` latches fatal and returns before any tip move. The tip still contains X.
2. Before RPC stops, the anchoring sidecar (or the operator) calls `submitanchor` for an anchor committing a block at height ≥ h on that chain, with enough SPV depth.
3. `RaiseFinalityFloorForBtcAnchorEx` passes every gate, because none consults the latch or X's FAILED bit, and durably writes floor ≥ h.
4. Restart. X is not failed (the mark was never persisted), and the floor is ≥ h. A retry of `invalidateblock X` is refused.

**Attack Requirements and Assumptions:**
- A local storage fault plus an anchor submission in the latch-to-RPC-stop window. Anchors are permissionless, but the RPC caller is the operator's sidecar.
- The result is a consistent but operator-unintended durable state. No silent divergence from replay is shown, hence Info.

## Impact on Users

Low today. The halt discipline the property states ("once a fatal condition is latched, no thread, RPC, peer path or startup step mutates or serves state") is not enforced for the anchoring writers. Their correctness after a fatal depends on an undocumented invariant: the RAM chain they read equals the committed chain. Any future fatal cause that breaks that invariant would let an irreversible floor or a durable conflict latch be derived from damaged RAM state.

## Technical Details / Code Analysis

`node_context.cpp:1304-1310` (durable floor write with no latch check):

```cpp
if (m_db && !m_db->WriteFinalityFloorRecord(rec)) {
  LOG_ERROR("FATAL: failed to persist finality-floor raise ...");
  return FloorRaiseResult::StorageError;
}
m_chainstate->SetFinalityFloor(static_cast<int64_t>(height));
```

The other checks in that function are for tip height, identity at height via `GetBlockAtHeight`, SPV depth, successor work and best-header fork. None of them looks at `HadFatalError()` or `IdxFailed(idx)`.

`init.cpp:300-312`: `Shutdown()` stops RPC first, but only after `WaitForShutdown()` returns on the main thread. The fatal path itself (`KernelNotifications::fatalError`) only sets the flag and requests shutdown.

## Reproduction

None. To confirm: with `SPECIE_TEST_SEAMS`, set `BlockDB::TestSetFailWrites(true)` just before `InvalidateBlock(X)` so the FAILED persist fails and the latch is set. Then call `RaiseFinalityFloorForBtcAnchorEx` (or the `submitanchor` RPC) for a height ≥ X's height and observe `Raised` and the durable floor record.

## Recommendations

Check `HadFatalError()` under `cs_main` at the top of `RaiseFinalityFloorLocked`, `RecordAnchorConflict*`, `ClearAnchorConflict` and `SubmitBtcHeaders`, and refuse with a storage/halted status. Optionally reject all state-serving RPCs once the latch is set (see also `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`). As defense in depth, refuse a floor raise whose target block or any ancestor up to the tip is `IdxFailed`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
