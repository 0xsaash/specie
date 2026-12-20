# The weak-subjectivity checkpoint gate turns "root_at could not be computed" into a block-invalid verdict that condemns the block

**Severity**: Info
**Impact**: If `FrontierRootOfAncestry` ever returns no value while the block at the checkpoint height is being connected, `ConnectTip` returns `INVALID` and `InvalidBlockFound` durably marks that block and its subtree `BLOCK_FAILED_VALID`. A local inability to compute becomes a permanent verdict on the checkpointed chain. Startup treats the same condition as a local fault and refuses to start. The path is not reachable under current parameters, so this is fragility, not a live bug.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (gate lambda lines 760-766; startup check lines 741-757; `FrontierRootOfAncestry` lines 1138-1187); `node/src/chainstate/chainstate_manager.cpp` (`ConnectTip` lines 778-783; `ConnectFromFork` lines 532-535; `InvalidBlockFound` lines 581-606)
**Found by agent:** sub-property-auditor, batch = security-properties.md#block-index-validity-flags-and-invalidity-marking/disposition-polarity
**Violates security property:** `security-properties.md#block-index-validity-flags-and-invalidity-marking/disposition-polarity`
**In scope of audit?** Yes

## Description

The gate installed at startup when a checkpoint ships:

```cpp
// node_context.cpp:760-766
m_chainstate->SetAnchorCheckpointGate([this, ws_floor, r0](const ::CBlockIndex& idx) ... -> bool {
  if (static_cast<uint64_t>(idx.nHeight) != ws_floor) return true;
  const auto r = FrontierRootOfAncestry(&idx, ws_floor);
  return r.has_value() && *r == r0;
});
```

```cpp
// chainstate_manager.cpp:778-783
if (anchor_checkpoint_gate_ && !anchor_checkpoint_gate_(*pindexNew)) {
  LOG_CHAIN_ERROR(...);
  return ConnectStatus::INVALID;
}
```

`INVALID` goes to `InvalidBlockFound` (`ConnectFromFork`, line 533), which persists `BLOCK_FAILED_VALID`. The gate collapses two outcomes into one `false`:
- a computed root that differs from `r0` (block-invalid: not the checkpointed chain);
- no root at all (`std::nullopt`).

The startup check classifies `nullopt` the other way:

```cpp
// node_context.cpp:742-749
const auto have = FrontierRootAt(ws_floor);
if (!have) {
  LOG_ERROR("Refusing startup: ... root_at(the checkpoint height) could not be computed (missing ancestry / accumulator fault) ... Refusing (fail closed).", ...);
  return false;
}
```

So the same "could not compute" outcome is a local fault at startup and a block-invalid verdict at connect.

`FrontierRootOfAncestry` returns `nullopt` when:
- `GetAncestor` yields null;
- `HistoryArchive::Append` fails;
- `FrontierAt` fails.

Under current parameters none of these is reachable for a block at the checkpoint height: the ancestry is in the index, and startup rejects `ws_floor > HIST_MAX_HEIGHT`. The `m_history->RootAtCount` fast path also returns `nullopt` on lock contention or a degraded history service, but that only falls through to the replay path. The polarity is therefore safe only because the uncomputable case cannot occur today.

## Attack Scenario and Steps

There is no attacker-driven path today. The risk is that a future change makes `FrontierRootOfAncestry` fallible: an allocation-bounded archive, a store-backed fast path that returns `nullopt` instead of falling through, or a capacity change. The first block at the checkpoint height would then be condemned durably on that node, the node could never follow the checkpointed chain, and the startup check would then refuse.

**Attack Requirements and Assumptions:**
- A checkpoint must ship (`nAnchorFloorHeight > 0`), which the spec calls dormant until then.
- Requires a code or parameter change that makes the root uncomputable at connect.

## Impact on Users

None today. It is a latent polarity inversion on a path that condemns durably.

## Technical Details / Code Analysis

See the quotes above. CSM-STATE-MACHINE.md §4 requires `INVALID` only for a checkpoint *miss* (`root_at(H0) != R0`). §3 classifies failures attributable to local computation as local-fault ("MUST NOT condemn"). The startup sibling (lines 741-757) applies §3.

## Reproduction

None. A unit test that installs a gate whose root function returns `nullopt` (for example, by stubbing `FrontierRootOfAncestry` through a test seam) and connects the block at `ws_floor` would show `BLOCK_FAILED_VALID` set on it.

## Recommendations

Make the gate tri-state: match → pass, computed mismatch → `INVALID`, `nullopt` → `FATAL` (halt). That mirrors the startup refusal and the §3 local-fault polarity.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
