# Genesis bootstrap ignores a failed coin-state checkpoint and commits the genesis tip anyway

**Severity**: Info
**Impact**: On a fresh datadir, a failed genesis coin-state checkpoint (full disk, I/O error) goes unnoticed. The genesis tip pointer is committed and the node runs with a poisoned engine. It fails closed at the first connect and refuses the next restart as "state DB torn". There is no divergence, but a relied-upon durable write is dropped without any signal.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (`Startup` lines 627-646)
**Found by agent:** sub-property-auditor, batch = security-properties.md#storage-fault-handling
**Violates security property:** `security-properties.md#durable-write-ordering-across-stores/durability-discipline-across-all-writes/relied-upon-writes-not-silently-dropped` (also `#storage-fault-handling/fault-class-handling`)
**In scope of audit?** Yes (full disk / I/O error at any point).

## Description

NODE-ORCHESTRATION.md §3 requires the genesis engine checkpoint to be written before the tip pointer: "its engine checkpoint MUST be written so the committed tip has a well-formed durable state". `Startup` calls `m_state->Checkpoint();` and discards the `CoinStateStatus`, then calls `m_db->CommitConnect(...)` for genesis.

If the checkpoint fails:
- `LdbBackend::commit` poisons the engine and sets `write_fault`;
- the node continues with a durable genesis tip and no coin-state metadata;
- the first `ApplyPlaced` throws `EnginePoisoned` → COINSTATE_ERR → ENGINE_POISONED → fatal halt;
- on restart, `OpenDurableInto` finds no meta on an empty tree, recovery returns IN_SYNC, and the cheap consistency check refuses (MissingHighWater).

Every outcome is fail-closed. The finding is that the documented ordering requirement is not enforced, and the operator gets no error at the point of failure.

## Attack Scenario and Steps

1. A fresh node starts on a nearly full disk. The genesis checkpoint's synced LevelDB write fails.
2. `Startup` returns true. The node reports itself up, then halts on its first block connect with a coin-state poison message instead of the real cause.

**Attack Requirements and Assumptions:** an environmental fault on first start.

## Impact on Users

Confusing failure attribution on first start; no state divergence.

## Technical Details / Code Analysis

`node/src/node/node_context.cpp:632-646`:

```cpp
    g->nTx = 1;
    g->m_chain_tx_count = 1;
    m_state->Checkpoint();
    const auto entry = EncodeDiskIndex(*g);
    ...
    m_db->CommitConnect(std::span<const uint8_t>(g->GetBlockHash().data(), 32), ...);
```

## Reproduction

None. Suggested test: inject a failing `leveldb::Env` into the coin-state store on a fresh datadir, and assert that `Startup()` returns false and no tip key is written.

## Recommendations

Check the return value (`if (m_state->Checkpoint() != CoinStateStatus::OK) return false;`) before committing the genesis tip. Consider marking `ICoinState::Checkpoint` `[[nodiscard]]`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
