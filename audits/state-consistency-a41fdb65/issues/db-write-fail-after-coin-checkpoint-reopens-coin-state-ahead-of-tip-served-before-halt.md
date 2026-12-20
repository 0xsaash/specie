# Commit failure after the coin-state checkpoint reloads coin state one block ahead of the tip, and it is served until shutdown

**Severity**: Info
**Impact**: After a disk write fault between the coin-state checkpoint (C4) and the tip commit (C5), the in-process coin state is reloaded at the child block's state while the tip and bridge stay at the parent. Until shutdown completes, `getcoin` and mempool liveness answer from that child state for a block that is not on the active chain.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/block_commit.cpp` (`BlockCommit::Connect` 255-278), `node/src/chainstate/coin_state_commit_sink_graft.cpp` (`OnConnect` 387-389, `RecoverCoinState` 184-187, `IsLive` 537-), `node/src/ledger/coin_state.cpp` (`CoinState::Reopen` 678-689), `node/src/node/node_context.cpp` (`CoinIsLive` 1956-1960, mempool liveness lambda 1967-1981), `node/src/rpc/node_rpc.cpp` (`getcoin` 527-552), `node/src/chainstate/kernel_notifications.cpp` (`fatalError` 15-23)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#cross-store-unwind-ordering` (with `#consensus-rejected-transitions-leave-state-consistent`, `#bridge-unwind-on-any-non-success`, `#cache-and-memo-coherence`)
**Violates security property:** `security-properties.md#cross-store-unwind-ordering` (under "Atomicity of a failed or rejected connect")
**In scope of audit?** Yes. The environment (IO errors, full disk) is in the adversary set. The property paragraph requires detection to fail closed "before the divergent state is used, served".

## Description
`BlockCommit::Connect` mutates the stores for a block in this order:
1. bridge, in RAM (`ApplyBlock`, unwound by `BridgeUnwindGuard`);
2. coin state, in RAM (`ApplyPlaced`);
3. C2: journal and pending-connect marker;
4. C4: coin-state checkpoint (`m_state.Checkpoint()`, a synced LevelDB batch);
5. C5: `CommitConnect`, which writes the index entry and the tip pointer and clears the marker in one synced batch.

If C5 throws (disk full, IO error, or a sticky LevelDB background error), `Connect` returns `DB_WRITE_FAIL`. On that return the guard reverts the bridge to the parent. The sink then calls `RecoverCoinState()`, which runs `CoinState::Reopen()` and rebuilds the engine from the *durable* checkpoint. That checkpoint landed in step 4, so it is the **child's** state.

The result:
- coin state: one block ahead (the child);
- bridge: the parent;
- RAM and durable tip: the parent.

The coin store is not unwound. It is reloaded ahead of the other stores, which is exactly what the sub-property forbids ("leaves no store ahead of the others").

The design accepts this because the outcome is `ENGINE_POISONED`. That becomes `FATAL`, then `EmitFatalError`, then `LatchFatalError` and `RequestShutdown()`. At restart, recovery reconciles the C4→C5 state from the marker (CSM §6a case 2). But the latch only gates `ConnectTip`, `DisconnectTip` and `ActivateBestChain`. Readers of the live coin state do not consult it, and shutdown is asynchronous: the main loop has to notice the flag before RPC stops. During that window:
- `getcoin` reports `live: true` ("an unspent coin in the confirmed state") for outputs created in the uncommitted child block, and `live: false` for coins the child spent.
- Mempool admission's liveness lambda (`LiveSlots`) does the same.

This is the RAM image of the C4→C5 crash state, which restart recovery repairs *before* serving. The in-process path serves it without that repair.

The disconnect direction has the same shape. In `BlockCommit::Disconnect`, the coin state is reverted and checkpointed to the parent (C4). If `CommitTip` then throws, `OnDisconnect` restores the bridge to the child (`restore_pre_bridge`) and returns `ENGINE_POISONED`, with the coin state left at the parent. Coin state is then one block *behind* a tip and bridge still at the child, and `getcoin` answers from the parent's state until shutdown.

## Attack Scenario and Steps
1. The node's datadir is near full, or its disk returns IO errors (environmental adversary).
2. A normal block B arrives. Connect reaches C4: `Checkpoint()` succeeds, so the synced coin-state batch for B lands. C5's synced `WriteBatch` then fails and `CommitConnect` throws.
3. `Connect` returns `DB_WRITE_FAIL`. The bridge guard reverts the bridge. `RecoverCoinState()` → `Reopen()` loads B's coin state. The sink returns `ENGINE_POISONED`, the fatal latch is set and shutdown is requested.
4. Before RPC is stopped, a wallet or exchange back end calls `getcoin <commitment of an output of B>` and gets `live: true`, although B is not on the active chain and its tip commit failed. A coin spent by B reads as not live.
5. On restart, recovery rolls B back (the spec mandates rollback for the C4→C5 state). The coin is "unconfirmed" again until B reconnects, which it may never do if a heavier sibling is chosen meanwhile.

**Attack Requirements and Assumptions:**
- A disk write fault at one specific point (C5 after C4). This is environmental, not attacker-steerable to the instant.
- A reader must query in the window between the fatal latch and the RPC server stopping. The window is short but not zero, and nothing closes it.
- No peer or miner capability is needed beyond producing an ordinary block.

## Impact on Users
For a short window, coin-state reads disagree with the active chain. A client that trusts `getcoin` as "confirmed state" could act on a coin that the recovered chain does not contain. The impact is bounded by the shutdown race and by the fact that restart repairs the store, hence Info.

## Technical Details / Code Analysis
`node/src/chainstate/block_commit.cpp:255-278`. The coin state is checkpointed before the tip commit:
```cpp
  try {
    m_db.WriteJournal(height, block_hash32, placed_record);
    m_db.WritePendingConnect(height, block_hash32);

    if (m_state.Checkpoint() != CoinStateStatus::OK)
      return CommitResult::COINSTATE_ERR;
    ...
    m_db.CommitConnect(block_hash32, index_entry, tip);
  } catch (const std::exception& e) {
    ...
    return CommitResult::DB_WRITE_FAIL;
  }
```
`node/src/chainstate/coin_state_commit_sink_graft.cpp:387-389, 184-187`. The sink reloads the engine from disk:
```cpp
  case specie::chainstate::CommitResult::DB_WRITE_FAIL:
    RecoverCoinState();
    return Result::ENGINE_POISONED;
...
void CoinStateCommitSink::RecoverCoinState() {
  m_state.Reopen();
  m_state_self_checked = false;
}
```
`node/src/ledger/coin_state.cpp:678-689`. `Reopen` constructs a fresh engine from the last durable checkpoint, which here is the child's.

`node/src/chainstate/kernel_notifications.cpp:15-23`. A fatal error only *requests* shutdown:
```cpp
  m_fatal.store(true, std::memory_order_release);
  LogError("*** FATAL: %s\n", message.original);
  RequestShutdown();
```
`node/src/node/node_context.cpp:1956-1960` → `ChainstateManager::CoinIsLive` → `CoinStateCommitSink::IsLive` → `m_state.Contains`. None of these checks `HadFatalError()`. `node/src/rpc/node_rpc.cpp:543-552` (`getcoin`) serves the result as "an unspent coin in the confirmed state".

Spec anchors:
- CSM §6a case 2: the C4→C5 state "momentarily violates invariant 3" and "Recovery MUST roll back".
- CSM local-fault rule: "MUST either halt (recovering durable state to its last checkpoint first)".
- NODE-ORCHESTRATION §7: "The node halts rather than continue on damaged state."

The code follows the letter of the local-fault rule: it reloads the last checkpoint and requests a halt. But "the last checkpoint" is the ahead-by-one state that restart recovery would roll back, and readers are not quiesced before the halt.

## Reproduction
None yet (no build tooling in this container). Suggested test:
1. Use the crash and fault seams (`node/src/storage/crash_inject.cpp`; `MaybeKill("c5_pre")` marks the spot) or a LevelDB `testing_env` (`BlockDB` accepts one) to make the C5 `WriteBatch` fail after `engine_commit_post`.
2. From another thread, call `NodeContext::CoinIsLive` on an output created by the block, before the shutdown flag is processed.
3. Expected: `1`, while `ActiveTip()` is the parent.
4. Mirror test for disconnect: fail `CommitTip` after the disconnect checkpoint, then query a coin the disconnected block spent.

## Recommendations
On `DB_WRITE_FAIL` (and `COINSTATE_ERR`) after the C4 checkpoint, do not leave the reloaded engine readable.

Either:
- run the same rollback that restart recovery would run (revert the marker-named block from its journal before returning), or
- make the coin-state read paths (`IsLive`, `LiveSlots`, `Prove`, `getcoin`, light serving) refuse once `HadFatalError()` is set.

The second option also covers every other fatal-window reader.

## Validation Information
