# Exceptions escaping ConnectTip/DisconnectTip are swallowed by the peer message loop without a fatal latch, leaving partly unwound RAM state and skipping UpdateForReorg

**Severity**: Low
**Impact**: An allocation failure (or any other exception) at certain points in a block connect, disconnect or multi-block reorg leaves the coin state, bridge state, RAM block index or active-tip pointer out of step with the committed tip. The node then keeps running and serving that state, because no fatal error is latched. The node-level reorg effects for tip moves that were already committed (mempool, tx-index, aggregate cursor, producer reorg signal, frontier follower) are skipped and never run later.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/coin_state_commit_sink_graft.cpp` (`OnDisconnect` lines 439-466, `OnConnect` lines 305-335), `node/src/ledger/coin_state.cpp` (`RevertPlaced` lines 533-541), `node/src/chainstate/bridge_state.cpp` (`RestoreTo`/`Decode`), `node/src/chainstate/chainstate_manager.cpp` (`ConnectTip` lines 809-814, `ActivateBestChain`, `DisconnectTip`), `node/src/node/node_context.cpp` (`NodeContext::ActivateBestChain` lines 3009-3018), `node/src/p2p/net_processing.cpp` (`ProcessMessages` lines 4269-4282)
**Found by agent:** sub-property-auditor, batch = security-properties.md top-level nodes "Per-block transition exactness" / "Atomicity of a failed or rejected connect" / "Disconnect exactly inverts connect" / "Reorganization correctness"
**Violates security property:** `security-properties.md#atomicity-of-a-failed-or-rejected-connect/bridge-unwind-on-any-non-success` and `security-properties.md#reorganization-correctness/off-root-reorg-effects-reconciled` (also `#storage-fault-handling/fatal-latch-and-halt-discipline`)
**In scope of audit?** Yes. The property's adversary explicitly includes the environment ("allocation failure ... at any point"). Detection counts only if it runs before divergent state is used or served.

## Description

On the commit path, the sink and `BlockCommit` turn every *returned* failure into a classified result. `ENGINE_POISONED` leads to `ConnectStatus::FATAL`, then `EmitFatalError`, `LatchFatalError` and a halt. Several statements on the path can still *throw* while a store is mutated but not yet unwound:

1. `CoinStateCommitSink::OnDisconnect` calls `m_bridge->RestoreTo(bh)`, which decodes the parent snapshot into the live bridge state. It then calls `m_verify_bridge_root(*parent)` (`BridgeMatchesCommittedRoot`). Neither call is inside a `try`. If either throws after `RestoreTo` has replaced the registry and nullifier trees, the bridge is left at the parent state (or torn: `Decode` assigns `m_registry` and `m_nullifier`, then `RebuildNullifierKeyIndex` can throw before `m_reg_words` is replaced and before `InvalidateAll()` clears the root caches). The coin state and tip are still at the block, and `restore_pre_bridge` never runs.
2. `BlockCommit::Connect` takes the STATE_MISMATCH branch after `ApplyPlaced` has already mutated the coin state, then calls `m_state.RevertPlaced(placed_record, tmp)`. In `CoinState::RevertPlaced`, `SplitPlacedRecord`, `DecodePlacedJournal` and `alloc_journal_decode` run *outside* the `try` (coin_state.cpp:534-540). A throw there leaves the live coin state at "parent + rejected block's effects". The exception propagates, the bridge guard reverts the bridge, and the coin state is not unwound.
3. The `make_entry` lambda in `OnConnect` raises `index.nStatus` to `BLOCK_VALID_SCRIPTS | HAVE_DATA` and sets `nFile/nDataPos`. It then calls `EncodeDiskIndex` (which allocates), and only afterwards restores `index.nStatus = live`. A throw in `EncodeDiskIndex` leaves a not-yet-connected RAM index entry claiming scripts-level validity.
4. `ChainstateManager::ConnectTip` performs `m_coverage_latched.insert(pindexNew)` (an allocation) after the sink has durably committed the block (`CommitConnect`) and before `block_manager_.SetActiveTip(*pindexNew)`. A throw there leaves the durable tip, coin state and bridge at the block while the RAM active chain still ends at the parent.

None of these exceptions is caught between the throw point and the peer message loop. `ChainstateManager::ActivateBestChain`, `TrySwitchToNewTip`, `DisconnectToFork`/`ConnectFromFork`, `NodeContext::ActivateBestChain` and the shim `Chainstate::ActivateBestChain` have no handler. `PeerManagerImpl::ProcessMessages` catches `std::exception`/`...`, logs at `LogDebug(BCLog::NET, ...)`, and continues. No `LatchFatalError`/`EmitFatalError` runs. `NodeContext::ActivateBestChain` also skips its `UpdateForReorg(old_tip, new_tip)` call, because that call follows the throwing `m_chainstate->ActivateBestChain(nullptr)`. The `pending_events` vector, holding `BlockConnected`/`BlockDisconnected` for steps already committed, is dropped without `DispatchNotifications`.

The node's own spec requires the opposite: "The CSM's unrecoverable conditions (engine poison, I/O failure, commit failure) are routed to a fatal-error notification ... The node halts rather than continue on damaged state" (NODE-ORCHESTRATION.md §7). It also requires: "`DisconnectTip` returning failure MUST raise a fatal error and halt after recovering durable state to its last checkpoint" (CSM-STATE-MACHINE.md, disconnect paragraph). An exception is the one failure channel that bypasses both rules.

## Attack Scenario and Steps

This is an environment fault (allocation failure), not something a peer can force deterministically. A peer can, however, choose when the node does the expensive work.

1. The node has an active branch A. A peer (or a miner with real work) relays a heavier branch B that forks a few blocks back. This triggers `TrySwitchToNewTip`, which runs `DisconnectToFork` and then `ConnectFromFork`.
2. Under memory pressure, `std::bad_alloc` is thrown at one of the points above. For example, during the third `OnDisconnect`, the throw comes inside `BridgeMatchesCommittedRoot` (body decode, op derivation, root hash) after `RestoreTo` succeeded.
3. The exception unwinds through `ActivateBestChain` to `ProcessMessages`, which logs at debug level and continues.
4. The resulting state is as follows. The first two disconnects are committed durably (tip pointer moved, coin state checkpointed), and the RAM active chain reflects them. The third block is still the committed tip, but the live bridge state is at its parent. `UpdateForReorg` never ran for the two committed disconnects, so their transactions are not re-admitted, the tx-index is not unindexed, `m_agg_active` is not re-pointed, `SignalProducerReorg` is not sent and `DriveFrontier(fork)` is not called.
5. Until the next connect attempt, RPC and peer paths that read the bridge state serve values that match no block on the active chain. These include release-mempool revalidation, `ProjectedBridgeRoot` for templates, and bridge queries. The next `OnConnect` detects the bridge drift (BRIDGE_MISMATCH, then `OurBridgeProvenSoundBeforeCondemn` fails, then ENGINE_POISONED) and halts. A later *successful* activation calls `UpdateForReorg(old_tip=<already-moved tip>, new_tip)`, so the skipped segment's off-root effects are never reconciled.

**Attack Requirements and Assumptions:**
- Requires an exception at a specific point in the commit path. Realistically this is allocation failure, which the audit's property lists as an in-scope environmental adversary. I did not find a peer-controlled input that makes these statements throw for other reasons.
- Exposure lasts only until the next connect or disconnect (which detects the coin or bridge drift and halts) or until restart. The skipped off-root reorg effects (mempool, tx-index, aggregate cursor, producer and frontier signals) are not self-healing within the session.

## Impact on Users

- Between the swallowed exception and the next detection point, the node serves bridge or coin-state reads that do not match any block on its active chain. This reaches release admission, templates, `getbridge`-style RPC and light-client membership proofs built from the live `CoinState`. Clients that check proofs against header roots would reject them. Wallets and relayers that trust the node's RPC would not.
- Mempool and tx-index can stay on the abandoned branch for the rest of the session. The producer and frontier follower may not get the reorg signal from these code paths. This is local off-root state, but it is exactly the state that REORG-EFFECTS.md says must be reconciled on every branch change.
- Consensus state on disk is not corrupted. Restart recovery and the next-connect checks fail closed. The severity is therefore Low.

## Technical Details / Code Analysis

`node/src/chainstate/coin_state_commit_sink_graft.cpp:439-470` (disconnect). `RestoreTo` and the verifier run outside any `try`, and `restore_pre_bridge` only runs on a returned non-OK result:

```cpp
  if (m_bridge) {
    bool restored = m_bridge->RestoreTo(BlockHashWord(bh));
    if (restored && m_verify_bridge_root && !m_verify_bridge_root(*parent)) {
      ...
      restored = false;
    }
    if (!restored) {
      bool rebuilt = false;
      try {
        rebuilt = m_rebuild_bridge && m_rebuild_bridge(*parent);
      } catch (const std::exception& e) {
      ...
  }
  const specie::chainstate::CommitResult r = m_commit.Disconnect(height, hash, parent_hash, proot);
  if (r != specie::chainstate::CommitResult::OK)
    restore_pre_bridge();
```

`node/src/chainstate/bridge_state.cpp` `Decode` (tail). The live trees are replaced before the allocating key-index rebuild, and `m_reg_words` and the caches are updated only afterwards:

```cpp
  m_registry = std::move(reg);
  m_nullifier = std::move(nul);
  RebuildNullifierKeyIndex();        // reserve/insert: can throw
  m_reg_words = std::move(rw);
  m_encoded_cache.reset();
  m_encoded_gen = 0;
  InvalidateAll();                   // clears m_reg_root_cache / m_null_root_cache
```

`node/src/ledger/coin_state.cpp:533-541`. The decode runs outside the `try` on the revert-after-mismatch path:

```cpp
CoinStateStatus CoinState::RevertPlaced(std::span<const uint8_t> record, Word& out_root) {
  std::vector<uint8_t> pj_bytes, aj_bytes;
  if (!specie::ledger::SplitPlacedRecord(record, pj_bytes, aj_bytes))
    return CoinStateStatus::MALFORMED;
  auto journal = specie::ledger::DecodePlacedJournal(pj_bytes);
  AllocJournal aj;
  if (!journal || !specie_core::alloc_journal_decode(aj_bytes, aj))
    return CoinStateStatus::MALFORMED;
```

`node/src/chainstate/block_commit.cpp:242-253`. The call follows a successful `ApplyPlaced`:

```cpp
  const CoinStateStatus st = m_state.ApplyPlaced(pblk, computed, placed_record);
  ...
  if (!RootEq(computed, expected_state_root32)) {
    Word tmp{};
    if (m_state.RevertPlaced(placed_record, tmp) != CoinStateStatus::OK)
      return CommitResult::STATE_MISMATCH_POISONED;
    return CommitResult::STATE_MISMATCH;
  }
```

`node/src/chainstate/coin_state_commit_sink_graft.cpp:305-314` (`make_entry`):

```cpp
    index.nStatus |= BLOCK_HAVE_DATA;
    const uint32_t live = index.nStatus;
    index.nStatus = (live & ~BLOCK_VALID_MASK) | BLOCK_VALID_SCRIPTS;
    const auto bytes = EncodeDiskIndex(index);   // allocates; a throw skips the restore below
    index.nStatus = live;
```

`node/src/chainstate/chainstate_manager.cpp:809-814` (`ConnectTip`, after the sink committed durably):

```cpp
    IdxRaiseFullyValid(pindexNew);
    m_coverage_latched.insert(pindexNew);
    m_coverage_pending.erase(pindexNew);
  }

  block_manager_.SetActiveTip(*pindexNew);
```

`node/src/node/node_context.cpp:3009-3018`. `UpdateForReorg` is skipped if the activation throws:

```cpp
bool NodeContext::ActivateBestChain() {
  LOCK(::cs_main);
  ...
  const ::CBlockIndex* const old_tip = m_chainstate->GetTip();
  const bool ok = m_chainstate->ActivateBestChain(nullptr);
  const ::CBlockIndex* const new_tip = m_chainstate->GetTip();
  if (new_tip && new_tip != old_tip)
    UpdateForReorg(old_tip, new_tip);
  return ok;
}
```

`node/src/p2p/net_processing.cpp:4269-4282`. The exception is swallowed with no fatal latch:

```cpp
    try {
        ProcessMessage(peer, node, msg.m_type, msg.m_recv, msg.m_time, interruptMsgProc);
        ...
    } catch (const std::exception& e) {
        LogDebug(BCLog::NET, "%s(%s, %u bytes): Exception '%s' (%s) caught\n", ...);
    } catch (...) {
        LogDebug(BCLog::NET, "%s(%s, %u bytes): Unknown exception caught\n", ...);
    }
```

No `std::set_new_handler` or `std::set_terminate` is installed in non-test node code (`grep` over `node/src`), so `bad_alloc` propagates as described.

## Reproduction

None yet (no compiler in this container). Confirm with the `SPECIE_TEST_SEAMS` build:
1. Add a test seam that throws `std::bad_alloc` from `BridgeMatchesCommittedRoot` (or from `RebuildNullifierKeyIndex`) on the Nth call. In a `node_context_tests` case, build a 3-block branch A, then submit a heavier 3-block branch B through the peer path (`PeerStack` / `ProcessMessages`), or through `NodeContext::ActivateBestChain()` wrapped in a `try` that mimics `ProcessMessages`.
2. Fire the seam on the 2nd `OnDisconnect`. Assert that after the call: `HadFatalError()` is false; `Tip()` is A2; the live `BridgeRoot()` matches A1's bridgeRoot, not A2's; A3's transactions were not re-added to the mempool; and `SignalProducerReorg` was not called.
3. Second variant: use `CoinState::TestFailNextApplyWithBadAlloc`-style seams on `DecodePlacedJournal` in the STATE_MISMATCH path. Assert that `m_state.Root() != tip->stateRoot` while the node is not halted.

## Recommendations

- Catch exceptions at the commit-sink boundary (`OnConnect`/`OnDisconnect`) and in `ChainstateManager::ConnectTip`/`DisconnectTip`/`ActivateBestChain`. Map any exception to the existing fatal path (`EmitFatalError` → halt), after running the same unwinding as a returned failure: `restore_pre_bridge()` in `OnDisconnect`, and `RecoverCoinState()` (`Reopen`) for the coin state.
- Move `SplitPlacedRecord`/`DecodePlacedJournal`/`alloc_journal_decode` in `CoinState::RevertPlaced` inside the `try`. Map a throw to `IO_ERROR` with engine poisoning, as `ApplyPlaced` does.
- In `BridgeState::Decode`, build every component (including the nullifier key index and reg-words map) into locals and commit them with non-throwing moves, followed by `InvalidateAll()`.
- In `make_entry`, encode from a copy of the index (or restore `nStatus` in a scope guard). In `ConnectTip`, perform `SetActiveTip` before any allocating side-band bookkeeping, or make that bookkeeping non-throwing.
- In `NodeContext::ActivateBestChain` and the other wrappers, run `UpdateForReorg` in a scope guard so it runs whenever the tip moved, even on exceptional exit.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
