# Pre-condemnation deep coin-state self-check is memoized for the whole process lifetime

**Severity**: Low
**Impact**: After one invalid block has been condemned in a process, every later state-root, value or slot rejection condemns the block without re-checking local coin state. Local corruption that appears after that first check can then mark a valid chain failed, durably, instead of halting.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/coin_state_commit_sink_graft.cpp` (`CoinStateCommitSink::OurStateProvenSoundBeforeCondemn` lines 189-221, `RecoverCoinState` lines 184-187, the `OnConnect` result switch lines 349-373); `node/src/chainstate/coin_state_commit_sink_graft.hpp:159` (`m_state_self_checked`)
**Found by agent:** sub-property-auditor, batch = security-properties.md#fail-closed-detection-default-config
**Violates security property:** `security-properties.md#fail-closed-detection-default-config/detection-precedes-reliance` (also bears on `#block-index-validity-flags-and-invalidity-marking/disposition-polarity`)
**In scope of audit?** Yes

## Description

The node does not condemn a block for a state-dependent reason (`STATE_MISMATCH`, `VALUE_FAIL`, `COINSTATE_REJECTED`) unless the local coin state first passes the deep O(live) audit, `CheckConsistency(true)`. The deep audit re-derives node hashes and checks map/tree correspondence. This gate is what separates "the block is invalid" from "our state is torn". If the check fails, the node halts (`ENGINE_POISONED`) and does not mark the block failed.

The check result is memoized in `m_state_self_checked`. The flag is set the first time the deep audit passes and is cleared only by `RecoverCoinState()` (after `Reopen`). Successful connects, disconnects, checkpoints, reorgs and elapsed time do not clear it. So the deep audit runs at most once per process between engine reopens. Every later condemnation relies on a verdict about an earlier state, one that has since been mutated and checkpointed many times.

The fail-closed argument needs the check to cover the state the verdict is actually computed against. A verdict "proven sound" at height h says nothing about torn internal nodes, a stale commitment-to-index map, or off-root allocator divergence introduced at height h+k. Sources include an engine bug, a stale-but-checksum-valid LevelDB block, or a RAM fault. With the flag already set, a valid block whose root fails to reproduce because of that local divergence gets `REJECT_INVALID`, is persisted as failed (`MarkFailedAtomic`), and leaves the node on a branch no replay would pick. The node does not halt.

## Attack Scenario and Steps

1. A miner with real proof of work publishes one block that is invalid on state (wrong `stateRoot`, or an invalid spend bound by `payloadRoot`). The victim connects it, gets `STATE_MISMATCH` or `VALUE_FAIL`, runs the deep audit (it passes), sets `m_state_self_checked = true`, and condemns the block correctly.
2. Later in the same process, the victim's coin state diverges locally without a fault being raised. Examples are an internal node read back stale but checksum-valid after a lying-device event, an allocator or map divergence from an engine bug, or a bit flip in a cached node.
3. An honest block arrives whose transition touches the divergent part of the tree. Its computed root differs from the header (`STATE_MISMATCH`), or a valid spend fails membership (`VALUE_FAIL` / `COINSTATE_REJECTED`).
4. `OurStateProvenSoundBeforeCondemn` returns `true` at once because of the memo. The block is condemned and marked failed durably, and the node stays on its old tip, or on a lower-work branch, while the honest network moves on.

**Attack Requirements and Assumptions:**
- Step 1 needs one block with real PoW. The attacker cannot cause step 2 directly; it is an environmental fault or a latent engine bug, which is exactly what the deep check exists to catch.
- The divergence must arise after the first deep check in the same process. A crash-and-restart path resets the memo, so the realistic window is a long-running node.

## Impact on Users

The victim node durably condemns a valid block and drops off the honest chain without a fatal halt. Its validity flags, active tip and everything derived from the tip (mempool, served headers and confirmations, membership and history serving) diverge from the replay of the active chain. Recovery needs an operator `reconsiderblock` after the underlying corruption has been found. The node does not signal that its own state, not the block, was at fault.

## Technical Details / Code Analysis

`node/src/chainstate/coin_state_commit_sink_graft.cpp`:

```cpp
184 void CoinStateCommitSink::RecoverCoinState() {
185   m_state.Reopen();
186   m_state_self_checked = false;
187 }
188
189 bool CoinStateCommitSink::OurStateProvenSoundBeforeCondemn(const char* trigger) {
190   if (m_state_self_checked)
191     return true;
192   bool ok = false;
193   try {
194     ok = (m_state.CheckConsistency(true) == specie::ledger::ICoinState::Consistency::Ok);
...
211   if (!ok) {
...                "FATAL: %s WITH a torn local coin state — this is OUR corruption, not the block's. "
217     return false;
218   }
219   m_state_self_checked = true;
220   return true;
221 }
```

The callers in the `OnConnect` result switch (lines 359-373) map a `true` return to `REJECT_INVALID`:

```cpp
  case specie::chainstate::CommitResult::VALUE_FAIL:
    if (!OurStateProvenSoundBeforeCondemn("value/membership rejection") ||
        !OurBridgeProvenSoundBeforeCondemn(index, "value/membership rejection"))
      return Result::ENGINE_POISONED;
    return Result::REJECT_INVALID;

  case specie::chainstate::CommitResult::STATE_MISMATCH:
    if (!OurStateProvenSoundBeforeCondemn("state-root mismatch"))
      return Result::ENGINE_POISONED;
    return Result::REJECT_INVALID;
  case specie::chainstate::CommitResult::COINSTATE_REJECTED:
    if (!OurStateProvenSoundBeforeCondemn("coin-state slot rejection"))
      return Result::ENGINE_POISONED;
    return Result::REJECT_INVALID;
```

`grep m_state_self_checked` over `node/src` finds only lines 186, 190 and 219 and the declaration at `coin_state_commit_sink_graft.hpp:159`. No connect, disconnect or checkpoint path clears the flag.

The sibling `OurBridgeProvenSoundBeforeCondemn` (lines 223-250) is not memoized. It re-checks the live bridge state against the parent's `bridgeRoot` on every call. So the two "proven sound" gates follow different policies.

The deep audit (`consensus/indexed_engine_inc.hpp:483-509`, `check_consistency_full`) is the only check that compares the commitment map to tree leaves and re-derives node hashes (`deep_audit`). The cheap check (`:470-481`) looks only at the high-water key, free-set range and hole canonicity. No other check in the default configuration catches a local divergence of the kind the memo hides.

## Reproduction

None (no build toolchain in this container). A test that would confirm it, with `SPECIE_TEST_SEAMS`:
1. Start a regtest node and connect blocks, then submit a PoW-valid block with a wrong `stateRoot`. Expect `REJECT_INVALID`, and the deep check runs once (`m_state_self_checked` set).
2. Corrupt one internal coin-state node in place (rewrite the LevelDB value for a sibling node on a path an upcoming honest block touches, with a well-formed but wrong hash), without reopening the engine.
3. Submit a valid block that touches that path. On current code it is condemned (`REJECT_INVALID`, failed mark persisted). Clearing the memo after each committed checkpoint should instead give `ENGINE_POISONED` and a halt.

## Recommendations

Tie the memo to the state it certified. Record the checkpoint identity (tip hash or committed root plus a commit counter) when the deep audit passes, and treat the memo as valid only while that identity is unchanged. Alternatively, clear `m_state_self_checked` on every successful connect or disconnect commit. To keep the DoS protection the memo gives against a flood of invalid blocks at one tip, keep it per tip rather than per process.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
