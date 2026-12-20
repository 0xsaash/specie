# Template/mint projection on the live coin state absorbs apply and revert faults (including durable corruption and a broken revert) by reopening, with no fatal latch and no reset of the pre-condemn soundness memo

**Severity**: Info
**Impact**: A coin-state fault raised while the node projects a template or mint block is silently "repaired" by reloading the last checkpoint, and the node keeps running. This includes LevelDB corruption and an in-memory revert that does not return to the parent root, which the connect path treats as proof of a broken engine and halts on. The commit sink's memoized "local state proven sound" verdict survives the observed fault, so a later value or state-root failure on an honest block can still be condemned on that stale memo.
**Validation Status**: Plausible
**Location**: `node/src/node/node_context.cpp` (`ProjectPlacedStateRoot` lines 5515-5587; callers at 2038, 2262, 2500, 2600), `node/src/chainstate/coin_state_commit_sink_graft.cpp` (`OurStateProvenSoundBeforeCondemn` lines 189-221, `RecoverCoinState` 184-187, `OnConnect` 360-376), `node/src/ledger/coin_state.cpp` (`Reopen` 678-688)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#storage-fault-handling/fault-propagation-and-engine-poisoning` (with startup recovery parents and faults-are-never-verdicts)
**Violates security property:** `security-properties.md#storage-fault-handling/fault-propagation-and-engine-poisoning` (also `#storage-fault-handling/fault-class-handling` and `#storage-fault-handling/faults-are-never-verdicts`)
**In scope of audit?** Yes. IO errors and corruption at any point are in the adversary model, and a fault must never feed a verdict.

## Description

`ProjectPlacedStateRoot` computes a mint or template block's `stateRoot` by running `ApplyPlaced` on the **live** `m_state` under `cs_main` and then `RevertPlaced`, guarded by `ProjectionRevertGuard`. Its fault handling differs from the commit path's for the same evidence:

| Evidence | Commit path (`BlockCommit` → sink → `ConnectTip`) | Projection path |
|---|---|---|
| `ApplyPlaced` returns `IO_ERROR`/`CORRUPT` (backend poisoned by `LdbIoError`/`LdbCorruptError`) | `COINSTATE_ERR` → `RecoverCoinState()` → `ENGINE_POISONED` → `FATAL` → halt | `m_state->Reopen()`; if it succeeds: `return false`, **no fatal** |
| Revert of a just-made apply fails, or returns a root ≠ the parent root ("cannot fail unless the engine itself is broken", CSM §4) | `STATE_MISMATCH_POISONED` → `ENGINE_POISONED` → halt | `Reopen()`; if it succeeds: `ok=false`, **no fatal** |

`CoinState::Reopen` (durable) destroys the engine handle and reopens the store. That clears the poison, including a `write_fault`, and passes the cheap `reopen()` consistency check. So after either fault the node continues:
- mining, serving and connecting on a store that just raised `LdbCorruptError`, or
- on an engine that just failed to undo its own journal,

with nothing latched. CSM §4 says such a revert failure is "a fast-path engine-fault signal". `state_engine.hpp` says of `LdbCorruptError`: "durable, the node refuses the root and reindexes from blocks".

The second part concerns the commit sink's soundness memo. The sink memoizes `m_state_self_checked = true` after its first passing deep check, and resets it only in its own `RecoverCoinState()`. The projection path's `Reopen` does not reset it. CSM §3 allows the memo, but says an implementation "MAY tighten the bound by resetting the memo on any detected fault". The projection path is the only coin-state path that detects a fault and keeps running, so it is exactly where the reset matters and where it is missing. After a projection-time `LdbCorruptError` (evidence of a misbehaving device), the next `VALUE_FAIL`, `STATE_MISMATCH` or `COINSTATE_REJECTED` on an honest block takes this path:
- `OurStateProvenSoundBeforeCondemn` returns the memoized `true`;
- the result is `REJECT_INVALID`;
- the block gets a durable `BLOCK_FAILED_VALID` and is not reconsidered automatically.

## Attack Scenario and Steps

1. The node has passed one pre-condemn deep check earlier in the process, so `m_state_self_checked` is `true`.
2. The datadir's device starts returning bad data. One coin-state node record reads back malformed, and others are silently altered but still well-formed.
3. An operator or pool calls the template/mint RPC. `ProjectPlacedStateRoot` → `ApplyPlaced` hits the malformed record → `LdbCorruptError` → `CORRUPT`. `Reopen()` succeeds, the RPC fails, and nothing is latched.
4. An honest block arrives that spends a coin whose leaf was silently altered, so its liveness lookup now reads as not live. The value gate returns `VALUE_FAIL`. `OurStateProvenSoundBeforeCondemn` returns the stale memo, and the honest block is condemned durably. The node is now forked off the honest chain until the operator notices.

Without step 4 the outcome is only that the node keeps running on a store with known corruption until some connect touches the bad record and halts.

**Attack Requirements and Assumptions:**
- Environmental: a corrupting or lying storage device. A peer cannot cause this. The template RPC is operator- or miner-driven but routinely called.
- Step 4 also needs silent, well-formed corruption that changes a verdict. That is the narrow stale-pass residual CSM §3 already acknowledges, but here it is reached *after* the process has observed corruption.

## Impact on Users

Usually none beyond delayed fail-closed. In the worst case, an honest block is condemned durably on stale soundness evidence after the node had already detected storage corruption, which forks the node off the network. Severity Info: the trigger is hardware failure, and the spec tolerates the memo window in general.

## Technical Details / Code Analysis

`node/src/node/node_context.cpp:5519-5532` handles the apply fault:
```cpp
  const auto apply_status = m_state->ApplyPlaced(pblk, applied, prec);
  if (apply_status != specie::ledger::CoinStateStatus::OK) {
    if (apply_status == specie::ledger::CoinStateStatus::IO_ERROR ||
        apply_status == specie::ledger::CoinStateStatus::CORRUPT) {
      if (!m_state->Reopen()) {
        EmitFatalError(std::string(context) +
                       ": coin-state projection apply faulted and Reopen() failed — engine unrecoverable");
      }
    }
    return false;
  }
```
`node_context.cpp:5543-5573` handles a revert that fails or mismatches:
```cpp
      try {
        specie::ledger::Word back{};
        revert_ok = (state->RevertPlaced(*prec, back) == specie::ledger::CoinStateStatus::OK && back == expected_back);
      } catch (...) { revert_ok = false; }
      if (revert_ok) { ok = true; return; }
      bool reopened = false;
      try { reopened = state->Reopen(); } catch (...) { reopened = false; }
      if (!reopened) { ... self->EmitFatalError(...); }
      ok = false;
```
For comparison, the commit path for the same evidence, `node/src/chainstate/block_commit.cpp:248-252` and `coin_state_commit_sink_graft.cpp:374-380`:
```cpp
    if (m_state.RevertPlaced(placed_record, tmp) != CoinStateStatus::OK)
      return CommitResult::STATE_MISMATCH_POISONED;      // -> ENGINE_POISONED -> FATAL
  ...
  case specie::chainstate::CommitResult::COINSTATE_ERR:
    RecoverCoinState();                                   // also resets m_state_self_checked
    return Result::ENGINE_POISONED;
```
The memo is in `coin_state_commit_sink_graft.cpp:184-221`. It is reset only by the sink's own `RecoverCoinState()`:
```cpp
void CoinStateCommitSink::RecoverCoinState() {
  m_state.Reopen();
  m_state_self_checked = false;
}
bool CoinStateCommitSink::OurStateProvenSoundBeforeCondemn(const char* trigger) {
  if (m_state_self_checked)
    return true;
```
`node/src/ledger/coin_state.cpp:678-688`: `Reopen` builds a fresh engine through `OpenDurableInto`, which clears all poison state.

## Reproduction

None run. Suggested `node_context_tests` case, using the existing seams:
1. Pass one pre-condemn self-check (submit a block that fails `VALUE_FAIL` on a sound state).
2. Arm `CoinState::TestFailNextApplyWithBadAlloc`, or a `leveldb::Env` that returns `Corruption` for one node key, and call the mint/template path. Assert that `HadFatalError()` is still false and the node accepts further blocks; this shows the gap.
3. Optionally, alter one leaf through a raw LevelDB write and submit an honest spend of that coin. Assert that the block is condemned without a fresh deep check.

## Recommendations

Treat a projection-time `CORRUPT` result and a revert failure or mismatch the same way the commit path does: latch fatal (`EmitFatalError`) after `Reopen`, rather than only when `Reopen` fails. At minimum, signal the commit sink to reset `m_state_self_checked` whenever any path observes a coin-state fault. Better still, run the projection on a scratch copy (as the bridge projection does with `ProjectionScratch()`) so that a fault there cannot touch the live engine at all.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
