# A torn coin state detected at runtime is not recorded, so a plain restart resumes on the store the node just declared torn

**Severity**: Low
**Impact**: After the node halts with "torn local coin state, our corruption, resync", restarting it without a resync passes the startup check and keeps serving and mining on the same torn tree. The documented path for durable corruption is to refuse the root and reindex, but here the node gets halt-and-retry instead.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/coin_state_commit_sink_graft.cpp` (`OurStateProvenSoundBeforeCondemn` lines 189-221, `OnConnect` result switch lines 349-373); `node/src/node/node_context.cpp` (`Startup` consistency gate lines 516-547); `node/consensus/indexed_engine_inc.hpp` (`check_consistency` vs `check_consistency_full` lines 469-509); `node/consensus/state_engine.hpp` (class contract comment lines 40-47); `node/src/node/init.cpp` (process exit status lines 741-757)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#storage-fault-handling/fault-class-handling`
**Violates security property:** `security-properties.md#storage-fault-handling/fault-class-handling` (also `#fail-closed-detection-default-config/detection-precedes-reliance`)
**In scope of audit?** Yes

## Description

The storage-fault contract gives durable corruption its own path, separate from transient IO (`node/consensus/state_engine.hpp:40-47`):

```cpp
// Device failure (leveldb IOError); transient, the node halts and retries on restart.
struct LdbIoError : StorageError { ... };
// Device returned unacceptable bytes; durable, the node refuses the root and reindexes from blocks.
struct LdbCorruptError : StorageError { ... };
```

The main runtime detector for durable tree corruption is the pre-condemnation deep self-check. When a peer block yields `STATE_MISMATCH`, `VALUE_FAIL` or `COINSTATE_REJECTED`, the sink runs `CheckConsistency(true)`. If that check reports a tear (`BadNodeHash`, `TreeLeafMismatch`, `MapTreeMismatch`, `MapCountMismatch`, `LiveSlotMarkedEmpty`), the sink prints "FATAL ... WITH a torn local coin state — this is OUR corruption ... Rebuild: delete the derived stores and resync" and returns `ENGINE_POISONED`. That becomes `FATAL`, the fatal latch and a shutdown request (`coin_state_commit_sink_graft.cpp:189-221, 360-373`).

The verdict lives only in process memory. No durable marker records "coin state found torn", and the exit is a normal one: the runtime fatal goes through `RequestShutdown()`, `WaitForShutdown()` returns, `Shutdown(state)` runs, and `main` returns `0` (`init.cpp:741-757`). Only `caught` or `g_init_error` make it 1.

On the next start, `RecoverCoinState` classifies the store as `IN_SYNC`, because the metadata root still equals the committed tip's root. `Startup` then runs only the cheap check, since `deep` is true only after a ±1 repair or with `-checkstatedb` (`node_context.cpp:522-526`):

```cpp
const bool unclean = (rec == REPAIRED_AHEAD || rec == REPAIRED_BEHIND);
const bool deep = unclean || m_check_statedb || (std::getenv("SPECIE_CHECKSTATEDB") != nullptr);
const auto cons = m_state->CheckConsistency(deep);
```

The cheap check looks only at the high-water key, the free-set range and the hole-set form (`indexed_engine_inc.hpp:469-480`). It cannot see the tear classes the deep check reported, so startup succeeds on the same store. A tear that passes LevelDB's checksum and the deserializer's canonical-form checks, such as a well-formed wrong internal hash or a wrong `K` map entry, is detected only by the deep audit. That is exactly the case where the first run had already proved the store torn.

This is related to `coin-state-deep-audit-opt-in-on-clean-start-self-mined-blocks-commit-torn-root` (deep audit is opt-in on an in-sync start) but is a different gap. That issue is about a tear nobody has detected yet, and its recommendation (deep audit after an *unclean* shutdown) does not cover this case, because the fatal halt is a clean shutdown. Here the node itself had a positive corruption verdict and dropped it.

## Attack Scenario and Steps

1. Environment fault: a write-reordering or lying-fsync device leaves an internal coin-state node with a well-formed but wrong hash. The metadata root is intact.
2. A peer relays a valid block whose spend path crosses the torn subtree. Connect yields `STATE_MISMATCH`. The deep self-check reports `BadNodeHash`, and the node logs "torn local coin state ... resync" and halts with exit status 0.
3. The operator, or a supervisor configured with `Restart=always`, restarts `specied` without deleting the stores.
4. Startup: `IN_SYNC`, then the cheap check reports Ok, and the node serves. RPC/light membership and `getcoin` answers come from the torn tree. Template projection on the live engine computes the root of self-mined blocks from the torn tree, and the connect-time comparison is the engine checking against itself (mechanism of the related issue). A mining node can therefore commit and relay a block whose `stateRoot` no honest node reproduces, and then sit on a branch only it accepts.
5. The next peer block that touches the torn subtree triggers the deep check and halts again. The loop repeats indefinitely and never reaches the documented "refuse root and reindex" path.

**Attack Requirements and Assumptions:**
- Needs a storage fault that survives LevelDB checksums. The spec acknowledges this class ("a device-durability tear (a lying fsync)", CSM §6a).
- Needs a restart without the resync the log message asks for. Exit status 0 after a fatal makes such a restart look routine. `Restart=on-failure` would not restart, but `Restart=always` or an operator would.

## Impact on Users

A node that has already proved its own coin state corrupt can resume serving membership and coin data from it, and can mine on it, after a plain restart. Users of that node, light clients relying on its proofs, and miners following its templates get state that diverges from a replay of the chain until the next lucky re-detection. No consensus verdict is corrupted (the condemn path still halts), so the impact is limited to the restarted node's served and self-produced state.

## Technical Details / Code Analysis

- `coin_state_commit_sink_graft.cpp:189-221`: `OurStateProvenSoundBeforeCondemn` returns false on a deep-check failure or exception. It sets no durable flag, and `m_state_self_checked` is a process-lifetime memo.
- `coin_state_commit_sink_graft.cpp:360-373`: false → `Result::ENGINE_POISONED`. `ConnectTip` maps that to `FATAL`, and `ConnectFromFork` calls `EmitFatalError`: the latch plus `RequestShutdown`.
- `chainstate/kernel_notifications.cpp:15-23`: `fatalError` stores the message in memory only.
- `init.cpp:741-757`: after `WaitForShutdown()` the process returns `(caught || g_init_error) ? 1 : 0`, i.e. 0.
- `node_context.cpp:516-547`: on restart, `IN_SYNC` plus the cheap check proceeds.
- `indexed_engine_inc.hpp:469-509`: the cheap check is not a subset that can see node-hash, map/tree or count tears.

Compare the other runtime corruption detector in the same function family. A live-root-versus-parent mismatch in `OnConnect` (lines 286-297) *is* re-detected at restart, because `RecoverCoinState` compares the root with the tip and refuses (LAST_RESORT). The deep-check verdict has no such durable echo.

## Reproduction

None (no build toolchain in this environment). To confirm: in a `SPECIE_TEST_SEAMS` unit or functional test, connect a few blocks on regtest, then stop. Rewrite one internal coin-state node in LevelDB to a well-formed wrong hash, keeping `m/meta`. Start without `-checkstatedb` and submit a block spending under that subtree. Expected: "torn local coin state" FATAL and exit code 0. Restart again without `-checkstatedb` and expect startup to log the `[cheap]` path and succeed. `generatetoaddress` with a spend in the torn subtree then commits a block that a clean second node rejects.

## Recommendations

When a deep self-check (or any `LdbCorruptError`) produces a corruption verdict, persist it before halting: for example a `coinstate/CORRUPT` marker or a BlockDB key. Make `Startup` refuse while the marker is present until the stores are rebuilt, or at least force the deep check when it is present. Also return a non-zero exit status after a runtime fatal, so supervisors and operators can tell a fatal halt from a clean stop.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
