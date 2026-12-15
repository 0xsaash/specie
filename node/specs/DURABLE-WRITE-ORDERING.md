# Durable write ordering

The node writes block bodies, coin state, block indexes and bridge state to separate stores. A batch in one store does not make writes to the others atomic. The committed tip pointer defines the visible chain; startup reconciles the other stores to it before serving. See [ChainstateManager](CSM-STATE-MACHINE.md) §§6–7 and [restart recovery](RESTART-RECOVERY.md) for the recovery contract.

The table records the current order at each function found by the direct-call scan in `ci/durable_write_ordering.py`. The first column is checked against `ci/durable_write_ops.manifest` by `ci/durable_write_ordering.sh`.

| Source function | Write order | Crash or failure handling |
|---|---|---|
| `node/src/chainstate/block_commit.cpp::Connect` | Body (unless already stored) → mutation journal → pending-connect marker → coin-state checkpoint → one BlockDB batch for index, tip and marker removal. | The tip batch commits the block. Before that batch, recovery can use the marker and journal to roll the coin state back to the old tip. After it, recovery uses the committed tip. Exercised by `crash_matrix_test`. |
| `node/src/chainstate/block_commit.cpp::Disconnect` | Coin-state checkpoint → BlockDB tip batch. | If the checkpoint lands without the tip move, recovery reapplies the block's journal to match the still-committed tip. Exercised by `crash_matrix_test`. |
| `node/src/chainstate/chainstate_manager.cpp::InvalidateBlock` | Persist the target block's failed index entry and failed-set mark in one batch → disconnect the active tip to the target's parent. | A failed mark write stops the disconnect. After a crash, startup sees the failed target and rolls back a tip still on its subtree. Exercised by the invalidate crash-window test in `node_context_tests`. |
| `node/src/chainstate/coin_state_commit_sink_graft.cpp::OnReconsiderBlock` | Persist the cleared index entry → remove the failed-set mark. | If the second write is lost, reload uses the persisted entry's status; the stale set mark does not restore the failed verdict. Exercised by `chain_persistence_graft_tests`. |
| `node/src/node/node_context.cpp::PersistTxLocations` | Erase **or** write tx-location entries; the two calls are on exclusive branches. | This is an auxiliary, unsynced lookup index. Write failures are caught, and confirmed-transaction lookup checks the active chain. The scanner includes this function because it sees both call names; it does not establish that two writes execute in one call. Exercised by `node_context_tests`. |
| `node/src/node/node_context.cpp::Startup` | On a fresh store only: coin-state checkpoint → genesis index and tip in one BlockDB batch. | A committed store is recovered or refused; it is not reinitialized as genesis. Exercised by `crash_matrix_test`. |

## Operations composed through helpers

These paths do not necessarily appear in the direct-call scan. Their ordering and recovery behavior must be reviewed when their callees change.

| Path | Ordering and recovery |
|---|---|
| Connect and disconnect bridge hooks | The block's tip batch precedes the `bridge.dat` snapshot. Startup compares the snapshot's block binding and root with the committed chain and rebuilds a stale or invalid snapshot. `bridge_restart_reconcile_tests` covers startup reconciliation. |
| `ReconsiderBlock` | Clears failed status through `OnReconsiderBlock` for affected entries. It does not move the tip; a later activation selects a chain again. |
| `TrySwitchToNewTip` and `ActivateBestChain` | A reorg disconnects old blocks, then connects new blocks, one committed tip move at a time. Startup can resume fork choice from the last committed tip. `crash_matrix_test` covers crash points during reorgs. |
| `RecoverCoinState` | Reconciles a checkpoint ahead of or behind the committed tip using the mutation journal, then clears the pending-connect marker. It refuses an unrecoverable state. |
| `SubmitBlock` and `UpdateForReorg` | Body storage and chain activation precede auxiliary tx-location updates. Failure of that index does not undo a committed tip move. |

`BridgeState::Persist` writes a temporary file, commits its contents, renames it to `bridge.dat`, then commits the directory. The loader checks the stored binding and root. `crash_matrix_test` exercises crashes around the rename.

## CI check scope

`ci/durable_write_ordering.py` scans C++ source for functions containing at least two **distinct named** persistence calls or durable wrappers. The shell gate compares that result with the manifest and requires one table row for each registered function. `ci/negative_controls.sh` checks that an unregistered source function makes the gate fail.

The scan is textual. It does not resolve call graphs, count repeated calls to one primitive, distinguish exclusive branches, verify the order in this table, or prove crash recovery. The tests above exercise selected crash points and failure paths; the recovery contract remains in the node specifications.
