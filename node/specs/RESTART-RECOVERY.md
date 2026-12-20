# Restart recovery

This inventory records how the node recovers its durable records or reads them
on demand after a restart. The startup order and failure handling are specified
in [Node orchestration](NODE-ORCHESTRATION.md) and
[ChainstateManager](CSM-STATE-MACHINE.md). The tests below exercise individual
paths; their presence is not a test-run verdict or an automated proof that every
future write has a reader.

| Durable record | Restart or read path | Check before use | Focused evidence |
|---|---|---|---|
| Coin-state tree and checkpoint | `CoinState::Reopen`, then `RecoverCoinState` reconciles it to the committed tip | `CheckConsistency`; recovered root must match the tip's `stateRoot` | `state_recovery_tests`, `state_mismatch_poisoned_tests`, `crash_matrix_test` |
| Framed block bodies (`blk*.dat`) | `RepairBodyStore` protects committed positions and removes an uncommitted torn tail; `BodyStore::ReadBody` reads by indexed position | Every read checks frame magic, length and trailing SHA-256. Validation and reconstruction paths separately compare the computed `payloadRoot` with the header; `ReadBody` itself does not. | `body_store_tests`, `feature_startup_corrupt_tip_body` |
| BlockDB format marker | `CheckFormatVersion` runs before recovery; a fresh empty store is stamped | Unversioned populated, malformed and unsupported stores are refused | `block_db_format_version_tests` |
| Committed tip and all block-index rows | `ReadTip` and `RebuildBlockTreeFromSubstrate` load the full tree, including off-main rows; recovery seeds fork-choice candidates and attempts activation | Index entry is bound to its key; inconsistent tip or incomplete index scan is refused | `chain_persistence_graft_tests`, `node_context_tests::a_valid_heavier_off_main_suffix_is_re_adopted_from_disk_after_restart` |
| Failed-block marks and descendant status | Full-tree recovery reads the saved index status. A failed block whose parent is missing is linked when its parent returns. | The header must hash to its stored key. A cleared index status takes precedence over a stale failure marker. | `mark_failed_atomic_tests`, `chain_persistence_graft_tests`, `deferred_failed_blocks`, `node_context_tests::an_invalidated_heavier_subtree_stays_invalid_and_is_not_re_adopted_after_restart` |
| Mutation journals and pending-connect marker | `ReadJournal` on disconnect or repair; `ReadPendingConnect` identifies an interrupted connect | `RecoverCoinState` reconciles the checkpoint, journal and committed tip; uncertain repairs refuse to serve | `state_recovery_tests`, `crash_matrix_test` |
| Transaction-location index | `ReadTxLocation` on demand | Reader checks that the named block remains on the active chain; the auxiliary index is not a consensus commitment | `tx_location_records_tests::records_survive_a_reopen` and `::a_stale_record_still_resolves_so_the_reader_must_filter` |
| Bridge-state snapshot and registration words | `BridgeState::LoadBound`; startup reconciles the loaded state with the tip or rebuilds it from the chain | Height/hash binding and `bridgeRoot` are checked. Registration words are not individually committed by that root and need their reopen tests. | `bridge_state_tests::snapshot_round_trips_through_a_reopen`, `::reg_words_survive_reopen_and_reverse_on_disconnect`, `bridge_restart_reconcile_tests` |
| Optional trailing frontier state | `FrontierFollower` reopens and reconciles its trailing coin state, or rebuilds it | Serves no membership proof while unavailable or stalled; root and height are checked against the recovered chain | `frontier_follower_tests::reverts_a_checkpointed_frontier_block_after_a_restart`, `::rebuilds_when_a_downtime_reorg_abandons_the_engine_branch` |
| Bitcoin-anchored finality floor (`AF`) | `ReadFinalityFloor` seeds the chainstate guard, taking the maximum with the configured checkpoint; `RaiseFinalityFloor` persists before updating RAM | A present but malformed record refuses startup rather than silently lowering the floor | `node_context_tests::finality_floor_survives_restart`, `::finality_floor_raise_write_fault_leaves_ram_unchanged_and_is_retryable` |
| History accumulator archive | `HistoryStore::Load` through `HistoryAccumulator::Recover`; the history worker reconciles it after startup | Rebuilt header ancestry authenticates stored nodes, not just the stored marker; a mismatch is rebuilt before receipts are served | `history_store_tests::append_round_trips_and_survives_reopen`, `::crash_before_flip_recovers_the_prior_generation`, `history_service_tests::recover_then_serve_bound_to_the_actual_tip` |
| Stored aggregate proofs | `AggregateStore::Read` on demand by ancestor identifier | `Read` checks file shape and size; acceptance paths verify the proof against derived inputs. An absent or unreadable copy can be re-sourced. | `aggregate_store_tests::reopen_is_durable`, `aggproof_retain_tests` |

The mempool, fork-choice candidate set and bridge snapshot cache are RAM state;
their restart behavior is reconstruction or re-admission, not a durable-record
reload. The transaction-location index and stored aggregates are auxiliary:
their absence must not change consensus validity.
