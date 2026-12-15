# Node effects across reorganization

The node reverses or reconciles local state when its active branch changes.
The six registered effects below are outside the state and bridge roots, so a
root comparison does not by itself verify their local behavior. The
[manifest](../../ci/reorg_effect_cells.manifest) names the source marker and
test references for each effect.

| Effect | Reorganization behavior | Tests named in the manifest |
|---|---|---|
| `mempool` | Reconsider transactions from disconnected blocks, remove transactions spent by the new branch, and sweep pooled transactions whose inputs are no longer live. A crash during invalidation also needs re-add on restart. | `feature_mempool_reorg.py`; `mempool_reorg_dropspend.py`; `node_context_tests::crash_mid_invalidate_restart_resurrects_the_rolled_back_tx` |
| `tx-index` | Unindex disconnected blocks. A stale durable location may remain, so `GetConfirmedTx` checks that the named block is on the active chain before reporting confirmation. | `tx_location_records_tests::a_stale_record_still_resolves_so_the_reader_must_filter`; `mempool_reorg_dropspend.py` |
| `reg-words` | Restore the bridge registration parameters for the adopted branch from the snapshot or chain rebuild. These words are not individually committed by `bridgeRoot`. | `bridge_state_tests::reg_words_survive_reopen_and_reverse_on_disconnect` |
| `agg-cursor` | Observe coverage on the new branch; serving and coverage-height queries select from the active branch even if an old cursor names an abandoned block. An uncovered heavier branch does not force a disconnect. | `aggproof_retain_tests::cursor_does_not_survive_a_reorg_off_its_branch`; `::uncoverable_heavier_branch_causes_no_disconnect` |
| `frontier` | Revert the optional trailing membership follower to the fork and reconcile it to the new tip. | `frontier_follower_tests::follows_through_reorg` |
| `reorg-failed-payloads` | Clear and repopulate the mining guard for blocks invalidated in this branch change, so automatic mining does not rebuild the same failed payload. | `bridge_lifecycle_test.cpp` (mining after disconnect) |

The `tx-index` storage test shows that stale records can remain; the functional
test checks that an orphaned transaction is not reported as confirmed after a
reorg. That functional case does not force a retained stale record through
`GetConfirmedTx`, so it does not isolate the reader's active-chain check.

The [CI tripwire](../../ci/reorg_effect_matrix.sh), called by `node-gate.sh`,
compares `REORG-EFFECT-CELL` markers with the manifest and checks that each
listed test file contains its token. It cannot discover an unmarked effect,
establish what a test asserts, or show that the test ran. The selected CTest
and functional tiers run the tests; the fast node gate does not run the
functional suite.
