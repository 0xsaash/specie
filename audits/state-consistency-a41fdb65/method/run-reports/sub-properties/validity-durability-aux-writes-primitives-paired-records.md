# Sub-property Audit Run: validity durability, auxiliary writes, durability primitives, paired records

**Batch**: `security-properties.md`, four leaves under "Durable write ordering across stores": "Per-store write protocols" (lines 59-60) and "Durability discipline across all writes" (lines 62-63).

Items audited:
- A (Validity status durability): the argument closes.
  - SCRIPTS is persisted only inside the `CommitConnect` batch together with the tip.
  - FAILED is persisted in one synced batch with its `F` mark, before any tip move. A failed persist latches fatal.
  - Un-failing writes the row first and then removes the mark, and reload is row-wins.
  - The vendored shell and shim write no status.
  - No new gap. The open gaps are already filed (see below).
- B (Auxiliary writes after tip): partly closes.
  - Aggregates are stale-but-harmless: tmp + rename, keyed by hash, re-verified at startup and at the gate.
  - The producer pointer and the frontier checkpoint are root-probed at load.
  - Gap: tx-locations are not harmless when stale. Already filed as `tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx`; not re-filed.
  - The aggregate presence-counting gap is already filed as `producer-commit-stores-unverified-aggregate-counted-as-coverage`.
- C (Durability primitives honoured): closes, with known gaps.
  - Every relied-upon LevelDB write is synced, and sync errors are sticky and throw.
  - `FileCommit` results are checked by every tmp + rename writer.
  - History GC runs only after the synced pointer flip and keeps the previous generation.
  - Gap: `DirectoryCommit` drops errors. Already filed for aggregates and blk files.
  - Gap: unsynced history node batches can be lost across a LevelDB log rotation. Already filed.
  - No new issue.
- D (Paired records written atomically): closes for five of six pairs.
  - Index row + `F` mark: one batch.
  - Cleared row + mark removal: row-wins rule.
  - Checkpoint + tip: marker/journal recovery rule.
  - Aggregate + cursor: the cursor is RAM-only and re-derived.
  - Index row + tip: one batch.
  - Gap: the floor + backing metadata pair is split by the startup checkpoint raise, which persists a bare-height record while RAM keeps the old Bitcoin anchor. Filed (Info): `startup-checkpoint-floor-raise-persists-bare-record-dropping-backing-metadata-ram-keeps`.

Items deferred: none.

Items skipped: none.

**Sub-leaves identified**:
- Inside A: `Status rows written from RAM encode only durably-earned levels`. Every row `OnInvalidBlock`/`OnReconsiderBlock` writes is `EncodeDiskIndex(index)` of the RAM entry. RAM can only hold SCRIPTS after `COMMITTED`, and only holds HAVE_DATA after a synced `WriteBody`. Holds.
- Inside A: `Multi-row reconsider atomicity`. `ReconsiderBlock` un-fails each failed descendant and ancestor with a separate pair of synced writes. A crash partway leaves some rows un-failed and others failed. Outcome: an unresolved intermediate state, but the RPC never returned and no tip moved before the crash. Recorded under Ambiguities, not filed. It overlaps the existing `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it`.
- Inside C: `Checkpoint-writer metadata preservation`. A writer that persists one field of a multi-field record must carry the others forward. Outcome: gap at the startup floor write (filed under D).
- Inside D: `Floor record writers agree with RAM`. Outcome: gap (filed).

**Context loaded**:
- Docs: AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (first part), SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, `security-properties.md` (property paragraph and tree).
- `failure-modes.md`: "Durable write ordering broken across stores" (lines 88-104), "Block index and validity status reloaded unfaithfully" (125-131), "Validity flags ... diverge" (149-160), the aggregate store/cursor items (203-219).
- `spec-statements.md`: `#rr-finality-floor` (RESTART-RECOVERY table), the CSM invalidate statement (line 461), `rule:btcfinality` floor maintenance (1043).
- Prior run log `durable-write-linearization-store-protocols-discipline-shutdown.md`, used as a map only. All citations below come from my own reading.
- Code (all under `targets/specie/specie/node/src/`):
  - `storage/block_db.cpp`: every write function and its sync flag; the floor record codec.
  - `chainstate/block_commit.cpp`: `Connect` tail, `Disconnect`, mark helpers.
  - `chainstate/coin_state_commit_sink_graft.cpp`: `make_entry`, `OnConnect`, `OnDisconnect`, `OnInvalidBlock`, `OnReconsiderBlock`.
  - `chainstate/chainstate_manager.cpp`: `IdxRaiseFullyValid`, `InvalidBlockFound`, `ConnectTip` tail, `InvalidateBlock`, `ReconsiderBlock`, test helpers.
  - `chainstate/chain_persistence_graft.cpp`: whole file.
  - `chainstate/state_recovery.cpp`: whole file.
  - `chainstate/aggregate_store.cpp`, `chainstate/bridge_state.cpp::Persist`, `chainstate/body_store.cpp::WriteBody`, `chainstate/flatfile.cpp::Flush`.
  - `node/producer_pointer.hpp`, `node/frontier_follower.cpp::WriteCheckpoint`, `node/node_producer_env.hpp` (`Cov`, `Commit`).
  - `storage/history_store.cpp`: `RewriteLocked`, `GcGeneration`.
  - `bitcoin_shell/util/fs_helpers.cpp`: `FileCommit`, `DirectoryCommit`.
  - `bitcoin_shell/leveldb/util/env_posix.cc` (`Sync`) and `db/db_impl.cc` (`bg_error_`).
  - `anchor/spv_chain.cpp::SaveSpvChainToFile` (sidecar only).
  - `node/node_context.cpp`: `Startup` 600-860, `SubmitBlock` 2810-2965, `PersistTxLocations`, `IndexConfirmedBlock`, `GetConfirmedTx`, `RaiseFinalityFloorLocked`, `RaiseFinalityFloorForBtcAnchor`, `UpdateFloorBackingLocked`, `BtcFloorBackingStatus`, `BuildProducerEnv`.
  - grep sweeps of `p2p/shim/` and `chainstate/vendor/` for status writes.

## Argument summary

### A. Validity status durability

Claim (strongest reading): a durable block-index row never carries a validity level (TREE, SCRIPTS) or a failed/un-failed status that is not justified by an event that is itself durable in the same write or earlier. For SCRIPTS that event is the connect commit; for FAILED it is the mark; for un-failing it is the reconsider. This must hold for every code path that writes rows, including the vendored shell. Adversary: crash or IO fault at any point.

1. **Inventory of row and mark writers** (grep over production code):
   - `BlockDB::CommitConnect` (block_db.cpp:215-227): index row, tip and marker erase, one synced batch.
   - `MarkFailedAtomic` (597-605): row and `F`, one synced batch.
   - `WriteIndexSync` (211-213), reached only from `BlockCommit::MarkFailed`, which only `OnReconsiderBlock` calls.
   - `RemoveFailedMark` (612-614), synced.
   - `AddFailedMark` has no production caller.
   - The genesis bootstrap `CommitConnect` in `Startup` (node_context.cpp:644).

   The vendored block manager keeps `m_dirty_blockindex` but never flushes it (block_manager_adapter.hpp:79-81). `p2p/shim/` and `chainstate/vendor/` only read `nStatus` (grep). `RaiseValidity` has no caller. So the only status writers are the commit sink graft and `BlockCommit`.
2. **SCRIPTS.** `make_entry` (sink graft:305-314) builds the encoded row with `BLOCK_VALID_SCRIPTS` and restores the RAM status afterwards. The bytes reach disk only through `CommitConnect` with the tip (block_commit.cpp:264). Before that, `WriteJournal` (sync), `WritePendingConnect` (sync) and `Checkpoint` have run. A crash before `CommitConnect` leaves no row with SCRIPTS. The RAM raise `IdxRaiseFullyValid` runs only on `COMMITTED` (chainstate_manager.cpp:809). Disconnect (`CommitTip`, block_db.cpp:268-274) leaves the row's SCRIPTS in place, which is correct because the level records that the block connected once and is not a chain-membership flag.
3. **Rows written from RAM.** `OnInvalidBlock`/`OnReconsiderBlock` write `EncodeDiskIndex(index)` of the live RAM entry.
   - RAM SCRIPTS is only set after `COMMITTED` (step 2).
   - RAM `HAVE_DATA` is only set after a successful synced `WriteBody`: in `SubmitBlock` (node_context.cpp:2945-2957, halting on a null position) and in `make_entry` after `WriteBody` returns non-null (block_commit.cpp:232-235).
   - The mining paths that stage payloads (2091, 2336) do not set `HAVE_DATA`.

   So no row written from RAM claims a level or a body that is not durable.
4. **FAILED.** The mark is persisted before anything acts on it:
   - `InvalidateBlock` (chainstate_manager.cpp:1052-1095) does `IdxMarkFailed`, then `OnInvalidBlock`, and only then the `DisconnectTip` loop. A false return latches fatal and returns before any tip move.
   - `InvalidBlockFound` (581-606) runs after a failed connect, so nothing was committed. It persists after the RAM marking, and latches fatal on failure, which stops further activation and disconnects (`HadFatalError` checks).
   - `OnInvalidBlock` maps any exception to `EmitFatalError` (sink graft:500-511).
   - Descendants are marked only in RAM, and reload re-derives them from the persisted parent through `parent_failed` (chain_persistence_graft.cpp:98-116). The CSM spec states this design (spec-statements line 461).
   - `TestPersistFailedNoDisconnect` ignores the result, but it has no production caller (grep).
5. **Un-failing.** `OnReconsiderBlock` (sink graft:515-529) writes the un-failed row (synced), then erases `F` (synced). Exceptions are fatal. On reload:
   - the tree pass uses the row's status (chain_persistence_graft.cpp:108);
   - `ReloadFailedBlocks` skips hashes already in the tree, and otherwise applies the row's own status (150-170).

   So the intermediate state (row un-failed, `F` present) resolves to "un-failed". The opposite intermediate (`F` removed, row still failed) cannot occur, because the row is written first.
6. **Failure modes checked.**
   - "Validity status durable before the justifying event": no.
   - "Failed flags changed in RAM before the persistent mark, and a persistence failure leaves RAM and disk disagreeing": RAM is changed first, but a persist failure latches fatal before any reliance.
   - "Validity level raised by recovery": `RecoverCoinState` writes no rows; the rebuild copies row status verbatim.
   - "Unsynced index write": none.

Conclusion: closes. Open gaps that are already filed, cited and not re-filed:
- `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`: the `F` mark on a block whose parent has no row is never applied.
- `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it`.
- Sibling of the first: `ReloadFailedBlocks` is a single pass, so a failed orphan child processed before its failed orphan parent is skipped.

### B. Auxiliary writes after tip

Claim: tx-location and aggregate writes (and the other auxiliary sidecars: producer pointer, frontier checkpoint) can lag or lead the tip after a crash, and no restart or runtime path trusts them as authoritative without re-checking them against the active chain.

1. **Tx-locations.**
   - `PersistTxLocations` (node_context.cpp:3037-3073) runs after the commit, from `IndexConfirmedBlock`/`UpdateForReorg`. It writes an unsynced batch (`WriteTxLocations`, block_db.cpp:229-243), and failures are only logged.
   - `GetConfirmedTx` (3121-3150) re-checks that the named block is in the active chain and that the body contains the txid. So a stale record never makes the node report a transaction it doesn't have.
   - However, `WriteTxLocations` skips keys that already exist (first-write-wins) and nothing rebuilds the index. A crash between an erase and a re-write, or a write for an abandoned branch, therefore permanently hides a confirmed transaction. "Stale but harmless" fails here; this is already filed as `tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx` (Low).
2. **Aggregates.**
   - `AggregateStore::Write` (aggregate_store.cpp:36-82): write to tmp, flush and check, `FileCommit` and check, rename and check, then `DirectoryCommit`.
   - Files are keyed by block hash. The ancestry each one covers is fixed by the hash.
   - At startup, `agg_active` is restored only after `VerifyAggregateForAncestor == 0` (node_context.cpp:781-799), and the gate's store scan re-verifies.
   - A file for an abandoned branch is therefore inert. A torn file cannot exist under the final name. A missing file only lowers re-derived coverage.
   - Remaining gaps, already filed: presence-counting by the producer `Cov()`/`CoverageHeight` (`producer-commit-stores-unverified-aggregate-counted-as-coverage`), and the directory-commit window (`aggregate-store-write-reports-durable-before-directory-entry-is-committed`).
3. **Producer pointer** (producer_pointer.hpp). It is written after the trailing checkpoint. At load, `BuildProducerEnv` (node_context.cpp:4018-4050) compares the trailing `Root()` with the active header root at the pointer height and wipes the replica on mismatch. A lagging pointer fails the probe and triggers a rebuild, which is harmless. Producer `Commit` (node_producer_env.hpp) stores the aggregate before advancing the replica. A crash between the two leaves an aggregate ahead of the replica, and the replica catches up.
4. **Frontier checkpoint** (frontier_follower.cpp:44-84): tmp, `FileCommit`, rename, `DirectoryCommit`. It is reconciled by root at load (per the parent run; not re-read in depth).

Conclusion: aggregates and sidecars hold. Tx-locations fail (existing issue).

### C. Durability primitives honoured

1. **LevelDB writes.** Every BlockDB write the recovery argument relies on uses `sync=true`:
   - journal (197), index sync (212), `CommitConnect` (225), `CommitTip` (272);
   - pending marker write and erase (360, 376), floor (408), anchor conflicts (478, 545), SPV headers (564), mark batch (604), format marker (187).

   Only tx-locations (242, 265) are unsynced, and they are auxiliary. The coin-state engine has one synced write per checkpoint (parent run: state_engine.hpp:472-477). A sync failure sets the sticky `bg_error_` (db_impl.cc:1228-1243), the write returns non-OK, and dbwrapper throws. Every caller maps the throw to `DB_WRITE_FAIL`/fatal, or to `false` for the floor and conflict writers. Holds.
2. **Temp-then-rename writers.** `FileCommit` returns false on `fflush` or `fdatasync` failure (it ignores EINVAL; fs_helpers.cpp:108-137). Every node writer checks it, and also checks the stream state and the rename error code: `AggregateStore::Write`, `BridgeState::Persist` (bridge_state.cpp:334-386), `WriteProducerPointer`, frontier `WriteCheckpoint`. The data is synced through a second `FILE*` on the same inode, which is valid on POSIX. `DirectoryCommit` is `void` and discards both the open and the fsync results (139-148), so a lost rename after a failed directory fsync is not reported. Each consumer tolerates that:
   - `bridge.dat` is re-bound or rebuilt at startup (node_context.cpp:801-835);
   - the producer pointer is probed;
   - the frontier checkpoint is root-reconciled;
   - for aggregates and blk files the gap is already filed (`aggregate-store-write-reports-durable-before-directory-entry-is-committed`, `body-store-new-blk-file-directory-entry-not-checked-before-index-commit`).

   `SaveSpvChainToFile` belongs to the `anchord` sidecar (out of scope).
3. **Body store.** `WriteBody` (body_store.cpp:78-135) checks `fwrite`, `fflush`, `fsync` and `fclose`, then `FlatFileSeq::Flush` (`FileCommit` checked; flatfile.cpp:88-116). Holds, apart from the directory gap already filed.
4. **Generational store (history).** `RewriteLocked` (history_store.cpp:338-375) runs in this order:
   1. unsynced node batches;
   2. synced marker;
   3. synced pointer flip;
   4. RAM switch;
   5. GC.

   GC starts at `gen_old-1` (the loop decrements before use), so it keeps the immediately previous generation. It runs only after the synced flip, and LevelDB applies writes in log order, so a durable GC implies a durable flip. A crash mid-GC leaves the marker in place, so the generation is re-collected later. Generation numbers come from the durable pointer, so a rewrite that crashed before its flip is overwritten in full by the next attempt (the marker gives the count, so leftover nodes are ignored). GC never runs ahead of durability. The open gap (node batches before the marker can be lost when LevelDB rotates its log) is already filed as `history-store-rewrite-generation-completeness-relies-on-unsynced-batches-surviving-leveldb-log-rotation` (Info, fail-closed through `Recover`).
5. **Failure modes checked.**
   - Missing sync: none on relied-upon writes.
   - Directory/rename: partial (already filed).
   - GC/flip: holds, except the filed log-rotation gap.
   - Lying storage: out of reach of static reading; startup deep checks are another leaf.

Conclusion: closes for every primitive except the already-filed `DirectoryCommit` and log-rotation gaps. No new issue.

### D. Paired records written atomically

1. **Index row + `F` mark** (invalidate): `MarkFailedAtomic`, one synced batch. Holds.
2. **Cleared row + mark removal**: two synced writes, row first, and both reload passes are row-wins (A.5). Holds. The multi-row reconsider is not atomic across blocks (see Ambiguities).
3. **Checkpoint + tip.**
   - Connect order: journal(sync), marker(sync), checkpoint(sync), then {row, tip, marker erase}(sync batch).
   - Disconnect order: checkpoint(sync), then tip(sync).

   `RecoverCoinState` (state_recovery.cpp:65-128) resolves each intermediate state:
   - coin state equal to the tip: IN_SYNC, and the marker is cleared;
   - coin state at the tip's parent root: roll forward from the tip journal (disconnect crash);
   - marker at P+1: revert that journal (connect crash);
   - anything else: LAST_RESORT (fail closed).

   Holds. A known ordering wrinkle is already filed as `coin-state-recovery-classifies-behind-by-root-before-consulting-marker`.
4. **Aggregate + cursor.** `m_agg_active` and the producer `Cov()` exist only in RAM and are rebuilt from the store: by verification at startup (node_context.cpp:781-799), and by presence walk in `Cov()` (node_producer_env.hpp:55-77). There is no durable cursor that could tear against the store. Holds, with the presence-counting issue already filed.
5. **Index row + tip**: one batch (`CommitConnect`). Holds.
6. **Floor + backing metadata.** One 112-byte record. `RaiseFinalityFloorLocked` (node_context.cpp:1293-1318) persists the full record, then updates RAM from the same values. Gap: `Startup` (770-777) persists the checkpoint-raised floor through `WriteFinalityFloor(floor0)` (block_db.cpp:438-442). That writes a record with only the height set and zeroes the identity and the BTC anchor. RAM still holds the old anchor loaded at 709-717. RAM and disk now disagree on the backing metadata, and the next restart reports `"none"` where this run reported backed/unbacked from the old anchor. Filed as `startup-checkpoint-floor-raise-persists-bare-record-dropping-backing-metadata-ram-keeps` (Info). The other production floor writers always carry an anchor. `RaiseFinalityFloorEx` (no anchor) is reached only from `node_run_main.cpp` (the test harness).
7. **Journal + marker.** Two synced writes, journal first. A journal without a marker is harmless, because recovery's ahead case needs the marker and disconnect needs the journal (which is present). Holds.

Conclusion: closes except the floor pair (filed).

**Issues filed**:
- `/workspace/audits/state-consistency/issues/plausible/startup-checkpoint-floor-raise-persists-bare-record-dropping-backing-metadata-ram-keeps.md` (Info)

Cited, not re-filed:
- `tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx` (B)
- `aggregate-store-write-reports-durable-before-directory-entry-is-committed` (B, C)
- `body-store-new-blk-file-directory-entry-not-checked-before-index-commit` (C)
- `history-store-rewrite-generation-completeness-relies-on-unsynced-batches-surviving-leveldb-log-rotation` (C)
- `producer-commit-stores-unverified-aggregate-counted-as-coverage` (B, D)
- `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart` (A)
- `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it` (A)
- `coin-state-recovery-classifies-behind-by-root-before-consulting-marker` (D)
- `floor-btc-backing-min-confs-not-persisted-backing-status-differs-across-restart` (a related floor-backing finding with a different root cause: `min_confs` is never persisted, whereas the new issue is the record being zeroed by a second writer)

**Unanchored findings**: none.

**Out-of-scope observations**:
- `BuildProducerEnv` ignores the `remove_all` error when it wipes an inconsistent trailing replica (node_context.cpp:4036-4038). If the removal fails, the old store is reopened with `start_height = 0`. The replica belongs to the producer, so this is a different leaf (trailing replica reconcile); noted only.
- `HistoryStore` GC stops at the first generation without a marker, so an older generation stranded behind a fully collected one leaks disk space. This is not a consistency problem.
- LevelDB (upstream behaviour) fsyncs the directory only for MANIFEST files, so the directory entry of a freshly rotated `.log` file is not synced before synced writes land in it. On filesystems that do not order directory metadata with the file fsync, a power loss could drop synced writes. This is an inherited upstream property and practically safe on ext4/xfs. Not filed.

**Items to add to enumeration lists**:
- **To `security-properties.md`**:
  - Under "Paired records written atomically": "Every writer of a multi-field durable record writes all paired fields (no legacy partial writer zeroes fields that RAM keeps)."
  - Under "Validity status durability": "Rows written from RAM status encode only durably earned levels and durable body positions."
- **To `failure-modes.md`**:
  - "Partial-record writer: a legacy or convenience overload writes one field of a paired record with defaults for the others, so the durable pair is reset while RAM keeps the old paired values."
  - "Multi-block status update (reconsider over a subtree) written per block without a batch, so a crash leaves a partial un-fail no complete operator event implies."
- **To `code-locations.md`**:
  - `node/src/storage/block_db.cpp::WriteFinalityFloor` (legacy bare-height writer);
  - `node/src/node/node_context.cpp::Startup` lines 667-777 (floor seeding and checkpoint raise);
  - `node/src/chainstate/block_commit.cpp::MarkFailed` (the reconsider row writer, named "MarkFailed" but used to un-fail);
  - `node/src/node/node_context.cpp::BuildProducerEnv` (pointer probe).
- **To `spec-statements.md`**: `node/src/node/producer_pointer.hpp` header contract ("written after a successful checkpoint, so a crash can leave the pointer lower or absent but never overstate it").

**Missing from targets**: none. Upstream LevelDB was not available for diffing the vendored `env_posix.cc`, which is only relevant to the upstream observation above.

**Ambiguities / uncertainties**:
- **Multi-block reconsider.** `ReconsiderBlock` (chainstate_manager.cpp:1161-1200) un-fails rows one block at a time, in hash-map iteration order, each with two synced writes. A crash mid-loop restarts with a partial un-fail. I did not file this: the RPC had not returned, no tip move had happened, and re-issuing the RPC converges. A strict reading of "Operator marks durable and restart-reproducible" (a different leaf) may want it filed. To test: a crash-inject point between `OnReconsiderBlock` calls in `crash_matrix_test`, on a subtree with two independently persisted failed blocks.
- **Leaf C wording.** "Sync errors are not treated as success" is literally violated by `DirectoryCommit`. I treated the existing filed issues as covering it.
- **Confirming tests for the batch** (none could be run here):
  - A: a `crash_matrix_test` crash point between `MarkFailedAtomic` and the first `DisconnectTip`. Restart should roll back off the failed tip.
  - A: a crash between `WriteIndexSync` and `RemoveFailedMark`. Reload should treat the block as un-failed.
  - B: `PersistTxLocations` erase without a re-write followed by a restart. `getrawtransaction` misses the transaction (existing issue).
  - C: an `LD_PRELOAD` shim failing directory `fsync`, combined with dm-log-writes replay after `AggregateStore::Write`.
  - C: `HistoryStore::SetStopBeforeFlipForTest`, then reopen.
  - D: the floor test in the filed issue's Reproduction section.
