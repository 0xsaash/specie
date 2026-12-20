# Sub-property Audit Run: per-store write protocols (coin-state checkpoint, pending-connect marker and journals, bridge.dat, history generation flip)

**Batch**: `security-properties.md` — Durable write ordering across stores → Per-store write protocols (children A–D)

Items audited:
- A (Coin-state checkpoint atomicity): argument closes. The checkpoint is one synced LevelDB `WriteBatch` (`LdbBackend::bcommit`, state_engine.hpp:439-481) covering tree nodes, `m/meta`, `H`, and every `K`/`F`/`O` aux key. It is taken only at block boundaries, and a write failure is old-XOR-new.
- B (Pending-connect marker and mutation journals): argument closes for the main coin state. The journal (`c2_journal`) and marker (`c2_done`) are separate synced BlockDB writes issued before `Checkpoint()`. `CommitConnect` erases the marker atomically with index and tip. Disconnect needs no marker, because the tip block's journal already exists and recovery handles behind-by-one. No new gap; the related existing issues are listed below.
- C (Bridge snapshot write protocol): the `bridge.dat` writer closes (tmp, fdatasync checked, rename, dir fsync; header binds height + 32-byte hash + state root; startup compares height, hash and the recomputed header bridgeRoot). Per-block "snapshots" are RAM-only. One ordering gap was filed as Info: `bridge-dat-persisted-at-parent-before-disconnect-tip-flip-on-rebuild-path`.
- D (History store generation flip): the pointer flip is atomic and synced, and append/reorg are single synced batches bound to the caller's count/root/peaks. "Complete generation" does not hold under power loss, because the node batches are unsynced and LevelDB log rotation breaks the "synced write makes earlier records durable" assumption. Filed as Info (fail-safe via `Recover`'s full re-authentication): `history-store-rewrite-generation-completeness-relies-on-unsynced-batches-surviving-leveldb-log-rotation`.
Items deferred:
Items skipped with reason:

**Sub-leaves identified**:
- Inside A: `Checkpoint failure reporting is exact — a checkpoint reported as failed was not durable, or the caller treats it as possibly durable`. The leveldb path is handled: `write_fault` marks the result indeterminate, and the marker resolves it at restart. Outcome: a non-storage exception after `bcommit` succeeded (`Store::commit` cache updates, e.g. `bad_alloc`) reports IO_ERROR for a durable batch. `OnConnect` then reopens onto the child state ahead of the tip. This is the same consequence class as the existing `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`, so it is noted here as a variant and not filed again.
- Inside B: `Every path that moves a durable coin-state checkpoint away from the committed tip has a durable record that identifies the step`. Connect: marker + journal. Disconnect: tip block's journal + parent root. Recovery roll: journal. Genesis: no movement. Trailing replicas (frontier follower, producer trailing): no marker; the cursor is written after the checkpoint, and reconcile uses root probing or rebuild. Outcome: holds for the main state. For replicas the design is fail-to-rebuild, not intent-record; existing issues cover the producer replica.
- Inside C: `bridge.dat` is written only after the tip commit it is bound to. Outcome: violated on the `RebuildBridgeTo` path inside `OnDisconnect`. Filed Info.
- Inside D: `Generation node records are durable before the marker/pointer that publishes them`. Outcome: not guaranteed (see issue). `Append/reorg are bound to the caller's ancestry view`: holds.

**Context loaded**:
- Process docs (AUDIT-GUIDE, issue template), `context/specie/TARGET.md`, the property paragraph and tree of `security-properties.md`.
- Code-locations entries: `state_engine.hpp`, `coin_state.cpp`, `block_commit.cpp`, `coin_state_commit_sink_graft.cpp`, `bridge_state.cpp`, `state_recovery.cpp`, `block_db.cpp`.
- Spec: `node/specs/DURABLE-WRITE-ORDERING.md` in full.
- Failure modes: `failure-modes.md` "Missing sync" (line 90).
- Prior run logs: `durable-write-linearization-store-protocols-discipline-shutdown.md`, `durable-ordering-recovery-storage-faults-validity-flags.md`.
- Code read directly: `consensus/state_engine.hpp` (LdbBackend, Store, PersistTree), `consensus/indexed_engine_inc.hpp` (whole), `src/ledger/coin_state.cpp` (OpenDurableInto/ApplyPlaced/Checkpoint/Reopen), `src/chainstate/block_commit.cpp` (Connect tail, Disconnect), `src/storage/block_db.cpp` (journal, marker, CommitConnect, CommitTip), `src/chainstate/state_recovery.cpp` (whole), `src/node/frontier_state.hpp`, `src/node/producer_trailing.hpp`, `node_context.cpp` (genesis bootstrap, bridge reconcile, `RebuildBridgeTo`, `ProjectPlacedStateRoot`), `src/chainstate/bridge_state.cpp` (snapshots, Persist, LoadBound), `coin_state_commit_sink_graft.cpp` (PersistBridge, OnDisconnect), `src/storage/history_store.{hpp,cpp}` (whole), `src/node/history_accumulator.hpp`, `src/node/history_service.hpp`, `bitcoin_shell/dbwrapper.cpp` (options, error handling), `bitcoin_shell/util/fs_helpers.cpp` (FileCommit/DirectoryCommit), `leveldb/util/env_posix.cc` (SyncFd), `leveldb/db/db_impl.cc` (Write, MakeRoomForWrite).

**Argument summary**:

*A — Coin-state checkpoint atomicity.* Claim: every durable coin-state image is exactly the state after some whole block (tree + allocator + maps together), whatever the crash or IO fault. Adversary: environment.
1. The only durable engine is `IncIndexedState` over `LdbBackend` (`CoinState::OpenDurableInto`, coin_state.cpp:436). Every aux mutation is staged in the backend overlay, never written directly to the DB:
   - commitment map `K` (`set_store`);
   - free set `F` and holes `O` (`stage_alloc` / `stage_alloc_inverse` / `revert`);
   - high-water `H` (in `commit()`).
2. `IncIndexedState::commit()` (indexed_engine_inc.hpp:420-426) runs `finish_block`, stages `H`, then `PersistTree::commit` → `Store::commit` → `LdbBackend::bcommit`. That builds one `leveldb::WriteBatch` holding the node puts/deletes, `m/meta` (root id + root hash) and all `kv_ops`, written with `sync=true` (state_engine.hpp:439-481).
3. LevelDB writes a batch as one logical log record. On recovery, a truncated trailing fragment is dropped whole, and with `paranoid_checks` (open(), line 401) mid-log corruption fails the open. `SyncFd` uses fdatasync/F_FULLFSYNC (env_posix.cc:375-395). So the durable state is the old or the new checkpoint, never a mix.
4. Whole-block granularity: `Checkpoint()` callers on the main state are only `BlockCommit::Connect` after `apply_block_placed` (which calls `finish_block`, so `pending` is empty), `Disconnect` after `revert_placed` (preflight requires `scratch.pending.empty()`), and recovery `ApplyJournalIs`. The pending set is never persisted and is empty at every checkpoint.
5. Write failure: `write_fault` makes the handle non-reopenable (`begin_reopen`). `CoinState::Reopen` destroys and reopens, so the RAM state is reloaded from whichever image LevelDB recovers. Reopen validates meta presence, recomputed root == pinned root hash, and the cheap check.
6. Residual risk, not filed: a success-then-throw in `Store::commit`, covered by the existing issue class. Projection on the live engine (`ProjectPlacedStateRoot`) leaves netting kv_ops/stage entries that a later checkpoint writes. They are logically neutral after a successful revert, and on revert failure Reopen discards them.
   - Confirm via `crash_matrix_test` points `engine_commit_pre`/`engine_commit_post`.
   - A LevelDB `Env` that fails `Sync` after `Append` (the "indeterminate" case).
   - `CoinState::TestFailNextApplyWithBadAlloc`.

*B — Pending-connect marker and mutation journals.* Claim: before the main coin state can be durably at a state other than the committed tip's, a durable record lets recovery name the block and roll exactly one step.
1. Connect (block_commit.cpp:255-266) does `WriteJournal` (synced `CDBWrapper::Write(..., true)`, crash point `c2_journal`), then `WritePendingConnect(height, hash)` (synced, `c2_done`), then `Checkpoint()`, then `CommitConnect` (index + tip + marker erase in one synced batch, `c5_pre`/`c5_post`). `CDBWrapper` throws on any non-OK status (`HandleError`), so a failed journal or marker write aborts before the checkpoint (`DB_WRITE_FAIL`).
2. Disconnect (block_commit.cpp:286-334) does `RevertPlaced`, the root check against the parent, `Checkpoint()`, then `CommitTip`. The intermediate durable state is "coin state = parent, tip = child". The child's journal was durably written when it was connected, and recovery's behind-by-one branch (state_recovery.cpp:99-110) replays it forward to `P.root`.
3. Recovery (state_recovery.cpp:65-125):
   - In-sync → clear the marker.
   - Behind → `ApplyJournalIs(forward)` with an exact journal-equality check (`ApplyPlacedRecordForward`) and a root check.
   - Ahead → only if the marker height == tip+1, `RevertPlaced` with the `validate_placed_undo` preflight, and the result root must equal `P.root`. The marker is cleared only after the repair checkpoint (`recover_repaired`).
   - Stale markers are harmless: every later connect overwrites the marker before its checkpoint, so a stale marker can only coexist with a coin state that is in-sync or behind, which are handled first. In the residual case the preflight or root check fails, giving LAST_RESORT (fail closed).
4. Other movers of the main state:
   - Genesis bootstrap checkpoints the empty tree, which is not a movement (existing issue on ignored failure).
   - The recovery roll is not "ahead".
   - Trailing replicas have their own checkpoint→cursor order without a marker. Their reconcile matches by root or rebuilds (frontier_state.hpp `Reconcile`), and serving is gated on `CanServe`.
5. Gaps already filed and not re-filed:
   - `coin-state-recovery-classifies-behind-by-root-before-consulting-marker`
   - `last-resort-recovery-clears-pending-connect-marker`
   - `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`
   - `genesis-bootstrap-ignores-coin-state-checkpoint-failure`
   - `producer-trailing-replica-ignores-failedopen-reuses-unrecovered-allocator`

   Small observation: `ReadPendingConnect` treats a wrong-length marker as absent (block_db.cpp:364-373). An "ahead" state with a malformed marker would fall to LAST_RESORT, so it fails closed.

*C — Bridge snapshot write protocol.*
1. Writer: `BridgeState::Persist` (bridge_state.cpp:334-386):
   - writes `bridge.dat.tmp` with magic, version, height, 32-byte block hash, `BridgeStateRoot` and the blob;
   - checks `f.flush()`/stream state, then `FileCommit` (fflush + fdatasync, failure checked);
   - renames over `bridge.dat` (error checked), then `DirectoryCommit` (unchecked; a lost rename only leaves the file stale, which reconcile handles).
2. Loader: `LoadBound` (388-438) is strict. `Decode` commits only after a full parse, the root is recomputed and compared, and missing or corrupt files fall back to genesis with no binding.
3. Binding check at startup (node_context.cpp:801-834), against the committed tip: height, hash, recomputed header bridgeRoot (with the tip body's op digest) and complete registration words. Disagreement → `RebuildBridgeFromChain` or refuse to start. This binds to height and hash, not height or root alone.
4. Call sites: `OnConnect` persists only after `COMMITTED` (coin_state_commit_sink_graft.cpp:347), and `OnDisconnect` only after `OK` (474). **Exception:** on a snapshot miss or verification failure, `RebuildBridgeTo(parent)` persists `bridge.dat` at the parent *before* `BlockCommit::Disconnect`'s `CommitTip`. This contradicts DURABLE-WRITE-ORDERING.md ("the block's tip batch precedes the bridge.dat snapshot"). It is fail-safe only because the startup check compares the hash. Filed Info.
5. Snapshots: the per-block snapshot ring is RAM-only, keyed by block hash (the pre-block state for that hash, so it is bound to a unique parent). It is verified against the parent bridgeRoot by the production-wired `BridgeMatchesCommittedRoot`. No on-disk snapshot exists, so "temp then rename" for snapshots is vacuous (see Ambiguities).

*D — History store generation flip.*
1. Rewrite (history_store.cpp:338-375): node chunks are written unsynced, then a synced `M<gen_new>`, then a synced `G` flip. GC runs after the flip, only for generations below `gen_old`, and its batches are unsynced (losing them is harmless).
2. **Gap:** the node chunks' durability is inferred from the later synced writes. Across a memtable/log rotation (`MakeRoomForWrite` closes the old log without fsync; `write_buffer_size` = 1 MiB for this store), that inference fails, so `G` can point at a generation with missing (or, after an aborted same-number attempt, stale) nodes. Two earlier run logs relied on the false premise.
3. Fail-safe today: `HistoryAccumulator::Recover` compares every stored node with the header-rebuilt archive and rewrites on any mismatch, and serving uses only the RAM archive behind `m_ready`. Filed Info.
4. Append/Reorg (230-327): one synced batch each. The precondition is that the store's (count, root) equals the caller's `expect_*`, the prefix or fork peaks read back from the store equal the caller's archive peaks, and the delta shapes are checked. "Caller's ancestry view" = the caller's archive, which `HistoryService::Drive` derives from one immutable `HistoryAncestry` snapshot (`ExtendsCompletedLocked` / `FindForkLocked`). Store RAM (`m_count`/`m_root`) can lag the disk after an indeterminate failed batch. That is harmless, because the peaks are re-read from disk and Recover re-checks.
5. Test seams `SetStopBeforeFlipForTest` and similar are compiled unconditionally but have no non-test callers (grep).

**Issues filed**:
- `history-store-rewrite-generation-completeness-relies-on-unsynced-batches-surviving-leveldb-log-rotation` (Info)
- `bridge-dat-persisted-at-parent-before-disconnect-tip-flip-on-rebuild-path` (Info)

**Unanchored findings**: none.

**Out-of-scope observations**:
- `GcGeneration` never erases leftover `n<gen>` records from an aborted rewrite whose count exceeds the final count for the same generation number. This is a storage leak only.

**Items to add to enumeration lists** (not applied):
- **To `failure-modes.md`**: "Cross-log durability assumption: a synced LevelDB write is assumed to make earlier unsynced writes durable, but a memtable/log rotation between them leaves the earlier log unsynced (closed without fsync) until compaction."
- **To `failure-modes.md`**: "Crash harness models power loss with SIGKILL, which preserves the page cache, so missing-fsync bugs pass the crash matrix" (`crash_inject.hpp` header claims SIGKILL models power loss).
- **To `failure-modes.md`**: "Success-then-throw: a durable write succeeds but a later in-memory bookkeeping step throws, so the caller reports failure for a write that landed."
- **To `security-properties.md`**: under Per-store write protocols, add "Derived-store files lead the tip only where startup reconcile compares block identity", or tighten C to "`bridge.dat` is written only after the tip commit it is bound to".
- **To `code-locations.md`**: `node/src/bitcoin_shell/leveldb/db/db_impl.cc` `DBImpl::MakeRoomForWrite` lines 1358-1376 (old log closed without sync on rotation); `node/src/bitcoin_shell/dbwrapper.cpp` `GetOptions` line 143 (`write_buffer_size = cache/4`); `node/src/node/history_service.hpp` `Drive` lines 48-64.
- **To `spec-statements.md`**: DURABLE-WRITE-ORDERING.md "Connect and disconnect bridge hooks — The block's tip batch precedes the `bridge.dat` snapshot..." and "`BridgeState::Persist` writes a temporary file, commits its contents, renames it to `bridge.dat`, then commits the directory."

**Missing from targets**: Upstream LevelDB `db/fault_injection_test.cc` (`FaultInjectionTestEnv`) is not vendored. It would be the natural harness to confirm the D issue.

**Ambiguities / uncertainties**:
- C's wording "bridge snapshots are written atomically (temp then rename, synced)" does not match the code. Snapshots are RAM-only, and only `bridge.dat` is durable. I read C as the `bridge.dat` protocol plus the hash binding of the RAM snapshots.
- The D issue's practical window (time between the pointer flip and the completion of `imm_` compaction) was not measured.
