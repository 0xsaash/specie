# Sub-property Audit Run: durable write linearization, per-store protocols, durability discipline, shutdown

**Batch**: `security-properties.md` children of "Durable write ordering across stores" (lines ~52-65)

**Items audited**:
- A (Single linearization point): the argument closes. `BlockCommit::Connect` writes the index row, tip pointer (height, hash, root) and marker erase in one synced `WriteBatch` (`BlockDB::CommitConnect`, block_db.cpp:215-227). `Disconnect` flips the tip in one synced batch (`CommitTip`, 268-274). The only tip readers, `RebuildBlockTreeFromSubstrate` (chain_persistence_graft.cpp:46,126-133) and `RecoverCoinState` (state_recovery.cpp:69), take `ReadTip` as authoritative. Every other store (coin state, bridge.dat, history, frontier and producer replicas, aggregates, tx-locations) is reconciled to it, not consulted to define it.
- B (Per-store write protocols): the argument closes for all seven children. The gaps that remain open are already filed (genesis checkpoint ignored; failed mark on a row-less parent unreachable; marker-precedence Info). No new issue.
- C (Durability discipline across all writes): the argument closes for primitives and paired records. Gap in "relied-upon writes": a failed SPV-header persist is only logged and never retried. Filed `spv-header-persist-failure-only-logged-ram-chain-ahead-of-durable-record` (Info). `DirectoryCommit` swallowing errors is recorded as a fragility; every consumer tolerates a lost rename.
- D (Shutdown quiescence and ordering): partly closes. Every thread is joined before any store is destroyed, no destructor persists, the validation queue writes no store, and interrupted activations stop only at committed tips. Gap: `Shutdown()` stops the producer before the P2P stack, and a P2P-driven connect restarts it. Filed `shutdown-producer-stop-undone-by-p2p-connect-before-peer-stack-stops` (Info). No lasting divergence, because startup reconciles everything the producer touches.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside D: `Background-writer stop is sticky`. Once shutdown stops a background writer, no event (connect, coverage, kick) can restart it before teardown. Outcome: gap for the producer (filed, Info). Holds for the history worker and release admission, which are only started from `Startup`.
- Inside D: `Teardown order among background writers`. Writers whose work triggers other writers are stopped first (producer before history worker). Outcome: gap. The destructor stops the history worker before the producer, and the producer can activate blocks. Folded into the same Info issue.
- Inside C: `Persist failure retry reachability`. A write whose failure is tolerated must be retried by some later path. RAM-side dedupe must not suppress the retry. Outcome: gap for SPV headers (filed). The anchor-conflict sibling is already filed.
- Inside A: `Tip pointer carries the root and is cross-checked`. The rebuild refuses if the tip row's height or `stateRoot` differs from the pointer. Outcome: holds.

**Context loaded**:
- Docs: AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (patterns), SECURITY-ISSUE-TEMPLATE, `context/specie/TARGET.md`, `security-properties.md` (property and full tree). `failure-modes.md` items: shutdown-order writer (line 104), halt-without-restoring (146), torn-state (117). Prior run log `durable-ordering-recovery-storage-faults-validity-flags.md` (used as research only; every claim below was re-read in code unless marked "per prior run").
- Specs: `node/specs/DURABLE-WRITE-ORDERING.md` (full), `NODE-ORCHESTRATION.md` §5-8, CSM-STATE-MACHINE §6-7 excerpts.
- Code:
  - `node/init.cpp` (signals, `Shutdown`, `AppInitMain`, `NodeMain`), `node/node_run_main.cpp` (test harness), `node/peer_stack.cpp` (Impl, `Stop`), `rpc/rpc_server_init.cpp` (`TeardownRpcServer`), `bitcoin_shell/httpserver.cpp` (`InterruptHTTPServer`/`StopHTTPServer`).
  - `node/node_context.cpp`:
    - shutdown and producer: `~NodeContext`, `Startup` excerpts, `MineTo`, `DriveProducer`, `Start`/`StopProducerThread`, `ProducerThreadLoop`, `ProduceBundleUpTo`, `CommitAggregate`, `KickProducerToTip`;
    - history and frontier: `NotifyHistory`, `DriveHistoryOnce`, `DriveFrontier`, `UpdateForReorg` tail;
    - floor and anchoring: `RaiseFinalityFloorLocked`, `RecordAnchorConflict`, `UpdateFloorBackingLocked`, `RestorePersistedBtcSpvLocked`, `SubmitBtcHeaders`;
    - `EmitFatalError`.
  - `node/history_worker.hpp`, `mempool/release_admission.cpp` (`Start`/`Stop`), `node/producer_pointer.hpp`, `node/frontier_follower.cpp` (`WriteCheckpoint`), `node/frontier_state.hpp` (Reconcile), `node/node_producer_env.hpp` (`Commit`).
  - `chainstate/block_commit.cpp` (`Connect` tail, `Disconnect`), `chainstate/coin_state_commit_sink_graft.cpp` (`make_entry`, `OnConnect` switch, `PersistBridgeBestEffort`, `OnInvalidBlock`/`OnReconsiderBlock`), `chainstate/chain_persistence_graft.cpp` (rebuild, `ReloadFailedBlocks`), `chainstate/body_store.cpp` (`WriteBody`), `chainstate/flatfile.cpp` (`Flush`), `chainstate/bridge_state.cpp` (`Persist`), `chainstate/aggregate_store.cpp` (`Write`), `chainstate/kernel_notifications.cpp`, `chainstate/chainstate_manager.cpp` (`EmitFatalError`, `DispatchNotifications`), `chainstate/vendor/block_manager_adapter.hpp`.
  - `storage/block_db.cpp` (every write function and its sync flag), `storage/history_store.cpp` (append, reorg, rewrite, GC), `consensus/state_engine.hpp` (single synced commit), `bitcoin_shell/util/fs_helpers.cpp` (`FileCommit`, `DirectoryCommit`), `bitcoin_shell/leveldb/db/db_impl.cc` (write and sync-error stickiness), `util/env_posix.cc` (Sync).

## Argument summary

### A. Single linearization point

Claim (strongest reading): for every tip move (connect, disconnect, genesis), the tip pointer and the connecting block's index row become durable atomically in one synced write. No startup or runtime path derives the active chain from any other store.

1. **Connect.** `BlockCommit::Connect` (block_commit.cpp:255-266) calls `m_db.CommitConnect(block_hash32, index_entry, tip)`, where `tip = {height, hash, computed root}`. `CommitConnect` (block_db.cpp:215-227) builds one `CDBBatch` with `Write(IndexKey)`, `Write(TipKey)` and `Erase(PendingKey)`, then `WriteBatch(batch, true)`. LevelDB applies a batch atomically via a single log record. With `sync=true` the record is fsynced before return. A sync error raises a sticky background error (db_impl.cc:1228-1243), and dbwrapper's `HandleError` throws, which is caught as `DB_WRITE_FAIL` (block_commit.cpp:267-278).
2. **Index row content.** `make_entry` (sink graft:305-314) stamps `HAVE_DATA`, the body position and `SCRIPTS` into the encoded row only. The row's header fields are the block's own, so the rebuild's key check (hash(header) == key) binds the row to the block.
3. **Disconnect.** `CommitTip` writes only the tip, in a synced batch (block_db.cpp:268-274). The disconnected block's row keeps its SCRIPTS status, which is a fact about the block, not about the chain.
4. **Genesis.** `Startup` calls `CommitConnect` for genesis (node_context.cpp:644) after a checkpoint whose result is ignored. That is already filed as `genesis-bootstrap-ignores-coin-state-checkpoint-failure` (Info).
5. **Only the tip defines the chain.** `ReadTip` callers are only `RebuildBlockTreeFromSubstrate` and `RecoverCoinState` (grep). The rebuild sets the active tip from the pointer and refuses if the row's height or `stateRoot` differs (chain_persistence_graft.cpp:126-133). The other stores are subordinate:
   - Coin state is reconciled to P (±1 by marker/journal).
   - `bridge.dat` is compared to the tip binding and root, and rebuilt otherwise.
   - History is re-authenticated against the header ancestry.
   - The frontier replica reconciles by header root at its cursor (frontier_state.hpp:160-198).
   - The producer pointer is probe-checked.
   - Aggregates are re-verified walking back from the tip.
   - Tx-locations are filtered by the active chain.

   The vendored block manager persists nothing (`m_dirty_blockindex` unused, adapter header:79-81). The shell `PeerStack` has its own `ChainstateManager`, `BlockManager` and mempool, but its blockman is bound to the live index and body store (`BindLive`) and writes no chain store.
6. **Failure modes checked.**
   - "Two stores both tip-defining": no.
   - "Tip batch not synced": no.
   - "Row written separately from tip": no.
   - "Tip pointer not cross-checked to the row": it is checked by height and root, though not separately by hash (the lookup is by hash).

Conclusion: closes.

### B. Per-store write protocols

Claim: each store's durable write is atomic within the store, happens at a fixed position relative to the tip batch, and carries a binding to the block it describes, so that startup can tell which block it reflects.

1. **Body-before-commit.**
   - `WriteBody` (body_store.cpp:78-135) frames the body (magic, length, body, hash), fwrites it, `fflush`es and `fsync`s, then `fclose`s, then calls `m_seq.Flush(pos)`, which `FileCommit`s and `DirectoryCommit`s the directory. It returns null on any failure, which becomes `BODY_WRITE_FAIL` → `ENGINE_POISONED` → halt.
   - The position goes into the row only through `make_entry`, which is called after `WriteBody` returns (block_commit.cpp:232-235). The prewritten-body path (`have_body`) passes the position recorded at receipt, which `SubmitBlock` wrote and halted on failure (per prior run, node_context.cpp:2951).
   - Directory fsync errors are ignored. A lost new blk file is detected by `RepairBodyStore`'s committed-file check, so the outcome is fail-closed (per prior run).
   - Holds.
2. **Coin-state checkpoint atomicity.** The engine has a single write site, `db->Write(w{sync=true}, &b)` (consensus/state_engine.hpp:472-477). Nodes, meta, aux and kv are all staged into `b`. A fault poisons the engine. Holds.
3. **Marker and journals.** `WriteJournal` (sync) → `WritePendingConnect` (sync) → `Checkpoint` → `CommitConnect`, which erases the marker in the same batch (block_commit.cpp:255-266). The journal key is (height, hash) and the marker value is (height, hash), so both are bound to the block. Disconnect reads the journal by (height, hash) and fails with `JOURNAL_MISSING` if absent. Holds. The recovery-side ordering gap is already filed (`coin-state-recovery-classifies-behind-by-root-before-consulting-marker`, Info).
4. **Bridge snapshot.** `Persist` (bridge_state.cpp:334-386) runs tmp, `FileCommit`, rename, then `DirectoryCommit`. The header carries magic, version, height, hash and root. It is called only after `CommitResult::OK` (sink graft:347) and after a successful disconnect (474), best effort and log-only. The file can only lag the tip and never lead it, and startup rebinds or rebuilds. Holds.
5. **History generation flip.**
   - Append and reorg are one synced batch in the active generation, guarded by `expect_count`/`expect_root` and prefix or fork peaks read back from the store (history_store.cpp:230-327).
   - Rewrite writes node batches unsynced, then the marker (synced), then the pointer (synced). LevelDB's log is sequential, so the synced pointer makes the earlier records durable. GC of older generations runs only after the flip and skips the immediately previous generation (366-375).
   - The binding to the caller's ancestry comes from `Drive(anc)` with `CBlockIndexAncestry(target)`. The target is only ever a committed RAM tip (`NotifyHistory` from `DriveFrontier`).
   - Holds.
6. **Validity status durability.**
   - SCRIPTS is persisted only in the C5 row. `IdxRaiseFullyValid` runs only after `COMMITTED` (chainstate_manager.cpp:809).
   - FAILED is written with its `F` mark in one synced batch (`MarkFailedAtomic`, block_db.cpp:597-605). A throw calls `EmitFatalError` (sink graft:500-511).
   - Reconsider writes the row first, then removes the mark (sink graft:516-527). On reload the row wins: `ReloadFailedBlocks` skips blocks already present and, when it loads one, uses the row's own status (chain_persistence_graft.cpp:150-170).
   - The open gap (a failed mark on a row-less parent) is already filed as `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`. A sibling: `ReloadFailedBlocks` is a single pass in key order, so a failed child processed before its failed (also orphan) parent is skipped. Same root cause; not re-filed.
7. **Auxiliary writes after tip.**
   - Tx-locations are an unsynced batch after the tip, filtered by the active chain. The stale-record problem is already filed (`tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx`).
   - Aggregates use tmp, `FileCommit`, rename, then `DirectoryCommit` (aggregate_store.cpp:36-82). They are keyed by block hash, re-verified at startup, and the cursor is re-derived.
   - The producer pointer is written after the trailing checkpoint and can only understate (producer_pointer.hpp header comment and code).
   - The frontier checkpoint is reconciled by root.
   - Holds.

Conclusion: closes (no new gap beyond the filed issues).

### C. Durability discipline across all writes

1. **Primitives.**
   - `FileCommit` returns false on `fflush`/`fdatasync` failure, except EINVAL (fs_helpers.cpp:108-137). Every tmp+rename writer checks it (bridge, aggregates, producer pointer, frontier checkpoint).
   - `DirectoryCommit` is `void`, and both the fopen and the fsync errors are dropped (139-148). Consequence: a power loss after a failed directory fsync can lose a rename the caller believed durable. Each consumer tolerates that:
     - `bridge.dat` is rebuilt;
     - the producer pointer is probed;
     - the frontier checkpoint is root-reconciled;
     - an aggregate is re-acquired, with a lower re-derived cursor;
     - a new blk file is caught by `RepairBodyStore`.

     So this is safe by design of the readers rather than by the primitive. Recorded under Ambiguities and not filed. The leaf wording "sync errors are not treated as success" is literally violated for directory syncs.
   - LevelDB: a sync failure raises a sticky background error (db_impl.cc:1239-1243), and dbwrapper throws.
   - The history generational store garbage-collects only after the synced flip.
   - BodyStore syncs before returning a position.
2. **Paired records.**
   - Row + mark: one batch.
   - Checkpoint + tip: recovery rule (marker/journal).
   - Cleared row + mark removal: row-wins rule.
   - Aggregate + cursor: the cursor is RAM-only and re-derived.
   - Floor + backing metadata: one 112-byte record (`WriteFinalityFloorRecord`, block_db.cpp:390-412).
   - Index row + tip: one batch.

   Holds.
3. **Relied-upon writes.**
   - Coin-state, journal, marker and tip failures → `DB_WRITE_FAIL`/`COINSTATE_ERR` → `ENGINE_POISONED` → fatal halt.
   - Failed-mark persist → fatal.
   - Floor raise: persist first, then the RAM raise. On failure it returns `StorageError` (node_context.cpp:1304-1309). Holds.
   - The startup checkpoint-raised floor write failure (773-777) is only logged, but it is reapplied from chain params on restart, so it is deterministic. Holds.
   - Bridge persist: log-only, and nothing relies on it (startup rebuilds). Holds.
   - Tx-locations: log-only, auxiliary.
   - Anchor conflicts: RAM-first, log-only. Already filed (`anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart`).
   - **SPV headers: RAM-first, log-only, and the dedupe in `AddHeader` (Duplicate) prevents retry, so later headers persist above a gap that reload cannot cross.** Filed (Info).
   - Genesis checkpoint: already filed.

Conclusion: closes except the SPV header write (filed) and the `DirectoryCommit` fragility (recorded).

### D. Shutdown quiescence and ordering

Claim: on every shutdown path, every background writer and queue is stopped and drained before the stores it uses are closed. Nothing persists after the last chain write. An activation cut by shutdown leaves a consistent committed tip.

1. **Paths.**
   - SIGINT/SIGTERM call `HandleSIGTERM`, which triggers `g_shutdown` (init.cpp:107,236-239).
   - RPC `stop` calls `SetRPCShutdownRequest` → `node.RequestShutdown()` (rpc_server_init.cpp:102).
   - The fatal latch runs `EmitFatalError` → `KernelNotifications::fatalError` → `RequestShutdown` (kernel_notifications.cpp:15-23), wired to `g_shutdown` by `SetShutdownRequest` (init.cpp:536).

   All three converge on `WaitForShutdown()` returning in `NodeMain`, then `Shutdown(state)` (init.cpp:744-757). A startup failure (`InitError` return, or an exception in `AppInitMain`) also reaches `Shutdown(state)` (757).
2. **Order in `Shutdown`** (init.cpp:300-312):
   1. RPC. `TeardownRpcServer` → `InterruptHTTPServer` → `StopHTTPServer`, which joins the HTTP worker pool (`g_threadpool_http.Stop()`) and the socket thread (httpserver.cpp:1405-1447). In-flight RPC handlers (`submitblock`, `submitanchor`, `submitbtcheaders`, mining loops that poll `ShutdownWasRequested`) finish before this returns.
   2. `StopProducerThread`.
   3. `PeerStack::Stop`: null the node hooks, unset the signal sink, unregister `peerman`, call `connman->Interrupt`/`Stop` (which joins msghand, net, addcon and similar), stop and join the scheduler, then `FlushBackgroundCallbacks`.
   4. `peer_stack.reset()`.
   5. `node.reset()`. `~NodeContext` stops `ReleaseAdmission` (joins and fails pending waiters), then `HistoryWorker` (sets cancel and joins), then `StopProducerThread` (joins). Only after that are members (BlockDB, engine, history store, frontier, aggregate store) destroyed.

   No `detach()` exists in the Specie-native code (grep), and no Specie destructor persists anything (grep of all destructors).
3. **Validation-signal queue.** Only `peerman` is registered. It is unregistered before the scheduler stops, and the queued callbacks iterate the registered interfaces at execution time, so they reach no store. `OnBlockConnected` reads bodies synchronously under `cs_main` from the live body store, which is still open. Holds.
4. **Release admission.** It keeps RAM queues only (no persistence in release_admission.cpp), is stopped in the destructor body, and its hooks are nulled by `PeerStack::Stop`. Holds.
5. **History worker.** It is joined before `m_history` is destroyed. Its target is only ever a committed RAM tip, so anything it persists describes a committed block. An in-flight drive may finish a persist before honouring cancel (history_worker.hpp:9-12), which is acceptable because each persist is an atomic synced batch or a generation flip. Holds.
6. **Frontier follower.** It is driven inline under `cs_main` (`DriveFrontier`), with no thread, and finishes before any join returns. Holds.
7. **Anchor intake.** `submitanchor`/`submitbtcheaders` arrive only through RPC, which is joined first. Holds.
8. **Fold producer.** **Gap.** `StopProducerThread` is not sticky. `StartProducerThread` clears `m_producer_stop` and restarts the thread, and `DriveProducer` calls it on every tip move, including P2P-driven connects in the window between `Shutdown` steps 2 and 3. The destructor also stops the history worker before the producer, while the producer can still activate blocks. The thread is joined before stores close, so there is no use-after-close. Every store it writes (aggregates, trailing state, pointer, block commits) is reconciled at startup. Filed `shutdown-producer-stop-undone-by-p2p-connect-before-peer-stack-stops` (Info).
9. **Interrupted activation.** Nothing interrupts a tip move: `ShutdownWasRequested` is consulted only by mining loops. Every thread that can activate is joined, so it finishes its current `ActivateBestChain` under `cs_main`, and each tip move is a complete C1-C5 commit. A fatal latch stops a reorg between committed tips (`ConnectFromFork`/`DisconnectToFork` emit fatal and return). Startup re-activation resumes fork choice. The committed tip is always a consistent state. Holds.
10. **RAM ahead of disk during the fatal window.** The RAM tip moves only after `COMMITTED`. In the C4→C5 failure case the engine is reopened at the child while the RAM tip is the parent. Background writers use the RAM tip, so none of them persist the child's effects. Serving the child state is already filed (`db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`). Peer header acceptance bypassing the latch is already filed (`shim-header-acceptance-bypasses-fatal-latch`). Holds for persistence.

Conclusion: closes except the producer ordering (filed, Info).

**Issues filed**:
- `/workspace/audits/state-consistency/issues/plausible/shutdown-producer-stop-undone-by-p2p-connect-before-peer-stack-stops.md` (Info)
- `/workspace/audits/state-consistency/issues/plausible/spv-header-persist-failure-only-logged-ram-chain-ahead-of-durable-record.md` (Info)

Referenced, not re-filed:
- `genesis-bootstrap-ignores-coin-state-checkpoint-failure`
- `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`
- `coin-state-recovery-classifies-behind-by-root-before-consulting-marker`
- `anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart`
- `tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx`
- `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`
- `shim-header-acceptance-bypasses-fatal-latch`
- `exception-escaping-connect-disconnect-swallowed-without-fatal-latch`

**Unanchored findings**: none.

**Out-of-scope observations**:
- `NodeContext::RelayAgg`/`RelayTx` copy the hook under a mutex and call it outside the lock. A producer or RPC thread holding a copy while `PeerStack::Stop`/`reset` destroys `Impl` could call into freed `connman` (UAF at shutdown). This is liveness/crash only, since every write is crash-safe. Not filed.
- `ProducerThreadLoop` catches `std::exception` but not `...`. A non-std throw terminates the process, which is a crash and is handled by recovery.
- `node_run_main.cpp` (the test harness) exits with `std::_Exit(0)` without shutdown. It is test-only.

**Items to add to enumeration lists**:
- **To `security-properties.md`**, under "Shutdown quiescence and ordering":
  - "Background-writer stop is sticky — once shutdown stops a writer, no tip move, coverage event or kick restarts it before teardown."
  - "Writers stopped in dependency order — a writer whose work triggers other writers (producer → activation → history/frontier) is stopped before them."
- **To `failure-modes.md`**:
  - "Restartable worker: a stop routine that a later event's lazy start undoes (start-if-not-joinable resets the stop flag)."
  - "RAM-first external input with deduped resubmission: a failed persist is never retried because the RAM structure reports the item as already present."
  - "Directory fsync result discarded: temp+rename writers report success although the rename may not survive power loss."
- **To `code-locations.md`**: `node/src/node/init.cpp::Shutdown` and `NodeMain`; `node/src/node/peer_stack.cpp::PeerStack::Stop`; `node/src/rpc/rpc_server_init.cpp::TeardownRpcServer`; `node/src/node/node_context.cpp::~NodeContext`, `StartProducerThread`, `StopProducerThread`, `SubmitBtcHeaders`; `node/src/node/history_worker.hpp::Stop`; `node/src/mempool/release_admission.cpp::Stop`; `node/src/bitcoin_shell/util/fs_helpers.cpp::DirectoryCommit`.
- **To `spec-statements.md`**:
  - NODE-ORCHESTRATION §7: "The CSM's unrecoverable conditions ... are routed to a fatal-error notification that trips the same shutdown path as an external terminate signal. The node halts rather than continue on damaged state."
  - history_worker.hpp header contract: "Stop the worker before destroying the service, store or captured ancestry."
  - producer_pointer.hpp: "It is written after a successful checkpoint, so a crash can leave the pointer lower or absent but never overstate it."

**Missing from targets**: none.

**Ambiguities / uncertainties**:
- `DirectoryCommit` ignores errors, against the literal wording of leaf C1. I did not file it, because every consumer re-validates or tolerates absence. If the operator reads the leaf strictly, an Info issue is warranted. Test: an `LD_PRELOAD` that fails `fsync` on directories, followed by a power-cut simulation (`dm-flakey`/`dm-log-writes`) after an aggregate write. The aggregate should be absent on restart with the cursor lowered, and nothing else should change.
- D's "nothing persists after the final chain flush" has no literal analogue: Specie has no final flush, and every commit is synced. I read it as "no writer persists state not bound to a committed block, and none after its store closes". Under that reading only the producer-ordering gap remains.
- Confirming tests:
  - Producer issue: stop the producer, submit a block, and assert the thread is not restarted.
  - SPV issue: set `m_test_fail_writes` on BlockDB, submit headers 1..10, clear the fault, submit 1..20, restart, and compare the SPV tip.
  - Crash points for A/B are covered by the existing `crash_matrix_test` points (c1_mid, c1_done, engine_commit_post, and the bridge persist pre/post rename).
- Known, pending (operator): the fold VK/profile rebake. Not encountered here.
