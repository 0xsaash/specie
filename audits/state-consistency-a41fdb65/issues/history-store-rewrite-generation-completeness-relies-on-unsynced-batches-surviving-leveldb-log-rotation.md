# History store rewrite publishes a generation whose node records may not be durable: completeness relies on unsynced LevelDB batches surviving a log rotation

**Severity**: Info
**Impact**: After a power loss shortly after a history rewrite, the active-generation pointer can name a generation whose node records were never made durable. The store is then torn, contrary to its documented contract. The node still fails safe, because startup `Recover` re-checks every node against the header-rebuilt archive and rewrites. No divergent history is served.
**Validation Status**: Plausible
**Location**: `node/src/storage/history_store.cpp` (`HistoryStore::RewriteLocked` 338-375); `node/src/bitcoin_shell/leveldb/db/db_impl.cc` (`DBImpl::MakeRoomForWrite` 1358-1376, `DBImpl::Write` 1200-1240); `node/src/bitcoin_shell/dbwrapper.cpp` (`GetOptions` 143); `node/src/node/history_accumulator.hpp` (`Recover` 43-75, `StoredPrefixMatches`)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#durable-write-ordering-across-stores/per-store-write-protocols` (label D)
**Violates security property:** `security-properties.md#durable-write-ordering-across-stores/per-store-write-protocols/history-store-generation-flip` ("history writes publish a complete generation with a single atomic pointer flip"). Also bears on `#durability-discipline-across-all-writes/durability-primitives-honoured` ("generational stores never ... publish ahead of durability").
**In scope of audit?** Yes. Power loss is in the environmental adversary set. The property is reported at Info because the consequence is fail-closed today.

## Description
`HistoryStore::RewriteLocked` publishes a new generation in three steps:

1. It writes every tree node of `gen_new` in chunks of 4096 records, each with `WriteBatch(batch, /*fSync=*/false)`.
2. It writes the generation marker `M<gen_new>` with a synced write.
3. It flips the pointer `G` to `gen_new` with a synced write.

Steps 2 and 3 are durable. Step 1 is assumed durable because "a LevelDB sync write makes earlier log records durable". That assumption appears in two earlier run logs of this audit (`durable-ordering-recovery-storage-faults-validity-flags.md` step 6, and `durable-write-linearization-store-protocols-discipline-shutdown.md` "History generation flip").

The assumption holds only while all of the writes sit in one LevelDB log file. When the memtable fills, `DBImpl::MakeRoomForWrite` rotates to a new log file:

```cpp
// node/src/bitcoin_shell/leveldb/db/db_impl.cc:1362-1374
      s = env_->NewWritableFile(LogFileName(dbname_, new_log_number), &lfile);
      ...
      delete log_;
      delete logfile_;          // PosixWritableFile::~ -> Close(); no fsync
      logfile_ = lfile;
      ...
      imm_ = mem_;
      ...
      MaybeScheduleCompaction();
```

The old log is closed without an fsync. Its records become durable only when the background compaction of `imm_` finishes: `BuildTable` syncs the new table, and `LogAndApply` syncs the MANIFEST. A later synced `Write` calls `logfile_->Sync()` on the new log only (`db_impl.cc:1229-1230`). It does not make the previous log's unsynced records durable.

The history store opens LevelDB with `cache_bytes = 4 MiB` (`history_store.cpp` constructor), so `write_buffer_size = 1 MiB` (`dbwrapper.cpp:143`). Each node record is about 70 bytes of key and value, so any rewrite of more than about 15,000 nodes (around 7,500 leaves) crosses at least one rotation. The marker and pointer are written immediately after the last node chunk. If `imm_`'s compaction has not finished when they land, a power loss in that window leaves:

- `G = gen_new` (durable, in the new log);
- `M<gen_new>` = (count, root) (durable);
- some `n<gen_new>…` node records missing, because they were only in the unsynced, rotated log.

This is exactly the "later synced record exists without the earlier one" pattern of failure mode "Missing sync" (`failure-modes.md:90`), which names "unsynced node batches before a synced marker".

## Attack Scenario and Steps
1. The chain is long enough that a full history rewrite writes more than 1 MiB of node records. A rewrite runs on a fork at count 0, on a failed incremental reorg, on corrupt metadata, or on a non-authentic stored prefix at `Recover`.
2. The rewrite rotates the LevelDB log at least once. The last rotated log's memtable is still being compacted when the synced marker and pointer writes complete.
3. Power is lost (not just a process kill) before that compaction completes.
4. On restart, the `HistoryStore` constructor reads `G = gen_new` and a valid marker. `Load()` reads node keys and finds some missing, so it reports `Corrupt`.

A rarer variant needs an earlier rewrite to the same `gen_new` number that was aborted before its flip (a crash between steps 1 and 3). In that case the "missing" keys may instead hold that earlier attempt's nodes, which were made durable by compaction. `Load()` then returns `Loaded` with a mixed tree.

**Attack Requirements and Assumptions:**
- An environmental fault (power loss or kernel crash) inside a window of tens to hundreds of milliseconds after a large rewrite. No remote attacker control is needed, and a remote attacker cannot force it.
- A process-only crash (SIGKILL) does not lose the page cache, so it does not reproduce the problem. The repository's crash matrix uses SIGKILL (`crash_inject.hpp` header comment) and therefore cannot detect it.

## Impact on Users
No divergent state is served today. `HistoryAccumulator::Recover` (`history_accumulator.hpp:43-75`) rebuilds the archive from the header ancestry. `StoredPrefixMatches` then compares every loaded node, and the count, root and level shape, against that archive. A missing node (`Corrupt`) or a stale node (mixed `Loaded`) fails that comparison and triggers `PersistRewriteFrom(auth)`. Serving uses only the RAM archive, gated on `m_ready`.

The store-level claim "a crash always recovers a complete generation" (`history_store.hpp` header comment) is therefore false. Correctness of the history derived state rests entirely on the caller's full re-authentication. A future optimization that trusts a `Loaded` generation (for example, skipping the full node comparison on start-up for speed) would turn this into silent history divergence.

## Technical Details / Code Analysis
```cpp
// node/src/storage/history_store.cpp:338-375
bool HistoryStore::RewriteLocked(const Levels& levels, uint64_t count, const Word& root) {
  if (!ValidTree(levels, count))
    return false;
  const uint64_t gen_new = m_gen + 1;
  {
    CDBBatch batch(m_impl->db);
    size_t pending = 0;
    for (size_t l = 0; l < levels.size(); ++l)
      for (uint64_t idx = 0; idx < (count >> l); ++idx) {
        batch.Write(KeyNode(gen_new, l, idx), WordBytes(levels[l][static_cast<size_t>(idx)]));
        if (++pending >= 4096) {
          m_impl->db.WriteBatch(batch, false);   // unsynced
          batch.Clear();
          pending = 0;
        }
      }
    if (pending)
      m_impl->db.WriteBatch(batch, false);       // unsynced
  }
  m_impl->db.Write(KeyMarker(gen_new), EncodeMarker(count, root), true);   // synced (new log only)
  if (m_test_stop_before_flip)
    return true;
  m_impl->db.Write(KeyGenPointer(), GenPointerBytes(gen_new), true);      // synced (new log only)
  ...
}
```

`gen_new = m_gen + 1` is reused after an aborted rewrite. GC (`for (g = gen_old; g > 1;) { --g; ... GcGeneration(g); }`) walks only downward from `gen_old - 1`. Leftover `n<gen_new>` records from an aborted attempt are therefore never erased before the next attempt writes over them. That is what makes the mixed-tree variant possible.

`PersistAppend` and `PersistReorg` are not affected. Each is a single synced `WriteBatch`, which LevelDB writes as one log record.

## Reproduction
None (no build tools in this container). To confirm, use a LevelDB `Env` wrapper that, on a simulated power cut, truncates each closed-but-unsynced `*.log` file to its last-synced length and drops unsynced bytes of the current log. LevelDB's upstream `FaultInjectionTestEnv` (`db/fault_injection_test.cc`) does exactly this. Run `PersistRewrite` with more than 16k nodes on a store opened with that Env. Cut power right after `PersistRewrite` returns, before `imm_` compaction finishes; a test hook can block the background thread. Reopen and expect `Load().status == Corrupt`, or `Loaded` with stale nodes if an aborted same-generation attempt was planted first. `HistoryAccumulator::Recover` should still rewrite. That last check confirms the fail-safe path.

## Recommendations
Make the generation's nodes durable before the marker and pointer. Either:
- write the last node chunk with `fSync = true` and add a LevelDB-level barrier (for example, `CompactRange` on the `n<gen_new>` range, or wait until `imm_` is flushed), or
- write the marker and pointer only after a `db->Write(sync=true)` that is guaranteed to cover all prior records. LevelDB does not provide this across rotations, so the simplest robust fix is to sync every node chunk (`WriteBatch(batch, true)`).

Also erase any leftover `n<gen_new>` / `M<gen_new>` records before starting a rewrite, so an aborted attempt cannot leave nodes visible. Correct the header comment and the two run-log arguments that claim a synced write makes earlier records durable.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
