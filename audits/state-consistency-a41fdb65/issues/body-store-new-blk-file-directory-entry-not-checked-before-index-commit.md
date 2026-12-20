# A body in a newly created blk file is reported durable, and committed, before its directory entry is known to be durable

**Severity**: Info
**Impact**: If a directory fsync fails, or the filesystem loses the new blk file's directory entry on power loss, the node commits a tip whose body file can vanish. Startup then refuses to run until the operator resyncs. State does not diverge silently, but the body-before-commit step holds only because of a startup backstop and not because of the write protocol.
**Validation Status**: Plausible
**Location**: `node/src/chainstate/body_store.cpp:78-134` (`BodyStore::WriteBody`), `node/src/chainstate/flatfile.cpp:88-116` (`FlatFileSeq::Flush`, `DirectoryCommit` at line 109), `node/src/bitcoin_shell/util/fs_helpers.cpp:139-148` (`DirectoryCommit`, `void`, drops errors), `node/src/chainstate/block_commit.cpp:235-262` (`BlockCommit::Connect`), `node/src/node/node_context.cpp:2944-2957` (`SubmitBlock` receipt-time body write), backstop `node/src/chainstate/recovery.cpp:23-58` (`RepairBodyStore`) and `node/src/chainstate/body_store.cpp:235-300` (`RepairTail`)
**Found by agent:** sub-property-auditor, batch = security-properties.md#durable-write-ordering-across-stores/per-store-write-protocols/body-before-commit
**Violates security property:** `security-properties.md#durable-write-ordering-across-stores/per-store-write-protocols/body-before-commit` (and the sibling `.../durability-discipline-across-all-writes/durability-primitives-honoured`). This is a verification gap: the step "the body is durable before the index commit" is not fully established by the writer.
**In scope of audit?** Yes. The scope names the durable write order across stores, including block bodies, and the environment adversary (crashes, power loss, IO errors).

## Description

`BodyStore::WriteBody` appends a framed record and checks `fwrite`, `fflush`, `fsync` and `fclose` on the data handle. It then calls `FlatFileSeq::Flush(pos)`, which runs `FileCommit` (checked) and then `DirectoryCommit(m_dir)`. `DirectoryCommit` returns `void`: it ignores a failed `fopen` of the directory and the return value of `fsync`. So `WriteBody` returns a valid position even when the directory entry of a blk file it has just created is not known to be durable.

A new blk file is created on the first write and on every rotation, when `m_cur_offset + framed > m_max_file_size`. `Allocate`/`Open` creates the file with `fopen(..., "wb+")`. The only step that makes the new name durable is the unchecked `DirectoryCommit`.

Both writers use the returned position as proof of durability:
- `BlockCommit::Connect` writes the body, builds the index entry from `body_pos`, applies the coin state, and later commits the index entry together with the tip pointer in one synced LevelDB batch (`CommitConnect`).
- `SubmitBlock` sets `nFile`/`nDataPos`/`BLOCK_HAVE_DATA` on the live index entry. Any later index row written from that entry (the connect commit using the prewritten position, `MarkFailedAtomic`, reconsider) references the position.

This is the body-store sibling of `aggregate-store-write-reports-durable-before-directory-entry-is-committed`. That issue lists the bridge snapshot, producer pointer, follower checkpoint and SPV header file as other `DirectoryCommit` callers, but not the body store. The consequence differs. A lost aggregate is re-derived. A lost committed body cannot be recovered locally, and startup refuses.

## Attack Scenario and Steps

This is an environment fault. No remote attacker is involved.
1. The body store rotates to `blk0000N.dat` (or writes the first body of a fresh datadir).
2. The data fsync succeeds. The directory fsync fails (EIO), or the filesystem does not persist the new entry before power loss. `DirectoryCommit` hides the failure.
3. `WriteBody` returns `(N, 0)`. `BlockCommit::Connect` proceeds to `CommitConnect`, and the tip pointer and index row naming `(N, 0)` become durable.
4. Power is lost. On restart `blk0000N.dat` is missing.
5. The `BodyStore` constructor discovers `blk0000{N-1}` as the highest file. `RepairBodyStore` sees a committed body in file `N > active_file` and returns false. Startup refuses. If `N == 0`, `RepairTail` finds committed positions in a missing file and refuses.

**Attack Requirements and Assumptions:**
- A directory fsync failure, or a filesystem that does not persist the entry of a new file whose data was fsynced, followed by a crash before the entry reaches disk. This is rare on journaling filesystems, but it is exactly the fault class the write protocol is meant to handle.
- No adversary control is needed. A miner cannot trigger it.

## Impact on Users

The node refuses to start until the operator deletes the derived stores and resyncs. Derived state is never served or used in a diverged form, because the startup check (`RepairBodyStore` → `max_committed_file > active_file`, or `RepairTail` with committed positions in an absent file) fails closed. The property is therefore still met through detection. The positive argument for body-before-commit, however, depends on that adjacent startup check and not on the writer. Any future change that lets startup tolerate a missing newest file (for example a "resume at the highest existing file" fallback) would turn this into a committed tip with no body.

## Technical Details / Code Analysis

`node/src/chainstate/body_store.cpp:78-134`:
```cpp
FlatFilePos BodyStore::WriteBody(std::span<const uint8_t> body) {
  ...
  if (m_cur_offset != 0 && static_cast<size_t>(m_cur_offset) + framed > m_max_file_size) {
    if (ScanValidLength(m_seq.FileName(FlatFilePos(m_cur_file + 1, 0))) != 0)
      return FlatFilePos();
    if (!m_seq.Flush(FlatFilePos(m_cur_file, m_cur_offset), true))
      return FlatFilePos();
    m_cur_file++;
    m_cur_offset = 0;
  }
  const FlatFilePos pos(m_cur_file, m_cur_offset);
  bool out_of_space = false;
  m_seq.Allocate(pos, framed, out_of_space);          // creates the new file ("wb+")
  ...
  FILE* f = m_seq.Open(pos);
  ...
  const bool ok = std::fwrite(rec.data(), 1, framed, f) == framed;
  const bool synced = ok && !m_test_fail_sync && std::fflush(f) == 0 && ::fsync(fileno(f)) == 0;
  const bool closed = std::fclose(f) == 0;
  if (!ok || !synced || !closed)
    return FlatFilePos();
  if (!m_seq.Flush(pos))                               // FileCommit + DirectoryCommit
    return FlatFilePos();
  specie::storage::MaybeKill("c1_done");
  m_cur_offset += framed;
  return pos;
}
```

`node/src/chainstate/flatfile.cpp:102-115`:
```cpp
    if (!FileCommit(file)) { ... return false; }
    DirectoryCommit(m_dir);                            // result not available
    if (fclose(file) != 0) { ... return false; }
    return true;
```

`node/src/bitcoin_shell/util/fs_helpers.cpp:139-148`:
```cpp
void DirectoryCommit(const fs::path& dirname)
{
#ifndef WIN32
    FILE* file = fsbridge::fopen(dirname, "r");
    if (file) {
        fsync(fileno(file));                          // return value ignored
        fclose(file);
    }
#endif
}
```

`node/src/chainstate/block_commit.cpp:235-262` (the consumer):
```cpp
  const FlatFilePos body_pos = prewritten_body_pos ? *prewritten_body_pos : m_bodies.WriteBody(body);
  if (body_pos.IsNull())
    return CommitResult::BODY_WRITE_FAIL;
  const std::vector<uint8_t> index_entry = make_index_entry(body_pos);
  ...
    m_db.CommitConnect(block_hash32, index_entry, tip);   // synced batch: index row + tip pointer
```

The backstop, `node/src/chainstate/recovery.cpp` (`RepairBodyStore`):
```cpp
  // A committed body beyond the contiguous append cursor means a middle file is missing;
  // appending could later overwrite committed bodies, so refuse writable operation.
  if (max_committed_file > active_file)
    return false;
```

## Reproduction

None run (no compiler in this container). Suggested test:
1. Build with `-DBUILD_TESTING=ON` (and `SPECIE_CRASH_INJECT` for the crash matrix). Set a small `max_file_size` for the `BodyStore` so the next connect rotates.
2. Use an `LD_PRELOAD` shim that makes `fsync` on a directory fd return `EIO` (or add a seam around `DirectoryCommit` in `FlatFileSeq::Flush`). Connect a block that rotates to a new file and observe `CommitResult::OK`.
3. Simulate entry loss by deleting the new `blk0000N.dat` and restart. Expected (current code): startup refuses through `RepairBodyStore`. With a checked directory commit, the connect would instead return `BODY_WRITE_FAIL` and no tip would reference the file.

## Recommendations

Give `FlatFileSeq::Flush` a checked directory sync, for example a `bool DirectoryCommitChecked(path)` that returns false when `open(dir, O_RDONLY|O_DIRECTORY)` or `fsync` fails, and return false from `Flush` (and so from `WriteBody`) when it fails. Alternatively, sync the directory only when a new blk file was created (first write and rotation), and treat failure as `BODY_WRITE_FAIL`. Fixing `DirectoryCommit` once would also close the aggregate, bridge snapshot, producer pointer, follower checkpoint and SPV header siblings.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
