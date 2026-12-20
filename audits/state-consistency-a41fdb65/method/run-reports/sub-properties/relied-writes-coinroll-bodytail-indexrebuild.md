# Sub-property Audit Run: relied-upon writes, coin-state roll, body torn-tail repair, block-index rebuild

**Batch**: `security-properties.md#durable-write-ordering-across-stores/durability-discipline-across-all-writes/relied-upon-writes-not-silently-dropped` + `security-properties.md#startup-recovery-restores-a-replay-equivalent-state-or-fails-closed/per-store-reconciliation-at-startup/{coin-state-roll-to-committed-tip, body-store-torn-tail-repair, block-index-rebuild}`

Items audited:
- A (Relied-upon writes not silently dropped): the argument closes for every write a restart or later step relies on, except the gaps already filed. Those are the SPV-header persist and the anchor-conflict persist (log-only, RAM ahead of disk) and the genesis checkpoint (return value ignored). Every other write either halts or latches fatal on failure, or a re-check at restart (binding or root probe) withdraws the reliance. No new issue.
- B (Coin-state roll to committed tip): the argument closes. In-sync is decided by root, behind by the parent header root, ahead by a marker at `P.height+1`. Each roll is one step and is verified against `P.root`, which is later bound to the tip row's `stateRoot`. Anything else is LAST_RESORT, which refuses startup. Residual gaps are existing issues (root before marker; marker cleared on the fall-through LAST_RESORT; deep check skipped when an interrupted repair is re-run). No new issue.
- C (Body store torn-tail repair): the argument closes. `RepairTail` truncates only past the leading intact run, refuses if any committed record ends beyond that run, and fsyncs both the file and the directory. Every body read goes through `BodyStore::ReadBody`, which checks magic, the length bound and the SHA-256. No new issue. The new-blk-file directory entry is an existing issue.
- D (Block index rebuild): the argument closes for the main chain, the tip check and the incomplete-scan refusal, and for descendant failure along the loaded tree. Gap filed (Info): mis-keyed rows are skipped silently along with their subtree, and undecodable rows are refused only because `RepairBodyStore` ran earlier. Unreachable rows (parent never persisted) are covered by an existing issue.

Items deferred: none.

Items skipped: none.

**Sub-leaves identified**:
- Inside A: *Write-before-RAM or halt on the consensus path* (body, journal, marker, checkpoint, tip batch, failed mark, reconsider row) — closes.
- Inside A: *Log-only writes whose record is re-validated at restart* (bridge.dat, checkpoint-raised floor, producer pointer, follower checkpoint, aggregate files, tx locations) — closes for chain-derived state. The tx-location case is an existing issue.
- Inside A: *Log-only writes of recorded external inputs* (SPV headers, anchor-conflict latches) — gap, existing issues.
- Inside B: *Coin-state durable writes happen only at Checkpoint* — closes. `LdbBackend` stages every node and aux write in an in-memory overlay. `bcommit` writes one `WriteBatch` with `sync=true`. `Checkpoint()` is called only by `BlockCommit::Connect`/`Disconnect`, by recovery and by the genesis bootstrap. Projection and template applies can never make a partial state durable.
- Inside B: *Marker identity* — closes by protocol. The marker is written only after the root check, for a block whose parent is the DB tip, and erased in the same batch as `CommitConnect`. A height match therefore implies the marker names a child of P.
- Inside C: *Every body reader goes through ReadBody* — closes (`ReadRawBlock` shim, `VendorBlockManager::ReadBody`, `GetBlockBody`, admission, startup tip read).
- Inside D: *Undecodable/mis-keyed rows refuse rather than drop* — gap (filed).
- Inside D (grandchildren argued, unlabeled): validity levels (closes), ancestor links (closes), side-branch rows (gap is the existing issue; see Ambiguities).

**Context loaded**:
- Specs: `node/specs/RESTART-RECOVERY.md`, `DURABLE-WRITE-ORDERING.md`; spec-statements `#csm-6a-*` (case1 orphan body, case2 ahead, case3 behind, fail-closed outside ±1, idempotent), the CSM §6 failed-mark restore statement (spec-statements.md:529), and the RESTART-RECOVERY rows (spec-statements.md:97-117).
- Code:
  - `chainstate/state_recovery.cpp`, `recovery.cpp`, `body_store.{hpp,cpp}`, `flatfile.cpp` (`Allocate`, `Flush`), `chain_persistence_graft.cpp`, `block_manager.cpp`, `chain.h` (status bits), `disk_index_codec.hpp`;
  - `block_commit.cpp` (`Connect`, `Disconnect`, mark helpers);
  - `coin_state_commit_sink_graft.cpp` (`make_entry`, `OnInvalidBlock`, `OnReconsiderBlock`, `PersistBridgeBestEffort`, `RecoverCoinState`);
  - `chainstate_manager.cpp` (`AcceptBlockHeader`, `InvalidBlockFound`, `SeedCandidatesAfterRecovery`, `ConnectTip`, `DisconnectTip`, `ReceivedBlockTransactions`, `InvalidateBlock`, `ReconsiderBlock`);
  - `storage/block_db.cpp` (key bands, `CommitConnect`, `CommitTip`, `ReadAllIndexEntries`, marker, failed marks);
  - `consensus/state_engine.hpp` `LdbBackend` (overlay, `bcommit`, `bopen`); `ledger/coin_state.cpp` (`Checkpoint`, `Reopen`);
  - `node/node_context.cpp` (`Startup` 416-800, `SubmitBlock` body write, `RebuildBridgeTo` persist, `RaiseFinalityFloorLocked`, `RecordAnchorConflict`, `ClearAnchorConflict…`, `SubmitBtcHeaders` persist, aggregate store writes, `PersistTxLocations`); `node/producer_pointer.hpp`; `node/frontier_state.hpp`.
- Failure modes: failure-modes.md lines 86, 89-103 (durability primitives, cross-store order, marker identity, log-only writes), 105-130 (recovery position, corrupt-as-absent, block index reload subtree), 310 (scan stops at first bad record).
- Prior runs (research): `startup-reconcile-recovery-discipline-fault-poisoning-verdicts.md`, plus log-only entries in `durable-write-linearization-…` and `validity-durability-aux-writes-…`. The relevant existing issues were read.

## Argument summary

### A — Relied-upon writes not silently dropped

Claim (strongest reading): for every durable write W, if a later runtime step or the restart path treats W's record as current, then a failure of W either aborts before RAM moves, or halts/latches fatal, or is backed by a restart check that detects the stale record and re-derives it. A failure that is only logged, with RAM moved ahead and the stale record used unchecked, is a violation.

Enumeration (every durable writer found by grepping the BlockDB, BodyStore, CoinState, bridge, aggregate, pointer and follower APIs):

| Write | Failure handling | Reliance and why it is safe |
|---|---|---|
| `BodyStore::WriteBody` in `BlockCommit::Connect` | null pos → `BODY_WRITE_FAIL` → `ENGINE_POISONED` → FATAL | before any RAM or index move |
| `WriteBody` in `SubmitBlock` (2944-2957) | null → `EmitFatalError`, return SYSTEM_ERROR before HAVE_DATA is set | HAVE_DATA is set only after the fsync succeeds |
| `WriteJournal`, `WritePendingConnect`, `CommitConnect` (synced) | throw → `DB_WRITE_FAIL` → poisoned → fatal | the coin-state checkpoint may lead the tip (existing issue `db-write-fail-after-coin-checkpoint-…`); restart recovery then handles ahead-by-one |
| `CoinState::Checkpoint` in Connect/Disconnect | non-OK → `COINSTATE_ERR` → fatal | — |
| `Checkpoint` in genesis bootstrap (node_context.cpp:638) | **ignored** | existing issue `genesis-bootstrap-ignores-coin-state-checkpoint-failure` |
| `CommitTip` (Disconnect) | throw → `DB_WRITE_FAIL` → fatal | restart sees behind-by-one |
| `MarkFailedAtomic` (`OnInvalidBlock`) | throw → `EmitFatalError`, false → `LatchFatalError` (InvalidateBlock persists **before** any disconnect; InvalidBlockFound marks RAM first, then latches) | RAM may be ahead only while halting |
| `WriteIndexSync` + `RemoveFailedMark` (reconsider) | throw → fatal + `LatchFatalError` | if the second write is lost, reload uses the row (`DURABLE-WRITE-ORDERING`) |
| `WriteFinalityFloorRecord` (`RaiseFinalityFloorLocked`) | persist first; on failure return StorageError, RAM unchanged | closes |
| `WriteFinalityFloor(floor0)` startup checkpoint raise | log-only | re-derived from chain params every start (deterministic); bare-record issue already filed |
| `BridgeState::Persist` after connect/disconnect, after rebuild | log-only | startup binds (height, hash, `BridgeRoot`, reg-word completeness) to the tip and rebuilds otherwise |
| `WriteBtcSpvHeaders` | log-only, RAM ahead | **existing issue** `spv-header-persist-failure-only-logged-…` |
| `WriteAnchorConflicts` (record) | log-only, RAM ahead | **existing issue** `anchor-conflict-latch-held-in-ram-when-persist-fails-…` |
| `WriteAnchorConflicts` (clear) | disk-first, RAM unchanged on failure | closes |
| `AggregateStore::Write` (accept path) | failure → do not adopt, `AGG_STORAGE_ERROR` | restart walk re-verifies; directory-entry issue already filed |
| `AggregateStore::Erase` of a provably bad aggregate | result ignored | restart re-verifies and does not adopt the bad aggregate |
| `WriteTxLocations`/`Erase…` | log-only, unsynced | existing issue `tx-location-index-first-write-wins-…` |
| `WriteProducerPointer` | silent | the pointer may only lag; a root probe at load wipes and rebuilds |
| Frontier `Checkpoint` | → `Health::Stalled`, serves nothing | closes |
| `ClearPendingConnect` (recovery) | throws out of `Startup` → InitError | closes |
| `RepairTail` truncate/fsync | `ok=false` → refuse | closes |

Conclusion: A closes apart from three existing issues. No new log-only relied-upon write was found.

What would confirm the remaining open item: inject `WriteBtcSpvHeaders`/`WriteAnchorConflicts` failure (BlockDB `m_test_fail_writes` does not cover these: they return bool and swallow), restart, and compare.

### B — Coin-state roll to committed tip

Claim: given durable `(P, coin store, marker, journals)` after any crash, `RecoverCoinState` yields either a coin state equal to the replay state at P or LAST_RESORT, which refuses startup. Only the ±1 cases are repaired, each with a single journal step whose result is checked against `P.root`.

1. **Possible durable states.** `BlockCommit::Connect` order: body → journal (sync) → marker (sync) → `Checkpoint` (one synced LevelDB batch, `LdbBackend::bcommit`) → `CommitConnect` (index + tip + marker erase, one synced batch). Disconnect: `Checkpoint` → `CommitTip`. All coin-store mutations are staged in `kv_overlay`/staging until `bcommit`. `Checkpoint()` is called only by these paths, recovery and genesis, so no other path makes a coin state durable. Reachable `(coin, P)` pairs are therefore `(P, P)`, `(child-of-P named by marker, P)` and `(parent(P), P)`.
2. **In sync** (state_recovery.cpp:83-86): `Re == P.root`. This also covers ahead or behind by a root-preserving block. An empty pre-maturity block changes neither the tree nor the allocator (deferred frees are promoted within the block that freed them), so the states are identical. The non-empty case that undoes a prior block is the existing Info issue.
3. **Deep check before replay** (88-97): catches a torn checkpoint, so it goes to LAST_RESORT and does not abort.
4. **Behind** (99-111): `P.height > 0`; P's header row and its parent's row are read by hash; `Re == parent.stateRoot` → `ApplyPlacedRecordForward(journal(P.height, P.hash))`. The forward replay regenerates the allocator journal and checks equality. Result root `== P.root`, then `Checkpoint`.
5. **Ahead** (113-121): the marker is read (40-byte value, else treated as absent → LAST_RESORT). `pc_height == P.height+1` → `RevertPlaced(journal(pc))`, result `== P.root`, `Checkpoint`. Identity holds by protocol (sub-leaf above).
6. **Outside** (123-124): LAST_RESORT, which `Startup` refuses (504-509 before; 516-521).
7. **Anchoring.** `P.root` is the root the tip batch committed. `RebuildBlockTreeFromSubstrate` later requires the tip row's `stateRoot == P.root` and height `== P.height` (graft 126-132), so the recovered root is tied to the header committed for the tip hash. After REPAIRED_*, `Startup` runs a deep `CheckConsistency` (523-547).

Gaps: all existing.
- `coin-state-recovery-classifies-behind-by-root-before-consulting-marker` (Info, fail-closed). This is the grandchild "position identified by block identity": the code identifies position by root, but every misidentification ends in LAST_RESORT or in an exact state.
- `interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check`.
- `last-resort-recovery-clears-pending-connect-marker`.

Confirming tests: `crash_matrix_test` points c2_journal, c2_done, engine_commit_pre/post, c5_pre/post, d4_pre/post and the `RunDoubleFault*` cases. A new case would kill at `c5_pre` after an empty pre-maturity block and assert IN_SYNC plus a deep-check Ok.

### C — Body store torn-tail repair

Claim: after a crash, startup removes only bytes past the last intact record of the active file that no committed row references, never alters a committed body, and every later read of a committed body verifies framing and checksum.

1. **Committed set.** `RepairBodyStore` (recovery.cpp:23-56) scans every `b` row. It refuses on an incomplete scan or an undecodable row, and collects `nDataPos` for every row with `BLOCK_HAVE_DATA` in the active file. If any committed row names a file beyond the active one (a missing middle or newest file), it refuses. Rows are the only durable references to bodies (`CommitConnect`, `MarkFailedAtomic`, `WriteIndexSync`). Side-branch bodies are unreferenced and therefore inert by design (CSM §6a case 1).
2. **Active-file discovery** (ctor 56-75): the first gap ends discovery. A stat error sets `FailedOpen` → refuse (422-430).
3. **RepairTail** (235-363):
   - `valid` is the leading run of records with magic, an in-bounds length and a matching SHA-256 (`ScanValidLength`, with I/O errors flagged → refuse).
   - Each committed position must show magic and an end within the file size, else refuse.
   - If `valid < max committed end`, refuse. So every committed record lies inside the intact prefix, which is never truncated.
   - Truncation happens only when the byte at `valid` begins a magic header, or fewer than 8 bytes remain. Otherwise (preallocated zeros, header lost) nothing is cut and `m_cur_offset = valid` makes the next write overwrite the gap.
   - `ftruncate`, file `fsync` and directory `fsync` are all checked.
4. **Torn records can only be last.** Writes are sequential; each is `fsync`ed before `m_cur_offset` advances. Any write failure halts the node (Connect → BODY_WRITE_FAIL → fatal; SubmitBlock → fatal). A non-crash failure therefore never leaves an interior hole followed by newer records. Rotation finalizes (truncates) the previous file before moving on, and refuses a non-fresh rotation target.
5. **Reads.** `ReadBody` (138-163) checks magic, rejects lengths `> MAX_PAYLOAD_BYTES`, and verifies the SHA-256. Every reader goes through it: the shim `ReadRawBlock`/`ReadBlock`, `VendorBlockManager::ReadBody`, node_context 167/651/3173/3961.

Failure-mode cross-check:
- Scan stops at the first bad record (FM 310): yes, but a stop below a committed end refuses, so it never treats committed data as absent.
- Body position reused after rotation: refused by the fresh-target check.
- Content hash proves self-integrity but not identity: outside C's claim (existing issue `served-block-bodies-not-rebound-…`).

Hint noted, not filed: if pages are reordered on power loss, a torn tail whose header page was lost but whose (peer-chosen) payload pages persisted is not truncated. A later shorter record can then end exactly where an embedded, well-framed fake record begins, so the intact run swallows it. It is unreferenced and inert (no row points to it), so there is no consequence.

Confirming tests: `body_store_tests` (torn tail, committed-position refusal), `crash_matrix_test` `c1_mid`.

### D — Block index rebuild

Claim: at startup, the RAM block index equals the set of persisted rows reachable from genesis, each with its persisted status, file, position and tx count. Every descendant of a persisted failed row is failed. Skip pointers, height and chain work are recomputed. Startup refuses if the scan is incomplete, the tip is missing or inconsistent, or rows cannot be trusted.

1. **Scan completeness** (graft 56-62; block_db 293-325): iterator `GetKey`/`GetValue`/`HasError` → `complete=false` → refuse. Keys are CompactSize-length-prefixed, so the 33-byte `b` band is contiguous and the `break` on the first non-`b`/33 key ends the band exactly (`F` sorts before it; `j`/`S`/`t` keys are longer).
2. **Row binding** (64-76): decode with a trailing-byte check, then `GetHash()` (which includes `hashPrevBlock`) must equal the key. The parent link is therefore authenticated by the key. **Gap:** both failures `continue` rather than refuse. Undecodable rows are refused only because `RepairBodyStore` ran earlier; mis-keyed rows are not refused at all. **Filed (Info).**
3. **Tree walk** (78-124): genesis via `BlockManager::Initialize` → `AddToBlockIndex`, with genesis status set from its row. DFS pushes a child only after inserting it, so every `AddToBlockIndex` finds `pprev`, and `nHeight`, `nChainWork = pprev + GetBlockProof`, `nTimeMax` and `BuildSkip()` are computed for every entry (block_manager.cpp:33-57). This is the ancestor-links grandchild, and it closes. Fork choice (`SeedCandidatesAfterRecovery`, activation) runs only after the rebuild returns.
4. **Failure re-derivation** (97, 114-115): a child of a `BLOCK_FAILED_VALID` parent gets `BLOCK_FAILED_VALID` before it is pushed, so propagation is transitive. `BLOCK_FAILED_CHILD` is never set anywhere in Specie, so testing only `FAILED_VALID` is complete. RAM `InvalidBlockFound`/`InvalidateBlock` mark descendants with `FAILED_VALID` as well, so RAM and reload agree. `ReloadFailedBlocks` cannot add any row: a row whose parent is loaded was already reached by the walk, and it re-applies the same decode and key checks. It is dead code, so "fallback-loaded rows" form an empty set.
5. **Validity levels** (grandchild): `make_entry` writes `BLOCK_VALID_SCRIPTS|HAVE_DATA` into the commit batch, and `ConnectTip` raises RAM to SCRIPTS (`IdxRaiseFullyValid`) only after COMMITTED. `OnInvalidBlock`/`OnReconsiderBlock` encode the live RAM entry. Disconnect does not touch rows. Reload copies `nStatus` verbatim. No row is ever written with a level the block has not earned in RAM, and none is lowered. Closes.
6. **Tip** (126-133): the tip hash must be loaded, `nHeight == P.height` and `stateRoot == P.root`, else refuse. Startup then re-reads the tip body with a framing and checksum check (650-659). A FAILED tip (crash after `MarkFailedAtomic`, before the disconnect) is rolled back by startup activation (prior run; `node_context_tests::a_crash_after_the_durable_invalidate_mark…`).
7. **Rows that do not exist.** Headers and receipt-time bodies of unconnected blocks never get a row (spec §6a case 1 says this is by design). Consequence: a failed or invalidated row whose parent has no row is unreachable and skipped (existing issue `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`).

Confirming tests: `chain_persistence_graft_tests` plus the two cases in the filed issue (a mis-keyed off-main row; a direct rebuild call with an undecodable row). `ci/chainindex_fuzz.sh` would cover structure.

## Issues filed
- `/workspace/audits/state-consistency/issues/plausible/block-index-rebuild-silently-skips-mis-keyed-rows-and-relies-on-body-repair-to-refuse-undecodable-ones.md` (Info) — D

## Existing issues re-encountered (not re-filed)
- A: `spv-header-persist-failure-only-logged-ram-chain-ahead-of-durable-record`, `anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart`, `genesis-bootstrap-ignores-coin-state-checkpoint-failure`, `tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx`, `aggregate-store-write-reports-durable-before-directory-entry-is-committed`, `startup-checkpoint-floor-raise-persists-bare-record-dropping-backing-metadata-ram-keeps`.
- B: `coin-state-recovery-classifies-behind-by-root-before-consulting-marker`, `interrupted-recovery-repair-reruns-in-sync-and-skips-post-repair-deep-check`, `last-resort-recovery-clears-pending-connect-marker`, `db-write-fail-after-coin-checkpoint-reopens-coin-state-ahead-of-tip-served-before-halt`.
- C: `body-store-new-blk-file-directory-entry-not-checked-before-index-commit`, `served-block-bodies-not-rebound-to-payload-root-and-read-faults-reported-as-absent`.
- D: `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`, `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it`.

## Unanchored findings
- None.

## Out-of-batch / out-of-scope observations
- `SeedCandidatesAfterRecovery` adds every non-failed leaf as a candidate with no `HAVE_DATA`/body check. Header-only rows can exist after a reconsider, because `OnReconsiderBlock` writes rows for RAM-failed header-only descendants. Candidate pruning in the vendored `FindMostWorkChain` (`fMissingData`) likely filters them, and `ConnectTip` asserts on a body. That is liveness at worst and belongs to "RAM-only state reconstructed"; not pursued.
- The `BodyStore` constructor ignores `ScanValidLength`'s `io_error`, but `RepairTail` re-scans with it checked before any write, so there is no impact.
- `ReloadFailedBlocks` is dead code (see D.4); its incomplete-scan warning is unreachable defence.

## Items to add to enumeration lists
- **To `failure-modes.md`**: "Restart loader refusal delegated to an adjacent pass: a loader skips rows it cannot trust (undecodable, mis-keyed) and the fail-closed outcome holds only because an earlier, separately-scanning function happens to refuse the same rows (or a subset), so reordering or relaxing that pass silently drops rows."
- **To `security-properties.md`**: under "Block index rebuild", consider the child "Untrusted rows refuse startup — every undecodable or mis-keyed persisted index row refuses startup within the rebuild itself, rather than being skipped with its subtree."
- **To `code-locations.md`**: `node/src/chainstate/block_manager.cpp` `AddToBlockIndex` (ancestor-link and work rebuild for loaded entries); `consensus/state_engine.hpp` `LdbBackend::bcommit`/`kv_overlay` (the coin store is durable only at Checkpoint); `node/src/chainstate/flatfile.cpp` `Allocate`/`Flush` (preallocation and finalize truncation that `RepairTail` reasons about).
- **To `spec-statements.md`**: the code comment in `chain_persistence_graft.cpp:59-60` ("A truncated index scan could silently drop off-main entries the tip check never covers, so an incomplete enumeration refuses startup"); the body_store.hpp header comment on zero-filled preallocation and hash-based torn detection.

## Missing from targets
- None needed.

## Ambiguities / uncertainties
- The grandchild "Side-branch and unconnected block rows" says such rows are persisted "so they survive restart". CSM §6a case 1 says the opposite by design: receipt-time fork bodies are unreferenced and inert, with no row. I read D as "faithful to persisted rows". The missing rows are design, and their one state-consistency consequence (lost failed marks) is the existing operator-invalidation issue. The enumerator may want to reword that grandchild to match the spec.
- A depends on the reading of "reliance". I treated a store that restart re-validates against the chain (bridge.dat, pointers, aggregates) as one whose reliance has been withdrawn, even though its persist failure is only logged.
- The mis-keyed-row trigger needs a checksum-preserving corruption or a software bug. LevelDB block CRCs make random rot surface as an iterator error, which refuses correctly. Severity Info reflects that.
