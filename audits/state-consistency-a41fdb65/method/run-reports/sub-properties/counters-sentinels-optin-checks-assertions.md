# Sub-property Audit Run: counters/epochs, invalid-input sentinels, opt-in checks, runtime checks vs assertions

**Batch**: `security-properties.md` lines 178-179 (children of "State-bearing arithmetic and capacity boundaries") and lines 193-194 (children of "Fail-closed detection runs in the default configuration before use")

Items audited:
- A (Counters and epochs never alias): the argument closes. I enumerated every counter, epoch and sequence id in the node's derived-state code. Each one is a monotone u64 bumped on every mutation of what it guards, or is content-addressed, or its reuse is harmless because every read is bounded by a marker rewritten in the same incarnation. No issue filed.
- B (Invalid-input sentinels never enter state): the argument closes on every live path. One gap: the block-index reload path compares the null-id sentinel against the row key and can insert an unchecked header under `uint256()`. Filed as `block-index-reload-accepts-null-id-sentinel-as-row-key-and-inserts-unchecked-header` (Info, unreachable today).
- C (Opt-in checks are not the only detection): `-checkblockindex` closes. Each of its assertions is either impossible by construction or detected or repaired on the default path. `-checkstatedb` (and the undocumented `SPECIE_CHECKSTATEDB` env var) has a gap, already filed as `coin-state-deep-audit-opt-in-on-clean-start-self-mined-blocks-commit-torn-root`. I did not file a duplicate.
- D (Runtime checks rather than assertions): the argument closes. `-UNDEBUG` is set on every node target. `SPECIE_ENSURE` always aborts. Durable-store corruption is a runtime poison, not an assert. `Assume()` guards no derived-state invariant. Every assert or ensure on a mutation path fires before the durable commit, or inside a window the crash-recovery machinery reconciles.

Items deferred: none.

Items skipped: none.

**Sub-leaves identified**:
- Inside A: `Positional cache coherence`. The coin-state engine's LRU node cache is keyed by positional `NodeId` (height, prefix), which is reused across states by design. It is updated only from committed staging and cleared on reopen. Closes.
- Inside A: `Generation reuse after crash is read-bounded`. A history-store generation number orphaned by a crash before the pointer flip is reused by the next rewrite. This is safe because every node index below the marker's count is rewritten in the current incarnation, and every read is bounded by that count. Closes.
- Inside A: `Journal-position marks are scope-local`. Bridge `Mark`s are journal lengths, which repeat after `Decode` or `revert_to`. They are taken and consumed within one `ApplyBlock`, `ProjectOnto` or `CommitBlock` scope that contains no decode. Closes.
- Inside B: `Persisted-record decoders refuse rather than default`. The tip pointer, pending marker, floor record, anchor-conflict list, history marker and `bridge.dat` all use exact sizes and refuse on mismatch. Zero ids in the floor record encode "absent" and are outside the domain of real ids. Closes.
- Inside B: `Reload-path key binding never accepts the sentinel`. Gap (filed, Info).
- Inside C: `Each CheckBlockIndex assertion has a default-path counterpart`. Closes (mapping below).
- Inside D: `Assertion aborts are crash-equivalent`. Every abort on a mutation path happens while the mutation is RAM-only or buffered (engine staging, `kv_overlay`, bridge journals), or inside a crash window that startup recovery reconciles and re-checks. Closes.

**Context loaded**:
- Process docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (headings and patterns), SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; property paragraph and the two parent subtrees.
- `failure-modes.md`: "Integer and boundary errors" (counter/epoch wrap), "Invalid-input sentinel values enter derived state" (all four leaves), "Fail-closed detection absent, opt-in or late" (all six leaves), "Build-mode dependence" and "Shipped artifact built under a configuration other than the tested one", and "Memoized or cached derived values go stale".
- `spec-statements.md`: `#csm-header-noncanonical-null-id`, `#csm-inv6-cumulative-count` (assert as fail-fast halt; "assertions are on in production"), `#csm-deep-check-memo-stale-window`, the RESTART-RECOVERY in-sync fsck window (line 573), `#code-history-store-generations`, `#code-bridge-snapshot-generation-shortcut`, the candidate-completeness and bypass statements (lines 311, 475), and the coverage I1 memo statement (line 769).
- Prior work, read as research only: `determinism-arithmetic-failclosed-parents.md` (parent composition), `header-accept-candidates-forkchoice-engine-tip.md` (sequence-id tie-break), `durable-ordering-recovery-storage-faults-validity-flags.md` (crash-mid-invalidate), and the titles of all plausible issues.
- Code read directly:
  - `chainstate/bridge_state.{hpp,cpp}`: generation, caches, `RevertTo`, snapshots, `Decode`, `ProjectionScratch`, `ApplyBlock`.
  - `consensus/registry_tree.hpp`: journal, `revert_to`, ensures.
  - `consensus/nullifier_tree.hpp`: ensures.
  - `consensus/bridge_release.hpp`.
  - `storage/history_store.cpp`: open, load, append, reorg, rewrite, GC.
  - `node/node_context.cpp`:
    - aggregate memos and epochs: 4400-4470 and 4570-4670.
    - staged gen: 2340-2400.
    - frontier root cache: 1138-1190.
    - floor raise: 1270-1376.
    - startup: 505-740.
  - `chainstate/aggregate_store.cpp`.
  - `consensus/state_engine.hpp`: LRU, `Store`, `PersistTree::g`, `LdbBackend` kv overlay and poison.
  - `consensus/indexed_engine_inc.hpp`: create, revert, placed apply and revert, consistency checks.
  - `chainstate/chainstate_manager.{hpp,cpp}`:
    - `ActiveTipCandidates`, `AcceptBlockHeader`, `CheckBlockIndex`, `ActivateBestChain` (failed-tip rollback).
    - `InvalidBlockFound`, `InvalidateBlock`, `ReconsiderBlock`, `RecalculateBestHeader`, `SeedCandidatesAfterRecovery`, `ReceivedBlockTransactions`.
  - `chainstate/chain.{h,cpp}`: comparator, `GetBitsProof`, `LastCommonAncestor`.
  - `chainstate/block_manager.cpp`.
  - `chainstate/chain_persistence_graft.cpp`.
  - `chainstate/disk_index_codec.hpp`.
  - `chainstate/block.cpp` and `blake3_pow.cpp`: null-id sentinel.
  - `chainstate/pow.cpp`: `CheckProofOfWork`, ASERT asserts.
  - `anchor/bitcoin_spv.cpp` and `spv_chain.cpp`: work only after `CheckHeaderPoW`.
  - `anchor/esplora_source.cpp`, `rpc_source.cpp`, `anchor_watcher.cpp`, `anchor_sync.cpp`, `anchor_verify.cpp`.
  - `storage/block_db.cpp`: tip, pending, floor and conflict codecs; index and F scans.
  - `chainstate/state_recovery.cpp`.
  - `chainstate/vendor/block_manager_adapter.cpp`.
  - `tx/transaction.cpp` and `tx/release_batch.cpp` asserts.
  - `bitcoin_shell/util/check.h` (`Assume`).
  - root `CMakeLists.txt`, `node/CMakeLists.txt`, `cmake/BitcoinShell.cmake`.
  - `node/init.cpp`: option table.
  - Rust `validity/src/header.rs` (`id`, `target_from_nbits`), `validity/src/mmr.rs` (`work_from_target`), `specie-fold/src/{abi.rs,fold_core.rs,pipeline.rs,fold_cache.rs,sample_cache.rs}`.

## Argument summary

### A — Counters and epochs never alias

**Claim (strongest reading).** Some cache or memo might treat a value as current because a counter, epoch, generation or sequence id matches. For every such cache, equality of the counter must imply that the guarded content is equal. Counters must not wrap, repeat after restart, or be shared between objects in a way that lets a stale value pass. The adversaries are a miner or peer (driving mutations) and the environment (crashes between steps).

**Enumeration.** I searched for `gen|epoch|seq|counter|version|memo|cache` across `node/src` (excluding `bitcoin_shell`), `node/consensus`, and the Rust fold and validity crates, then read each hit.

1. **Bridge state generation** (`bridge_state.hpp:237-263`, `bridge_state.cpp:118-127,186-215,255-330,440-537,762-771`).
   - Values. `m_gen_counter` is a u64 starting at 1. `m_state_gen` takes only `++m_gen_counter`, or a snapshot's own `state_gen` immediately after decoding that snapshot's blob (`RestoreTo` 318-325).
   - Every tree or words mutation bumps the generation:
     - `RegisterChain` → `InvalidateRegistry` (149).
     - `CreditReserve` → `InvalidateRegistry` (156).
     - `apply_releases` success → `InvalidateAll` (752).
     - `RevertTo` when a journal moved (209, 214).
     - `Decode` and `Reset` → `InvalidateAll`.
   - The `m_reg_words[chain_id] = ...` write (599) follows `RegisterChain`'s bump with no encode in between.
   - The release-failure path self-reverts, so the trees end bit-identical to their state at the earlier generation.
   - Snapshots record `m_state_gen` at `SnapshotFor`. The shortcut skips decode iff `it->state_gen == m_state_gen`, and both values come from the same monotone counter, so equal generations mean equal content.
   - `ProjectionScratch` builds a fresh object (counter = 1, no snapshots) and is never moved back into the live state (no assignment to `*m_bridge`). So the scratch counter, which collides with the live counter, never meets a live snapshot.
   - The `state_gen = 0` "always decode" marker is used only by `ReplaceSnapshotForTest` under `SPECIE_TEST_SEAMS`.
   - A u64 cannot wrap.
2. **Bridge journal `Mark`s** (registry and nullifier `checkpoint()` = `journal.size()`).
   - These positions repeat after `revert_to` or after `Decode`, which replaces the trees with empty journals.
   - Marks are taken and consumed within one scope: `ApplyBlock` 582/758, `ProjectOnto` 777/781, and `CommitBlock`'s `BridgeUnwindGuard` (`block_commit.cpp:88-98`). None of these scopes contains a `Decode` or `RestoreTo`.
   - Inside the scope the journal only grows, except for an internal self-revert back to the same mark, after which "unchanged" is true.
   - Holds.
3. **Aggregate-store epochs** (`node_context.hpp:812-821`, `node_context.cpp:4414-4469, 4580-4600, 4624-4663`).
   - Readers. `m_agg_store_epoch` and `m_agg_gap_epoch` are atomic u64. The two memos, `ActiveAggregate` (negative-only) and `CoverageHeight`, are keyed by (active tip hash, store epoch) and take `LOCK(cs_main)`.
   - Writers. There are exactly three store mutation sites: `Write` at 4585 and 4659, and `Erase` at 4630. Each bumps the epoch under `cs_main` before writing (`AggregateStore` has no other mutator, and Read, Has and Size are pure).
   - So no reader can observe a store change without an epoch change. The tip hash pins the walked ancestry, and `kServeWalkLimit` is a compile-time constant.
   - Holds. A side observation is recorded under Out-of-scope.
4. **History-store generation** (`history_store.cpp:99-139, 333-376`).
   - Reuse. `gen_new = m_gen + 1`. A crash after `Write(KeyMarker(gen_new))` but before the `G` flip leaves an orphan generation `g+1`, and the next rewrite reuses that number.
   - Every node in the current incarnation is rewritten:
     - `RewriteLocked` writes every index in `[0, count>>l)` at every level.
     - `PersistAppend` writes every index in `[old>>l, new>>l)`.
     - `PersistReorg` writes `[fork>>l, new>>l)`.
     - So each index below the marker count was written by the current incarnation.
   - Every read is bounded by the marker:
     - `Load` reads only below the marker's count.
     - The prefix-peak reads in append and reorg are below `expect_count`/`fork_count`.
     - There are no other `KeyNode` reads.
   - Orphan nodes above count are a storage leak, not state.
   - A pointer of 0 or a corrupt pointer sets `m_corrupt`, and the next rewrite writes generation 1 over possible old generation-1 debris. The same argument covers it.
   - Holds.
5. **Block sequence ids** (`chainstate_manager.hpp:62-89`, `chain.h:28-29,97,237-248`).
   - An `int32_t m_next_sequence_id` stamps a candidate once, on its first `Add`. Growth is bounded by block-index entries with bodies, all of which carry real PoW, so it cannot practically wrap.
   - Ids restart at 2 after a restart, and no entry ever receives `SEQ_ID_BEST_CHAIN_FROM_DISK`. Sequence ids are not a cache key. They only order equal-work candidates, and stickiness (`TrySwitchToNewTip` refuses `<=`) keeps the reloaded tip.
   - Reassignment at restart in hash order is a tie-break question, already recorded in `header-accept-candidates-forkchoice-engine-tip.md`, so it is not re-raised here.
6. **Producer `Cov()` memo** (`node_producer_env.hpp:54-77`). It is keyed by (tip, gap epoch), and the gap epoch is bumped on erase. It only drives producer scheduling, not derived state.
7. **`m_staged_gen`** (`node_context.cpp:2174-2400, 2672, 2687`). This is miner staging bookkeeping: it decides whether to keep staged releases after a condemned self-mined block. It is u64 and never reset. It is not derived chain state.
8. **`m_agg_fr_episode` / peer `m_agg_pull_epoch`** (`node_context.cpp:4170-4200`). These are relay-round accounting (failed-round counters) and touch no derived state.
9. **Coin-state LRU** (`state_engine.hpp:536-660`).
   - Keys are positional `NodeId`s, with no counter. `get` consults staging first and caches only backend reads.
   - `commit` writes through to the cache after `bcommit` succeeds. `reopen` clears the cache. Discarded staging never reaches the cache.
   - The kv auxiliary maps go through `kv_overlay`/`kv_ops`, committed with the batch (`state_engine.hpp:281-299`).
   - Holds.
10. **Frontier root cache** (`node_context.cpp:1138-1186`). It is keyed by the target block hash, which determines H and the whole ancestry, so it is content-addressed. Holds.
11. **Pointer-keyed sets** (`m_agg_verified_ancestors`, `m_coverage_latched`, ...). `CBlockIndex` entries are never erased after startup (the only `m_chainstate` construction is `node_context.cpp:549`), so pointers are never reused. Holds.
12. **Rust fold library.** The only atomics are test-local counters (`fold_cache.rs:517`, `sample_cache.rs:265-271`, both under `#[cfg(test)]`) and a server concurrency count. There are no chain-state epochs.

Failure-mode cross-check:
- "Counter or epoch wrap" is ruled out: every counter is u64 except the int32 sequence id, which is bounded by PoW.
- "Memoized ... generation counter not invalidated by some mutation path" is ruled out by the exhaustive mutator enumeration in items 1 and 3.
- "Generation flip unsafe / GC of a referenced generation": GC starts at `gen_old - 1` and leaves the just-retired generation in place. It never touches the active generation.

What would confirm: a unit test that drives `RewriteLocked` with `SetStopBeforeFlipForTest(true)` at count C1, restarts, rewrites at C2 < C1, appends up to C1+k, and checks that `Load` returns the replay levels. A second test: for a bridge snapshot taken at generation g, apply one failing release block and one successful registration, then `RestoreTo` and assert the decode counter incremented.

### B — Invalid-input sentinels never enter state

**Claim.** Every function that encodes failure as a value has its result rejected before that result is summed into work, stored, used as a map key or anchor, or compared as a valid value. The failure-as-value functions are: `GetBitsProof` / `GetBlockProof` → 0, `CBlockHeader::GetHash` → `uint256()`, SPV `GetBlockProof` → 0, Rust `Header::id` → `[0;32]`, Rust `work_from_target(0)` → 0, IMT `UINT64_MAX`, empty or default decodes, and failed numeric parses → 0. "Rejected where produced" is read as "rejected before any state-bearing use", because the producers are deliberately total functions.

1. **Zero work.**
   - Node block index. `nChainWork` is computed only in `AddToBlockIndex` (`block_manager.cpp:47-53`) and never persisted or loaded (the disk row contributes only nStatus, nFile, nDataPos and nTx).
   - On the live path, `AcceptBlockHeader` runs `CheckProofOfWork` before the insert. That check rejects negative, zero, overflowing or above-limit targets (`pow.cpp:145-155`).
   - On the reload path, the header must hash to its row key, which binds `nBits` to a previously accepted header, except in the sentinel case (item 2).
   - Genesis `nBits` comes from chain params.
   - SPV. `AddHeader` runs `CheckHeaderPoW` (rejects zero, negative or overflowing targets) before `chain_work += GetBlockProof` (`spv_chain.cpp:115-126`). The checkpoint is checked the same way (`:40-51`), and the replay path re-adds through `AddHeader`.
   - Other callers:
     - `init.cpp:400` turns zero work into a refusal.
     - `CalculateClaimedHeadersWork`, headerssync and the net_processing anti-DoS thresholds only under-count unverified headers. Those headers are then validated, so the sums never enter state.
     - `GetBlockProofEquivalentTime` divides by the tip's work, which is non-zero for any accepted tip.
   - Rust. `work_from_target(0)` and `target_from_nbits` (`Some(0)` for a zero mantissa) are reached only for headers the node accepted, which have a non-zero target. The cross-language agreement leaf (ticked) covers the edge encodings.
2. **Null id.**
   - Live path: `AcceptBlockHeader` rejects `hash.IsNull()` before lookup, insert or pre-index-reject caching (chainstate_manager.cpp:87-90), as spec `#csm-header-noncanonical-null-id` requires.
   - No writer persists a row or F mark under the null key. Keys always come from `phashBlock` of an accepted entry.
   - **Gap.** The reload paths compare the sentinel with the row key (`chain_persistence_graft.cpp:72`, `:160`) and then call `AddToBlockIndex` with no PoW or canonicity re-check. `ReloadFailedBlocks` also treats a null `hashPrev` as "genesis" without a genesis-hash check (`:162`). So the argument holds only because nothing writes a zero-keyed row. Filed (Info) as `block-index-reload-accepts-null-id-sentinel-as-row-key-and-inserts-unchecked-header`.
   - Rust `Header::id` zero sentinel: the only non-test callers are fixture builders (`pipeline.rs:1241-1247`). The node-reached ABI uses `pow_hash(...).ok_or(5)?` / `?` (`abi.rs:152,409`, `fold_core.rs:68`).
3. **IMT `UINT64_MAX`.** It is checked at every call site: `RegisterChain` (147), the nullifier insert in `apply_releases` (→ `ReplayedNullifier`), and `Decode` (`index_of` == `UINT64_MAX` → refuse, `bridge_state.cpp:527-530`).
4. **Default or empty decodes.**
   - Exact-size refusing decoders: `DeserializeTip` (88 bytes), `ReadPendingConnect` (40), `ReadFinalityFloorRecord` (112, with height ≤ int64 max), `ReadAnchorConflicts` (exact count×104), history `DecodeMarker` (56), `bridge.dat` `Decode` (magic, version, H, leaf ranges, sentinels, trailing bytes, reg-word binding).
   - The floor record uses all-zero ids to mean "absent" (`has_identity`, `has_btc_anchor`). These are outside the domain of real ids: Specie ids are non-null as above, and Bitcoin block hashes carry PoW.
   - A corrupt out-of-range `btc_block_height` reads as 0, which only skips the early return in `UpdateFloorBackingLocked`. The depth check on the hash still decides.
   - `RaiseFinalityFloorLocked`'s `value_or(0)` / `value_or(uint256{})` are unreachable defaults: the only BTC-backed caller has just checked `Depth(btc_block_hash)`.
   - `AggregateStore::Read` returns success with an empty vector for a zero-length file. Coverage counts existence (`Has`). Unverified producer bytes are already filed (`producer-commit-stores-unverified-aggregate-counted-as-coverage`), and startup restore re-verifies.
5. **Failed numeric parse read as zero.**
   - `EsploraSource::GetTipHeight` (`atoll`) and the source-side `FromHex(...).value_or(uint256{})` (esplora, rpc, watcher) are used only by the anchoring sidecar tools (`anchor/tool/*`), whose own state is out of scope.
   - The node's `submitanchor` path recomputes the txid from the raw transaction (`anchor_verify.cpp:49-50,207-221`) and checks Merkle inclusion, so a sentinel txid cannot be anchored.
   - `-btcanchorcheckpointheight` ≤ 0 is refused on value-bearing networks (prior run, re-checked at `init.cpp:387-400`).

Failure-mode cross-check: "zero work summed" closes; "all-zero id keyed or compared" has the reload gap (filed); "failed numeric parse read as zero" closes for the node; "sentinel convention differs across implementations" closes for node-reached paths (C++ rejects null, Rust uses `Option` / error codes on the ABI).

What would confirm the gap: the `chain_persistence_graft_tests` case described in the issue (zero-keyed row with a non-canonical header, then assert there is no null-keyed entry and the best header is unchanged).

### C — Opt-in checks are not the only detection

**Claim.** For every check that runs only under an opt-in flag, an undocumented environment variable, a test build or a compile-time macro, every divergence it would detect is either made impossible on the default path or detected there before the state is relied on.

**Opt-in checks enumerated.** These come from the `init.cpp` option table, `getenv` and macro searches:
- `-checkblockindex` (`ShouldCheckBlockIndex`: default on for regtest only, `chainstate_manager.cpp:241-243`).
- `-checkstatedb` and the env var `SPECIE_CHECKSTATEDB` (`node_context.cpp:526`).
- `STATE_TREE_SELFCHECK`, a compile macro that is never defined and guards an incremental-vs-full root differential in the in-memory `StateTree`.
- The `#ifndef NDEBUG` read-after-write in `VendorBlockManager::WriteBody`. NDEBUG is always undefined, and the adapter is instantiated only by the vendored test oracle.

There is no `-checkmempool`, `-checklevel` or `-checkblocks` option.

**`-checkblockindex` mapping** (assertions at `chainstate_manager.cpp:245-382`):
1. *Single genesis; forward count; `nHeight`; `nChainWork == pprev + proof`; `nTimeMax`; `pskip`.* Impossible by construction. Every insertion, live and reload, goes through `AddToBlockIndex` (genesis through `Initialize`). That function derives height, work, nTimeMax and skip from `pprev`, and none of these fields is loaded from disk or mutated later (the only `nChainWork =` assignments are `block_manager.cpp:49,52`). Entries are never erased. The one caveat is the B gap: a null-id second "genesis" via `ReloadFailedBlocks` would break the single-genesis assertion. It is covered by the filed issue.
2. *No non-genesis block below `VALID_TREE`.* The live path raises `VALID_TREE` at accept (`IdxRaiseTree`, asserted). The reload path takes nStatus from the row, which is always written from an in-memory entry that has `VALID_TREE`. A well-formed but stale nStatus is a lying-storage case. LevelDB checksums cover it, and the default effect is exclusion from `TryAddBlockIndexCandidate`, which is fail-safe. Not filed (see Notes).
3. *Failed-descendant propagation.* This is maintained at every marking site:
   - `InvalidBlockFound` marks all descendants (583-591).
   - `InvalidateBlock` does the same (1117-1124).
   - Header acceptance refuses a failed parent (128-133).
   - The rebuild re-marks children of failed parents (graft 113-116).
   - Reconsider clears the whole descendant set plus the ancestor path. It only removes marks, and every remaining failed block's descendants are still failed.
4. *Best header present, non-failed, and of maximal work among non-failed.* `AcceptBlockHeader` raises it with strict `>`. `RecalculateBestHeader` (a full scan that skips failed blocks) runs on `InvalidBlockFound`, `InvalidateBlock`, `ReconsiderBlock` and after seeding. Those are all the marking and clearing sites except the test-only `TestPersistFailedNoDisconnect`. Holds. The shim's separate copy is already filed (`shim-best-header-stale-after-invalidate-reconsider`).
5. *Active chain contains no failed block.* At runtime, `InvalidateBlock` disconnects until the chain no longer contains the block, and `InvalidBlockFound` only marks blocks that are not connected. Across restart, a crash between the durable F mark and the disconnect leaves a failed tip. The default `ActivateBestChain` rolls back while the tip is failed (`chainstate_manager.cpp:398-421`), or halts at the floor. Because of propagation (item 3), "tip not failed" implies "no active block failed". Detected and repaired on the default path.
6. *Candidates are non-failed with work > 0.* Every marking site removes the block from candidates. Seeding skips failed blocks. Each `AddTipCandidate(pprev)` in a rollback or invalidate loop is followed by that block's own removal, or by a descendant removal pass. Work is ≥ genesis work, which is > 0.
7. *`HAVE_DATA ⇒ nTx > 0`; cumulative count consistent.* The live path sets `nTx = txs+1`. Counts are re-derived on reload. A zero nTx from disk only makes the block non-connectable (fail-safe). `ArrivingCountIsUnsetOrCorrect` is a release-on assert (spec `#csm-inv6-cumulative-count`: a fail-fast halt).
8. *Candidate completeness (stall).* This is a liveness property of the selection parent, and the check is vacuous on live nodes. Already filed: `checkblockindex-stall-check-vacuous-genesis-not-connectable`.
9. *`m_blocks_unlinked` / `m_counted_bodyless_strand` shape.* RAM bookkeeping for body arrival (liveness).

**`-checkstatedb` / `SPECIE_CHECKSTATEDB`.**
- The deep check (`check_consistency_full`: map count, live slot marked empty, map↔tree, leaf count, `deep_audit` node hashes) runs by default only after a ±1 repair. An in-sync start runs only the cheap check (`indexed_engine_inc.hpp:470-481`).
- Default-path counterparts:
  - For peer blocks, root comparison at connect catches a torn subtree that a peer block touches. The pre-condemn self-check then applies, and its memo is already filed as `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn`.
  - For self-mined blocks there is none: projection and connect read the same stored siblings. Already filed as `coin-state-deep-audit-opt-in-on-clean-start-self-mined-blocks-commit-torn-root` (Low).
- The spec documents this window deliberately (`#csm-deep-check-memo-stale-window`, and RESTART-RECOVERY "caught only by `-checkstatedb`"). The audit property says opt-in detection does not count, so the filed issue stands. I referenced it rather than filing a duplicate.
- The env var is undocumented. The same issue covers it, so I mention it here only.

**`STATE_TREE_SELFCHECK`.** This differential compares two root algorithms of the in-memory `StateTree`. The production durable engine's root is compared with the header's `stateRoot` at connect, before commit (ticked leaf). That is the default-path detection for peer blocks. For self-mined blocks, the same residual as `-checkstatedb` applies, covered by the existing issue.

Failure-mode cross-check: "Detection gated off by default" means `-checkstatedb` (filed); "only reported" and "after reliance" are outside this leaf; "exemptions" are covered by the stall-check issue; "inherited invariant checks bypassed": the reload path bypasses the accept-time PoW and canonicity checks (the B gap, filed).

### D — Runtime checks rather than assertions

**Claim.** (i) No invariant guarding derived state is enforced only by a construct that compiles out or is a no-op in the shipped build. (ii) No such construct aborts partway through a multi-store mutation and leaves durable state that restart uses without re-checking.

(i) **Present in release.**
- Root `CMakeLists.txt:50` sets `add_compile_options(-UNDEBUG)`.
- Every node target repeats `-UNDEBUG` in its own options (`node/CMakeLists.txt:37-287`: consensus, storage, tx, sync, mempool, ledger, chainstate sources, node, rpc, net, peerstack, specied, cli). So does `BitcoinShell.cmake:115,220` (LevelDB, bitcoin_shell).
- CMake places per-target `COMPILE_OPTIONS` after `CMAKE_CXX_FLAGS_RELEASE`'s `-DNDEBUG`, so `assert` is live in Release. TARGET.md records the same ("assertions stay on in Release").
- No target defines NDEBUG.
- `SPECIE_ENSURE` has exactly two definitions (`poseidon2_w24.hpp:24-31`, `xmss_w24.hpp:27-34`), and both always `abort()`.
- `Assume()` is a no-op in release (`bitcoin_shell/util/check.h:28-45`, and `ABORT_ON_FAILED_ASSUME` is never defined). Its uses are in the peer and network layer, addrman, headerssync (presync anti-DoS), and `chain.cpp:148-149`. The `chain.cpp` uses inside `LastCommonAncestor` are height equalities that hold by construction: both sides are first brought to the same height, and `pskip` height is a function of height. None guards derived state.
- The only `#ifndef NDEBUG` block (`block_manager_adapter.cpp:40-51`) is always compiled and is not on a production path.
- Durable coin-state corruption is a **runtime** poison or throw, not an assert (`PersistTree::g` durable branch, `state_engine.hpp:684-694`; `LdbBackend::corrupt`/`poison`). Ensures are used only for the in-memory backend.

(ii) **Aborts during mutations are crash-equivalent.**
- Coin-state engine ensures fire before anything is durable. Engine mutations are staged in RAM (`Store::stage`, `kv_overlay`/`kv_ops`) and become durable only at the checkpoint batch. The ensures are:
  - canonicity in `create`/`create_at_placed`;
  - `alloc.pending.empty()`;
  - journal corruption in `revert`;
  - `validate_placed_undo` preflight before `revert_placed_unchecked`.
- An abort during apply or revert therefore equals a crash before C2 or C4. Recovery classifies it as in-sync or ±1 and re-runs the root and journal checks (ticked recovery parents).
- Canonicity inputs are already checked at body decode (ticked leaf), so a peer cannot reach these ensures.
- Bridge IMT ensures (`registry_tree.hpp:119-223`, `nullifier_tree.hpp:81-110`, `bridge_release.hpp:41-53`) act on RAM journals. The `apply_releases` overflow and canonicity ensures run before any insert and after proof verification (`bridge_state.cpp:610-725`). `bridge.dat` is persisted only after C5 and is re-bound or rebuilt at startup.
- Chainstate asserts are either before mutation or bookkeeping-only:
  - `ConnectTip` 757-763 and `DisconnectTip` 833-843 fire before mutation.
  - `AcceptBlockHeader` 140 and 163 fire before or just after a RAM insert.
  - `ReceivedBlockTransactions` 897 and 905 are RAM count bookkeeping after the body write and before any index row.
  - The ASERT asserts in `pow.cpp:36-51` and `consensus_graft.cpp:75-76` sit in header acceptance, and their bounds hold for u32 timestamps.
- Serializer asserts (`SerializeBlockBody`, `ToPlacedReleases`) are in template, assembly and encode paths, before any mutation.

Failure-mode cross-check: "invariants enforced only by assert make behaviour differ between builds" is ruled out, since there is a single build mode with asserts on. "Abort partway through multi-store mutation without restart re-check" is ruled out by the staging argument above. "Shipped artifact built under a different configuration": both Release and test builds pass `-UNDEBUG`, and `SPECIE_TEST_SEAMS` is the separate, ticked leaf.

Residual (already recorded by the parent run, out of scope): `ConnectTip`'s `assert(HasConnectableBody)` (763) makes the graceful FATAL branch right after it dead. This happens before any mutation, so it is a liveness issue.

What would confirm: build with `-DCMAKE_BUILD_TYPE=Release` and check `compile_commands.json` for `-DNDEBUG ... -UNDEBUG` ordering on `chainstate_manager.cpp`, `coin_state.cpp` and `bridge_state.cpp`. Also run `crash_matrix_test` with an injected `SPECIE_ENSURE` failure inside `revert_placed` preflight, and check that restart reaches IN_SYNC or ±1 and re-verifies.

**Issues filed**:
- `block-index-reload-accepts-null-id-sentinel-as-row-key-and-inserts-unchecked-header` (Info).

Existing issues referenced (not re-filed):
- `coin-state-deep-audit-opt-in-on-clean-start-self-mined-blocks-commit-torn-root` (C).
- `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn` (C; detection timing).
- `checkblockindex-stall-check-vacuous-genesis-not-connectable` (C).
- `shim-best-header-stale-after-invalidate-reconsider` (C).
- `producer-commit-stores-unverified-aggregate-counted-as-coverage` (B; empty or unverified aggregate bytes).
- `exception-escaping-connect-disconnect-swallowed-without-fatal-latch` (D-adjacent: runtime exceptions rather than asserts).

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- `ActiveAggregate`'s negative memo and `CoverageHeight`'s memo cache a transient read or `exists` fault (IO error) as "absent" until the tip or store epoch changes. The served "no active aggregate" or lower coverage answer is a liveness or served-availability effect. It cannot be told apart from "absent", which is the same pattern as the filed `served-block-bodies-not-rebound-to-payload-root-and-read-faults-reported-as-absent`. Coverage gating does not use these memos.
- `HistoryStore::RewriteLocked` with a well-formed corrupt pointer `UINT64_MAX` gives `gen_new = 0`, which the next open reads as corrupt. This fails closed.
- `HistoryStore` GC leaves the just-retired generation (the loop starts at `gen_old - 1`). This is a storage leak only.
- The sidecar's `EsploraSource::GetTipHeight` reads a garbage response as height 0 via `atoll`. This is sidecar state.

**Items to add to enumeration lists**:
- **To `security-properties.md`**: under "Invalid-input sentinels never enter state": `Reload paths re-establish the accept-time guards they rely on — a persisted row is admitted only if its key is a non-sentinel id the row's content hashes to, so key binding never stands in for a PoW, canonicity or genesis check when the key is the sentinel value.`
- **To `failure-modes.md`**: under "Invalid-input sentinel values enter derived state": `Integrity binding passes on the sentinel: a "content hashes to key" check uses a hash function that returns a sentinel on invalid content, so a record stored under the sentinel key self-verifies and is inserted without the live path's checks.` Under "Fail-closed detection absent, opt-in or late": `Opt-in check duplicated by an undocumented environment variable (SPECIE_CHECKSTATEDB), so the detection's availability is invisible to operators reading the option table.`
- **To `code-locations.md`**: `node/src/chainstate/chain_persistence_graft.cpp::RebuildBlockTreeFromSubstrate` lines 66-76 and 102-105 and `::ReloadFailedBlocks` lines 153-165 (sentinel compared as key); `node/src/storage/history_store.cpp::RewriteLocked` 333-376 (generation reuse after crash); `node/consensus/state_engine.hpp::Store` 580-660 and `PersistTree::g` 684-694 (cache coherence; runtime poison vs ensure); `node/src/chainstate/chainstate_manager.hpp::ActiveTipCandidates::Add` 62-89 (sequence-id stamping).
- **To `spec-statements.md`**: the `CBlockHeader::GetHash` comment at `node/src/chainstate/block.cpp:35-36` ("Use the id only to look up, never to insert, count or rate-limit, before CheckBlockHeader passes") as the code-level contract that the reload path breaks.

**Missing from targets**: none for this batch. A Release `compile_commands.json` would settle the flag-ordering point for D empirically, but it needs a build, which this container cannot do.

**Notes**:
- Batch coherence: A and B share the "value equality stands in for identity" mechanism, and C and D share the "detection present in the default build" mechanism. All four were argued with reading done in this run.
- Item 2 of the `-checkblockindex` mapping: reload trusts the validity bits (nStatus) of each row, bound only by LevelDB checksums, while the header fields are bound by the PoW hash key. The parent "Block index validity flags" is ticked. If the coordinator wants this closed independently, a narrow dispatch is "validity bits in persisted index rows are authenticated, or re-derived, on reload".
- No new consequence of the pending recursion-profile fixtures (23/59/62) was relevant here.

**Ambiguities / uncertainties**:
- The B claim's wording "rejected where they are produced" would, read literally, condemn the deliberately total `GetHash` and `GetBitsProof`. I read it as "rejected before any state-bearing use", which matches the code's own contract comment and spec `#csm-header-noncanonical-null-id`.
- For C, the spec itself accepts the in-sync `-checkstatedb` window as a design trade-off (CSM §3, RESTART-RECOVERY §6a). The audit's property paragraph rejects opt-in-only detection. The filed Low issue stands, and the user should decide whether the property or the spec governs.
