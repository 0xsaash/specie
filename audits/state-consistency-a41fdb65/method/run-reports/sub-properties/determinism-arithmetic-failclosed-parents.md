# Sub-property Audit Run: determinism, arithmetic boundaries, fail-closed default-config detection (parents)

**Batch**: `security-properties.md#determinism-and-replay-equivalence`, `#state-bearing-arithmetic-and-capacity-boundaries`, `#fail-closed-detection-default-config` (three internal nodes, each argued across its subtree)

Constraint: static reading only. There are no compilers, cargo, cmake or Lean in this container. Each residual risk below names the test that would settle it. I used the two earlier run logs on A and B (`determinism-testpaths-arithmetic-encodings.md`, `determinism-arithmetic-encodings-checked-object.md`) as research. I re-read the code behind every step this argument depends on, and argued here the parts those logs left open: A.2 off-root bridge state; B.1, B.4 and B.5; all of C.

**Items audited**:
- A (Determinism and replay equivalence of derived state): the argument closes. The open child from earlier runs, path independence of off-root bridge state, closes: registration words are bound to the registered chain id by `RegParamsChainId` on every decode path, the nullifier key index is rebuilt from leaves, root caches and the generation are reset on every load, and the snapshot shortcut is sound. No consensus-derived store depends on a serving, cache or pruning option (there is no pruning). Ticked children and existing issues are cited.
- B (State-bearing arithmetic and capacity boundaries): the argument closes. I completed the B.1 sweep: every height, lag and count subtraction on a state path is signed or guarded. B.4: the history-store generation, aggregate-store epoch, producer coverage memo and bridge generation either cannot alias or alias harmlessly. B.5: the C++ null id is rejected before any key, insert or PoW use, and the Rust `Header::id()` zero sentinel has no node-reached caller.
- C (Fail-closed detection runs in the default configuration before use): gaps filed as `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn` (Low) and `coin-state-deep-audit-opt-in-on-clean-start-self-mined-blocks-commit-torn-root` (Low). The assertion policy (C.2) and the ordering of startup detection before reliance (C.3, except the memo) close.

**Items deferred**:
- None of the three labels. Within C.1, I did not re-derive each `-checkblockindex` assertion's invariant from scratch. I argued that each maps onto the ticked selection, validity-flag and shell parents. If the coordinator wants C.1 closed independently, re-dispatch "C.1 restricted to the CheckBlockIndex sweep (`chainstate_manager.cpp:244-382`): for each assertion, name the default-path mechanism that keeps it true across `ReloadFailedBlocks`, `SeedCandidatesAfterRecovery`, invalidate/reconsider and failed connect".

**Items skipped with reason**:
- None.

**Sub-leaves identified**:
- Inside A: `Registration words are a deterministic function of the registered chain ids (preimage binding checked on every decode, completeness checked on bridge.dat load and maintained by apply/revert)`. Closes.
- Inside A: `Snapshot keyed by block hash holds the pre-block state, which is a function of the parent alone, so a retained snapshot can never be stale for its key across reorgs`. Closes.
- Inside C: `Pre-condemnation self-checks certify the state the verdict was computed against, not an earlier state`. Gap (filed: memo).
- Inside C: `Self-produced blocks are checked against something other than the engine that produced them`. Gap (filed as part of the opt-in deep-audit issue).
- Inside B: `Generation counters that are re-derived after a crash (history store m_gen+1) cannot resurrect orphaned partial generations as current`. Closes (see B.4 argument).

**Context loaded**: process docs, the property paragraph and the three subtrees, `TARGET.md`, the two prior A/B run logs and the titles of all existing plausible issues. Failure-mode sections: "Deep-reorg or restart rebuild is not faithful", "Bridge state treated as authority", "Integer and boundary errors", "Invalid-input sentinel values", "Fail-closed detection absent, opt-in or late", "Agreement between implementations assumed rather than bound", and durability primitives (lying storage). Code read: `bridge_state.{hpp,cpp}` (whole), `nullifier_tree.hpp` and `registry_tree.hpp` (insert/revert), `bridge_release.hpp`, `bridge_register_gate.hpp`, `tx/transaction.cpp` (`RegParamsChainId`, reg-params decode), `coin_state_commit_sink_graft.cpp` (184-530), `node_context.cpp` (startup 420-600, 672-850, `RebuildBridgeTo` 900-1032, bridge witness scratch 3685-3760, coverage verdict 4225-4290, aggregate commit/memo 4405-4670, projection 5515-5576), `chainstate_manager.cpp` (header accept 78-170, `CheckBlockIndex` 240-382, `ConnectTip` 745-800), `indexed_engine_inc.hpp` (consistency checks), `state_engine.hpp` (LevelDB options), `storage/history_store.cpp` (rewrite/GC), `history_service.hpp`, `producer_pointer.hpp`, `node_producer_env.hpp`, `anchor/spv_chain.cpp`, `pow.cpp`, `block.cpp`, `blake3_pow.cpp`, `vendor/block_manager_adapter.cpp`, `util/check.h`, `node/CMakeLists.txt`, root `CMakeLists.txt`, `init.cpp` option table; Rust `validity/src/header.rs` (`pow_hash`/`id`) and its callers in `specie-fold`.

## Argument summary

### A — Determinism and replay equivalence

Claim, at the strongest reading: for a fixed active tip and fixed recorded external inputs, every derived store has the same value whether it was produced by forward connect, by reorg (snapshot restore or rebuild), by startup recovery (load and reconcile or rebuild) or by any configuration of serving/cache options. Adversary: a PoW miner (chooses blocks and reorgs) and the environment (crashes at any point).

How the children compose. A.1 (genesis), A.3-A.7 and A.6.* are ticked. The earlier runs left A.2 (path independence) open only for off-root bridge state. With A.2 closed below, the parent follows: each store is either recomputed from the chain on every path (ring: re-derived from the last N bodies; history: rebuilt from headers and authenticated), root-bound on every path with exact-journal off-root restore (coin state, earlier run), or argued here (bridge).

A.2, bridge, step by step:
1. *Registry/nullifier trees.* Forward connect: `BridgeState::ApplyBlock` (`bridge_state.cpp:576-760`). Rebuild: `RebuildBridgeTo` (`node_context.cpp:940-1032`) replays the same `ApplyBlock` over the target's ancestry with `BurnedFeeAt(idx->baseFee, height)`. Restore: `RestoreTo`/`Decode` (`:314-332`, `:440-538`). Load: `LoadBound` (`:388-438`). All tree fields that go into a leaf are covered by the registry or nullifier root. The root is compared with the authoritative header `bridgeRoot` on disconnect restore (`coin_state_commit_sink_graft.cpp:440-447`, `m_verify_bridge_root(*parent)` → `BridgeMatchesCommittedRoot`), on rebuild (at every bridge-touching block and at the target, `:1010-1021`), on startup (`node_context.cpp:801-834`: height, hash, `BridgeRoot(bd_tip) == tip->bridgeRoot` and `HasCompleteRegWords`, else rebuild, else refuse), and in the witness scratch (`BridgeReplayMatchesParentCommit`). Off-root `H` is fixed by `leaves.size() == H` in Decode, and IMT revert restores `H` exactly (`nullifier_tree.hpp:108-114`, `registry_tree.hpp:213-232`).
2. *Registration words* (off-root). Forward: `m_reg_words[RegParamsChainId(p)] = p` immediately after a successful `RegisterChain`, and a duplicate is rejected before overwrite (`CheckRegistration` precedence). Decode requires `RegParamsChainId(p) == key` for every entry (`:516`) and requires every key to be a registered, non-sentinel chain (`:524-528`). `RegParamsChainId` (`transaction.cpp:147-160`) hashes all six fields (four words and a cfg word with `envelope_version`/`staleness_window`). So under collision resistance the words for a chain id are unique, and words in any decoded state equal the forward-connect words for the same registry. Completeness is checked on `bridge.dat` load (`LoadBound` → `HasCompleteRegWords`) and at startup, and maintained by `RevertTo` (erases words of unregistered ids, `:205-209`). Snapshots skip the completeness check, but they are encoded in-process from a complete live state. Canonicity: registration words are canonicity-checked at body decode (`transaction.cpp:283-289`), so `Encode`/`Decode` (which rejects limbs ≥ P) round-trip every accepted state.
3. *Nullifier key index* (`unordered_set` with a random per-process SipHash salt). Only membership is used (`IsNullifierSpent`), and the index is rebuilt from leaf values on every Decode and every nullifier revert (`RebuildNullifierKeyIndex`). It is insert-maintained in apply with the same `nf_key(chain_id, nf)` that `NullifierTree::insert` stores as `v` (`nullifier_tree.hpp:84`). Iteration order never reaches state, since `Encode` iterates the ordered `std::map` leaves and words.
4. *Cached roots, encoded blob and generation.* Every tree mutation path calls an `Invalidate*` (RegisterChain, CreditReserve, `apply_releases` success → `InvalidateAll`, `RevertTo` when either journal moved). `apply_releases` failure self-reverts, and then the caches are still correct because the state is bit-identical. `Decode` and `Reset` call `InvalidateAll`. The shortcut `RestoreTo` skips decoding iff `it->state_gen == m_state_gen`. `m_state_gen` takes only fresh `++m_gen_counter` values, or a snapshot's own generation right after decoding that snapshot. So equal generations imply equal content (also argued in the prior run; re-checked here, including the new path where the reg-word assignment follows `InvalidateRegistry` with no encode in between). `ProjectionScratch` copies the caches together with the trees they describe.
5. *Snapshot semantics.* `SnapshotFor(h)` is taken before applying h on both connect (`coin_state_commit_sink_graft.cpp:323-324`) and rebuild priming (`node_context.cpp:982-991`). So it is the post-parent state, a function of the parent hash alone. A retained snapshot therefore cannot be stale for its key across reorgs, and priming depth (`max(floor, h-64)`) changes only which snapshots exist, never their content.
6. *Configuration.* The option table (`init.cpp`) has no pruning or cache-size option. `-servemembership` and `-servehistory` create separate trailing stores, which feed no consensus store. `-checkblockindex` and `-checkstatedb` are checks only. The `-btcanchor{powlimit,retarget,noretarget}` options are refused off regtest (`init.cpp:263-265`). The checkpoint override is an operator trust root recorded with the floor (A.7, ticked). `-aggproof=0` and non-default `-provefri` are refused on value-bearing networks (prior run). `-prove` adds aggregates, a recorded external input under the property's replay clause. `kSnapshotDepth`, `kServeWalkLimit` and `AGG_LAG` are compile-time constants. The coverage gate walk is bounded by the consensus `AGG_LAG`, not a local cap (`node_context.cpp:4230-4290`).

Failure-mode cross-check: "rebuild checks only at bridge-touching blocks" is safe, because a non-touching block leaves trees and words untouched and the target is always checked. "Snapshot bound only by hash" is safe by step 5. "Generation lets a restore skip decoding when the state only appears equal" is ruled out by step 4.

Cited existing issues bearing on A: `spv-header-reload-order-changes-equal-work-tip-across-restart` (A.7), `commit-sink-unwired-admission-and-bridge-root-verifiers-default-permissive` (A.5; production wires all of them), `trailing-replica-revert-not-checked-against-parent-header-root`.

Residual: the argument rests on the IMT leaf hash committing `next_index`/`next_value`. That is not re-read here; the KAT on `imt::leaf_hash` settles it. Confirming test: a differential that connects N blocks with registrations, locks and releases, then (a) disconnects or reconnects via snapshot, (b) forces `RebuildBridgeTo(tip, true)`, (c) restarts with `bridge.dat` present or absent, and byte-compares `EncodeSnapshotBlob()` across all four.

### B — State-bearing arithmetic and capacity boundaries

B.2 and B.3 are ticked. Parent closure needs B.1, B.4 and B.5, completed here.

- **B.1, height and lag arithmetic.** I swept every `height|nHeight|count|floor - x` in `node/src` (outside `bitcoin_shell` and tests) and `node/consensus`. The results:
  - Signed `int`/`int64_t`: `chainstate_manager.cpp:650-651,1012`, `node_context.cpp:1060,3216,3513,3899,4230,4248`, `frontier_state.hpp:102` (`max(0, tip - lag)`), `spv_chain.cpp:84-195` (all `int64_t`, `idx` casts guarded by `height >= m_checkpoint_height`), `consensus_graft.cpp:45,57`.
  - Guarded unsigned: `block_commit.cpp:316` (`height==0 ? 0 : height-1`), `history_service.hpp:124-216` (`count==0` / `C==0` / `h>0` guards precede each `-1`), `anchor_watcher.cpp:84` (`active_tip_height < H ||` precedes the subtraction).
  - Floor comparisons (`persisted_floor` `u64` vs `tip_h` `int64`) are done after a sign check (`node_context.cpp:676-683`).
  - `static_cast<int>(persisted_floor)` only runs after `tip_h >= persisted_floor`, so the value fits.
  - I found no underflow, overflow or signedness mix on a state path.
- **B.4, counters and epochs.**
  - Bridge `m_gen_counter`: monotone `u64` (A step 4).
  - `m_agg_store_epoch`/`m_agg_gap_epoch`: `u64`, bumped under `cs_main` on every store write or erase (`node_context.cpp:4582,4628-4629,4658`). The two memo readers (`ActiveAggregate`, `CoverageHeight`) also run under `cs_main`, so no bump-then-write window is observable. Both memos are keyed by tip hash as well.
  - Producer `Cov()` memo (`node_producer_env.hpp:55-77`): keyed by tip and gap epoch, and only extends forward. Producer scheduling, not consensus.
  - History store generation (`history_store.cpp:338-376`): `gen_new = m_gen + 1`. After a crash between the marker write and the pointer flip, the next rewrite reuses the orphan's generation number. This is harmless: the rewrite overwrites every node index below its own `count`, reads never go past the marker's `count`, and the archive is re-authenticated against header ancestry before serving (ticked light-client parent). Orphan nodes beyond `count` are a leak, not state.
  - Producer pointer: a restart hint with `h < 0` rejected, reconciled by the trailing state.
  - Block-index-pointer-keyed caches: entries are never freed (prior run).
- **B.5, sentinels.**
  - C++ `CBlockHeader::GetHash()` returns `uint256()` for a non-canonical header (`block.cpp:33-38`). `AcceptBlockHeader` rejects a null id before lookup, insert or pre-index-reject caching (`chainstate_manager.cpp:81-90`). `CheckProofOfWork` recomputes `PowHash` and fails on `nullopt`, so a null id never "meets" a target (`pow.cpp:160-164`).
  - Rust `Header::id()` maps invalid to `[0;32]` (`validity/src/header.rs:209-211`). Its only `specie-fold` callers are fixture helpers (`pipeline.rs:1241-1247`, `testkit.rs`, `gen_aggregate_kats`). Node-reached ABI paths use `pow_hash(...).ok_or(5)?` / `?` (`abi.rs:152,409`, `fold_core.rs:68`).
  - IMT `UINT64_MAX` returns are checked at every call site (`RegisterChain`, `apply_releases`, `AnchorFor`, Decode).
  - Zero work for an invalid target, and failed numeric parses (`-btcanchorcheckpointheight` refused at ≤ 0 on value-bearing networks, producer pointer, bridge.dat): prior run plus re-check.
  - Residual fragility, not filed: `pipeline.rs::genesis_id_of` is a `pub` helper with the zero sentinel, kept beside the `Option` path.

### C — Fail-closed detection in default configuration, before use

Claim: every check the fail-closed argument relies on runs in a default build and configuration (non-regtest, no debug flags), before the checked state feeds tip selection, a later block, a persisted record or a served answer.

- **C.2, runtime checks vs assertions.** Asserts are on in every target: root `CMakeLists.txt:50` `add_compile_options(-UNDEBUG)`, repeated per target in `node/CMakeLists.txt:37-145` and `BitcoinShell.cmake:115,220`. So an `assert` never silently compiles out. `SPECIE_ENSURE` always aborts. `Assume()` is a no-op in release (`util/check.h:28-34`; `ABORT_ON_FAILED_ASSUME` is never defined). Its uses are in the peer layer and `chain.cpp:148-149` (`LastCommonAncestor` height equalities that hold by construction). None guards a Specie derived-state invariant.
  - Aborts partway through mutation: the `SPECIE_ENSURE`s in IMT and engine apply/revert (`registry_tree.hpp`, `nullifier_tree.hpp`, `indexed_engine_inc.hpp:162-417`) fire on canonicity or journal-corruption conditions. The canonicity inputs are already checked at body decode. An abort is a crash, and the crash-recovery parents (ticked) re-run the root and journal checks on restart.
  - Out-of-scope note: `ConnectTip`'s `assert(HasConnectableBody(...))` (`chainstate_manager.cpp:763`) fires before the graceful `FATAL` branch on the next line, so that branch is dead in release. This happens before any mutation, so it is liveness, not divergence.
- **C.3, detection precedes reliance.** Startup is synchronous and runs before P2P and RPC (`init.cpp:538` then `:577-591`), in this order:
  - body repair → coin-state recovery → consistency check (deep only on repair) → chainstate load → failed-mark reload → floor and identity check → SPV restore → weak-subjectivity root check → aggregate restore with re-verify → bridge reconcile/rebuild → `ActivateBestChain` → frontier/history drive.

  Every reload authentication completes before activation and serving. At runtime:
  - Root comparison at connect precedes commit (ticked).
  - Disconnect verifies the restored bridge against the parent's `bridgeRoot` before the coin-state disconnect (`coin_state_commit_sink_graft.cpp:440-447`).
  - Persist failures for `bridge.dat` only log, which is acceptable because startup re-binds and rebuilds.

  **Gap**: the pre-condemnation deep check (`OurStateProvenSoundBeforeCondemn`) is memoized for the process lifetime (`m_state_self_checked`, cleared only by `RecoverCoinState`). Every condemnation after the first relies on a soundness verdict about an older state → filed `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn`. The bridge sibling is not memoized, which shows the coin-state memo is not a necessary design choice.
- **C.1, opt-in checks.**
  - `-checkstatedb`: the deep audit (`check_consistency_full`: map counts, slot occupancy, map↔leaf, `deep_audit` node hashes) runs on a default node only after a repair. The cheap check covers only `H`, free range and hole canonicity (`indexed_engine_inc.hpp:470-481`). An in-sync-by-root but internally torn store is therefore relied on: served, admitted against and mined on. A self-mined block over the torn subtree passes its own root comparison, because projection (`ProjectPlacedStateRoot`, `node_context.cpp:5515-5576`) and connect read the same stored siblings. That gap is filed as `coin-state-deep-audit-opt-in-on-clean-start-self-mined-blocks-commit-torn-root`. Mitigation that makes this Low: LevelDB `paranoid_checks` and `verify_checksums` are on (`state_engine.hpp:298-520`), so only stale-but-well-formed content escapes.
  - `-checkblockindex` (default off off regtest, `chainstate_manager.cpp:241-243`): its assertions each map to an invariant argued as maintained by construction under ticked parents:
    - tree shape, height, `nChainWork` and skip: rebuilt on load, under the block-index rebuild parent.
    - failed-descendant propagation: under the validity-flag lattice.
    - active chain and candidates never failed: under the active-tip and validity parents.
    - best header not failed: under the best-header parent; see existing `shim-best-header-stale-after-invalidate-reconsider`.
    - candidate completeness: under the selection parent; see existing `checkblockindex-stall-check-vacuous-genesis-not-connectable`.

    I did not re-prove each of these (see Items deferred note).

Cited existing issues bearing on C: `genesis-bootstrap-ignores-coin-state-checkpoint-failure`, `anchor-conflict-latch-held-in-ram-when-persist-fails-lost-on-restart`, `btc-spv-header-reload-swallows-iterator-errors`, `shim-header-acceptance-bypasses-fatal-latch`, `exception-escaping-connect-disconnect-swallowed-without-fatal-latch`, `trailing-replica-revert-not-checked-against-parent-header-root`, `checkblockindex-stall-check-vacuous-genesis-not-connectable`.

Confirming tests for C are in the two issue files: a corrupt-sibling-node fault injection with and without `-checkstatedb`, and the memo test with one invalid block followed by in-process corruption.

## Issues filed
- `coin-state-deep-self-check-memoized-for-process-lifetime-before-condemn` (Low)
- `coin-state-deep-audit-opt-in-on-clean-start-self-mined-blocks-commit-torn-root` (Low)

## Unanchored findings
- None.

## Out-of-batch findings
- None filed. See out-of-scope observations.

## Out-of-scope observations
- `chainstate_manager.cpp:763`: the release-enabled `assert(HasConnectableBody)` pre-empts the graceful `FATAL` return on the next line. A body-less candidate crash-loops the node instead of latching fatal. That is liveness, and no state is mutated.
- `history_store.cpp:369-375`: GC never erases orphan nodes beyond `count` of a reused generation number. This is a storage leak only.
- `producer_pointer.hpp:36-51` accepts a pointer file longer than 40 bytes (no EOF check). It is a restart hint and reconciled.
- Known and pending (operator): fold VKs, verifier profile and fixtures predate the 23/59/62 recursion-profile raise. Not pursued.

## Items to add to enumeration lists
- **To `security-properties.md`**: under `#fail-closed-detection-default-config/detection-precedes-reliance`: `Memoized soundness verdicts are scoped to the state they certified — a pre-condemnation self-check result is invalidated by any later commit, so no condemnation relies on a check of an earlier state.` Under `#fail-closed-detection-default-config/opt-in-checks-are-not-the-only-detection`: `Self-produced blocks are checked independently of the producing engine — template projection and connect-time root comparison do not both read the same possibly-torn store as their only evidence.`
- **To `failure-modes.md`**: `Soundness self-check memoized per process (or per engine open) rather than per committed state, so a check passed once certifies every later verdict.` Also: `Producer and validator share one engine read path, so a store torn below the root makes the node's own blocks self-consistent and accepted locally while every replay rejects them.`
- **To `code-locations.md`**: `node/src/chainstate/coin_state_commit_sink_graft.cpp::OurStateProvenSoundBeforeCondemn/RecoverCoinState` lines 184-221; `node/src/node/node_context.cpp::Startup` deep-check gate lines 521-548; `node/consensus/indexed_engine_inc.hpp::check_consistency/check_consistency_full` lines 470-509; `node/src/storage/history_store.cpp::RewriteLocked/GcGeneration` lines 338-402; `node/src/tx/transaction.cpp::RegParamsChainId` lines 147-160; `prover/validity/src/header.rs::Header::id` lines 209-211.
- **To `spec-statements.md`**: none identified.

## Missing from targets
- None for this batch.

## Ambiguities / uncertainties
- The severity of both filed issues depends on how often storage returns stale-but-checksum-valid content, or an engine bug produces off-root divergence, after startup. The code's own help text treats the first case as real ("lying device"). Validators may grade them Info.
- A's bridge argument assumes the IMT leaf hash commits `next_index`/`next_value`. I did not re-read it in this run.

## Coordinator note (audit-execute, 2026-12-19)
- Ticked: A, B, C (readback matched dispatch). No children ticked.
- Proposed list additions above were NOT applied in this run (operator scope: record only). Pending for a later run.
