# Sub-property Audit Run: served re-bind / path independence / Rust build-profile parity / height arithmetic

**Batch**: four children from different parents, fixed by position by the operator:
- `security-properties.md#light-client-served-state-matches-the-active-chain/served-data-re-bound-and-faults-surfaced`
- `security-properties.md#determinism-and-replay-equivalence-of-derived-state/path-independence`
- `security-properties.md#production-builds-exclude-test-fault-injection-and-mock-paths/build-profile-parity-for-linked-rust-code`
- `security-properties.md#state-bearing-arithmetic-and-capacity-boundaries/height-and-lag-arithmetic`

Each item was argued on its own terms from the code it names. No verdict was inherited from a ticked parent or from earlier run logs. Existing issue files are cited only where a gap I found is already filed.

Known and pending (operator), recorded once: the checked-in fold verifying keys, verifier profile and derived fixtures predate the recursion-profile raise (23/59/62). This did not bear on any argument below and was not pursued.

```
Items audited:
- A (Served data re-bound and faults surfaced): gap. No serve path re-binds bodies to payloadRoot, and a body read fault on getrawtransaction is reported as "No such transaction". Filed as served-block-bodies-not-rebound-to-payload-root-and-read-faults-reported-as-absent (Info).
- B (Path independence): argument closes for the coin-state allocator and the bridge registry/nullifier/reg-words state on the durable production engines (exact journaled undo; full-state encode/decode). The remaining path-dependent gaps (aggregate cursor, SPV tip, bridge.dat binding, tx index, trailing replicas) are already filed. No new issue.
- C (Build-profile parity for linked Rust code): argument closes. The shipped fold library is built with the default release profile and tests use the dev-derived test profile, so the profiles differ. No value the node consumes from the library depends on overflow checks, debug_assert! or panic strategy. The panic strategy is unwind in both. No issue.
- D (Height and lag arithmetic): argument closes on every site checked (aggregate lag gate, follower lag, ring window, finality floor, anchor depth gate, history count-1, SPV checkpoint offsets, ASERT, Rust frontier/receipt). Each is signed, clamped or guarded before subtraction. No issue.
Items deferred:
- (none)
Items skipped:
- (none)
```

**Items audited** (aviation-style readback):
- A (Served data re-bound and faults surfaced — bodies and blocks served are re-bound to the header's payload root at read time, and read failures are returned as errors rather than empty or default objects): gap filed as `served-block-bodies-not-rebound-to-payload-root-and-read-faults-reported-as-absent` (Info). Re-binding is absent on every serve path. Read faults are errors on P2P, getblock and getblockstats, but on `getrawtransaction` they become an absence answer.
- B (Path independence — state reached by forward connect, by reorg, by startup recovery and by rebuild from snapshot or genesis is identical for the same active tip): the argument closes for coin state (IncImpl) and bridge state, citing `indexed_engine_inc.hpp:revert_placed/validate_placed_undo/reopen` and `bridge_state.cpp:Encode/Decode/RestoreTo`, plus `node_context.cpp:RebuildBridgeTo`. The other path-dependence gaps are covered by existing issues (listed below).
- C (Build-profile parity for linked Rust code — Rust code linked into the node behaves the same under the shipped release profile as under the test profile, so no state, work, height, count or history computation depends on `debug_assert!`, integer-overflow checks or panic behaviour that differ between the two): the argument closes per consumed value (`abi.rs` verify paths, `history_w24.rs`, `header.rs`). The profile settings themselves are not pinned (see Notes).
- D (Height and lag arithmetic — subtraction and comparison of heights, lags, ring sizes and floors never underflow, overflow or mix signedness): the argument closes; sites and guards are listed below.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `A1 read-time binding`: every served body is checked against `index.payloadRoot` at read time. Outcome: **fails** on all serve paths (P2P shim `ReadBlock`/`ReadRawBlock`, `GetBlockBody`). It holds today only through write-side construction (fsync before index commit, frame hash, `RepairTail`/`RepairBodyStore` refusals).
- Inside A: `A2 fault vs absence`: a body read fault is reported as an error distinguishable from "not found" or "not confirmed". Outcome: **fails** for `GetConfirmedTx`/`getrawtransaction` (fault reported as "No such transaction", which the help text says means reorged away). **Weak** for `getblock`/`getblockstats` (an error, but carrying the not-found code). **Holds** for P2P `getdata` (disconnect plus `LogError`).
- Inside B: `B1 coin-state off-root representation`: allocator `h`, free set, hole set and pending set are bit-identical across forward connect, journaled revert, marker roll-forward and reopen. Outcome: holds for the durable `IncImpl`. Does not hold representationally for the test-only `MemImpl`, whose revert re-derives the allocator with `rebuild_from` (see Notes). That is allocation-equivalent and not reachable in production.
- Inside B: `B2 bridge state representation`: registry leaves (including next pointers and H), nullifier leaves, reg-words and the nullifier key index are identical after incremental apply, `RestoreTo` (decode of a snapshot), `LoadBound` (decode of bridge.dat) and `RebuildBridgeTo` (replay from genesis). Outcome: holds. `Encode` serializes the entire state, `Decode` reconstructs it and rebuilds the derived key index, and the per-block journals are in-block only.
- Inside B: `B3 non-chain/auxiliary state across restart`: aggregate cursor, SPV tip, floor metadata, tx index and trailing replicas. Outcome: gaps exist and are already filed (references below).
- Inside C: `C1 release-profile arithmetic in consumed values`. Outcome: holds.
- Inside C: `C2 panic strategy parity` (catch_unwind effectiveness). Outcome: holds by default (unwind in both profiles). Not pinned: it is not set explicitly in the manifest, and CMake does not clear `CARGO_PROFILE_RELEASE_*`.

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES (first half), SECURITY-ISSUE-TEMPLATE; `context/specie/TARGET.md`; `security-properties.md` header and lines 140-195.
- failure-modes.md: "Light-client served data ..." section (served body not re-bound; read failure as default object), "Build mode or build configuration changes state behaviour" (release-profile Rust semantics; shipped artifact configuration), "Derived state depends on the path or order".
- code-locations.md: `blockstorage_shim.cpp` / `blockstorage.h` entries, `light_serve.cpp`, `getblock`, `getaggregatebytes`, `GetBridgeMembership`, `UpdateForReorg`, `kServeWalkLimit`, `HistoryService` entries.
- spec-statements.md: body-retention and serving statements (lines ~7, ~1259).
- Code read:
  - node: `rpc/light_serve.cpp`, `p2p/shim/blockstorage_shim.cpp`, `p2p/net_processing.cpp` `ProcessGetBlockData`, `chainstate/body_store.{hpp,cpp}`, `chainstate/recovery.cpp`, `chainstate/vendor/block_manager_adapter.cpp`, `node/node_context.cpp` (`RequiredBaseFee`, `GetBlockBody`, `GetConfirmedTx`, `IndexConfirmedBlock`, `UpdateForReorg`, `SubmitBlock`, `DeriveCheckedEffects`, `VerifyBlockRootsForAdmission`, `ReconstructConnectPayload`, `RebuildBridgeTo`, `BridgeMatchesCommittedRoot`, `ComputeRingTransition`, ring witness builder, `AggproofVerdict`, `AggPullTarget`, floor restore and raise), `rpc/node_rpc.cpp` (`getblock`, `getrawtransaction`, `getblockstats`)
  - coin state and bridge: `consensus/indexed_ledger.hpp` (allocator, `rebuild_from`, `ledger_revert_placed`), `consensus/indexed_engine_inc.hpp` (revert, `validate_placed_undo`, commit, reopen, consistency), `ledger/coin_state.cpp` (IncImpl/MemImpl, constructors), `chainstate/bridge_state.{hpp,cpp}`, `consensus/registry_tree.hpp`
  - floor and lag: `anchor/anchor_watcher.cpp`, `anchor/spv_chain.cpp`, `chainstate/consensus_graft.cpp`, `chainstate/chainstate_manager.hpp` floor, `storage/block_db.cpp` floor record, `node/frontier_state.hpp`, `node/history_service.hpp`, `chainstate/coinbase_ring.hpp`, `chainstate/block_prescreen.hpp`
  - Rust: `prover/fold/Cargo.toml`, `prover/fold/specie-fold/Cargo.toml`, `prover/validity/Cargo.toml` profile, `rust-toolchain.toml`, `cmake/Rust.cmake`, `prover/fold/specie-fold/src/abi.rs` (all exports), `prover/validity/src/history_w24.rs`, `header.rs` (`pow_words`/`pow_hash`), `difficulty.rs` (`asert_target`), and a grep of all `debug_assert` sites in fold and validity `src/`.

## Argument summary

### A — Served data re-bound and faults surfaced

**Claim (strongest reading).** For every path that hands a block body or block to someone outside the node's state machine (P2P peers, RPC/wallet clients, `/light` clients), two things hold. (i) Before serving, the bytes are checked against the header's `payloadRoot` for the block identity they are served under. (ii) A failure to read them yields an error that the client can tell apart from "absent", "not confirmed" or an empty or default body. Adversary: the environment (IO error, rot, misdirected or substituted record) plus any client.

**Serve-path inventory.**
1. `/light/*` (`light_serve.cpp:79-209`): its allowlist is getblockcount, getbestblockhash, getblockhash, getblockheader, getblockheadersbytes, getaggregatebytes, getmembershipproof. **No body is served through /light**, so A is vacuous there.
2. P2P `getdata` block/witness/cmpct (`net_processing.cpp:1831-1925`): `block_pos` is taken from `pindex->GetBlockPos()` under cs_main after `BLOCK_HAVE_DATA`. The body comes from `ReadRawBlock(block_pos)` or `ReadBlock(*pblockRead, block_pos, inv.hash)`.
3. RPC `getblock` (`node_rpc.cpp:717-846`), `getblockstats` (`:1943`), `getrawtransaction` via `GetConfirmedTx` (`:697`, `node_context.cpp:3121-3150`): all go through `GetBlockBody` (`node_context.cpp:3153-3189`).
4. `getbridgemembership` via `GetBridgeMembership` (`node_context.cpp:1750-1844`): replays ancestor bodies through `GetBlockBody`. It serves only if the replayed bridge root equals the header's `bridgeRoot`, which binds the result indirectly.

**Step A1 (read-time binding).**
- `BodyStore::ReadBody` (`body_store.cpp:138-165`) checks the magic, `size ≤ MAX_PAYLOAD_BYTES` and `SHA256(payload) == stored`. That establishes the record is intact. Against §8: the frame hash is self-referential. It ties the payload to a hash stored next to it, never to the header, so it does not bind the body to the block.
- The shim's `ReadBlock`/`ReadRawBlock` (`blockstorage_shim.cpp:33-79`) and `GetBlockBody` add nothing. **No serve path recomputes `ComputePayloadRoot`.**
- Sibling comparison (§10):
  - `VendorBlockManager::ReadBody` (`block_manager_adapter.cpp:22-33`) recomputes and refuses (invariant "I5").
  - `RequiredBaseFee` (`node_context.cpp:178-183`), `DeriveCheckedEffects` (`:3845-3852`) and `VerifyBlockRootsForAdmission` (`:3891-3917`) all recompute.
  - The serve paths do less than all of these siblings.
- Can the modeled adversary make a committed position hold a different intact record? I followed every way a position is written:
  - `SubmitBlock` sets `nFile/nDataPos/HAVE_DATA` only after `WriteBody` returns. `WriteBody` fsyncs the data and calls `Flush` before returning (`body_store.cpp:121-133`).
  - At startup, `RepairBodyStore` (`recovery.cpp:23-55`) refuses when any committed body is in a file beyond the append cursor (`max_committed_file > active_file`). `RepairTail` refuses truncation below the end of any committed record in the active file (`body_store.cpp:270-300`).
  - A torn record fails the frame hash and reads as a fault, not a substitute.
  - The directory-entry loss case (`body-store-new-blk-file-directory-entry-not-checked-before-index-commit`) also ends in a startup refusal.

  I found no environment-only path to substitution. **Conclusion:** the sub-property as stated (re-bound *at read time*) does not hold. The weaker property (served bodies match) holds today, but only by write-side construction. That is fragility, filed at Info.

**Step A2 (fault surfaced).**
- P2P: a read failure leads to `LogError("Cannot load block from disk")` and disconnect (`net_processing.cpp:1874-1889`). This holds; nothing default is sent.
- `getblock`/`getblockstats`: `GetBlockBody` false leads to `JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "Block not found ...")`. This is an error and not an empty body, so it is acceptable, but the code misclassifies a fault as not-found.
- `getblock` verbosity 0 serializes `{}` when `body.coinbase.empty()`. I checked whether this could serve an empty body for a real block: `CheckBlockCoinbase` requires `1 ≤ |coinbase| ≤ MAXCB` (`consensus/ledger.hpp:516`) and `SerializeBlockBody` asserts non-empty. Only genesis (`GetBlockBody` returns `BlockBody{}` for height 0) yields an empty body, and that is correct for genesis. Holds.
- `GetConfirmedTx`: after an index hit on an active block, `GetBlockBody` false leads to return false, and `getrawtransaction` throws "No such transaction (mempool or confirmed)". **A fault becomes an absence answer** that the RPC help text defines as "reorged away". This is a gap and is part 2 of the filed issue. It is distinct from the existing tx-index issue, which concerns a missing or stale index record rather than a failed body read.
- `GetBlockBody`'s pending branch (`PeekPendingBody`) serves a body not yet durable. That body was produced locally and checked against the payload root at assembly (`ConnectAssembledBlock` computes `payloadRoot` from the body), so the binding holds by construction.

**Confirm or refute with:** `SetBodyReadFailForTest(true)` followed by `getrawtransaction` (A2); `BodyStore::TestOverwriteBody(pos(B1), body(B2))` followed by `getblock B1 0` and P2P `getdata` (A1). Details are in the issue's Reproduction section.

### B — Path independence

**Claim.** For a fixed active tip T, every derived store reaches the same value whichever path produced it: (a) forward connect from genesis, (b) any sequence of connects and disconnects (reorgs), (c) startup recovery (reopen, marker roll-forward), (d) rebuild (bridge from genesis or snapshot, history full rebuild, trailing replicas). That includes off-root state no header commits to. Adversary: miner-driven reorgs and environment crashes.

**B1 Coin state, production engine (IncImpl, `indexed_engine_inc.hpp`).** All production `CoinState` instances are durable: `m_state` (`node_context.cpp:473`), the producer trailing replica (`:4026/4038`) and the frontier follower (`frontier_follower.cpp:115-120`). The in-memory `CoinState(int depth)` → `MemImpl` has no production constructor call.
- Forward: `create_at_placed`/`spend_at_placed` mutate the allocator only through `alloc_apply(aj, ...)`, which records each primitive (`SetH`, `FreeIns/Erase`, `HoleIns/Erase`, `PendIns/Erase`) in the alloc journal. `finish_block` moves pending to free (journaled). `commit` writes `H` and the staged free and hole keys in one batch.
- Disconnect: `revert_placed` runs the preflight `validate_placed_undo` (`:350-397`). It undoes the alloc journal on a scratch copy, replays the placed journal to regenerate the alloc journal, and requires `scratch.h/free/holes/pending == alloc.*` and a primitive-by-primitive match with the stored journal. It then applies `alloc.undo(aj)`, an exact inverse. The parent representation is therefore restored bit-for-bit, not merely an equivalent one.
- Recovery: `reopen` reloads `H`, `kv_each_free` and `kv_each_hole` exactly as committed. Marker roll-forward (`forward_placed`) replays the recorded placed journal in recorded order and then `finish_block`, which reproduces the live order and therefore the same `place_at`/`defer_free` sequence and the same holes.
- Rebuild from genesis for coin state happens only as a fresh replica sync (follower or producer), which is forward-only, i.e. path (a).

So (a), (b) and (c) agree for IncImpl. Against §8: `validate_placed_undo` compares against the live allocator, and the live allocator is itself only checked for canonical form (`check_consistency`). The anchor that the allocator equals the replay is the deterministic placement rule plus the header state root, and the ticked "Off-root state exactness" sibling covers that. I did not rely on it for the path-equivalence argument, which is purely about exact inversion.

**B1 note (MemImpl, test-only).** `MemImpl::revert_placed` calls `ledger_revert_placed`, which ends with `st.alloc.rebuild_from(st.map)` (`indexed_ledger.hpp:493-504, 201-217`). That clears `free` and `pending`, turns every gap into a hole and lowers `h` to max(live)+1. The representation therefore differs from the forward path (free slots become holes, and trailing freed slots drop below `h`). I checked allocation equivalence:
- `allocate` picks the minimum of `free.begin()` and `holes.begin()`, then `h++`. Both representations enumerate the same empty slots in ascending order.
- `place_at` accepts exactly the empty slots in both.

So the allocation behaviour is equal while the representation is not. This engine has no production instance. I recorded it as a list addition and did not file it.

**B2 Bridge state (`bridge_state.cpp`).**
- Forward: `ApplyBlock` applies ops sequentially and writes `m_reg_words[chain_id]` only after a successful `RegisterChain` (`:592-599`). On failure, `RevertTo(mark)` undoes both journals, prunes `m_reg_words` to the chains still in the registry and rebuilds `m_nullifier_keys`.
- Disconnect: `RestoreTo(hash)` decodes the pre-block blob unless the generation shows the state is untouched. Mutation-path coverage of the generation counter belongs to the ticked cache-coherence sibling.
- Restart: `LoadBound` → `Decode` plus a self-root and `HasCompleteRegWords` check, then compared to the header elsewhere.
- Rebuild: `RebuildBridgeTo` resets to genesis and replays `ApplyBlock` with `verifier=nullptr, require_verify=false` for blocks already accepted once. It checks the replayed root against `idx->bridgeRoot` at every block with bridge ops and at the target.

Representation: `Encode` (`:217-255`) writes the registry `H` and every leaf (`chain_id, anchor_state, mono, balance, next_index, next_value`), the nullifier `H` and every leaf, and every reg-words entry. `Decode` (`:440-535`) reconstructs exactly those, rejects inconsistent counts, a bad sentinel, duplicate indices, reg-words not matching `RegParamsChainId`, and trailing bytes, then rebuilds `m_nullifier_keys` from the leaves. The only state not encoded is the undo journals, which are in-block only (a `Mark` never crosses a block), and the snapshot ring, a cache whose contents differ by path (rebuild primes up to `kSnapshotDepth` only with `prime_full_path`). The ring changes whether a later disconnect uses `RestoreTo` or a full rebuild, not the resulting state. `leaf_hash` binds `next_index` (`registry_tree.hpp:69-73`), so even the pointer fields are root-committed. The process-salted hash in `m_nullifier_keys` affects iteration order only, and only membership is used. The argument closes.

Release verification differs between forward and rebuild (verifier present vs absent). It is outcome-equivalent for blocks already accepted because rebuild replays only those. If a verifier would now reject a historical batch, the forward path never reaches that block either.

**B3 Non-chain and auxiliary state.** Path-dependent gaps here are already filed. I re-checked enough to confirm each is still present and did not file duplicates:
- aggregate cursor: `adopted-aggregate-above-tip-or-on-side-branch-loses-coverage-on-restart`, `coverage-gate-mid-reorg-adoption-clobbers-active-aggregate-after-failed-reorg`
- SPV view: `spv-header-reload-order-changes-equal-work-tip-across-restart`, `spv-median-time-past-truncated-at-checkpoint-not-bitcoin-exact`
- floor metadata: `floor-btc-backing-min-confs-not-persisted-backing-status-differs-across-restart`, `startup-checkpoint-floor-raise-persists-bare-record-dropping-backing-metadata-ram-keeps`
- bridge.dat binding: `bridge-dat-persisted-at-parent-before-disconnect-tip-flip-on-rebuild-path`
- tx index: `tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx`
- trailing replicas: `producer-trailing-replica-ignores-failedopen-reuses-unrecovered-allocator`, `trailing-replica-revert-not-checked-against-parent-header-root`
- operator marks: `operator-invalidation-of-unconnected-side-branch-block-lost-on-restart`, `reconsider-leaves-sibling-subtree-failed-in-ram-only-restart-unfails-it`

B is reported as audited because the chain-derived stores named in the claim (coin state, bridge) close. The open path-dependence lies in the auxiliary and non-chain stores above, all already filed. History forward vs rebuild was not re-argued beyond confirming that `FindForkLocked` falls back to a full rebuild from block ids, a deterministic function of the ancestry. Its store-level coherence belongs to the ticked archive-coherence sibling and the open `history-store-rewrite-generation...` issue.

**Confirm or refute with:** `crash_matrix_test` points around `CommitConnect` and the pending-connect marker, comparing `TestAllocatorSnapshot` (IncImpl) after forward-only replay with the snapshot after a connect–disconnect–reconnect and after a kill-and-reopen at each `MaybeKill` seam. For bridge, `EncodeSnapshotBlob()` byte equality after forward apply, after `RestoreTo` across a 2-block reorg, and after `RebuildBridgeTo(tip, true)`.

### C — Build-profile parity for linked Rust code

**Claim.** For every value the node consumes from `libspecie_fold` (verdict codes, ids, aggregates, release screen codes, profile pins), the result is the same whether the library is built with the shipped profile or the profile its Rust tests run under.

**Step 1: what are the profiles?**
- Shipped: `cmake/Rust.cmake` runs `cargo build --locked --release -p specie-fold --lib --bin specie-proverd` in the `prover/fold` workspace. That workspace has **no `[profile.release]`** (`prover/fold/Cargo.toml`), so Cargo defaults apply: `overflow-checks=false`, `debug-assertions=false`, `panic="unwind"`, `opt-level=3`. The `[profile.release]` in `prover/validity/Cargo.toml` (debug=1, lto=thin) is ignored here because validity is a path dependency, not the workspace root. It applies only to the test-only `libspecie_prover.a`.
- Tests: `cargo test` uses `[profile.test]` (`opt-level=3`, inheriting dev, so `overflow-checks=true`, `debug-assertions=true`, `panic` unwind).
- So overflow checks and debug assertions **do** differ. The panic strategy does not.
- C++ node tests (`ctest`) link the same release `libspecie_fold`, so node-level differential tests exercise the shipped profile.

**Step 2: per consumed value.**
- `specie_verify_aggregate` / `verify_aggregate_impl` (`abi.rs:62-196`):
  - The one `debug_assert!` (genesis root/id non-zero, `:107`) is redundant: `network_of_genesis(gid)` returns `None` for any id that is not pinned, giving `Err(5)` in both profiles.
  - VK decode, aggregate decode and plonky2 verify run under `catch_unwind`. In tests an overflow panics and is caught as `Err(2|3|4)`. In release it wraps. A wrapped decode either fails or yields a proof that must still verify against the pinned VK with PIs bound to node-derived values, so the verdict for the node's statement is the same (proof soundness is out of scope).
  - PI binding uses only fixed constant indices, `as_canonical_u32() as u64` and equality, so there is no overflow-sensitive arithmetic.
  - `Header::deserialize`/`pow_hash` run outside `catch_unwind`. They use fixed-layout array writes (bounds checks are active in every profile) and return `None` for non-canonical roots. The `debug_assert_eq!(l.n, POW_LIMBS)` is a layout constant.
- `specie_verify_history_receipt`: `Frontier::from_authenticated(peaks, height+1)` with `height < 2^31` and an explicit `count > HIST_MAX_COUNT` rejection. `covering_peak`/`verify_leaf_at` have `start + size ≤ count < 2^24` and `pos = h - start` with `h ≥ start` by construction. `Frontier::append`'s `debug_assert!(!carry)` is preceded by the real check `count > HIST_MAX_HEIGHT → Err`, so it is redundant.
- `specie_accept_batch_release_stateless`: `n_rel` is bounded by `MAX_BRIDGE_PROOFS` before `n_rel * REC_LEN`, and the length is checked exactly. Release verdicts belong to the bridge-release audit. The node's reserves are debited by C++ `BridgeState`, not by Rust.
- `specie_fold_prove*`: native witness code (the `debug_assert!`s in `prove.rs`, `pipeline.rs`, `exec_root.rs`, `indexed_tree_w24.rs`, `air/*`) feeds only the prover. Its output is an aggregate the circuit constrains. A wrap there produces a proof that fails verification (liveness) or, if stored unverified, falls under the existing `producer-commit-stores-unverified-aggregate-counted-as-coverage`.
- Native work and ASERT in Rust (`difficulty.rs`): not consumed by the node. Node work and nBits are C++ (`consensus_graft.cpp`). `cum_work_be` is passed into the verifier, not computed by it.

The argument closes. **Fragility (not filed; see Notes):** the panic strategy and overflow semantics come from Cargo defaults, not from the manifest. `Rust.cmake` unsets `RUSTFLAGS`/`CARGO_ENCODED_RUSTFLAGS` but not `CARGO_PROFILE_RELEASE_*`, and `SPECIE_FOLD_PREBUILT` accepts a library of unknown profile.

**Confirm or refute with:** build `specie-fold` with `cargo test --release` (`overflow-checks=false`) alongside the default test profile and diff the outcomes of `gen_aggregate_kats` and the `history_receipt_abi_tests`. Optionally rebuild with `CARGO_PROFILE_RELEASE_PANIC=abort` and run the C++ `node_context_tests` aggregate-garbage cases to show that the abort is a configuration hazard.

### D — Height and lag arithmetic

**Claim.** Every subtraction or comparison over heights, lags, ring sizes, counts and floors in C++ and Rust that feeds derived state either uses signed arithmetic with sufficient width or is guarded before an unsigned subtraction, and mixes signedness only with non-negative constants.

Sites checked, with the guard for each:
- Aggregate lag gate: `AggproofVerdict` (`node_context.cpp:4226-4235`) uses `int64` `N`, returns exempt for `N ≤ AGG_LAG`, and has a redundant `floor_h < 0` check. `AggPullTarget` (`:4153`) uses an `int64` sum. Release-height checks (`block_prescreen.hpp:40,55`, `bridge_state.cpp:608`, `fee_assembly.hpp:42`) compare `uint64` height with a cast of the positive constant 6.
- Follower lag: `FrontierState` (`frontier_state.hpp:102`) computes `max<int64>(0, TipHeight() - m_lag)`.
- Coinbase ring window, in all three derivations (`ComputeRingTransition` `:3214`, the ring witness `:3513`, `VerifyBlockRootsForAdmission` `:3899`): the loop index `k` is `int` and goes down to `height - N`, but `&& a` stops at genesis's null `pprev`, so `k` never reaches −1 and `slot_of` never sees a negative value cast to `uint64`. `slot_of` is `height % size`. Heights are bounded below 2^24 by `HIST_MAX_HEIGHT`, so `static_cast<int>(height)` is exact.
- Finality floor:
  - `RaiseFinalityFloorLocked` checks `height > tip->nHeight` before any cast.
  - Startup restore casts `static_cast<int>(persisted_floor)` only when `tip_h ≥ persisted_floor`.
  - The decoder rejects `h > kMaxValidFloorHeight` (`block_db.cpp:423`), so `static_cast<int64_t>(floor0)` cannot go negative and be silently ignored by `SetFinalityFloor`.
  - All `chainstate_manager.cpp` floor comparisons are `int` against `int64`.
- Anchor depth gate: `AnchorState::Observe` (`anchor_watcher.cpp:84`) checks `active_tip_height < H` before `active_tip_height - H`.
- History: `ServeProofAtTip`/`RootAtCount`/`ExtendsCompleted`/`FindFork`/`RunDrive` (`history_service.hpp`) all check `count == 0` / `C == 0` / `h > 0` / `tcount > 0` before `-1`. `block_commit.cpp:316` uses `(height == 0) ? 0 : height - 1`.
- SPV: `n->height - m_checkpoint_height` is cast to `size_t` only for nodes at or above the checkpoint (`OnActiveChain`/`ActiveHashAt` check first; `SetTip` loops `n->height ≥ m_checkpoint_height`). `ExpectedBits`'s `Ancestor(child_height - interval)` is signed `int64` with a null fallback.
- ASERT: C++ `RequiredBitsForHeader` uses signed `int64` and checks `parent_height < anchor_height` first. Rust `asert_target` uses signed `i64` with bounded magnitudes.
- Confirmations (`node_context.cpp:1887`) are computed only for blocks on the active chain, otherwise −1.
- Rust receipt: `height + 1` in `u64` from a canonical `u32`. The count range is checked.

The argument closes. I did not exhaustively enumerate every `nHeight` expression in `net_processing.cpp` (vendored, `int`-typed, upstream semantics) or `mempool/`. The mempool's `next_height` arithmetic does not feed derived chain state.

**Confirm or refute with:**
- the `ci/chainindex_fuzz.sh` harness, with heights near 0, `AGG_LAG`, `N=nCoinbaseMaturity` and `HIST_MAX_HEIGHT`;
- a unit test calling `AnchorState::Observe` with `H > active_tip_height`;
- a `BlockDB` test writing a floor record with height `2^63` (expect the read to be refused).

## Issues filed

- `audits/state-consistency/issues/plausible/served-block-bodies-not-rebound-to-payload-root-and-read-faults-reported-as-absent.md` (Info; violates `.../served-data-re-bound-and-faults-surfaced`)

## Unanchored findings

None.

## Out-of-scope observations

- **Rust panic strategy not pinned (node-liveness).** All `catch_unwind` guards in `abi.rs` (aggregate decode of peer-supplied bytes, VK decode, receipt check, release screen) rely on `panic="unwind"`, which the fold workspace never sets explicitly. `cmake/Rust.cmake` clears `RUSTFLAGS` but not `CARGO_PROFILE_RELEASE_PANIC` (or `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS`). A build host with `CARGO_PROFILE_RELEASE_PANIC=abort` set would ship a node that aborts on any panic during peer-aggregate decoding. That is a DoS concern for node-liveness, not a state divergence: the abort happens before adoption, and crash recovery covers it.
- **`AggregateSizeForBlockHex`/`HeldAggregateForBlockHex`** serve aggregates for off-active blocks by explicit hash. This is already covered by a ticked sibling and was not re-examined.

## Notes

- A's filed gap partly overlaps `tx-location-index-first-write-wins-never-rebuilt-hides-confirmed-tx`. That issue already names `UpdateForReorg`'s silent skip on `GetBlockBody` failure. Mine covers the serve-time read of a correctly indexed body, plus the missing payload-root re-bind.
- `ComputeRingTransition` and the ring-witness builder read ancestor bodies through `GetBlockBody` without re-binding the payload root. This is the same root cause, consumed for state rather than served, and is covered by `receipt-time-root-check-condemns-on-unauthenticated-ancestor-bodies`. Suggest `/audit-variant-sweep` on "BodyStore read without payloadRoot re-bind".
- For a future labelled dispatch: the parent "Light-client served state matches the active chain" names light clients, but `/light` serves no bodies. A's real surface is P2P and RPC.

## Items to add to enumeration lists

(Not applied this run, per operator.)
- **To `security-properties.md`**:
  - Under A: `Fault vs absence on confirmed-transaction lookups: a body read fault on getrawtransaction/GetConfirmedTx is reported as a storage error, never as "not confirmed"` (sub-leaf A2).
  - Under the build-profile parent: `Rust release-profile settings the node relies on (panic=unwind for catch_unwind; overflow semantics) are pinned in the manifest and not overridable by the build environment`.
- **To `failure-modes.md`**:
  - `Self-referential frame hash taken as body identity: a storage-level checksum (SHA-256 of the payload stored beside it) is treated as proof that the record is the block's body`.
  - `Test-only engine revert re-derives off-root allocator state (rebuild_from) instead of exact undo, so representation differs by path; harmless only while no production instance uses it`.
  - `Cargo profile set by environment (CARGO_PROFILE_RELEASE_*) or prebuilt library overrides the manifest's assumed panic/overflow semantics for the linked Rust library`.
- **To `code-locations.md`**:
  - `node/src/p2p/shim/blockstorage_shim.cpp` `ReadRawBlock()` lines 68-79: raw body for the P2P wire path, no payloadRoot check.
  - `node/src/node/node_context.cpp` `GetBlockBody()` lines 3153-3189: shared body accessor for serving and derivation; no payloadRoot check; fault and absence both return false; pending-body and genesis branches.
  - `node/src/node/node_context.cpp` `GetConfirmedTx()` lines 3121-3150.
  - `node/src/rpc/node_rpc.cpp` `getrawtransaction()` lines ~665-713 and `getblockstats()` ~1930-1960.
  - `node/consensus/indexed_ledger.hpp` `LedgerAllocator::rebuild_from()` lines 200-217 and `ledger_revert_placed()` lines 493-504.
  - `node/src/ledger/coin_state.cpp` `MemImpl` lines 321-420.
  - `cmake/Rust.cmake` fold build command lines 108-121: environment sanitization covers `RUSTFLAGS` only.
  - `prover/fold/Cargo.toml`: no `[profile.release]`; `[profile.test]` opt-level only.
- **To `spec-statements.md`**: none needed. The binding rule (payloadRoot over the body) is already extracted.

## Missing from targets

Nothing needed was missing. Upstream Cargo default-profile documentation would firm up the C argument, but the defaults (`overflow-checks=false`, `debug-assertions=false`, `panic=unwind` for release; dev-inherited for test) are stable and well known.

## Ambiguities / uncertainties

- A's wording, "re-bound at read time", is stricter than the main property requires, since served bodies currently match by construction. I filed at Info and left severity to the validator. The `getrawtransaction` half is a concrete wrong answer under an IO fault and might merit Low.
- For B, I treated the snapshot ring and undo journals as caches outside "derived state". If the operator considers snapshot-ring contents derived state, it is path-dependent by design (rebuild primes differently), but the state it restores is equivalent.
