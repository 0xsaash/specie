# Sub-property Audit Run: Build-configuration agreement, children (test seams, release-profile semantics, configuration independence)

**Batch**: `security-properties.md#node-prover-trust-boundary-and-build-agreement/build-configuration-agreement`, its three children (lines 211–213). I argued each child on its own terms. The parent's verdict (`runs/sub-properties/verifier-absence-buildconfig-parents.md`) was used only as research.

**Items audited** (aviation-style readback):
- A (Production builds exclude test seams): **the argument closes; no new issue.**
  - C++: every `SPECIE_TEST_SEAMS` site (17, enumerated) is a counter, a seeder or a fault injector and gates no check. `SPECIE_TEST_SEAMS` is off by default (`BUILD_TESTING` defaults OFF).
  - Every verdict-changing unguarded `*ForTest` / `TestSet*` / `EnableMock*` hook either throws or returns false off REGTEST, or has no non-test caller and no RPC or CLI route.
  - `SPECIE_FEE_TEST_NODE` and `SPECIE_CRASH_INJECT` are confined to test-only targets.
  - Rust: every `test-seams` / `test-fixtures` / `fault-injection` / `test-forge` switch compiles to the same constant default without the feature (16 thread-locals and 1 global checked). The features are reachable only through self dev-dependencies, which `cargo build --lib --bin` does not unify.
- B (Release-profile semantics agreement): **the argument closes; no new issue.**
  - The Rust surface that renders a node verdict was enumerated: `specie_verify_aggregate`, `specie_accept_batch_release_stateless`, `specie_verify_history_receipt`, and the vendored plonky2 native verifier. No check on it lives only in `debug_assert!` or `cfg(debug_assertions)`, and no arithmetic on it relies on overflow checks.
  - Every value-dependent constructor (`from_canonical_u32/u64`) on peer data is preceded by an explicit `< p` check or by canonical re-encode equality.
  - The plonky2 FRI `debug_assert_eq!(evals.len(), arity)` is backed by an unconditional `validate_fri_proof_shape` `ensure!`.
  - The 79 `debug_assert` sites in fold and validity were classified individually: all are prover witness-generation, serializer, layout or circuit-construction invariants, or KAT-only helpers.
  - Gate tests run `cargo test --release`, the same overflow and debug-assertion semantics as the shipped build.
- C (Build-configuration independence of consensus checks): **gap found and filed: `fold-panic-strategy-unpinned-on-shipped-cdylib-runtime-pin-test-is-vacuous`.**
  - NDEBUG closes: root `-UNDEBUG` plus per-target `-UNDEBUG`, and the consensus headers refuse to compile under NDEBUG.
  - Default features close: a build without `history` fails to link `specied`, and a daemon without it fails the VK preflight.
  - The alternate panic strategy is the gap:
    - The shipped `libspecie_fold.so` and `specie-proverd` take their panic strategy from any cargo config or `CARGO_PROFILE_RELEASE_PANIC`, and the cmake build does not scrub these.
    - The only runtime pin (`panic_unwind_pinned`) cannot fail, because `cargo test` always builds test units and their dependencies with unwind.
    - So the configuration the tests exercise is not tied to the shipped one on this axis.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `C++ SPECIE_TEST_SEAMS sites are behaviour-neutral and off by default`. Closes. `CMakeLists.txt:34-39`: `option(BUILD_TESTING ... OFF)`, and the define is added only when it is ON. Sites: `bridge_state.cpp:103,113,219,301,441`; `bridge_state.hpp:75,198,264`; `node_context.cpp:228,3777,5578`; `node_context.hpp:514,521,533,946`; `coin_state.cpp:424,509,633`; `coin_state.hpp:69`; `registry_tree.hpp:189`. All are counters, test seeders, a snapshot replacer or a `bad_alloc` injector.
- Inside A: `Unguarded verdict-affecting test hooks are unreachable on value-bearing networks`. Closes.
  - `TestSetSkipPoWChecks`, `TestSetSkipContextualChecks`, `TestJumpOutOfIbd` and `TestResetIbd` throw off REGTEST (`chainstate_manager.cpp:1227-1257`).
  - `EnableMock{Verifier,Producer}` return false off REGTEST (`node_context.cpp:4060-4079`), and `-provemock` / `-verifymock` turn that into `InitError` (`init.cpp:525-534`).
  - `setmocktime` is REGTEST-only (`node_rpc.cpp:2440-2455`).
  - `SetRequireReleaseVerifyForTest`, `SetSuppressActivationForTest` and `SetMonotonicNowForTest` have no non-test caller (grep over `node/src`, `miner`, `wallet`), and no RPC or CLI wiring.
- Inside A: `Rust forge switches are constant-default without their feature`. Closes. Each `cfg(not(feature=…))` fallback was compared with the thread-local initialiser: `forge_matured_word`, `FORGE_HEIGHT_PI`, `forge_unchecked_placement`, `forge_lock_word_delta`, `forge_leaf_slots`, `forge_lock_fold_words`, `escape_v1_register`, `forge_truncated_lock`, `forge_preprocessed_cell`, `forge_ignore_caps`, `release_slot`, the fold `testkit` balance and mint forges, `skip_native_final_poly_check`, the p3-fri `FORGE_FINAL_POLY_DELTA` (adds 0) and `fork_pair_table` (falls through to `production_pairs()`).
- Inside A: `Test seams do not reach the shipped Rust artifact through feature unification`. Closes. The shipped build is `cargo build --locked --release -p specie-fold --lib --bin specie-proverd` (`cmake/Rust.cmake:110-121`) with resolver 2. Dev-dependency features (`specie-fold/test-seams`, `specie-prover/test-fixtures`) apply only to test, bench and example targets.
- Inside B: `Node-verdict Rust surface has no debug-only or overflow-reliant check`. Closes (argument B below).
- Inside B: `Peer-supplied field limbs are canonical-checked before any debug-asserted constructor`. Closes. `word_from_bytes_checked_12`, `word12_from_bytes_le` (explicit `< ORDER`), `Header::pow_words` `root()`, `decode_proof_canonical`, and `decode_verifier_only_canonical` (re-encode equality).
- Inside C: `Shipped C++ targets keep assertions under Release` — closes (argument C.1).
- Inside C: `Shipped feature set carries every binding check` — closes (argument C.2).
- Inside C: `Shipped Rust artifact unwinds on panic, and the test configuration proves it` — **gap** (argument C.3, issue filed).

**Context loaded**:
- Process docs; `security-properties.md` (paragraph, scope, lines 190-213); `context/specie/TARGET.md`; `missing.md`.
- `failure-modes.md`:
  - line 12 (mode flags);
  - line 45 (height mod p under an optional feature);
  - lines 318-327 (ambient context and test seams);
  - lines 366-369 (native panic, debug-only shape checks);
  - lines 425-464 (trust boundary, including 432 panic strategy, 447, and 452-462 build-feature divergence).
- `code-locations.md`:
  - `node_context.{hpp,cpp}` test seams (lines 59, 75, 102, 460, 495-496, 513);
  - `mock_aggregate.hpp` (354-357);
  - `init.cpp` (453-455);
  - `poseidon2_w24.hpp` NDEBUG guard (702);
  - fold `testkit` / `native` / `prove` seams (1615, 1626-1627, 1657-1659, 1679-1682);
  - validity `Cargo.toml` features (1378-1380);
  - vendored `monty-31` `from_canonical_u32` (1395);
  - p3-uni-stark `check_constraints` (1409);
  - `digest_w24` `FORGE_IGNORE_CAPS` (887);
  - `forge_write_at` (951-953).
- `spec-statements.md`: `#p3mod-test-forge-gating`, the p3 height-1 refusal statement (line 1265), and the Verus debug-assert discharge statements (1649-1655).
- **Code read directly:**
  - Build: `CMakeLists.txt`, `node/CMakeLists.txt:1-300`, `node/test/CMakeLists.txt:1-40, 670-800`, `cmake/Rust.cmake`, `cmake/{BitcoinShell,Secp256k1,Libevent}.cmake`.
  - Manifests and toolchain: `prover/fold/Cargo.toml`, `prover/fold/specie-fold/Cargo.toml`, `prover/fold/specie-fold/build.rs`, `prover/validity/Cargo.toml`, `rust-toolchain.toml`.
  - CI: `ci/check_panic_unwind.sh`, `ci/prover-gate.sh` (cargo invocations), `ci/node-gate.sh` (cmake args), `ci/release.sh`, `RELEASING.md`, `prover/fold/ci/cdylib_boundary.sh`.
  - Fold: `abi.rs:1-290, 600-800`, `screen.rs:1-280`, `vk.rs:50-260`, `encoding.rs:40-75`, `pipeline.rs:178-187, 1575-1610`, `config.rs:190-230`, `fold_core.rs:878-915`, `canonicity.rs:490-584, 1010-1111`, `native.rs:300-333`, `sample_cache.rs:75-100`, `prove.rs:150-166, 340-445, 727-780, 1230-1236`, `fold_cache.rs:450-485`, `lib.rs`, `work_inline_lab.rs` head, `testkit.rs` head.
  - Validity: `state_machine.rs:120-215`, `signing_domain.rs:20-110`, `header.rs:150-230`, `bridge_verify.rs:60-100`, `hash.rs:30-40`, `exec_root.rs:70-120`, `digest_w24.rs:30-60`, the `air/block_tx24.rs` forge blocks (1160-1340, 1555-1600, 3270-3290), and `air/bridge_block24.rs:375-415`.
  - Vendored: `p3-uni-stark/src/prover.rs:30-130`, `plonky3/monty-31/src/monty_31.rs:180-210`, `plonky3/fri/src/prover.rs:14-130` and `Cargo.toml`, plonky2 `plonk/verifier.rs:1-80`, `fri/verifier.rs:15-60`, `fri/validate_shape.rs`, `hash/merkle_proofs.rs:100-140`, `gadgets/split_base.rs:50-75`, `gadgets/split_join.rs:27-165`.
  - Node: `chainstate_manager.cpp:1215-1260`, `validation_shim.cpp:90-115`, `node_context.cpp:224-236, 3772-3790, 4005-4085, 5572-5592`, `coin_state.{hpp,cpp}` seam sites, `bridge_state.cpp` seam sites, `init.cpp:150-260, 340-365, 420-560`, `release_verifier_fold.cpp:57-84`, `block_manager_adapter.cpp:30-50`, `poseidon2_w24.hpp:15-35`, `state_engine.hpp:20-40, 215-235`, `node_rpc.cpp:2440-2455`.
- **Earlier runs used as research:** `verifier-absence-buildconfig-parents.md`, `canonicity-limb-intwidth-hashprim-children.md`, `loaded-build-constants-fri-mode-daemon-handshake-children.md` (for `-provefri` refusal off regtest), and the issue `linked-fold-verifier-build-not-bound-to-designated-profile-build.md`.

**Argument summary**

*A. Production builds exclude test seams.*

Claim (strongest reading). Consider a node built the documented way (`-DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=OFF`, `libspecie_fold.so` and `specie-proverd` from `cargo build --release` without extra features), or any node running on a value-bearing network (MAIN or TESTNET), whatever the build. No mock verifier, forge hook, test-seam builder, test define or test flag can change a witness the prover builds, a constraint the circuit enforces, or a verdict the node renders.

Adversary: a peer, miner, registrant or relayer, who can send bytes, RPC (if exposed) and P2P messages, but cannot edit the operator's command line or build environment.

1. **C++ compile-time seams.**
   - `SPECIE_TEST_SEAMS` is defined only under `BUILD_TESTING`, which defaults OFF (`CMakeLists.txt:34,37-40`).
   - The 17 guarded sites listed in the sub-leaf are all counters (`m_reg_root_computes`, `m_encode_calls`, …), seeders (`SeedBridge*`, `SeedRegWords*`), a snapshot replacer, or `bad_alloc` throwers. In the shipped build they are absent. In the tested build they run only when a test calls them. None guards a check, so removing them removes no check.
   - `SPECIE_FEE_TEST_NODE` (changes `nBaseFeeTargetPayload` on regtest params) is defined only on `specied_fee_fixture` in `node/test/CMakeLists.txt:11-13`, built only with tests, and it also refuses non-REGTEST (`init.cpp:248-253`).
   - `SPECIE_CRASH_INJECT` is defined only on the `*_inject` library twins (`node/test/CMakeLists.txt:22-40`). `crash_inject.cpp` is a no-op translation unit without it.
2. **C++ runtime seams in production classes.**
   - The verdict-affecting ones are the PoW and contextual skips, the mock aggregate verifier and producer, `setmocktime`, and the release-verify requirement toggle. The first three are guarded on `ChainType != REGTEST` (throw, return false, or RPC error).
   - `ChainType` comes from compiled chainparams selected by `-chain`. A peer cannot change it.
   - The remaining setters have no non-test caller. I grepped `node/src`, `miner` and `wallet` for each symbol: only declarations and definitions, plus `init.cpp` for `EnableMock*`. RPC tables (`node_rpc.cpp:3510` area) expose none of them.
   - Mock flags on a value-bearing network cause `InitError` before `Startup` (`init.cpp:525-536`).
3. **Rust compile-time seams.**
   - Features: `test-seams = ["p3-fri/test-forge", "specie-prover/test-fixtures"]`, `fault-injection`, `test-fixtures`. They are enabled only by the self dev-dependencies (`specie-fold/Cargo.toml` `[dev-dependencies] specie-fold = { features = ["test-seams"] }`; `prover/validity/Cargo.toml` likewise).
   - With resolver 2 (fold workspace, explicit) and edition-2024 resolver 3 (validity), dev-dependency features are not activated for `cargo build --lib --bin`. That is exactly the shipped command (`cmake/Rust.cmake:110-121`, also `:151-160` for extra profiles). `RUSTFLAGS` cannot add `--cfg feature=…`, since cmake unsets it.
   - Without the feature, every accessor returns the constant default, and the setters do not exist. With the feature but unset, every accessor returns the same default (thread-local initialisers matched one-for-one, sub-leaf above).
   - The tested build therefore computes the same witnesses and constraints as the shipped one unless a test sets a forge.
   - Structural confirmation: `fold_vk_pin` (`ci/prover-gate.sh:331`) builds the circuit in the test (seams-on) configuration and compares it with the committed VK produced by `gen_fold_vk`, a no-dev-deps binary build. A seams-only constraint would break that pin. (The committed fold VK and profile await the known 23/59/62 rebake; that does not affect this structural argument.)
4. **Production use of `testkit` / `work_inline_lab`.**
   - These modules are `pub` and compiled into the production library. Production circuit construction calls non-`_for_test` builders from them (sample builders, `MembershipAir`, `TransitionAir`, `work_inline_lab::direct`).
   - The `testkit.rs:1-7` header promises only that `_for_test` functions are never on a production path. The only `_for_test` symbol reached from production code is `sample_cache_pristine_for_test`, which is under `test-seams`.
   - Forge accessors consulted by the composed builders are constant-default. Whatever these modules build is pinned by the VK.
   - Conclusion: this is documentation drift (same shape as the filed `state-machine-rs-declares-test-only…`), not a seam. Not filed again.
5. **Environment and CLI test flags in Rust.** The environment reads in production code are:
   - logging and profiling: `FOLD_BUILD_WHY`, `SPECIE_FOLD_DEBUG`, `SPECIE_RELEASE_PROFILE`, `WRAP_PROFILE`, `SPECIE_BRIDGE_SUBPROFILE`;
   - cache control: `SPECIE_FOLD_CACHE_DIR`, `SPECIE_FOLD_SAMPLE_CACHE`, `SPECIE_FOLD_WRAP_CACHE`;
   - `SPECIE_GPU_MERKLE`, inside `cfg(feature="gpu")`;
   - `SPECIE_FOLD_PROD` (FRI mode).

   FRI mode is set explicitly by the node before use, and `-provefri != 0` is refused off REGTEST (sibling leaf, already argued). Cache paths are anchored to the pin in FRI mode 0. None changes a node verdict on a value-bearing network.

Failure-mode cross-check:
- FM323 / FM324 (seam defined tree-wide by `BUILD_TESTING`): true for the tested tree, but every site is neutral and the shipped tree is OFF.
- FM325 (`*ForTest` outside a guard): present but unreachable (step 2). The fragility is recorded below as out-of-scope.
- FM225 / FM277 (mock verifier reachable): REGTEST-only.

Tests or fault injections that would confirm:
1. `strings build/specied | grep -c SeedBridgeForTest` in a `BUILD_TESTING=OFF` tree should give 0.
2. `specied -testnet -verifymock` should give `InitError`.
3. Build `specie-fold` with and without `--features test-seams` and run `gen_fold_vk --full` and `specie_fold_release_profile_pin` on both. The outputs should be identical.
4. `nm -D libspecie_fold.so | grep -i forge` should be empty (forge symbols are Rust-mangled and not exported anyway). Better: `cargo build --release -p specie-fold --lib -v` and check that no `--cfg feature="test-seams"` appears.

*B. Release-profile semantics agreement.*

Claim. For every input, the Rust code that the node links (`libspecie_fold.so`, which includes `specie-prover` as an rlib) and that the prover runs (`specie-proverd`) makes the same accept/reject decision, with no reduce, truncate or wrap, in the shipped release profile as in any test build. That decision also matches the C++ node. Concretely: no consensus or binding check is a `debug_assert!` or `cfg(debug_assertions)` block, and no consensus arithmetic depends on overflow checks to reject.

1. **Shipped and tested profiles.**
   - The fold workspace declares only `[profile.test] opt-level = 3` (`prover/fold/Cargo.toml`). The shipped `--release` therefore has `debug-assertions = false`, `overflow-checks = false` and `panic = unwind` by default.
   - The validity `[profile.release]` (`debug = 1`, `lto = "thin"`) is ignored inside the fold workspace and changes no semantics.
   - Every gate test runs `cargo test --release` (all invocations in `ci/prover-gate.sh`, `ci/conformance.sh`, `ci/formal_audit.sh`, `ci/rebake*.sh` and `ci/release_acceptance.sh` carry `--release`; no non-release `cargo test` appears in `ci/`). That uses the `bench` profile, which inherits from release, so overflow and debug-assertion semantics match the shipped build.
   - So "test build" and "release build" agree by configuration, provided the environment does not override them (see C.3). What remains to show is that no check needed for agreement with C++ is debug-only, since such a check would be absent from both.
2. **Node-verdict Rust entry points**, from the `no_mangle` census in `abi.rs`:
   - `specie_verify_aggregate`:
     - Null and empty checks.
     - `verify_aggregate_impl`. Its only `debug_assert!` (`abi.rs:107`, genesis root and id nonzero) guards caller wiring; the node always passes compiled genesis constants.
     - VK, aggregate and verify, each under `catch_unwind`.
     - PI comparisons by `as_canonical_u32` equality and length `<` checks on constants.
     - `Header::pow_hash` rejects root limbs `>= ORDER` explicitly (`header.rs:160-167`) before `F::new`.
     - `id_groups_kb` builds 16-bit values.
     - `network_of_genesis`.
     - History anchor equality under `history`; C.2 shows this is redundant with the in-circuit derivation.
   - `specie_accept_batch_release_stateless`:
     - `Network::from_id`.
     - `word_from_bytes_checked_12` on every Word.
     - `n_rel ∈ [1, MAX_BRIDGE_PROOFS]` before `4 + n_rel*156` is computed, so there is no overflow.
     - `screen::accept_batch_release_inner`. `check_release_amount` checks `gross > u32::MAX` and `> MAX_RELEASE_AMOUNT`. `release_fee` uses `u128` and `checked_sub`. `sec_fee_bps` and `domain_limbs` index tables with a clamp.
     - `verify_batch_burn_wrap` repeats the range checks, then `verify_supplied_wrap` (length bounds, cap-height compare, canonical VK decode, commit compare, verify under `catch_unwind`), then `pis.len() == BATCH_WRAP_NUM_PIS` before indexing.
     - `batch_statement_digest` → `amount_word_12` uses an `assert!` (not debug) of `<= A_MAX`, already guaranteed.
   - `specie_verify_history_receipt`: RPC-only, not a block verdict. It uses `checked_add`, and the path length is bounded at `HIST_PEAKS`.
   - Vendored plonky2 native verify:
     - `validate_proof_with_pis_shape` → `validate_fri_proof_shape` uses `ensure!` on cap heights, evals per oracle, Merkle proof lengths, step count, `evals.len() == arity` and final-poly length (`fri/validate_shape.rs`).
     - That makes the `debug_assert_eq!(evals.len(), arity)` in `compute_evaluation` (`fri/verifier.rs:31`) redundant on every input.
     - Field limbs are protected by canonical re-encode equality (`encoding.rs:62-72`, `vk.rs:54-61`). The reader's `from_canonical_u32` (debug panic / release reduce) therefore gives a reject in both profiles: a panic is caught, and a reduced value fails re-encode.
3. **All 79 `debug_assert` sites in `fold/specie-fold/src` and `validity/src`** (full list, not a sample):
   - **Witness generation.** `block_tx24.rs` ×24 (`build_from_witnesses`, `public_inputs_*` layout, `fill_fork_domain`, one layout constant in `eval`), `bridge_block24.rs` ×5, `balance_weld24.rs` ×2, `base_fee_next_model.rs` ×4, `multi_wots_batch24.rs` ×2, `digest24.rs`, `digest_var24.rs`, `word_cmp24.rs`, `header_pow24.rs`, `expand_msg24.rs`, `txmsg_fold24.rs`.
   - **Producer / prover state.** `indexed_tree_w24.rs` ×6, `prove.rs` ×2 (one-slot-per-seg push invariants), `pipeline.rs` ×3 (fixture asserts), `trace_check.rs`.
   - **Serializers.** `tx_wire.rs` ×9, `xmss_sig.rs` ×2, `xmss_w24.rs`, `header.rs:185`.
   - **Circuit construction with constant sizes.** `gadgets.rs:218-219`.
   - **Daemon status frame length.** `server.rs:328`.
   - **KAT-only Rust ASERT.** `difficulty.rs` ×2; Verus also discharges these (`#verus-asert-debug-assert-discharge`).
   - **KAT-only helpers.** `exec_root.rs` ×4: `op_word_12_*` / `exec_leaf_12_*` have no production caller (only `gen_conformance`).
   - **`history_w24.rs:84`** (`!carry`): the existing issue `node-has-no-native-cap-at-hist-max-height-aggregate-does`.

   None is on the node-verdict surface. On the prover side, a release-mode violation produces a witness that the circuit rejects. That is a completeness concern only, and it is the same in tests because they also run `--release`.
4. **`cfg(debug_assertions)` in vendored proof code.** The only occurrence is `p3-uni-stark/src/prover.rs:39-41,58-60,78-80,92-93`, the debug constraint checker. It is prover-side: a release prover commits to an unsatisfied trace, and the in-circuit verify or native OOD check fails. The height-≥2 soundness refusal next to it is a plain `assert!` (`prover.rs:96-100`). The plonky2 gadget `debug_assert`s (`split_join.rs:93,155`, `split_base.rs:62`) are in witness generators or circuit-construction sizing. Constraints are fixed by the pinned VK.
5. **Circuit constants built with `from_canonical_*`** (it truncates `u64` to 32 bits and reduces in release). I grepped every non-literal site in fold and validity, 241 in all. Arguments are bounded:
   - `1u64 << j` with `j < log_max_height`;
   - `BASE_FEE_GENESIS` limbs, masked to 16 bits;
   - degree bits;
   - cap lengths;
   - 16-bit id groups;
   - history `count <= 2^24`;
   - testkit fixtures.

   No in-circuit constant silently differs from its native integer.
6. **C++ side.** The C++ node keeps `assert` on in every build (C.1). It is not Rust-profile dependent. Disagreement with C++ would need a Rust-only debug check, and step 3 rules that out.

Failure-mode cross-check:
- FM457 (debug-only check, or `from_canonical` truncation, on a consensus value): absent on the verdict surface, by steps 2 and 5.
- FM369 (shape check only as `debug_assert` or `zip_eq`): plonky2 native verify validates shape unconditionally. The p3-uni-stark verifier is never run by the node (prover-side native OOD only).
- FM366 (native panic on reachable input): every node-reachable Rust panic is inside `catch_unwind`, except the pre-verify parsing in `specie_verify_aggregate`, which is panic-free on its input domain.
- FM456 (member-crate profile ignored): true for validity's `[profile.release]`, but semantically inert.

Tests or fault injections that would confirm:
1. Run `cargo test` (debug) on `release_boundary_battery`, `native_gate_negatives`, `wire_fuzz_bridge`, `vk_canonical_tests`, `canonical_tests` and the C++ `release_accept_kat_test` / `fold_aggregate_kat_test` built against a debug `.so`. Every verdict should equal the `--release` run, and any difference names a debug-only check.
2. Feed `specie_verify_aggregate` the KAT aggregate with one public-input limb set to `v+p`. Expect rc 3 in both profiles.
3. Mutation: change `ensure!(evals.len() == arity)` in `validate_fri_proof_shape` to `debug_assert!`, then run `wire_fuzz_bridge` in release. Expect the fuzz to find a mis-paired opening. This shows the unconditional check is load-bearing.

*C. Build-configuration independence of consensus checks.*

Claim. For each configuration the project ships, every consensus and binding check the tested configuration carries is present and behaves identically, and the tests exercise the configuration that is shipped. Configurations considered:
- `specied` under CMake `Release` / `RelWithDebInfo` (assertion handling);
- the fold `.so` and daemon with default features, CPU profiles baseline / avx2 / avx512, or `--no-default-features` through `SPECIE_FOLD_PREBUILT`;
- whatever panic strategy and profile settings the cargo build ends up with.

1. **NDEBUG** — closes.
   - The root CMake defaults `CMAKE_BUILD_TYPE` to Release and adds `add_compile_options(-UNDEBUG)` (`CMakeLists.txt:24-28,50`). On the compile line this comes after `CMAKE_CXX_FLAGS_RELEASE` (`-DNDEBUG`), and GCC and Clang apply `-D` / `-U` in order.
   - The targets created before line 50 carry their own `-UNDEBUG`: `leveldb`, `bitcoin_shell` (`cmake/BitcoinShell.cmake:115,220`). `specie_libevent` is INTERFACE only.
   - Every node target, `specied` and `blake3` is created in `node/CMakeLists.txt` after line 50 and also carries a per-target `-UNDEBUG`.
   - `poseidon2_w24.hpp:17-20` / `xmss_w24.hpp` refuse to compile under NDEBUG, and `SPECIE_ENSURE` aborts unconditionally.
   - The only `#ifndef NDEBUG` block in the node (`block_manager_adapter.cpp:40-50`) is a read-after-write self-check of body storage, not a consensus check.
   - The node gate builds `Release` or `RelWithDebInfo` (`ci/node-gate.sh:91-97`), and both are covered by `-UNDEBUG`.
2. **Default features disabled** — closes.
   - The only default fold feature is `history`. Without it:
     - (a) the fold circuit lacks the history PIs and the `< 2^24` height bound (`canonicity.rs:559-578, 1086-1105`), so its VK differs and a daemon built that way fails the startup VK-digest preflight (`init.cpp:476-494`);
     - (b) `libspecie_fold.so` lacks `specie_verify_history_receipt`, which `specied` references unconditionally (`history_receipt_verifier_fold.cpp:31`, compiled into `specied`), so the link fails;
     - (c) the in-process verifier would skip the native genesis-history-anchor compare (`abi.rs:173-186`). That compare duplicates an in-circuit weld (`derived_anchor` from `id_initial`, which is natively checked against the pinned genesis id), so the circuit keeps the binding.
   - FM45 (height mod p bound only under an optional feature): the production lane also applies `c_canonical_msg_word(new_height)` unconditionally (`canonicity.rs:1106`).
   - Validity has no default features. `gpu` and `simd-avx512` are prover arithmetic choices, not checks; their equivalence belongs to the "Host independence" sibling and the existing designated-build issue.
3. **Alternate panic strategy** — **gap.** Node verdicts depend on `catch_unwind`:
   - aggregate decode and verify map a panic to rc 2/3/4, a positive reject;
   - a panic anywhere in the release screen maps to -3;
   - `verify_supplied_wrap` maps a panic to `false`, a positive reject.

   The supporting chain fails at two steps:
   - (a) **The shipped artifact's panic strategy is not pinned.** `ci/check_panic_unwind.sh` greps three manifests. The cmake build scrubs only `RUSTFLAGS` and `CARGO_ENCODED_RUSTFLAGS`, so `CARGO_PROFILE_RELEASE_PANIC`, `CARGO_BUILD_RUSTFLAGS`, `CARGO_TARGET_*_RUSTFLAGS`, `$CARGO_HOME/config.toml` and any ancestor `.cargo/config.toml` still take effect.
   - (b) **The runtime pin cannot fail.** `panic_unwind_pinned` claims "Under abort the test binary aborts". But cargo ignores `panic` for test targets and builds their dependencies with unwind (Cargo reference, profiles, `panic`; only `-Zpanic-abort-tests` differs).
   - Nor does any startup check query the library.

   So "the configuration tests exercise is the one shipped" does not hold on this axis. Filed as `fold-panic-strategy-unpinned-on-shipped-cdylib-runtime-pin-test-is-vacuous` (Low, configuration-dependent). The same mechanism lets `CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS` / `OVERFLOW_CHECKS` differ from the tested settings. By B.2-B.3 that is verdict-neutral, but it should be pinned together with the panic strategy.
4. **Tested Rust configuration versus shipped.**
   - Rust gate tests always run with `test-seams` and `test-fixtures` unified (dev-deps). By A.3 that is behaviour-identical unless a test sets a forge.
   - The C++ KAT tests (`fold_aggregate_kat_test`, `fold_history_receipt_kat_test`, `release_accept_kat_test`, `node/test/CMakeLists.txt:692-800`) link the same `specie_fold` imported target, built by the same command as for `specied`. They therefore exercise the shipped no-seams artifact on the verify and screen ABI.
   - `derust_equivalence_test` links the validity staticlib from a separate workspace build (`lto = "thin"`). Same source, no features, semantically identical.
5. **CPU profiles, prebuilt and daemon identity.** These are owned by the sibling leaf "Loaded verifier code is the designated build" and its issue `linked-fold-verifier-build-not-bound-to-designated-profile-build`. Cited, not re-filed.

Tests or fault injections that would confirm:
1. `CARGO_PROFILE_RELEASE_PANIC=abort cargo test --release --test panic_unwind_pinned` passes, which shows the pin is vacuous.
2. Build `specie_fold_build` with that variable, then run `fold_aggregate_kat_test` with a reader-panicking aggregate. Expect the process to abort, where an unwind build gives rc 3.
3. `-DCMAKE_BUILD_TYPE=Release` compile commands (`compile_commands.json`) show `-DNDEBUG ... -UNDEBUG` in that order for every node source.
4. `cargo build --release -p specie-fold --no-default-features --lib` followed by linking `specied` should fail with undefined `specie_verify_history_receipt`.

**Issues filed**:
- `audits/native-circuit/issues/plausible/fold-panic-strategy-unpinned-on-shipped-cdylib-runtime-pin-test-is-vacuous.md` (Low)

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- Unguarded public test setters on production classes (`NodeContext::SetRequireReleaseVerifyForTest`, `SetSuppressActivationForTest`, `SetMonotonicNowForTest`, `BlockDb::TestSet*`, `BodyStore::TestSet*`) have no production caller today. The risk is future wiring, and the parent run already noted it. Not a current violation.
- `abi.rs:107` `debug_assert!` sits outside `catch_unwind` inside an `extern "C"` call. In a debug build, an all-zero genesis argument would panic across the FFI boundary and abort. The node never passes zeros, so this is unreachable.
- `exec_root.rs` `op_word_12_release` / `op_word_12_txbound` silently truncate `gross >> 16` and reduce `idx` in release if their debug preconditions fail. They are used only by `gen_conformance` with fixed inputs, but a KAT generated from an out-of-range value would differ from the C++ node without warning.
- `testkit.rs` / `work_inline_lab.rs` are public production modules whose names and docs say "test lane". This is documentation drift, the same shape as the filed `state-machine-rs-declares-test-only…`.
- `RELEASING.md`: a release is a source commit plus evidence. No script builds the operator's `specied`, so "the build the project ships" is whatever each operator's environment produces, which is the root of C.3.

**Items to add to enumeration lists** (proposals only, not applied):
- **To `security-properties.md`** (under line 213): add a leaf, "Shipped artifact build settings are pinned and attested at startup — panic strategy, debug-assertions, overflow-checks and enabled features of the linked fold library and daemon are fixed against environment and cargo-config overrides and reported by the library, and the node refuses a mismatch on value-bearing networks."
- **To `failure-modes.md`** (under line 432 or 458):
  - "Runtime self-test of a build setting (panic strategy, debug-assertions) is compiled by `cargo test`, which forces its own settings (unwind for test units and their dependencies), so the test cannot observe the shipped artifact's setting."
  - "Build wrapper scrubs `RUSTFLAGS` but not `CARGO_PROFILE_*`, `CARGO_BUILD_RUSTFLAGS`, `CARGO_TARGET_*_RUSTFLAGS` or ancestor `.cargo/config.toml`, so operator environment changes shipped codegen semantics."
- **To `code-locations.md`**:
  - `ci/check_panic_unwind.sh` (source-level panic guard; three manifests only);
  - `prover/fold/specie-fold/tests/panic_unwind_pinned.rs` and `prover/validity/tests/panic_unwind_pinned.rs` (runtime pins, vacuous under cargo test);
  - `prover/fold/specie-fold/build.rs:85-115` (`class_cache_build_id`: hashes in-repo `.cargo/config.toml` and build environment into a cache id only);
  - `node/test/CMakeLists.txt:11-13` (`specied_fee_fixture`, `SPECIE_FEE_TEST_NODE`);
  - `node/src/node/init.cpp:212-219, 248-253` (`SPECIE_FEE_TEST_NODE` regtest param override);
  - plonky2 `fri/validate_shape.rs` (`validate_fri_proof_shape`, the unconditional shape check that makes `fri/verifier.rs:31`'s `debug_assert` redundant).
- **To `spec-statements.md`**: none.

**Missing from targets**: a cargo, cmake and C++ toolchain, to run the confirming experiments above: vacuity of `panic_unwind_pinned` under `CARGO_PROFILE_RELEASE_PANIC=abort`; an abort-built `.so` against a reader-panicking aggregate; debug versus release verdict comparison of the release and aggregate KAT tests. This is already recorded generically in `missing.md`. Also missing: the crates.io and cargo documentation for the exact nightly (`nightly-2026-10-08`), to confirm that this cargo still forces unwind for test-unit dependencies. That is stable cargo behaviour to date; I did not verify it locally.

**Ambiguities / uncertainties**:
- For C.3, I read "each configuration the node and prover ship" as including builds affected by the operator's cargo environment, because the project ships source and no binaries (`RELEASING.md`). If the coordinator reads "ship" as only the designated reference build in `verifier-profile.json`, C.3's gap reduces to the vacuous-test half (tests do not prove the setting) and stays Info/Low.
- The claim that cargo forces `panic = unwind` for test targets and their dependencies comes from the Cargo reference and cargo's `UnitFor` / `PanicSetting` design. It was not run here (no toolchain).
- B's argument covers the node-verdict surface fully. On the prover side it argues only that profile differences change completeness or failure classification, not soundness. It relies on the gate running `--release` everywhere, which I checked by grep over `ci/`.
