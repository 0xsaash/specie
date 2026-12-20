# Sub-property Audit Run: Verifier absence and build-configuration agreement

**Batch**: `security-properties.md#node-prover-trust-boundary-and-build-agreement` (line 200). Items at lines 209 and 210.

## Items audited

These are for the coordinator to tick. Each label is echoed with its description.

- A (Verifier absence never yields acceptance; line 209): **Argument closes on value-bearing networks (MAIN and TESTNET). No new issue.** I traced every path where a verifier can be absent: a fold-free build, a null aggregate or release verifier, an unreachable daemon, a missing VK, a panic, a mock verifier, and a skipped verify. Each one ends in a refusal to start, a withheld block (`TransientUnavailable`, `ConfigUnavailable` or `Pending`), or `ENGINE_POISONED` (halt). None ends in `Covered`, `COMMITTED` or a coverage cursor or latch. The only "unavailable means skip" branch is the regtest one (`bridge_state.cpp:695`, `!require_verify`). It is unreachable when `ChainType != REGTEST`.
- B (Build-configuration agreement; line 210): **B's own claim holds by static reading, and its three children compose to it. No new issue.** The depth of child B.2 (release-profile semantics) was sampled, not swept. That depth belongs to B.2's own dispatch. C++ side: every `SPECIE_TEST_SEAMS` site is behaviour-neutral, all consensus targets are compiled after the tree-wide `-UNDEBUG`, and `specied` is always built with `SPECIE_HAVE_FOLD`. Rust side: the shipped artifact is `cargo build --locked --release -p specie-fold --lib --bin` with RUSTFLAGS unset. Seams and forges are reachable only through the self dev-dependency. The prover gate runs `cargo test --release`, so tests use release semantics. The `history` feature and the `simd-avx512` feature are pinned by the VK, by link, or by the sibling "designated build" leaf.

## Items deferred
- None of the labelled items.
- Scope hint for the B children's own dispatches:
  - **B.2 (release-profile):** sweep the debug-only checks in the node-linked verify and screen code. There are 79 `debug_assert` sites in `prover/fold/specie-fold/src` and `prover/validity/src`, plus the vendored plonky2 and p3 `debug_assert`s on the verify path and the `p3-uni-stark/src/prover.rs` `cfg(debug_assertions)` constraint checker. I sampled about 60 of the fold and validity sites. All of them were witness-generation, serializer or circuit-construction invariants on the prover side. None was a node verdict. The exhaustive sweep is still open.
  - **B.1 (test seams):** the `pub mod testkit` / `work_inline_lab` question below.

## Items skipped
- None.

## Sub-leaves identified
These were argued individually in this run. They are proposals only and were not added to the list.

- Inside A: `Startup refuses a value-bearing node that has no aggregate or release verifier.` Argument closes.
  - `init.cpp:346` sets `value_bearing = ChainType != REGTEST`. `-aggproof=0` is refused on value-bearing networks (`init.cpp:355-361`).
  - `want_verify = (value_bearing || -aggproof) && !mock_agg` (`init.cpp:425`), so a real `FoldVerifier` or `VerifierClient` is installed (`init.cpp:503-512`).
  - The release verifier is installed whenever `want_release_verify` is set (`init.cpp:513-516`).
  - `Startup` refuses `m_require_release_verify && !m_release_verifier` (`node_context.cpp:477-485`).
  - The fold-free `#else` branch refuses value-bearing networks (`init.cpp:518-524`). `specied` itself always defines `SPECIE_HAVE_FOLD` (`node/CMakeLists.txt:268-272`).
- Inside A: `Mock verifiers are reachable only on regtest.` Argument closes.
  - `EnableMockVerifier` and `EnableMockProducer` return false unless REGTEST (`node_context.cpp:4060-4079`).
  - `-provemock` and `-verifymock` turn that false into `InitError` (`init.cpp:525-534`).
  - With a mock flag on a value-bearing network, `want_verify` is false, but startup still fails at the mock enabler, so no node runs with neither verifier.
- Inside A: `Aggregate-verifier unavailability withholds and never covers.` Argument closes.
  - `NullVerifier` returns -1. `FoldVerifier` returns `VK_UNAVAILABLE` (2) when `FoldVkFor` is empty. `ProverClient::Verify` returns -1 for `!m_ok`, a failed transport, op status != 0, a bad frame size, or a verdict outside [0,5] (`prover_client.cpp:737-803`).
  - `ClassifyAggCoverage` maps rc<0 to `TransientUnavailable` and rc 2 to `ConfigUnavailable`. Only rc 0 is `Covered` (`node_context.cpp:4202-4215`).
  - `AggproofVerdict` stops at the first rc<0 or rc 2 and returns it without falling through to `Covered` (`:4268-4273`).
  - The gate `SetCoverageGate` returns `AggCovered(v)` (`node_context.cpp:551-560`). `ConnectTip` returns `ABORT_UNCOVERED` (`chainstate_manager.cpp:773-777`).
- Inside A: `Coverage caches are populated only after rc == 0.` Argument closes.
  - Every writer of `m_agg_verified_ancestors`, `m_agg_active` and `m_agg_acquiring` is gated on a verify returning 0:
    - startup restore (`:786-793`);
    - `AggproofVerdict` (`:4262-4267`);
    - `VerifyStoreAggImpl`, both for fresh writes and for re-adopting a held aggregate (`:4527-4533`, `:4568-4602`);
    - producer adoption (`:4917-4924`).
    - The verified-set membership shortcut also requires the store to still hold the bytes.
  - The writes that are not gated on a verify only clear or retreat a cursor: `CommitAggregate` and reorg (`:4636-4662`, `:5113-5124`).
  - `CoverageHeight()` counts held aggregates without verifying them. It feeds only RPC status, mining waits and serving (`:1100`, `:1689`, `:4343`), never `AggproofVerdict`.
  - `m_coverage_latched` is set only after `COMMITTED`, and at recovery only over the active chain (`chainstate_manager.cpp:699-707`, `:810`).
- Inside A: `Release-verifier unavailability at connect halts.` Argument closes.
  - At height > `AGG_LAG`, `BridgeState::ApplyBlock` sets `VerifierUnavailable` when `!verifier && require_verify`. It maps any rc<0 to `VerifierUnavailable` unless rc == -100 and `!require_verify` (`bridge_state.cpp:625-697`). Missing local words become `LocalStateMissing`.
  - `BlockCommit::Connect` maps all three to `RELEASE_VERIFY_UNAVAILABLE` (`block_commit.cpp:165-169`). The sink maps that to `ENGINE_POISONED` (`coin_state_commit_sink_graft.cpp:384-385`). This matches `#csm-release-verify-unavailable`.
  - Releases at height <= `AGG_LAG` are rejected earlier (`block_prescreen.hpp:39-41`), so no unverified ramp path exists.
  - On the ABI side:
    - a panic in `specie_accept_batch_release_stateless` becomes -3, which halts the node;
    - the inner verify panics in `vk.rs` are mapped by `unwrap_or(false)` to reject;
    - no path returns 0 without `verify_batch_burn_wrap` returning `Ok` (`abi.rs:673-740`, `screen.rs:98-171`, `vk.rs:77-127`).
  - `BridgeState::ApplyBlock` is also called without a verifier (`RebuildBridgeTo`, membership, witness, template packing; `node_context.cpp:994, 1830, 3752, 5607, 5686`). Each of these either replays blocks that are already connected or is policy, never a connect verdict.
- Inside A: `Mempool and screening absence is not admission.` Argument closes.
  - `ReleaseAdmission::DryRunVerify` and `ProcessJob` treat a null verifier as `VerifierUnavailable` with `local_fault` and not admitted. rc<0 is handled the same way (`release_admission.cpp:663-747`).
  - This is policy only. Block validity is decided again at connect.
- Inside B: `Every SPECIE_TEST_SEAMS site is behaviour-neutral for consensus.` Argument closes.
  - I enumerated all guarded sites outside the tests: `registry_tree.hpp:189` (advance, KAT only), `bridge_state.cpp` (counters and `ReplaceSnapshotForTest`), `bridge_state.hpp` (seeders), `coin_state.cpp` (bad_alloc injector), and `node_context.cpp` (seeders and the projection throw).
  - None of them gates a check.
  - The shipped `specied` (BUILD_TESTING=OFF) differs from the tested one only by the absence of these hooks.
- Inside B: `The C++ assertion configuration is uniform.` Argument closes.
  - `add_compile_options(-UNDEBUG)` (`CMakeLists.txt:50`) comes before `add_subdirectory(node)`. Every node target also carries `-UNDEBUG` itself.
  - The targets created before line 50 are `leveldb` and `bitcoin_shell`, and both carry their own `-UNDEBUG`. The remaining one is libevent, which is an INTERFACE target.
- Inside B: `The shipped Rust artifact's features and profile equal the tested ones on every verdict path.` Argument closes, with B.2's depth deferred.
  - Build: `cargo build --locked --release -p specie-fold [--features simd-avx512] --lib --bin`, with RUSTFLAGS and CARGO_ENCODED_RUSTFLAGS unset (`cmake/Rust.cmake`). There is no `.cargo/config*` in the tree.
  - Default features are `history`. `test-seams` (`p3-fri/test-forge`, `specie-prover/test-fixtures`) is enabled only through the self dev-dependency (`specie-fold/Cargo.toml:57`).
  - Every forge switch compiles to a constant when the feature is off: `native.rs:308-316`, `sample_cache.rs:80-90`, `block_tx24.rs:1183-1186`, `digest_w24.rs:48`, and the p3-fri final-poly delta.
  - The prover gate runs `cargo test --release` (`ci/prover-gate.sh`), which matches the shipped overflow and debug-assert settings.
  - A build without `history` changes the fold circuit (`canonicity.rs:1086`). The daemon VK preflight then fails, and the node cannot link `specie_verify_history_receipt`.

## Context loaded
- **security-properties.md:** the property paragraph, scope and out-of-scope, and lines 180-213.
- **failure-modes.md:**
  - §Bridge release: "Release verification unavailable treated as pass" (225) and the condemn/unavailable classification block (246-251).
  - §Aggregate coverage (270-282), including "Aggregate verifier unavailable treated as pass" and "Locally produced aggregate stored ... without verification".
  - §Ambient context and test seams (318-327).
  - §Native entry points: "Connect path skips a check when a local component ... is absent" (376).
  - §Trust-boundary and linkage, including "Build-feature and configuration divergence" (425-464).
- **spec-statements.md:** #csm-release-verify-unavailable, #foldprod-coverage-never-verdict, #foldprod-daemon-guarantees, #p3mod-test-forge-gating.
- **Code read directly:**
  - `node/src/node/init.cpp:330-560`.
  - `node/src/node/node_context.cpp`: Startup 420-560 and 760-800, `RebuildBridgeTo`, the setters at 3979-4079, and the coverage, verdict, store and adopt functions 4085-4720, 4900-4935, 5100-5130.
  - `node/src/node/node_context.hpp` (seams and setters).
  - `node/src/chainstate/bridge_state.cpp:576-760` and `block_commit.cpp:1-200`.
  - `node/src/chainstate/coin_state_commit_sink_graft.cpp:257-395` and `chainstate_manager.cpp:280-300, 695-820, 1295-1310`.
  - `block_prescreen.hpp`.
  - `node/src/consensus/fold/{aggregate_verifier.hpp, aggregate_verifier_fold.cpp, release_verifier.hpp, release_verifier_fold.cpp, mock_aggregate.hpp, mock_release.hpp, prover_client.cpp:585-870}`.
  - `node/src/mempool/release_admission.cpp:650-790`.
  - `prover/fold/specie-fold/src/{abi.rs:60-290, 665-800; server.rs:50-175, 270-300; screen.rs:90-260; vk.rs:50-135; native.rs:300-330; sample_cache.rs:70-100; lib.rs}`.
  - The cargo manifests and `cmake/Rust.cmake`.
  - `CMakeLists.txt` and `node/CMakeLists.txt`.
  - `ci/prover-gate.sh` (the test invocations).
- **Earlier runs and issues used as research:** `node-prover-trust-boundary-parent.md`, plus the issues `agg-verifier-swap-keeps-coverage-cursors-and-latches`, `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs`, `linked-fold-verifier-build-not-bound-to-designated-profile-build` and `state-machine-rs-declares-test-only-but-feeds-air-and-node-release-screen`. None is re-filed.

## Argument summary

### A: Verifier absence never yields acceptance

**Claim, strongest reading.** Take any honest node on a value-bearing network, any adversary (peer, miner, registrant, relayer), and any local environment fault (daemon crash, missing VK, library panic). It never reaches either of these:
- (i) `COMMITTED` for a block whose bridge releases were not checked by the real release verifier with result 0;
- (ii) a `Covered` coverage verdict, a coverage cursor, a verified-ancestor entry or a coverage latch, unless the real aggregate verifier returned 0 for that ancestor under node-derived inputs.

By "the other side would verify" I mean the aggregate circuit, which verifies releases in-circuit and is itself verified by the node.

Ambiguity: the claim does not say whether regtest counts. I took value-bearing networks as the claim. The regtest skip is deliberate and documented (`release_verifier.hpp:1-10`).

**Steps.**

1. **Install (absence at startup).** A value-bearing node either has both a real aggregate verifier and a real release verifier, or it does not start. See the "Startup refuses" sub-leaf for the code. The authoritative anchor is `ChainType`, from compiled chainparams selected by `-chain`. Network-switching flags cannot make `value_bearing` false except by selecting regtest, and regtest has a different genesis. The setters `SetAggregateVerifier`, `SetReleaseVerifier` and `SetRequireReleaseVerifyForTest` have no production caller. A grep over `node/src`, excluding tests, found calls only in `init.cpp` and inside `NodeContext`.
2. **Runtime unavailability of the aggregate verifier.** Every "absent" outcome is negative or `VK_UNAVAILABLE`. Only rc 0 is `Covered`. `AggproofAccept` returns true only for `Exempt` (N <= `AGG_LAG`) or `Covered`.
   - The daemon path returns the daemon's verdict only when op status is 0 and the verdict is in [0,5].
   - The daemon produces verdict 0 only when `specie_verify_aggregate` returned 0 (`server.rs:122-162` and `verify_frame`).
   - Reconnects re-run `CheckVerifyVk` (`prover_client.cpp:618`).
3. **Caches cannot launder unavailability** (sub-leaf above). This includes the restart path: `m_agg_active` is restored only after a fresh rc 0 verify (`node_context.cpp:782-797`). The latch is rebuilt only over the already-connected active chain. A locally produced aggregate is written without verification (`CommitAggregate`), but it is evicted from the verified set first. It is therefore re-verified on the next `AggproofVerdict`, or adopted only after `top_verified`.
4. **Runtime unavailability of the release verifier at connect** (sub-leaf above). On value-bearing networks `require_verify` is true from `Startup` (`node_context.cpp:477-478`), so the -100 skip branch is dead. `ConnectTip` has no path to `COMMITTED` other than `m_commit.Connect`, which always runs `BridgeState::ApplyBlock` with the verifier (`coin_state_commit_sink_graft.cpp:318-329`). `m_bridge` is always constructed (`node_context.cpp:206`).
5. **Other entry points.**
   - The mempool and screening paths reject when the verifier is absent. They are policy only.
   - The history receipt verifier is consumed only by RPC (`node_rpc.cpp:3404-3409`). It is not a block verdict and is out of scope.
   - `RebuildBridgeTo`, the membership and witness replays, and the template packer call `ApplyBlock` without a verifier. They act only on blocks already connected under the gate, or on candidate templates that peers re-verify.

**Failure-mode cross-check.**
- FM225 and FM277 ("unavailable treated as pass"): ruled out on value-bearing networks (steps 2 and 4).
- FM277b ("locally produced aggregate stored without verification, later counted as coverage"): stored yes, counted no (step 3).
- FM376 ("connect path skips a check when a local component is absent"):
  - a missing bridge with bridge ops or a nonzero bridge root gives `RELEASE_VERIFY_UNAVAILABLE` (`block_commit.cpp:148-149`);
  - a missing verifier gives `VerifierUnavailable`.
- FM246/247 (block-fixed failure classified as unavailable "accepts it on a configuration where unavailable is not enforced"): that configuration exists only on regtest.

**Confirming tests and fault injections.**
1. On testnet config, start `specied -verifymock` and expect `InitError`.
2. Start testnet with `SPECIE_PROVERD` pointing at a binary that exits right after the handshake. Mine past `AGG_LAG` and expect the tip to stop advancing with `ArmCoverageRetry`, and no `Covered`.
3. In `bridge_lifecycle_test`, install a `MockReleaseVerifier` with `code=-100` on a node with `m_require_release_verify=true`. Expect `ENGINE_POISONED` for a release block, not `COMMITTED`.
4. Patch `FoldVkFor` to return empty for the current rules version. Expect `ConfigUnavailable` and a withheld block.
5. In a unit test, stop the daemon and restart the node with a held but unverifiable aggregate. Expect `m_agg_active` to stay null and coverage to be withheld.

### B: Build-configuration agreement

**Claim.** For each artifact the project ships, consider `specied`, built with BUILD_TESTING=OFF, Release, and any `SPECIE_FOLD_CPU_PROFILE`, together with `libspecie_fold.so` and `specie-proverd`. Every consensus or binding check present in the tested configuration is present in the shipped one, with the same semantics. The tested configuration is the BUILD_TESTING=ON tree, `cargo test --release` with dev-dependency feature unification, and `test-fixtures`. No test seam, mock or forge can change a witness, constraint or verdict in the shipped artifact.

**Composition.** The ways a tested build and a shipped build can differ are:
- (a) preprocessor or Cargo feature flags: seams, history, simd, gpu, fault-injection;
- (b) the Rust profile: debug-assertions and overflow-checks;
- (c) NDEBUG;
- (d) the panic strategy;
- (e) a different artifact or link mode: prebuilt library, CPU-profile daemon, validity staticlib;
- (f) codegen and SIMD.

How the children cover them:
- B.1 covers the seam half of (a), plus "no test seam".
- B.2 covers (b).
- B.3 covers the feature half of (a), (c), (d), and "the configuration tests exercise is the one shipped".
- (e) and (f) are build-identity questions that the sibling leaves already own: "Loaded verifier code is the designated build" (line 204, issue `linked-fold-verifier-build-not-bound-to-designated-profile-build`) and "Host independence" (line 182).

B's wording, "every build the node and prover ship", therefore draws on those siblings for (e) and (f). With them, the children compose. Without them, B has a gap that its own children do not cover. See the proposal below.

**B's own claim, as checked here.**
- **(a) Seams.** All `SPECIE_TEST_SEAMS` sites are neutral (sub-leaf). The Rust forges are constant-off without the feature. `test-forge` changes only the prover (`#p3mod-test-forge-gating`). The `*ForTest` setters declared outside any seam guard (`SetRequireReleaseVerifyForTest`, `SetSuppressActivationForTest`, `SetMonotonicNowForTest`, `SetFatalForTest`, `SetBodyReadFailForTest`) have no non-test caller, and no RPC reaches them. Of these, `SetRequireReleaseVerifyForTest(false)` would be the one that matters for A. B.1's dispatch should confirm this exhaustively.
- **(a) History.** It changes the VK, so the node refuses a build without it (startup or preflight) or fails to link it.
- **(b) Profile.** Shipped fold is release with overflow-checks off and debug-assertions off. The validity `[profile.release]` is ignored inside the fold workspace, but it does not change those two settings anyway. The gate tests run `--release`, so the configuration matches. I sampled the `debug_assert` sites and found none that guards a node verdict:
  - `abi.rs:107` guards caller wiring only. The node always passes nonzero pinned genesis values.
  - `gadgets.rs:218-219` asserts constant circuit-construction sizes.
  - `tx_wire.rs:806, 821-822` are in producer-body serializers.
  - The `indexed_tree_w24`, `block_tx24`, `base_fee_next_model`, `bridge_block24` and `balance_weld24` sites are witness-generation invariants. If one were violated, the honest proof would fail to verify (completeness), and the node verdict would not change.
  - `history_w24.rs:84` is covered by the existing issue `node-has-no-native-cap-at-hist-max-height-aggregate-does`.
- **(c) NDEBUG.** Uniform -UNDEBUG (sub-leaf).
- **(d) Panic strategy.** unwind, guarded by `ci/check_panic_unwind.sh`, as in the parent run.

**Gaps.** None that are new and in scope. Residual dependence:
- the exhaustive B.2 sweep, including the vendored plonky2 verify path;
- B.1's check of `pub mod testkit` and `work_inline_lab`, which are compiled into the production library and used by production circuit construction (`sample_cache.rs:38-60`, `fold_core.rs:211`, `canonicity.rs:644`, `pipeline.rs:165`). Their forges are gated, but the module headers say "Test-lane helpers ... never used on a production path".

**Confirming tests.**
- `nm -D libspecie_fold.so | grep -v ' specie_'` should be empty. This is `cdylib_boundary.sh`.
- Build `specie-fold` with and without `--features test-seams` and diff the `release_profile_pin` and `fold_vk` digests. They should be equal.
- Run `cargo test --release` and `cargo test` (debug) over `release_boundary_battery`, `native_gate_negatives` and `wire_fuzz_bridge`. Any test that passes only in debug identifies a debug-only check.
- `strings specied | grep -c ForTest` in a BUILD_TESTING=OFF tree, then grep RPC dispatch tables for them. Expect none.

## Issues filed
- None.

## Unanchored findings
- None.

## Out-of-batch findings
None of these is filed.

- The unguarded public test setters on `NodeContext` (`SetRequireReleaseVerifyForTest`, `SetReleaseVerifier`, `SetAggregateVerifier`) could, if they were ever wired to RPC, turn release verification off on a value-bearing node. Today there are no callers. This is a fragility for B.1 to weigh (FM325).
- `testkit.rs` and `work_inline_lab.rs` are `pub mod` in the production fold library and are used by production circuit construction, while their docs describe them as test-lane code. This has the same shape as the filed `state-machine-rs-declares-test-only...` issue. It is for B.1 (FM327).
- `CoverageHeight()` reports stored, unverified aggregates as `coverage_height` in RPC status. This is operator-visible only and not a verdict.

## Items to add to enumeration lists
These are proposals only.

- **To `security-properties.md`** (under line 209): add these leaves:
  - "Startup refuses a value-bearing node lacking a real aggregate or release verifier";
  - "Coverage caches (cursors, verified set, latch, restart restore) are populated only after a verify returning 0";
  - "Release-verifier absence or panic at connect halts (ENGINE_POISONED) and never connects".
- **To `security-properties.md`** (under line 210): a leaf or cross-reference, "Shipped build identity: CPU-profile, prebuilt-library and daemon-profile variants carry the same checks as the tested baseline", so that B composes without borrowing from the sibling at line 204.
- **To `failure-modes.md`:**
  - "A public `*ForTest` setter that disables a required verify (require-release-verify, verifier pointer) exists outside a seam guard on a production class; a future RPC or init wiring turns verification off on a value-bearing network."
  - "A production library module documented as test-only (testkit, lab) builds the circuit or verifier samples the production fold uses."
- **To `code-locations.md`:**
  - `node/src/chainstate/block_prescreen.hpp` (`rule:releaseheight` prescreen);
  - `node/src/mempool/release_admission.cpp` (`DryRunVerify`, `ProcessJob`: null-verifier handling);
  - `prover/fold/specie-fold/src/sample_cache.rs` (`fixtures_pristine`, production use of testkit builders);
  - `prover/fold/specie-fold/src/native.rs` (`skip_native_final_poly_check` seam).
- **To `spec-statements.md`:** none.

## Missing from targets
- No new gaps. As before, a cargo, cmake and C++ toolchain is needed to run the confirming tests listed above. This is already recorded in `missing.md`.

## Ambiguities and uncertainties
- For A, I treated regtest as out of the claim. If the coordinator wants regtest included, the `!require_verify` skip at `bridge_state.cpp:695` and the regtest `NullVerifier` default would be by-design exceptions, not bugs.
- The operator note on the pending fold-VK and profile rebake (23/59/62) was not encountered on these paths.

## Coordinator note

- Readback labels A and B matched the dispatch descriptions, so the coordinator ticked security-properties.md lines 209 and 210 and nothing else. The children of B (lines 211–213) stay unticked.
- On operator instruction, the proposed list additions above were recorded here only and were not applied to any list file.
- This run created no new `missing.md` entries.
