# Sub-property Audit Run: loaded build / constant equality / production verifier mode / daemon handshake (leaves)

**Batch**: `security-properties.md` → Node–prover trust boundary and build agreement → leaves at lines 204 (Loaded verifier code is the designated build), 206 (Build-time constant equality), 207 (Explicit production verifier mode) and 208 (Daemon parameter handshake). Each leaf was argued on its own terms, from the code, not from the parent's verdict.

**Items audited** (aviation-style readback):
- A (Loaded verifier code is the designated build): gap. The claim does not hold. The linked `libspecie_fold.so` and the spawned `specie-proverd` are bound only by key and circuit-shape digests (`CheckFoldVkDigest`, `CheckReleaseProfilePin`, `PreflightVkDigest`, `CheckVerifyVk`) and a protocol version, never by a build or feature digest. This is already filed as `linked-fold-verifier-build-not-bound-to-designated-profile-build` (confirmed, not re-filed). A respawn variant that skips even the protocol check is filed under D. A build-identity hash already exists in the fold crate (`SPECIE_FOLD_SAMPLE_CACHE_BUILD_ID`) but is used only as a cache key.
- B (Build-time constant equality): gap filed as `node-prover-constant-equality-checked-only-by-test-gates-not-build-or-startup` (Info). JSON to C++ header is checked at configure time. Rust to JSON is checked only by the CI gate or ctest. Nothing checks at startup (`PARAMETER_DIGEST_SHA256` has no consumer). The node's live base-fee and capacity-class constants in `ledger.hpp` are tied to neither the generated header nor Rust.
- C (Explicit production verifier mode): the argument closes on value-bearing networks. `SelectAndAssertReleaseFriMode(0)` is a one-shot compare-exchange with read-back, run before any verifier is installed. `-provefri != 0` is refused off regtest. The daemon freezes the argv mode in `FoldCore::new`. Aggregate and receipt verification take FRI from the pinned VK bytes. The validity block STARK uses fixed `PROD_*` constants with no env path. The dev default (`SPECIE_FOLD_PROD` unset) is unreachable on value-bearing nodes, and any premature freeze fails closed.
- D (Daemon parameter handshake): the argument closes for agreement, with a gap filed as `respawned-prover-daemon-skips-startup-handshake-proto-and-status-vk` (Info). The handshake binds only the VK digest and the protocol version, and only at startup. Network id and FRI mode are never compared, and ring depth and FRI mode are bound only through the VK. Network id is bound downstream by the aggregate's network PI. Self-produced output counts as coverage only after the VK-checked verify socket accepts it. After `RestartOwnedDaemon`, neither protocol nor STATUS-VK preflight is repeated.

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside A: `Linked fold library is built from in-tree source with the designated feature set` — partial. `Rust.cmake` forces `SPECIE_FOLD_DIR` to be the in-tree real path, uses `--locked --release`, unsets RUSTFLAGS and adds only `simd-avx512` for the avx512 profile. Dev-dependency `test-seams` is not unified (resolver 2). The `gpu` feature is never enabled by cmake. But `SPECIE_FOLD_PREBUILT` and non-baseline profiles bypass the designated build (existing issue).
- Inside A: `Spawned daemon is the same compilation as the linked library` — gap (existing issue). Extra-profile daemons are separate cargo invocations. `SPECIE_PROVERD` overrides the path. Under `SPECIE_FOLD_PREBUILT`, `SPECIE_PROVERD_PATH` still points at the unbuilt or stale cargo target dir.
- Inside A: `Loader resolves the linked library to the built artifact` — fragility, not filed. `IMPORTED_NO_SONAME` plus `CMAKE_BUILD_RPATH` only, with no install rules. If the linker emits RUNPATH, `LD_LIBRARY_PATH` takes precedence. This has the same root cause as the existing A issue (no build-identity check at load).
- Inside B: `Node executing copies (specie_core::) equal the generated header` — partial. Ten constants are `static_assert`ed. The base-fee and class constants are not (filed).
- Inside B: `Rust prover constants equal the exported JSON at build time` — gap (filed; CI/ctest only).
- Inside B: `Startup parameter digest comparison` — absent (filed).
- Inside B: `Network-id table agreement (C++ SigningNetworkId(chain type) vs Rust Network::from_id and the genesis table)` — holds today: ids 1/2/3 on both sides, and testnet genesis `b6d0...deac` is the byte-reverse of C++ `acde...d0b6`. The tie is a CI script (`ci/check_genesis_network_pins.py`), not a build check. Mainnet is absent from the Rust table (already filed).
- Inside C: `No env or feature default reachable on a value-bearing node` — closes (env sweep below).
- Inside D: `Handshake repeated on every respawn or reconnect` — gap (filed).
- Inside D: `Daemon output used only after verification` — closes. `CommitAggregate` stores the aggregate, and coverage is decided only by `AggproofVerdict` through the installed verifier. `NoteProducerCoveredIfActive` moves only the mining-scheduler cursor.

**Context loaded**:
- failure-modes.md lines 426-464 (Trust-boundary and linkage disagreement: verifier mode, parameters and keys; prover daemon not bound; linked verifier library not the designated one; build-feature divergence).
- Prior runs `node-prover-trust-boundary-parent.md` and `verifier-profile-evidence-abi-params-children.md`, plus the existing issues `linked-fold-verifier-build-not-bound-to-designated-profile-build`, `daemon-aggregate-verifier-ignores-rules-version-and-remaps-abi-rcs`, `state-machine-rs-declares-test-only-...`, `release-vk-size-cap-hand-copies-...`, `conformance-release-envelope-dims-stale-...` and `fold-blake3-pure-feature-...` (to avoid re-filing).
- Spec statements as cited by the prior runs: #verifierprofile-designation-rules, #verifierprofile-designation-fri-params, #verifierprofile-vk-trust, #foldprod-daemon-guarantees, #genconsts-source-of-truth.
- Code read directly: `node/src/node/init.cpp:330-560`; `node/src/consensus/fold/prover_client.cpp` (whole); `release_verifier_fold.cpp`; `node/src/node/node_producer_env.hpp:150-200`; `node_context.cpp` (`CommitAggregate`, `NoteProducerCoveredIfActive`, `MineTo`, base-fee dispatch 180-195, `SigningNetworkId`); `node/src/chainstate/chainparams.hpp:31-40`; `node/consensus/ledger.hpp` constants and `base_fee_next`; `node/src/ledger/ledger_abi.cpp:1-35`; `node/consensus/ring.hpp`; `node/test/unit/consensus/fee_constant_lockstep_tests.cpp`; `cmake/Rust.cmake`; `cmake/GeneratedHeaders.cmake`; `node/CMakeLists.txt:255-275`; `ci/constants_equivalence.sh`; `ci/conformance.sh`; `prover/fold/specie-fold/{Cargo.toml, build.rs (build id), src/bin/specie-proverd.rs, src/server.rs, src/config.rs, src/fold_core.rs:230-260, 870-915, src/abi.rs:96-200, 307-328, src/network_pins.rs, src/sample_cache.rs:60-140, src/native.rs:1-30, 100-120}`; `prover/validity/src/{config.rs (fixed PROD_*), state_machine.rs constants}`; `docs/spec/verifier-profile.json` (`build`, `reference_binary`); `conformance/consensus_constants.json`; `RELEASING.md` (gate_full).

**Argument summary**:

### A — Loaded verifier code is the designated build

Claim (strongest reading): on a value-bearing node, every Rust artifact that renders a consensus verdict is bound, at build or startup and by version or digest, to the build `verifier-profile.json` designates (source revision, lock, toolchain, RUSTFLAGS `-C target-cpu=x86-64`, default features). Those artifacts are the linked `libspecie_fold.so` (release screen, aggregate verify without `-prove`, history receipts) and the spawned `specie-proverd` (aggregate verify with `-prove`, proving). Key digests alone do not count.

1. What is designated: `verifier-profile.json` `build` = `cargo +nightly-2026-10-08 build --locked --release -p specie-fold --lib --bin export_verifier_profile`, RUSTFLAGS `-C target-cpu=x86-64 ...`, plus `reference_binary` with its SHA-256.
2. What the node links: `Rust.cmake:105-121` runs `with-cpu-profile.sh <profile> cargo build --locked --release -p specie-fold [--features simd-avx512] --lib --bin specie-proverd`, or takes `SPECIE_FOLD_PREBUILT` verbatim (`:102-104`). Baseline flags match the designated `-Ctarget-cpu=x86-64`. avx2 and avx512 do not. Source is forced in-tree (`:16-37`). Features: default `history`; `gpu` is never enabled; dev-dependency `test-seams` is not unified under resolver 2. Up to this point the build path can produce the designated build.
3. What binds it at runtime: `CheckFoldVkDigest` hashes bytes embedded in the node. `CheckReleaseProfilePin` exercises the library's circuit builder for release common data only. `PreflightVkDigest` and `CheckVerifyVk` cover the daemon's VK. `PreflightProtoVersion` covers framing. **None reads a build identity.** The library exports no build-info symbol. The daemon has `--build-info` (CPU profile only), and the node never calls it. `build.rs` computes `SPECIE_FOLD_SAMPLE_CACHE_BUILD_ID` over sources, vendored code, features, `CARGO_CFG_*`, RUSTFLAGS and rustc. That is exactly a designated-build digest, but it is used only as a sample and fixed-point cache key (`sample_cache.rs:24`, `fold_cache.rs:475`).
4. Gap: the step from "the build path can produce the designated build" to "the loaded artifact is the designated build" has no check. Filed already (existing issue). Variants confirmed in this run: stale daemon under `SPECIE_FOLD_PREBUILT`, loader resolution through RUNPATH and `LD_LIBRARY_PATH`, and a mid-run respawn of a replaced binary (filed under D).
Known pending rebake (recorded once): source `PROD_NUM_QUERIES = 62` against the pinned profile's older counts (23/59/62 raise). `CheckReleaseProfilePin` and the daemon bake anchor fail closed until rebake. Not filed.

### B — Build-time constant equality

Claim: every constant both the node and the prover or fold library use to decide or constrain a consensus value is checked equal across the two compilations, at build (configure/compile) or at node startup.

1. JSON → C++ generated header: `GeneratedHeaders.cmake:26-48` regenerates and `compare_files` at configure, with `FATAL_ERROR`. `CMAKE_CONFIGURE_DEPENDS` re-runs it whenever the JSON changes. Holds.
2. Generated header → node's executing `specie_core::` copies: `static_assert` in `ledger_abi.cpp:17-33` and `transaction.cpp:506-509` for AGG_LAG, F_FEE, FLOOR, VSIZE_REF, REGISTRATION_FEE, MIN_LOCK, MAX_RELEASE_AMOUNT, RELEASE_VBYTES, EMISSION_INITIAL and HALVING_INTERVAL. **Not** for SEG_PER_SIG_EQUIV, SIG_CLASSES, TOP_SIG_CLASS, MAX_PAYLOAD, BASE_FEE_MAX_CHANGE_DENOM, BASE_FEE_MAX (`ledger.hpp:42-44, 111-116`), SEC_FEE_BPS (already filed), ring.hpp RING_DEPTH, or HIST_*. The live base-fee path is `node_context.cpp:192-194` → `specie_base_fee_next` → `ledger.hpp:120-150`, which uses the untied literals. Gap.
3. Rust → JSON: `gen_conformance --constants-only` plus `cmp`, in `ci/constants_equivalence.sh` and `ci/conformance.sh`. Reachable only through ctest (`BUILD_TESTING=ON`) or the CI gate. Neither `validity` nor `specie-fold` has a build.rs check. Gap. The tree already contains a stale export (existing issue `conformance-release-envelope-dims-stale-...`), which shows that drift passes configure.
4. Startup: the fold ABI exports no constants or parameter digest. `PARAMETER_DIGEST_SHA256` is generated into the node and consumed by nothing. Gap.
5. Mitigation (why only Info): circuit-side constants move the fold VK, so the node refuses to start until a rebake. Behavioural tests (`fee_model_kat_tests`, `occupancy_kat_tests`, `full_block_diff`) and `gate_full` (required by `RELEASING.md`) would catch drift. The gap is that the leaf's "at build or startup" is not what the code enforces.

### C — Explicit production verifier mode

Claim: on every value-bearing node, FRI mode and verifier profile are chosen explicitly (not from an env default, CLI default or feature), are identical for node aggregate verification, the node's release screen, and the daemon's proving and self-screen, and cannot be changed afterwards.

1. Node: `init.cpp:362-367` refuses `-provefri != 0` when `value_bearing`, where `value_bearing` is any chain type except REGTEST. `want_verify` is true on value-bearing networks (mocks are refused later), so `want_release_verify` is true and `SelectAndAssertReleaseFriMode(0)` runs (`init.cpp:428-432`) before any verifier is installed. It calls `specie_fold_set_fri_mode` and reads back `specie_fold_active_fri_mode`, and fails startup on a mismatch (`release_verifier_fold.cpp:57-70`).
2. Freeze: `config.rs:179-191` is a compare-exchange from 0 (unset) to 2 or 1. Conflicting re-selection returns Err. `fri_params()` on an unset mode freezes the env default (dev unless `SPECIE_FOLD_PROD=1`). Any fold use before step 1 would freeze dev, and `set_fri_mode(0)` would then fail, giving InitError. That path fails closed, and nothing before `init.cpp:428` calls into the fold library.
3. Daemon: argv `fri_mode` = node's `prove_fri` (0). `FoldCore::new` (`fold_core.rs:239-244`) panics if the mode was already frozen to something else, and the bake is refused. The daemon's in-process self-certifying release screen uses the same process-global mode.
4. Aggregate and receipt verification read FRI from pinned VK bytes (`abi.rs:115-120`), not from `fri_params()`. Release in-circuit common data is the designated `release-common.bin` when the mode is 0 (`pipeline.rs:1131`), and the startup pin checks it.
5. Validity block STARK: `prover/validity/src/config.rs:159-167` fixed `PROD_*` with no mode switch.
6. Env sweep of non-test linked Rust (fold src, validity src, vendored plonky2 and Plonky3): `SPECIE_FOLD_PROD` (dominated by the explicit freeze), `SPECIE_GPU_MERKLE` (only under `feature = "gpu"`, never built), and cache, profiling and logging switches (`SPECIE_FOLD_SAMPLE_CACHE`, `SPECIE_FOLD_CACHE_DIR`, `SPECIE_FOLD_WRAP_CACHE`, `SPECIE_RELEASE_PROFILE`, `WRAP_PROFILE`, `SPECIE_BRIDGE_SUBPROFILE`, `SPECIE_PI_WELD_*`). None selects a verifier parameter. Cache reuse is keyed by mode and build id and anchored to the prod pin.
Argument closes. Test to confirm the fail-closed freeze: inject a `fri_params()` call into a static initializer reachable before `init.cpp:428` and run `-testnet`. Expect "fold FRI mode: ... Refusing to start".

### D — Daemon parameter handshake

Claim: before any daemon output is used, whether a produced aggregate or a verify verdict, the daemon process is shown to run with the node's network id, ring depth, FRI mode, protocol version and pinned VK digest. "Before" includes every respawn and reconnect.

1. Parameters in: `SpawnDaemonProcess` execs with argv `SigningNetworkId(chain type)`, `prove_fri` and `RingDepth()`, all taken from the node's own chainparams. Connect-mode is refused (`init.cpp:495-497`).
2. Checked at startup: protocol version (`PreflightProtoVersion`); VK digest from STATUS (only when `prove_fri == 0`); verify-socket VK bytes (`CheckVerifyVk`). Not checked: network id (not in STATUS), STATUS `ring_depth` and `fri_mode` (present but unread). On value-bearing networks ring depth and FRI mode are covered by the VK digest.
3. Network id downstream: `verify_aggregate_impl` checks PI `NET_OFF_CLASSED` against `network_of_genesis(node gid)` (`abi.rs:164-177`). The circuit welds network to the baked genesis table. A daemon with the wrong network therefore cannot produce an accepted aggregate (liveness only). `specie_fold_prover_new_with_ring_depth` refuses an unknown network id.
4. Output use: produced aggregates go through `CommitAggregate`, which stores them unverified and invalidates the verified-ancestor cache. Coverage comes only from `AggproofVerdict` through the installed verifier, which is the verify socket under `-prove`. The producer cursor gates only the local miner's scheduling. Holds.
5. Respawn: `ProveBundle` → `RestartOwnedDaemon` re-execs `daemon_path()` and reconnects without any preflight. Verify reconnects re-run only `CheckVerifyVk`. Gap (filed). Its consequence is code identity, the same class as A, not wrong parameters, since the VK still binds depth and FRI.
6. `rules_version` ignored by the daemon: already filed (`daemon-aggregate-verifier-ignores-rules-version-...`).

**Issues filed**:
- `/workspace/audits/native-circuit/issues/plausible/node-prover-constant-equality-checked-only-by-test-gates-not-build-or-startup.md` (Info)
- `/workspace/audits/native-circuit/issues/plausible/respawned-prover-daemon-skips-startup-handshake-proto-and-status-vk.md` (Info)

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- Regtest `-provefri=1` appears unusable. `ConnectVerifySocket` (in the `ProverClient` constructor) always compares the daemon VK with the production `FoldVkFor(RULES_VERSION, depth)` pin, so a dev-FRI daemon makes `ok()` false and init fails. The `-prove` error text, however, recommends `-provefri=1` for dev testing. This is regtest liveness only.
- `-provefri` is parsed as `static_cast<uint32_t>(GetIntArg)`, so values such as 4294967296 wrap to 0 (production). That is benign, since it maps to the safe mode.
- `MineTo` waits on the producer cursor, which is advanced on store before verification. This is a scheduling-only effect.

**Items to add to enumeration lists**:
- **To `security-properties.md`** (under Daemon parameter handshake): `Handshake on respawn — every respawn or reconnect of the owned prover daemon repeats the full startup handshake (protocol version, VK digest, ring depth, FRI mode, network id, build id) before either socket is used.`
- **To `security-properties.md`** (under Build-time constant equality): `Node executing-copy tie — every hand-copied consensus constant the node executes (node/consensus/ledger.hpp, ring.hpp, history_w24.hpp) is static_asserted against, or defined from, the generated consensus_constants.h.`
- **To `failure-modes.md`** (under Prover daemon or out-of-process verifier not bound): `Startup-only handshake: the daemon is respawned after a crash or timeout from a path whose binary may have changed, and the respawned process is checked only for VK bytes (or not at all on the prove socket).`
- **To `failure-modes.md`** (under Node and prover compiled with different constants): `Generated header exists but the node's live rule uses a separate hand literal with no static_assert to it, so regenerating constants leaves the node's behaviour unchanged.`
- **To `failure-modes.md`** (under Linked verifier library not the designated one): `A build-identity digest is computed (cache key) but never exported or compared at the node/library boundary.`
- **To `code-locations.md`**: `node/consensus/ledger.hpp` — constants block 24-44, 111-116, 153-154, 193-214 and `base_fee_next` 120-150 (hand literals and which are tied); `node/src/ledger/ledger_abi.cpp:17-33` (static_assert tie set); `prover/fold/specie-fold/build.rs` (`SPECIE_FOLD_SAMPLE_CACHE_BUILD_ID` inputs); `node/src/consensus/fold/prover_client.cpp` `RestartOwnedDaemon` / `SpawnDaemonProcess` / `RequestResilient`; `node/src/chainstate/chainparams.hpp:31-40` (`SigningNetworkId`); `prover/fold/specie-fold/src/network_pins.rs` (genesis→network table).
- **To `spec-statements.md`**: none new.

**Missing from targets**: no toolchain (cargo, cmake, a C++ compiler) to run the confirming builds and fault injections listed in each issue's Reproduction section. This is already recorded in `missing.md`.

**Ambiguities / uncertainties**:
- Leaf B's "checked equal at build or startup" could be read as satisfied by the release-process gate (`gate_full`). I used the literal reading (the build or the binary itself), and filed at Info for that reason.
- Leaf D's "before its output is used": I read "used" as counted toward coverage or acceptance. Storing and scheduling are not use. Under that reading the agreement holds, and the filed gap is about the handshake's scope rather than an acceptance path.
