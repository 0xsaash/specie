# The shipped fold library's panic strategy is not pinned: cargo config and `CARGO_PROFILE_RELEASE_*` environment overrides reach the cmake build, and the runtime "panic = unwind" pin can never fail because `cargo test` always builds with unwind

**Severity**: Low
**Impact**: If an operator's build environment sets `panic = "abort"` for release builds, through `$CARGO_HOME/config.toml`, any ancestor `.cargo/config.toml` or `CARGO_PROFILE_RELEASE_PANIC=abort`, `specied` links a `libspecie_fold.so` whose `catch_unwind` verdict mapping does nothing. A peer's crafted aggregate, or a registrant's crafted release VK or proof, then aborts the node instead of being rejected. Every gate stays green, so nodes split by build configuration (crash versus reject) on the same input.
**Validation Status**: Plausible
**Location**: `cmake/Rust.cmake:110-121` (fold build command; scrubs only `RUSTFLAGS` and `CARGO_ENCODED_RUSTFLAGS`); `ci/check_panic_unwind.sh:12-21` (greps three `Cargo.toml` files); `prover/fold/specie-fold/tests/panic_unwind_pinned.rs:1-19` and `prover/validity/tests/panic_unwind_pinned.rs:1-14` (run by `ci/prover-gate.sh:285, 403`); `prover/fold/specie-fold/src/abi.rs:106-133, 673-740`; `prover/fold/specie-fold/src/encoding.rs:62-72`; `prover/fold/specie-fold/src/vk.rs:54-89`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#node-prover-trust-boundary-and-build-agreement/build-configuration-agreement` (children, lines 211-213)
**Violates security property:** `security-properties.md#node-prover-trust-boundary-and-build-agreement/build-configuration-agreement/build-configuration-independence-of-consensus-checks` (line 213: "every consensus and binding check is present in each configuration the node and prover ship (... alternate panic strategy), and the configuration tests exercise is the one shipped"). This is mainly a verification gap.
**In scope of audit?** Yes. The threat model lets the adversary choose inputs "whose handling depends on how the node and prover were built (release vs test profile ...)". Failure mode `failure-modes.md` line 432 names this case: "Panic strategy or unwind policy changed for some build (panic = abort in a profile, dependency or link mode), so a verifier panic aborts the node instead of being caught and mapped to a verdict."

## Description

The node maps every panic in the fold library to a verdict, and that mapping depends on unwinding.

**Aggregate verification** (`specie_verify_aggregate` → `verify_aggregate_impl`, `abi.rs:106-133`):
- VK decode, aggregate decode and plonky2 verification each run inside `catch_unwind`.
- A caught panic becomes rc 2, 3 or 4, which the node treats as a proof reject.
- `decode_proof_canonical` (`encoding.rs:62-72`) depends on this explicitly: "A panic in the reader is a parse failure."

**Release screen** (`specie_accept_batch_release_stateless`, `abi.rs:673-740`):
- The whole call is wrapped, and a caught panic becomes -3, a local fault.
- `verify_supplied_wrap` (`vk.rs:64-89`) decodes the registrant-chosen VK and verifies the proof inside `catch_unwind(..).unwrap_or(false)`, which is a positive reject.

Under `panic = "abort"`, `catch_unwind` cannot intercept anything. The same input then aborts the process.

The project knows this and has two guards. Neither covers the artifact `specied` actually links:

1. **The source-level guard is narrow.** `ci/check_panic_unwind.sh` greps only `prover/validity/Cargo.toml`, `prover/fold/Cargo.toml` and `prover/fold/specie-fold/Cargo.toml` for `panic = "abort"`. Cargo also takes profile settings from:
   - `$CARGO_HOME/config.toml`;
   - any `.cargo/config.toml` in the build directory or its ancestors, including directories above the checkout;
   - the environment variable `CARGO_PROFILE_RELEASE_PANIC`;
   - `CARGO_BUILD_RUSTFLAGS` or `CARGO_TARGET_<triple>_RUSTFLAGS` set to `-C panic=abort`.

   The cmake fold build (`cmake/Rust.cmake:110-121`) unsets only `RUSTFLAGS` and `CARGO_ENCODED_RUSTFLAGS` and runs `cargo build --locked --release -p specie-fold ... --lib --bin specie-proverd`, so every one of these overrides reaches the shipped library and the daemon. The fold `build.rs:95` hashes four in-repo `.cargo/config.toml` paths into a sample-cache id. That shows the build is known to depend on cargo config, but nothing rejects a config that changes the panic strategy.

2. **The runtime pin is vacuous.** `ci/check_panic_unwind.sh:8` calls `prover/fold/specie-fold/tests/panic_unwind_pinned.rs` "the definitive check": "Under abort the test binary aborts, which also turns CI red." That is not true. Cargo ignores the profile `panic` setting for test and bench targets and their dependencies, because the libtest harness needs unwinding (Cargo reference, profiles, `panic`: "Tests, benchmarks, build scripts, and proc macros ignore the panic setting"; only the unstable `-Zpanic-abort-tests` changes this). So `cargo test --release --test panic_unwind_pinned`, as run by `ci/prover-gate.sh:285, 403`, always compiles the test and the `specie-fold` and `specie-prover` crates it links with unwind. `cfg!(panic = "unwind")` is then always true there. The test passes whatever the profile, environment or config sets for the release `cdylib` and `specie-proverd`.

3. **Nothing checks at startup.** The fold library exports no ABI that reports its panic strategy, and `init.cpp` does not test for one. `CheckFoldVkDigest` and `CheckReleaseProfilePin` bind keys and circuit shapes, not codegen settings.

As a result, the configuration the tests exercise (unwind, always) is not tied to the configuration shipped. The same holds, with smaller consequences, for `CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS` and `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS`. The gate runs `cargo test --release`, which matches the shipped profile only while no override is present.

## Attack Scenario and Steps

1. An operator builds `specied` with the documented `cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=OFF` on a machine whose `~/.cargo/config.toml` holds `[profile.release] panic = "abort"`, a common size or speed setting for developers. Exporting `CARGO_PROFILE_RELEASE_PANIC=abort` has the same effect. The build succeeds. If the operator also runs the gate, the panic pin tests pass.
2. An attacker sends a crafted aggregate over P2P (GETAGGTIP response or unsolicited aggproof) whose bytes make the plonky2 proof reader panic. The canonical decoder exists because "the plonky2 reader ... reader panic = failure".
   - Unwind nodes return rc 3, a proof reject, and continue.
   - The abort-built node aborts.
3. Variant at connect: a registrant registers a chain whose release VK is, or a releaser submits a release proof that is, crafted to panic in `VerifierOnlyCircuitData::from_bytes` or `vd.verify`.
   - Unwind nodes map the panic to `false` → `ProofOrVkRejected` → the block is invalid.
   - Abort-built nodes crash each time the block or transaction is screened, and they do it again after restart while peers keep relaying it.
4. Result: nodes on the same network give different outcomes for the same input, decided only by build environment. That is a crash on one side and a positive reject on the other. In a block context, the abort-built nodes cannot advance past the point where the honest network rejected and moved on, until the offending relays stop.

**Attack Requirements and Assumptions:**
- Some operators build with a panic-abort release profile through a cargo config or environment setting outside the repository. This is a configuration precondition, so severity is capped at Low (`docs/AVOIDING-FALSE-POSITIVES.md` §7). The setting is silent: the project's own guard and test pass, and no startup check flags it.
- An input that makes the vendored plonky2 reader or verifier panic. The code already treats such inputs as realistic: the decoder, VK decoder and verify wrappers all use `catch_unwind` for that reason. This run did not construct one.

## Impact on Users

Affected nodes can be crashed remotely, and nodes diverge by build configuration on peer-supplied aggregate or release inputs. Value is not misattributed: the abort side never accepts. The impact is availability and agreement between differently built honest nodes, and the project's evidence that the shipped library unwinds does not establish that it does.

## Technical Details / Code Analysis

`cmake/Rust.cmake:110-121` (fold build; only two variables scrubbed):
```cmake
  add_custom_target(
    specie_fold_build
    BYPRODUCTS ${SPECIE_FOLD_LIB} "${SPECIE_FOLD_TARGET_DIR}/release/specie-proverd"
    COMMAND
      ${CMAKE_COMMAND} -E env --unset=RUSTFLAGS --unset=CARGO_ENCODED_RUSTFLAGS
      MAKEFLAGS= "PATH=${_cargo_bin}:$ENV{PATH}"
      "${SPECIE_BASH}" "${CMAKE_SOURCE_DIR}/cmake/with-cpu-profile.sh"
      "${SPECIE_FOLD_CPU_PROFILE}" "${SPECIE_CARGO}" build --locked --release -p specie-fold ${_fold_features} --lib --bin
      specie-proverd --manifest-path ${SPECIE_FOLD_DIR}/Cargo.toml --target-dir
      ${SPECIE_FOLD_TARGET_DIR}
```

`ci/check_panic_unwind.sh:12-21` (three files only):
```bash
FILES="prover/validity/Cargo.toml prover/fold/Cargo.toml prover/fold/specie-fold/Cargo.toml"
...
  if grep -nE '^[[:space:]]*panic[[:space:]]*=[[:space:]]*"abort"' "$f" | grep -qv '^[[:space:]]*#'; then
```

`prover/fold/specie-fold/tests/panic_unwind_pinned.rs:5-12` (always built with unwind by `cargo test`):
```rust
//! The test asserts the cfg and then catches a real panic, so the compiled artifact proves it.
//! Under abort the test binary aborts, which also turns CI red. Run it with --release, the profile
//! the node's static library links. ci/check_panic_unwind.sh guards the source-level setting.
#[test]
fn catch_unwind_actually_catches_a_panic() {
    assert!(cfg!(panic = "unwind"), "fold/specie-fold compiled with panic=abort — the catch_unwind DoS defense is VOID");
```

`prover/fold/specie-fold/src/abi.rs:115-131` (the verdict depends on unwinding):
```rust
    let vk = match catch_unwind(AssertUnwindSafe(|| {
        VerifierCircuitData::<KoalaBear, C, D, NHO>::from_bytes(vk_slice.to_vec(), &SpecieGateSerializer)
    })) {
        Ok(Ok(vk)) => vk,
        _ => return Err(2),
    };
    let proof = match catch_unwind(AssertUnwindSafe(|| decode_aggregate(agg_slice, &vk.common))) {
        Ok(Ok(p)) => p,
        _ => return Err(3),
    };
    let verified = catch_unwind(AssertUnwindSafe(|| {
        check_cyclic_proof_verifier_data(&proof, &vk.verifier_only, &vk.common).is_ok()
            && vk.verify(proof.clone()).is_ok()
    }));
```

`prover/fold/specie-fold/src/vk.rs:77-88` (registrant-chosen VK; a panic is a positive reject only under unwind):
```rust
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let Some(verifier_only) = decode_verifier_only_canonical(vk_bytes) else {
            return false;
        };
        ...
        vd.verify(proof.clone()).is_ok()
    }))
    .unwrap_or(false)
```

Related, not duplicated: `issues/plausible/linked-fold-verifier-build-not-bound-to-designated-profile-build.md` covers CPU-profile, prebuilt and daemon identity (codegen and SIMD), and notes that only key digests are checked. This issue has a different root cause: the panic strategy and profile settings come from the environment and are not scrubbed or detected, and the runtime pin cannot fail.

## Reproduction

None in this container (no cargo). Two experiments would confirm or refute the finding:
1. Vacuity: `cd prover/fold/specie-fold && CARGO_PROFILE_RELEASE_PANIC=abort cargo test --release --test panic_unwind_pinned`. It is expected to pass.
2. Shipped artifact:
   - Build: `CARGO_PROFILE_RELEASE_PANIC=abort cmake --build build --target specie_fold_build`. Confirm that `readelf -Ws target/release/libspecie_fold.so` no longer references `_Unwind_Resume` from the Rust code.
   - Crash: run `node/test/consensus/fold_aggregate_kat_test` (which links `specie_fold`) with an extra case that feeds `specie_verify_aggregate` an aggregate truncated inside a length-prefixed vector so the plonky2 reader panics. Unwind gives rc 3; abort kills the process.

## Recommendations

- Pin the panic strategy and assertion settings explicitly in the workspace that builds the shipped artifacts. In `prover/fold/Cargo.toml`, add `[profile.release] panic = "unwind"`, `debug-assertions = false`, `overflow-checks = false`. In `cmake/Rust.cmake`, unset `CARGO_PROFILE_*`, `CARGO_BUILD_RUSTFLAGS` and `CARGO_TARGET_*_RUSTFLAGS`, or pass `--config profile.release.panic="unwind"`.
- Export a build-info ABI from `specie-fold`, for example `specie_fold_build_info()` returning `cfg!(panic = "unwind")`, `cfg!(debug_assertions)`, `cfg!(overflow_checks)` and the enabled features. Have `init.cpp` refuse to start on a value-bearing network unless it reports the designated values.
- Replace the vacuous `panic_unwind_pinned` claim with a check on the shipped `.so`. For example, a C++ test linking `specie_fold` that triggers a known reader panic and expects rc 3.
