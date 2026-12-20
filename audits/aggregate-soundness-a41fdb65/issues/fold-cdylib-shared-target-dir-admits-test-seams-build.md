# The node links and RPATH-loads the fold cdylib from the same cargo target directory where `cargo test` builds it with `test-seams`, and nothing checks the loaded library's features

**Severity**: Info
**Impact**: In a checkout where the prover gate or any `cargo test --release` ran in `prover/fold`, the CMake-built `specied` and `specie-proverd` can link or load a `libspecie_fold` compiled with the `test-seams` (forge) and `specie-prover/test-fixtures` features. The release record's node evidence can also be produced against that library. No check would notice. No forge seam is reachable at runtime through the C ABI, so no false aggregate is accepted today.
**Validation Status**: Plausible
**Location**: `cmake/Rust.cmake:88-121,167-176`; `prover/fold/specie-fold/Cargo.toml:17-22,55-57`; `ci/prover-gate.sh:344-385,446`; `prover/fold/ci/cdylib_boundary.sh:17-18`; `ci/node_evidence.py:101-108`; `ci/release_record.py:128-140`
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-designation-and-build-integrity/production-build-excludes-test-and-mock-verification
**Violates security property:** `security-properties.md#verifier-designation-and-build-integrity/production-build-excludes-test-and-mock-verification` (also `.../verifier-reproducibility-and-designation-consistency/release-record-binding`)
**In scope of audit?** Yes. The scope names "mock or test verifier implementations that could be selected in a production build" and test-only code "that can reach a production build (mocks, test feature flags, ...)".

## Description

The sub-property says no test seam or forge feature can be compiled into a production node or daemon. For the Rust side, the positive argument rests on one step: the library the node links is built by CMake with `cargo build --locked --release -p specie-fold --lib --bin specie-proverd`, without `--features test-seams`, and cargo's resolver 2 does not unify dev-dependency features into that build. That step is correct for the cargo invocation. It does not establish that the file the node loads came from that invocation.

1. **One artifact path, two feature sets.** `specie-fold`'s `[dev-dependencies]` include the crate itself with `features = ["test-seams"]`, so every `cargo test` build of the crate compiles the library unit with `test-seams` → `p3-fri/test-forge` and `specie-prover/test-fixtures`. CMake fixes the production build's target directory to `prover/fold/target`, which is the workspace's default target directory and the one the prover gate's `cargo test --release` uses. Both builds use the `release` profile, so both write to `prover/fold/target/release/`.
2. **No hash in the cdylib's filename.** For a path package whose lib target includes `cdylib`, cargo emits the outputs without a `-C extra-filename` hash: `deps/libspecie_fold.so` (and `.rlib`/`.a`). The test-seams variant and the production variant therefore overwrite the same file. On every build, fresh or not, cargo hard-links (uplifts) that file to `target/release/libspecie_fold.so`.
3. **The node loads that path at runtime.** CMake imports `specie_fold` from `${SPECIE_FOLD_TARGET_DIR}/release/libspecie_fold.so` and adds `${SPECIE_FOLD_TARGET_DIR}/release` to `CMAKE_BUILD_RPATH`. A `specied` built earlier therefore loads whatever library is in that directory when it starts. The same holds for the `specie-proverd` path that the profile table points at.
4. **Nothing checks the loaded library.**
   - The node's startup checks (`CheckFoldVkDigest`, `CheckReleaseProfilePin`, `SelectAndAssertReleaseFriMode`) check keys and FRI mode, not build features.
   - `cdylib_boundary.sh` checks exported symbol names only.
   - The release record's `fold_default_features` is parsed from the `Cargo.toml` text (`release_record.py:135-140`), not from the artifact.

The CI order makes this concrete. `ci/gate.sh` → `ci/prover-gate.sh` runs `cargo test --release` in `prover/fold/specie-fold` (lines 344-382), which builds and uplifts the test-seams library. It then immediately runs `cdylib_boundary.sh`, whose `cargo build --release` finds the production unit fresh if it was built before, and so re-uplifts the overwritten `deps/` file. Later, `ci/node_evidence.py` builds the node test executables with `-DSPECIE_FOLD_TARGET_DIR=prover/fold/target` and runs `fold_aggregate_kat_test` and `receipt_after_reorg_real_fold_test` against whatever library is there. Line 446 also builds the same library with `--features fault-injection`.

## Attack Scenario and Steps

This is not an attacker-triggered path, and no proof forgery follows from it today:
1. A developer, CI runner or release operator builds the node with CMake (`BUILD_TESTING=ON` or `OFF`) and then runs `ci/gate.sh`/`ci/prover-gate.sh`, or any `cargo test --release`, in `prover/fold`. Alternatively the release flow runs `gate_full` and then `node_evidence`.
2. `prover/fold/target/release/libspecie_fold.so` now holds the build with `test-seams`, `test-forge` and `test-fixtures` (or `fault-injection`).
3. `specied` started from that build directory loads it. Release evidence attached to the release record was produced with it.

**Attack Requirements and Assumptions:**
- Needs a checkout where both CMake and cargo tests run against the default fold target directory. That is the documented CI and release flow, but not the README's plain `cmake -DBUILD_TESTING=OFF` user build.
- The forge seams in the variant are thread-local or static overrides that default off (`SKIP_NATIVE_FINAL_POLY_CHECK`, `FORGE_FINAL_POLY_DELTA`, `FORGE_HEIGHT_PI`, `FORGE_FORK_PAIRS`, ...). Their setters are Rust functions that the C ABI does not export. The only `test-seams` branches on production paths (`sample_cache::fixtures_pristine`, `fold_cache::load_or_bake_fixed_point`) change cache use, not verification. A peer therefore cannot select a seam, and no false aggregate is accepted. That is why the severity is Info.

## Impact on Users

None on acceptance today. The impacts are:
- **A gap in the D argument and in release evidence.** The property "no test seam can be compiled into a production node" holds only if nobody runs cargo tests in the build's target directory.
- **The node evidence in a `COMPLETE` release record may describe a different library from the one users build.** The two may contain different code: the forge-feature build of `p3-fri` and the `test-fixtures` build of the block AIR crate.
- **The guard depends on the C ABI never exporting a seam.** A future seam that is enabled through an environment variable or an exported symbol would become reachable in such a node with no compile-time or runtime guard.

## Technical Details / Code Analysis

`prover/fold/specie-fold/Cargo.toml:17-22, 55-57`:
```toml
[features]
default = ["history"]
...
test-seams = ["p3-fri/test-forge", "specie-prover/test-fixtures"]
...
[dev-dependencies]
specie-prover = { path = "../../validity", features = ["test-fixtures"] }
specie-fold = { path = ".", features = ["test-seams"] }
```

`cmake/Rust.cmake:88-121` (production build into the default target dir) and `:167-176` (import plus RPATH):
```cmake
set(_fold_target "${SPECIE_FOLD_DIR}/target")
...
  set(SPECIE_FOLD_LIB
      ${SPECIE_FOLD_TARGET_DIR}/release/libspecie_fold${CMAKE_SHARED_LIBRARY_SUFFIX})
  ... "${SPECIE_CARGO}" build --locked --release -p specie-fold ${_fold_features} --lib --bin
      specie-proverd --manifest-path ${SPECIE_FOLD_DIR}/Cargo.toml --target-dir ${SPECIE_FOLD_TARGET_DIR}
...
  list(APPEND CMAKE_BUILD_RPATH "${SPECIE_FOLD_TARGET_DIR}/release")
```

`ci/prover-gate.sh:344-385` (cargo test in the same workspace, default target dir, release profile, then a plain build):
```sh
run_cargo_tests "$ROOT/prover/fold/specie-fold" cargo test --release \
    --test specie_profile_pin ...
run_cargo_tests "$ROOT/prover/fold/specie-fold" cargo test --release --lib
...
stage "fold cdylib isolation boundary (only the specie_* C ABI is globally exported)"
"$ROOT/prover/fold/ci/cdylib_boundary.sh"      # runs `cargo build --release`, checks symbol names only
```

`ci/node_evidence.py:101-108` builds the evidence executables against the same directory:
```python
f"-DSPECIE_FOLD_TARGET_DIR={os.path.join(ROOT, 'prover', 'fold', 'target')}",
```

`ci/release_record.py:135-140` records the features from source text:
```python
cargo = open(os.path.join(ROOT, "prover", "fold", "specie-fold", "Cargo.toml")).read()
m = re.search(r'^default\s*=\s*\[(.*?)\]', cargo, re.M)
... "fold_default_features": [...], "SPECIE_FOLD_PROD": "1", ...
```

A production-path branch that exists only in the test-seams build (`prover/fold/specie-fold/src/fold_cache.rs:455-459`) shows the variants differ in code that runs during a daemon bake:
```rust
#[cfg(feature = "test-seams")]
if std::env::var("SPECIE_FOLD_SAMPLE_CACHE").as_deref() == Ok("1")
    && !crate::sample_cache::fixtures_pristine() {
    eprintln!("specie-fold: durable cache BYPASS — fixture overrides or recording active");
    return bake();
}
```

Not verified statically: (a) the cargo behaviour in steps 2 and 3 on the pinned `nightly-2026-10-08` toolchain (no metadata hash on path cdylibs, and uplift of a fresh unit); (b) whether `gate_full` runs before `node_evidence` in the same checkout in every release, rather than in shard checkouts.

## Reproduction

None (no cargo in this container). To confirm:
1. `cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=OFF && cmake --build build --target specie_fold_build`.
2. `cd prover/fold/specie-fold && cargo test --release --lib --no-run`.
3. `strings prover/fold/target/release/libspecie_fold.so | grep -c "durable cache BYPASS"`. A nonzero count means the loaded library is the test-seams build.
4. `cmake --build build --target specie_fold_build` again, then repeat step 3. If the count is still nonzero, the production build re-uplifted the clobbered file.
5. `ldd build/specied | grep specie_fold` shows the path the node loads.

To rule it out, the counts in steps 3 and 4 must be zero, or the production and test builds must be shown to use different output paths.

## Recommendations

- Give the production fold build its own target directory, e.g. `${CMAKE_BINARY_DIR}/fold-target`, never the workspace default that `cargo test` uses. Or build it with `--config 'profile.release...'`, or into a dedicated `--profile production`, so the output path differs.
- Export a build-info symbol (e.g. `specie_fold_build_features()` returning a bitmask of `test-seams`, `fault-injection` and `test-fixtures`). `init.cpp` and `specie-proverd` should refuse to start if any is set. The release record should take its features from that symbol, not from `Cargo.toml`.
- Replace the self dev-dependency that turns on `test-seams` with explicit `--features test-seams` in the gate commands, so test builds and production builds are distinguishable by invocation.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
