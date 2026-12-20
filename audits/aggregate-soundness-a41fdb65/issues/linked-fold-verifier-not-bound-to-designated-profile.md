# The fold verifier library the node links is never tied to the designated verifier profile: `SPECIE_FOLD_PREBUILT` is unchecked, the source build uses different settings, and the release record carries no artifact hash it compares

**Severity**: Info
**Impact**: Nothing in the build, at node startup or in the release record establishes that the `libspecie_fold` a node links and loads is the verifier the designated profile (`docs/spec/verifier-profile.json`: source trees, lockfile, toolchain, build command, reference binary SHA-256) describes. A different or modified verifier can be linked without any check noticing. No peer-triggered acceptance follows; the gap is in designation and reproducibility evidence.
**Validation Status**: Plausible
**Location**: `cmake/Rust.cmake:42-43, 99-124, 167-176`; `cmake/with-cpu-profile.sh`; `docs/spec/verifier-profile.json` (`source_tree_objects`, `dependency_lock`, `build`, `reference_binary`); `docs/spec/tools/check_release_profile.py`; `ci/receipt_capture.py:60-61`; `ci/release_record.py:128-140, 284-288`
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-designation-and-build-integrity/verifier-reproducibility-and-designation-consistency
**Violates security property:** `security-properties.md#verifier-designation-and-build-integrity/verifier-reproducibility-and-designation-consistency` (child `.../release-record-binding`)
**In scope of audit?** Yes. The scope covers "the generated VK and profile pins compiled into the node". The sub-property requires that the designated profile identify "the verifier actually built and linked into the node".

## Description

The verifier profile designates one verifier:
- source trees `prover/fold` = `072f22f4…` and `prover/validity` = `f5ae6516…`;
- `prover/fold/Cargo.lock` by SHA-256;
- toolchain `nightly-2026-10-08`;
- build command `cargo +nightly-2026-10-08 build --locked --release -p specie-fold --lib --bin export_verifier_profile`, with `RUSTFLAGS="-C target-cpu=x86-64 -C linker=gcc-13 --remap-path-prefix=/build/cargo=/cargo"`;
- a reference shared library with `uncompressed_sha256 = 341223911f…`.

The node does not link that artifact, and nothing ties what it links to it:

1. **Prebuilt path, no check.** `cmake/Rust.cmake:42` declares `SPECIE_FOLD_PREBUILT "" CACHE FILEPATH "Prebuilt fold verifier; skip the Cargo build"`. When set, `SPECIE_FOLD_LIB` is that path (`:99-101`), the RPATH points at its directory (`:171-173`), and no hash, size or profile comparison is made. This is the natural way to link the designated reference binary, yet even that is not checked against `reference_binary.uncompressed_sha256`. Any library exporting the `specie_*` symbols is accepted.
2. **Source build differs from the designated build.** Without a prebuilt, CMake runs `cargo build --locked --release -p specie-fold [--features simd-avx512] --lib --bin specie-proverd` through `with-cpu-profile.sh`. That sets `CARGO_ENCODED_RUSTFLAGS` per CPU profile (`-Ctarget-cpu=x86-64`, `+avx2`, or `x86-64-v4` plus the `simd-avx512` feature) and unsets `RUSTFLAGS`, so there is no linker override and no path remap. `cargo` is whatever `find_program` found (`:47-49`). The `rust-toolchain.toml` pin applies only if that `cargo` is a rustup proxy. Nothing compares the built tree with `source_tree_objects`. `check_release_profile.py` does that only in CI, and only for the committed tree, not for the artifact.
3. **Startup checks do not identify the library.** `CheckFoldVkDigest` checks the node's own embedded VK bytes. `CheckReleaseProfilePin` checks the release common-data digest and D_release that the library derives. `SelectAndAssertReleaseFriMode` checks the FRI mode. None identifies the aggregate verifier code (`verify_aggregate_impl`, the vendored plonky2 verifier) that the library contains.
4. **The release record does not bind the artifact.** `build_info()` records `rustc --version` and `cargo --version` from the recording environment, default features parsed from `Cargo.toml` text, and hard-coded `"SPECIE_FOLD_PROD": "1"` and ring depths (`release_record.py:128-140`). The receipt capture records `fold_lib_sha256` and `proverd_sha256` (`receipt_capture.py:60-61`). `validate_node_evidence` checks only that these are 64-hex strings (`release_record.py:286-288`). They are never compared with the profile's reference binary or with any other build.

So the sub-property's premise, "the designated profile identifies the verifier actually built and linked", has no implementing step. The profile describes a reference binary that is tested (`check_verifier_binary.py` replays acceptance vectors through it). The node links a different binary, built from source with different settings or taken from an arbitrary path, whose identity no check establishes.

The related filed issue `fold-cdylib-shared-target-dir-admits-test-seams-build` covers one specific way the linked library can differ: a test-seams build overwriting the production cdylib. This issue covers the absence of any binding between the linked library and the designation.

## Attack Scenario and Steps

Not peer-triggered. Scenarios in which a weaker verifier runs unnoticed:
1. A packager or operator configures `-DSPECIE_FOLD_PREBUILT=/path/libspecie_fold.so` with a library built from a modified tree, an older release or a fork. `specied` links and loads it. Startup passes, because the node-embedded VK, the library-derived release pin and the FRI mode all still match: the release circuit and the C ABI are unchanged.
2. A release record is assembled. Its node evidence carries a `fold_lib_sha256` that nobody compares with the profile's `reference_binary`. A consumer following RELEASING.md's verification steps sees `COMPLETE` with no statement about which verifier binary the evidence ran against.

**Attack Requirements and Assumptions:**
- Requires an operator, packager or build-environment choice (configuration-dependent), not a network adversary.
- Realistic as a distribution practice: prebuilt verifier libraries are the stated purpose of `SPECIE_FOLD_PREBUILT`.

## Impact on Users

No false aggregate is accepted by a node built as the README instructs. The impact is that reproducibility and designation are asserted but not enforced. Users and reviewers who rely on the profile and the release record to know which verifier code runs get no machine-checked link between those documents and the library their node loads.

## Technical Details / Code Analysis

`cmake/Rust.cmake:42-43, 99-101`:
```cmake
set(SPECIE_FOLD_PREBUILT "" CACHE FILEPATH "Prebuilt fold verifier; skip the Cargo build")
...
if(SPECIE_FOLD_PREBUILT)
  set(SPECIE_FOLD_LIB "${SPECIE_FOLD_PREBUILT}")
  add_custom_target(specie_fold_build COMMENT "Using prebuilt fold verifier")
```
Note the comparison with `SPECIE_PROVER_PREBUILT`, described as "Pinned prebuilt libspecie_prover.a" (`:39-41`), which is likewise never hash-checked.

`docs/spec/verifier-profile.json` `build`:
```json
"command": "cargo +nightly-2026-10-08 build --locked --release -p specie-fold --lib --bin export_verifier_profile",
"environment": { "RUSTFLAGS": "-C target-cpu=x86-64 -C linker=gcc-13 --remap-path-prefix=/build/cargo=/cargo", ... }
```
compared with the node build (`cmake/Rust.cmake:106-118`, `cmake/with-cpu-profile.sh`):
```
env --unset=RUSTFLAGS --unset=CARGO_ENCODED_RUSTFLAGS ... with-cpu-profile.sh <profile> cargo build --locked --release -p specie-fold [--features simd-avx512] --lib --bin specie-proverd
# with-cpu-profile.sh: CARGO_ENCODED_RUSTFLAGS='-Ctarget-cpu=x86-64' | '...+avx2' | '-Ctarget-cpu=x86-64-v4'
```

`ci/release_record.py:286-288`:
```python
for name in ("receipt_exe_sha256", "proverd_sha256", "fold_lib_sha256"):
    if not re.fullmatch(r"[0-9a-f]{64}", str(cap.get(name, ""))):
        p.append(f"receipt capture {name} missing")
```

## Reproduction

None executed (no toolchain). To confirm, configure with `-DSPECIE_FOLD_PREBUILT=<any libspecie_fold.so built from a modified tree that keeps the release circuit>`, build and start `specied -regtest`. Expect a successful start. Grep the CMake log and node log for any comparison with `341223911f…` and expect none. For the record, run `release_record.py validate` on a record whose capture's `fold_lib_sha256` is an arbitrary 64-hex string, and expect no problem to be reported.

## Recommendations

- When `SPECIE_FOLD_PREBUILT` is set, require its SHA-256 to equal `reference_binary.uncompressed_sha256` (or a list of designated per-CPU-profile digests) at configure time, unless an explicit, recorded override is given.
- Export a build-identity function from the fold library (source tree id, lockfile digest, features, FRI mode) and check it at node startup against values the node compiled in from the profile.
- In the release record, compare `fold_lib_sha256` with a reproducible build of the designated profile, or with the reference binary when the release ships it. Record the toolchain and features from the artifact's build-identity export rather than from the environment and `Cargo.toml` text.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
