# The fold verifier the node links, and the daemon it spawns, are not bound to the designated verifier build; supported CPU-profile and prebuilt builds run undesignated verifier code with no identity check

**Severity**: Info
**Impact**: No disagreement is shown. Some supported build options give a node a fold verifier and release screen compiled differently from the build the verifier profile designates: `SPECIE_FOLD_CPU_PROFILE=avx2/avx512`, `SPECIE_FOLD_PREBUILT`, a daemon chosen per CPU or by `SPECIE_PROVERD`. Nothing at build, startup or release time binds the loaded verifier code to the designated build. A codegen- or SIMD-specific difference in verification would split nodes by build, and only key digests would be checked.
**Validation Status**: Plausible
**Location**: `cmake/Rust.cmake:39-44, 85-123, 125-177`; `cmake/with-cpu-profile.sh:24-29`; `docs/spec/verifier-profile.json:18-44` (`build`, `reference_binary`); `node/src/node/init.cpp:426-441, 466-504`; `node/src/consensus/fold/prover_client.cpp:60-80` (`daemon_path`); `node/src/consensus/fold/proverd_profile.hpp:1-12`; `ci/circuit.sh:84-98`, `ci/rebake.sh:181-184` (acceptance replay on a separately built library); `ci/release_record.py:100-106` (`build` = export and spec version only); `prover/validity/Cargo.toml:26`, `prover/validity/src/config.rs:43-58`, `prover/validity/src/poseidon2.rs:167-173` (profile-dependent arithmetic)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#node-prover-trust-boundary-and-build-agreement/linked-code-and-abi-agreement` (line 201)
**Violates security property:** `security-properties.md#node-prover-trust-boundary-and-build-agreement/linked-code-and-abi-agreement/loaded-verifier-code-is-the-designated-build` (line 204). This is a verification gap.
**In scope of audit?** Yes. The adversary may choose inputs "whose handling depends on how the node and prover were built ... (release vs test build profile, CPU-feature dispatch ...)", and the scope includes vendored proof-system code that decides what consensus circuits constrain.

## Description

The spec (`§sec:verifierprofile`, `#verifierprofile-designation-rules`) says the designated profile "MUST identify the immutable source revision including vendored changes, locked dependencies, exact build settings and toolchain, verification entry points ... developer or test modes MUST NOT substitute for the designated mode. Independent implementations MUST reproduce the designated acceptance behavior". `docs/spec/verifier-profile.json:18-44` designates one build: `cargo +nightly-2026-10-08 build --locked --release -p specie-fold --lib` with `RUSTFLAGS = -C target-cpu=x86-64 ...`, plus a reference `.so` with a recorded digest.

What the node actually loads and spawns:

1. **Linked library.** `cmake/Rust.cmake` builds `libspecie_fold.so` for `SPECIE_FOLD_CPU_PROFILE` (cache option `baseline|avx2|avx512`, `:44`). `avx2` adds `+avx2`. `avx512` uses `-Ctarget-cpu=x86-64-v4` and enables cargo feature `simd-avx512` (`:89-95`, `with-cpu-profile.sh:24-29`), which turns on `p3-koala-bear/nightly-features` (`prover/validity/Cargo.toml:26`). It also switches the packed-field and Poseidon2 code paths in `prover/validity/src/config.rs:43-58` and `poseidon2.rs:167-173`. Only `baseline` matches the designated flags. Alternatively, `SPECIE_FOLD_PREBUILT` (`:43, 102-104`) links any file the operator names and adds its directory to the RPATH (`:172-174`). There is no version, digest or source check.
2. **Daemon.** `daemon_path()` (`prover_client.cpp:60-80`) runs `SPECIE_PROVERD` if it is set, and otherwise a per-CPU profile build from `SPECIE_PROVERD_PROFILES`. `proverd_profile.hpp:3-6` asserts "Every profile computes identical proofs; they differ only in speed". Under `-prove` that daemon is also the node's aggregate verifier (`init.cpp:503`).
3. **Runtime checks that exist.** All of them bind keys or circuit shapes, not verifier code:
   - `CheckFoldVkDigest` hashes the VK bytes embedded in the node, not anything in the library (`init.cpp:441`).
   - `CheckReleaseProfilePin` has the library rebuild the release common data and `D_release` and compares them with the pin (`init.cpp:433-439`). This exercises the library's circuit builder. It does not exercise its verifier, its native FRI checks or the screen logic.
   - `PreflightVkDigest`, `CheckVerifyVk` and the protocol version check the daemon's baked VK and framing (`init.cpp:476-494`; `prover_client.cpp:805-818`).
4. **Release-time evidence.** The C-ABI acceptance replay (`check_verifier_binary.py`) runs only on a library built inside `ci/circuit.sh finish` or `ci/rebake.sh --full` with the designated flags (`circuit.sh:84-98`, `rebake.sh:181-184`). The `libspecie_fold.so` that `cmake` builds for `specied` is never replayed or compared with `reference_binary`. The release record's `build` block holds only `export_version` and `spec_version` (`release_record.py:100-106`), not the CPU profile or the library digest the node shipped with. The packed-versus-scalar equality test (`ci/prover-gate.sh:300-326`) covers Poseidon2 only, runs only in the full tier, and runs only for the profiles the CI host's CPU supports.

So the property's claim "bound by version or digest to the designated build and feature set, not only by key digests" does not hold. The binding is by key digests plus one release circuit-shape pin.

## Attack Scenario and Steps

This is a verification gap. The scenario below needs a latent codegen- or SIMD-specific defect, which this audit has not demonstrated:
1. Some operators build with `SPECIE_FOLD_CPU_PROFILE=avx512`, a supported cache option, while others use `baseline`.
2. A block producer or registrant finds an input (a release proof or VK, or an aggregate) for which the AVX-512 packed KoalaBear or Poseidon2 path used in verification differs from the scalar path. An example would be a non-canonical-representative edge case in packed Montgomery arithmetic.
3. Nodes split: one build accepts the release or aggregate and the other rejects it. The circuit, proven by a daemon of whichever profile, agrees with only one side.
4. No startup or release check would flag that the avx512 node runs a verifier that the profile does not designate.

**Attack Requirements and Assumptions:**
- A real arithmetic or codegen difference between profiles on a verification path. None was found statically. The evidence that none exists is the full-tier Poseidon2 packed-equality test on whichever profiles the CI host can run.
- Operators choosing a non-default build option that cmake supports.

## Impact on Users

None shown. If a profile-specific defect exists, the result is a consensus split by build flavour, with no startup diagnostic.

## Technical Details / Code Analysis

`cmake/Rust.cmake:89-95, 102-121`:
```cmake
set(_fold_features "")
if(SPECIE_FOLD_CPU_PROFILE STREQUAL "avx2")
  string(APPEND _fold_target "/avx2")
elseif(SPECIE_FOLD_CPU_PROFILE STREQUAL "avx512")
  string(APPEND _fold_target "/avx512")
  set(_fold_features --features simd-avx512)
endif()
...
if(SPECIE_FOLD_PREBUILT)
  set(SPECIE_FOLD_LIB "${SPECIE_FOLD_PREBUILT}")
  add_custom_target(specie_fold_build COMMENT "Using prebuilt fold verifier")
else()
  ... "${SPECIE_BASH}" "${CMAKE_SOURCE_DIR}/cmake/with-cpu-profile.sh"
      "${SPECIE_FOLD_CPU_PROFILE}" "${SPECIE_CARGO}" build --locked --release -p specie-fold ${_fold_features} --lib --bin specie-proverd ...
```
`cmake/with-cpu-profile.sh:24-29`:
```sh
  x86_64-*:baseline) flags='-Ctarget-cpu=x86-64' ;;
  x86_64-*:avx2) flags=$'-Ctarget-cpu=x86-64\x1f-Ctarget-feature=+avx2' ;;
  x86_64-*:avx512) flags='-Ctarget-cpu=x86-64-v4' ;;
```
`docs/spec/verifier-profile.json:29`: `"RUSTFLAGS": "-C target-cpu=x86-64 -C linker=gcc-13 --remap-path-prefix=/build/cargo=/cargo"`.

`node/src/node/init.cpp:426-441`: the only library-facing startup checks are `SelectAndAssertReleaseFriMode`, `CheckReleaseProfilePin` and `CheckFoldVkDigest`. None reads a build identity from the library. The library exports no build-info symbol. Only the daemon binary has `--build-info` (`bin/specie-proverd.rs:14-33`), and the node never calls it to check the result.

`prover_client.cpp:60-80`:
```cpp
const char* daemon_path() {
  if (const char* e = std::getenv("SPECIE_PROVERD"); e && *e)
    return e;
  const auto table = ParseProfileTable(SPECIE_PROVERD_PROFILES);
  ...
```

## Reproduction

None run (no toolchain in the container). To confirm or rule out a split:
- Build `libspecie_fold.so` for `baseline`, `avx2` and `avx512` (each needs a host that can run it). Run `docs/spec/tools/check_verifier_binary.py --library <each>` and the aggregate and release KAT corpora (`conformance/*/aggregate_kats`, `node/test/fixtures/release_accept.json`), plus a mutated corpus (bit flips in proofs and VKs, alias-band field encodings). Compare the rc vectors.
- Compare `sha256` of the cmake-built `baseline` library against `reference_binary.uncompressed_sha256` to see whether the designated build is reproducible from the node's build path.

## Recommendations

- Export a `specie_fold_build_info()` symbol (source tree hash, feature set, target-cpu) and have `init.cpp` refuse value-bearing startup unless it matches the designated build, or record the mismatch prominently. Do the same for the daemon (`--build-info` or a STATUS field), checked in `PreflightVkDigest`.
- Run the C-ABI acceptance replay against the library that `cmake` actually links for every supported profile, and record the profile and library digest in the release record.
- Either designate the non-baseline profiles in `verifier-profile.json`, with their own acceptance evidence, or restrict value-bearing builds to `baseline` and remove `SPECIE_FOLD_PREBUILT` from the value-bearing path.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
