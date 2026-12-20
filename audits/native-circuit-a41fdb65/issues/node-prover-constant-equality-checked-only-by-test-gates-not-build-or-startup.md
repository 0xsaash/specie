# Node and prover consensus constants are compared only by optional test and CI gates, not at build or startup; the node's live base-fee and capacity-class copies are tied to nothing

**Severity**: Info
**Impact**: No disagreement exists today, because every value is equal. Two things can change independently and still build and start a value-bearing `specied` with no diagnostic: a Rust prover constant, and the node's hand-copied rule constants in `node/consensus/ledger.hpp`. Those copies are the base-fee denominator and cap, `MAX_PAYLOAD`, the capacity-class table, the class rounding and `TOP_SIG_CLASS`. The node and the circuit would then compute a different next base fee or capacity class, which splits the chain or leaves blocks unprovable. Only a test build (`BUILD_TESTING=ON`) or the CI gate would notice.
**Validation Status**: Plausible
**Location**: `cmake/GeneratedHeaders.cmake:26-48` (configure-time JSON to header only); `ci/constants_equivalence.sh:12-20` and `node/test/CMakeLists.txt:880-881` (Rust to JSON, as a ctest only); `node/consensus/ledger.hpp:42-44, 111-116, 120-150` (untied hand literals used by the live rule); `node/src/ledger/ledger_abi.cpp:17-33` and `node/src/tx/transaction.cpp:506-509` (the static_asserts that do exist); `node/src/node/node_context.cpp:192-194` (live base-fee call); `prover/validity/src/state_machine.rs:49-55, 106-118` (Rust source of the same constants); `node/src/consensus/consensus_constants.h:13` (`PARAMETER_DIGEST_SHA256`, which nothing consumes); `node/src/node/init.cpp:426-441` (startup checks, none of them on constants)
**Found by agent:** sub-property-auditor, batch = `security-properties.md#node-prover-trust-boundary-and-build-agreement/parameter-and-verifier-mode-agreement/build-time-constant-equality`
**Violates security property:** `security-properties.md#node-prover-trust-boundary-and-build-agreement/parameter-and-verifier-mode-agreement/build-time-constant-equality` ("the constants compiled into the node and those compiled into the prover and fold libraries are checked equal at build or startup"). This is a verification gap.
**In scope of audit?** Yes. The scope covers "generated constants and verifier profiles, where drift can hide or cause a disagreement", and the next base fee is one of the post-state values the property names.

## Description

The sub-property requires an equality check *at build or startup* between the constants compiled into `specied` and those compiled into `libspecie_fold.so` and `specie-proverd`, which include the validity crate as an rlib. The chain of ties that actually exists is:

| Link | Where checked | When |
|---|---|---|
| Rust source to `conformance/consensus_constants.json` | `ci/constants_equivalence.sh` step 1 and `ci/conformance.sh` step 1, which run `gen_conformance --constants-only` and `cmp` | CI gate, or ctest `constants_equivalence_test` (needs `BUILD_TESTING=ON` and cargo). **Not** part of `cmake --build` |
| JSON to generated `node/src/consensus/consensus_constants.h` | `GeneratedHeaders.cmake` (`compare_files`, `FATAL_ERROR`) | configure time (build) |
| Generated header to the node's executing copies in `node/consensus/ledger.hpp` (`specie_core::`) | `static_assert`s in `ledger_abi.cpp:17-33` and `transaction.cpp:506-509` for `AGG_LAG`, `F_FEE`, `FLOOR`, `VSIZE_REF`, `REGISTRATION_FEE`, `MIN_LOCK_AMOUNT`, `MAX_RELEASE_AMOUNT`, `RELEASE_VBYTES`, `EMISSION_INITIAL`, `HALVING_INTERVAL` (and `WIRE_SIG_LEN` in a unit test) | build, **only for those constants** |
| Library to node at startup | none. The fold library exports no constant or parameter digest. `PARAMETER_DIGEST_SHA256` is generated into the node header and read by nothing | — |

Two gaps follow:

1. **Rust against everything else is checked only at test or gate time.** The documented release build (`cmake -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=OFF`) never runs `gen_conformance`. A Rust-side constant change that was not re-exported builds and starts cleanly. Its first symptom is a consensus disagreement at run time. This has already happened in this tree: `conformance-release-envelope-dims-stale-legacy-84-215-vs-source-57` shows a committed `consensus_constants.json` that its own regeneration gate would reject. Configure still passes, because configure checks only JSON against the header.

2. **The constants the node actually executes for base fee and capacity class are tied to nothing.** `node_context.cpp:192-194` computes the next base fee through `specie_base_fee_next` → `specie_core::base_fee_next` (`ledger.hpp:120-150`). That function uses the hand literals `MAX_PAYLOAD = 33488896`, `TARGET_PAYLOAD = MAX_PAYLOAD/2`, `TARGET_LOAD = TOP_SIG_CLASS/2`, `BASE_FEE_MAX_CHANGE_DENOM = 8` and `BASE_FEE_MAX = 4294967295`. Capacity-class selection (`ledger.hpp:60-110`) uses the hand literals `SEG_PER_SIG_EQUIV = 8` and `SIG_CLASSES = {128, 256, 512}`. None of these is `static_assert`ed against the generated `MAX_PAYLOAD_BYTES`, `TARGET_PAYLOAD_BYTES`, `BASE_FEE_MAX_CHANGE_DENOM`, `BASE_FEE_MAX`, `SEG_PER_SIG_EQUIV`, `SIG_CLASSES` or `TOP_SIG_CLASS`, even though those exist in `consensus_constants.h`. The generated header's values therefore never reach the node's base-fee or class rule. Editing either the Rust source and regenerating, or `ledger.hpp`, leaves the other side unchanged and the build green. (`chainparams.cpp:19` asserts a literal `16744448` against `TARGET_PAYLOAD_BYTES`. That literal is only the default of `nBaseFeeTargetPayload`, not the `ledger.hpp` value the live path uses when the two are equal.)

The circuit's side of the same rules comes from `prover/validity/src/state_machine.rs:49-55, 106-118` (`SEG_PER_SIG_EQUIV`, `SIG_CLASSES`, `TOP_SIG_CLASS`, `MAX_PAYLOAD`, `TARGET_PAYLOAD`, `BASE_FEE_MAX_CHANGE_DENOM`, `BASE_FEE_MAX`, `TARGET_LOAD`), together with the block AIR that consumes them. These are baked into the fold VK. A Rust-side change therefore moves the VK, and the node refuses to start on the VK digest (`CheckFoldVkDigest`) until the conformance pins are re-baked. That only prompts a rebake. Nothing then forces `ledger.hpp` to follow, because the rebake regenerates the JSON and the header and neither feeds `ledger.hpp`.

The `SEC_FEE_BPS` hand copy belongs to the same class. It is already filed as `state-machine-rs-declares-test-only-but-feeds-air-and-node-release-screen` and is not counted here. The release proof and VK size caps are filed as `release-vk-size-cap-hand-copies-without-cross-implementation-tie`.

## Attack Scenario and Steps

This is a verification gap. No adversary can change constants. The failure is a maintenance drift that the claimed build or startup check would have caught:
1. A developer changes `BASE_FEE_MAX_CHANGE_DENOM` (or the class table) in `prover/validity/src/state_machine.rs`, re-bakes the fold VK and regenerates `conformance/` and `consensus_constants.h`, so every build-time check passes.
2. `node/consensus/ledger.hpp` still holds the old literal, and no `static_assert` links it to the regenerated header.
3. A release `specied` built with `BUILD_TESTING=OFF` starts cleanly, since startup compares only VK and release-profile digests.
4. At the first block whose base-fee step differs, the node's next base fee differs from the one the circuit constrains. Either the node rejects headers that honest provers can prove, or it accepts headers no prover can prove. The result is a chain split or a coverage halt.

**Attack Requirements and Assumptions:**
- A source change merged without the full test gate. Per `RELEASING.md`, release requires `gate_full`, which runs the fee and occupancy KAT tests and `constants_equivalence_test`, so a release that follows the process would catch this. The gap is that build and startup do not enforce it, as the sub-property claims.

## Impact on Users

None today. If drift lands, a consensus split appears on base fee or capacity class, and nothing at build or startup reports it.

## Technical Details / Code Analysis

`node/consensus/ledger.hpp:42-44, 111-116` (hand literals with no tie):
```cpp
static const uint64_t SEG_PER_SIG_EQUIV = 8;
static const uint64_t SIG_CLASSES[3] = {128, 256, 512};
static const uint64_t TOP_SIG_CLASS = 512;
...
static const uint64_t MAX_PAYLOAD = 33488896;
static const uint64_t TARGET_PAYLOAD = MAX_PAYLOAD / 2;
static const uint64_t TARGET_LOAD = TOP_SIG_CLASS / 2;
static const uint64_t BASE_FEE_MAX_CHANGE_DENOM = 8;
static const uint64_t BASE_FEE_GENESIS = F_FEE;
static const uint64_t BASE_FEE_MAX = 4294967295ull;
```

`node/src/node/node_context.cpp:192-194` (the live call goes to the `ledger.hpp` copy):
```cpp
  if (target == static_cast<uint64_t>(specie::consensus::TARGET_PAYLOAD_BYTES))
    return specie_base_fee_next(parent->baseFee, parent_payload_len, parent_load);
```

`node/src/ledger/ledger_abi.cpp:17-33`: the existing `static_assert` block, which covers fee, floor, lock, release and emission constants but not the ones above. A repository grep for `specie_core::(BASE_FEE|MAX_PAYLOAD|TARGET_|SIG_CLASSES|TOP_SIG|SEG_PER)` outside tests finds only `node_context.cpp:5674` (a size bound) and the full-block differential test.

`ci/constants_equivalence.sh:12-20` runs `cargo run --bin gen_conformance -- --constants-only` and `cmp`. It is reachable only through ctest (`node/test/CMakeLists.txt:880`) or the CI gate.

`node/src/consensus/consensus_constants.h:13`: `PARAMETER_DIGEST_SHA256 = "3e655afa..."`. Repository grep shows no consumer in the node or the fold ABI, so no startup comparison exists against what the library was compiled with.

## Reproduction

None run (no toolchain in the container). To confirm:
- Change `BASE_FEE_MAX_CHANGE_DENOM` in `node/consensus/ledger.hpp` to `9`. Run `cmake -DBUILD_TESTING=OFF` and build. Expect configure and build to succeed, and `specied -testnet` to start past `CheckFoldVkDigest` and `CheckReleaseProfilePin`. Then build with `BUILD_TESTING=ON` and expect `fee_model_kat_tests` and `full_block_diff` to fail.
- Change `SIG_CLASSES` in `ledger.hpp` to `{128, 256, 1024}` and expect the same green build.

## Recommendations

- Add `static_assert`s in `ledger_abi.cpp` tying every `specie_core::` constant the node executes (`SEG_PER_SIG_EQUIV`, `SIG_CLASSES[i]`, `TOP_SIG_CLASS`, `MAX_PAYLOAD`, `BASE_FEE_MAX_CHANGE_DENOM`, `BASE_FEE_MAX`, `SEC_FEE_BPS[i]`, `RING_DEPTH`, `HIST_*`) to the generated header. Better still, define them from the generated header.
- Have the fold library export a constants digest, for example a `specie_fold_parameter_digest()` over the same fields `gen_conformance` exports, and compare it at startup with a digest the node computes from `consensus_constants.h`. Alternatively, run `gen_conformance --constants-only` as a build step of `specie_fold_build`, so the Rust-to-JSON check is part of every build.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
