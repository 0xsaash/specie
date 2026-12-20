# A verify-only node starts and verifies aggregates under a fold VK pin that no longer matches the linked library's recursion profile; it refuses to start today only because the release-common pin is stale too

**Severity**: Info
**Impact**: When the compiled-in fold VK pin falls behind the circuit source (as it has now, with the 23/59/62 rebake pending), a node that only verifies (no `-prove`) checks nothing at startup or at verification that ties the pinned key to the linked fold library. It would accept aggregates proven under the superseded recursion profile (21 permutation challenges, 54 outer queries, inner 57 queries) that the pinned bytes carry. In the current tree the node refuses to start, but only because the release-common profile pin went stale at the same time. A future change that leaves the fold VK stale but the release common current would start cleanly.
**Validation Status**: Plausible
**Location**: `node/src/node/init.cpp:425-444` (startup checks); `node/src/consensus/fold/fold_vk.hpp:42-49` (`CheckFoldVkDigest`); `node/src/consensus/fold/aggregate_verifier_fold.cpp:25-46`; `prover/fold/specie-fold/src/abi.rs:104-131` (`verify_aggregate_impl` takes `common` from the VK bytes); `prover/fold/specie-fold/src/sample_cache.rs:151-155` (sibling that does check config); `prover/fold/specie-fold/src/abi.rs:756-790` with `pipeline.rs:1115-1128` (`specie_fold_release_profile_pin`, the check that fails today); `cmake/GeneratedHeaders.cmake:51-77` (fold VK drift check)
**Found by agent:** sub-property-auditor, batch = security-properties.md l.122-124 / l.154 (depth 6: pinned-artifact freshness, bake-input integrity, circuit-change key rotation, verify-to-commit re-check)
**Violates security property:** `security-properties.md#verifier-designation-and-build-integrity/verifying-key-and-parameter-pinning/pinned-artifact-provenance/pinned-artifact-freshness`
**In scope of audit?** Yes. The node's aggregate verifier accepts untrusted proofs and must run "under pinned keys, pinned parameters". The question is whether a pin that has fallen behind the designated recursion profile is detected or fails closed.

## Description

The node verifies every aggregate with the bytes compiled into `fold_vk.gen.h` (`FoldVkFor`). `specie_verify_aggregate` decodes `VerifierCircuitData` from those bytes and verifies under the `CommonCircuitData` they carry: circuit config, `num_challenges`, FRI query rounds, PoW bits and the gate list (`abi.rs:113-131`). The recursion profile the node enforces is therefore whatever the pin says, not what the linked library is built for.

These checks tie the pin to something:

| Check | When | What it compares | Detects pin-vs-source staleness? |
|---|---|---|---|
| CMake drift check (`GeneratedHeaders.cmake:51-77`) | configure | `fold_vk.gen.h` vs `conformance/*/fold_vk.{bin,json}` | No (header vs files) |
| `CheckFoldVkDigest` (`fold_vk.hpp:42-49`, `init.cpp:441`) | startup | SHA-256(embedded bytes) vs embedded digest | No (both come from the same files) |
| `PreflightVkDigest` / `CheckVerifyVk` (`init.cpp:476-485`, `prover_client.cpp:805-830`) | `-prove` only | daemon's baked key vs pin | Yes, but only for prover nodes |
| `fold_cache::anchor_or_reject` | daemon bake, conditional | baked key vs pin | Yes, prover side only (and see the filed `daemon-production-fold-bake-skips-pin-anchor-without-cache-dir-or-pin`) |
| `tests/fold_vk_pin.rs` (prover-gate full tier), `ci/check_vk_fresh.sh` (prelaunch) | release | re-baked key vs pin | Yes, for shipped artifacts only |

A node that only verifies (`want_verify && !prove`) runs none of the checks in the last three rows. Nothing in `verify_aggregate_impl` compares the decoded `vk.common.config` with `CircuitConfig::standard_recursion_config_kb()` or with the PROD FRI constants of the library it is linked against.

A sibling path in the same crate does make that comparison. `sample_cache::decode` rejects a cached class sample whose `common.config != CircuitConfig::standard_recursion_config_kb()` (`sample_cache.rs:151-152`). The consensus-critical aggregate verifier performs no equivalent check on the pinned key (AUDIT-GUIDE §10).

The tree is in this state now (operator-known, pending rebake). I decoded the pinned keys with a stand-alone parser (`poc/stale-fold-vk-pin-accepted-at-startup-refusal-only-via-release-pin/parse_vk.py`, following `write_verifier_circuit_data`):
- `conformance/mainnet/fold_vk.bin`, `conformance/regtest/fold_vk.bin` and both `aggregate_kats/vk.bin`: `num_challenges = 21`, outer `num_query_rounds = 54`, `proof_of_work_bits = 22`, `degree_bits = 17`, 587 PIs.
- `docs/spec/verifier-profile/release-common.bin`: `num_challenges = 21`, 54 queries, `degree_bits = 15`.
- Source: `SPECIE_NUM_CHALLENGES = 23` and `SPECIE_OUTER_NUM_QUERY_ROUNDS = 59` (`plonky2/src/plonk/circuit_data.rs:125,132`), and `PROD_NUM_QUERIES = 62` (`config.rs:170`). The spec table (`#fpi` rung-1 table, spec-statements l.903) and `docs/security/soundness-calc.py:129` ("Deployed verifier profile … 23 base pairs, 62 inner / 59 outer") both describe 23/59/62 as deployed.

Why the current node still refuses to start: in production FRI mode `init.cpp:433-438` calls `CheckReleaseProfilePin`. That hashes the *circuit-built* batch-burn common (`build_canonical_batch_burn_common()`, built with today's 23/59 config) and compares the hash with the stale pin generated from `verifier-profile.json` (21/54). The hashes differ, so `InitError`. This refusal is a side effect of the release profile having been baked alongside the fold VK. The check never looks at the fold VK.

## Attack Scenario and Steps

No attack exists on the current tree, because the node refuses to start. The latent scenario:

1. A change moves the fold circuit or the recursion profile the fold uses, but not the batch-burn common. Examples: an AIR edit under `prover/validity/` (routed by `ci/test_map.txt` to `prover-fast`, not to the rebake flow), a canonicity or bridge-weld fix in `canonicity.rs`, or a fold-only parameter. The pin is not re-baked.
2. A node is built from that commit, for example by an operator building from source before a release. The CMake drift check passes, and `CheckFoldVkDigest` and `CheckReleaseProfilePin` both pass.
3. The node verifies peer aggregates under the old pinned relation. If the source change was a soundness fix (a missing constraint, or a raised challenge or query count), the node still accepts proofs that the fix was meant to exclude. A prover can produce them with the previous source.

**Attack Requirements and Assumptions:**
- The node is built from a commit between a circuit or profile change and its rebake. Shipped releases are protected, because `fold_vk_pin` is a required `gate_full` marker.
- The adversary can only exploit a weakness that the newer source fixed. Producing a proof under the old pin needs no special capability beyond running the old prover.

## Impact on Users

None for release builds, and none on the current tree, because of the incidental refusal. The finding is about how freshness fails. Freshness of the fold VK is enforced only at release time. At run time the node fails closed on a stale pin only by coincidence. The configuration the node enforces (its pin) can differ from the one the spec, the profile calculator and the source call "deployed" without any runtime signal.

## Technical Details / Code Analysis

`prover/fold/specie-fold/src/abi.rs:113-131`: the verifier takes all parameters from the supplied (pinned) bytes:
```rust
    let vk = match catch_unwind(AssertUnwindSafe(|| {
        VerifierCircuitData::<KoalaBear, C, D, NHO>::from_bytes(vk_slice.to_vec(), &SpecieGateSerializer)
    })) { Ok(Ok(vk)) => vk, _ => return Err(2), };
    let proof = match catch_unwind(AssertUnwindSafe(|| decode_aggregate(agg_slice, &vk.common))) { … };
    let verified = catch_unwind(AssertUnwindSafe(|| {
        check_cyclic_proof_verifier_data(&proof, &vk.verifier_only, &vk.common).is_ok()
            && vk.verify(proof.clone()).is_ok()
    }));
```

`node/src/consensus/fold/fold_vk.hpp:42-49`: the only startup check on the fold VK is self-referential:
```cpp
inline bool CheckFoldVkDigest() {
  if (FoldVkDigestHex(FOLD_VK, FOLD_VK_LEN) != FOLD_VK_SHA256)
    return false;
  ...
}
```

`prover/fold/specie-fold/src/sample_cache.rs:151-152`: the sibling that does compare against the live config:
```rust
        if data.common.config != CircuitConfig::standard_recursion_config_kb()
            || data.common.fri_params.degree_bits > 20
```

`node/src/node/init.cpp:433-443`: the release pin check (the one that fails today) runs before the fold VK self-check. It hashes a circuit-built release common and never reads `FOLD_VK`.

## Reproduction

No PoC was run (no toolchain in this container). The decoder and its output are in `audits/aggregate-soundness/poc/stale-fold-vk-pin-accepted-at-startup-refusal-only-via-release-pin/` (`parse_vk.py`, `parse_common.py`, `output.txt`, `README.md`); it is a model of the plonky2 decoder, not the real code path. It shows 21 challenges and 54 queries in every pinned key.

Confirming test, with a toolchain:
1. On the current tree, build `specied` and start it on testnet. Expect `release verifier profile pin FAILED … Refusing to start.` (the incidental refusal).
2. Re-bake only the release profile (`export_verifier_profile`, regenerate `release_profile_pin.gen.h`) and leave `conformance/*/fold_vk.*` stale. Start the node. Expect it to start, `CheckFoldVkDigest` to pass, and the node to accept `conformance/mainnet/aggregate_kats/aggregate.bin` (a 21-challenge proof) through `specie_verify_aggregate`, although the library's `standard_recursion_config_kb()` is 23/59.
3. With the proposed check below, step 2 should refuse to start.

## Recommendations

- Export a cheap check from the fold library, for example `specie_fold_vk_matches_profile(vk, len)`. It would decode the pinned key and require `common.config == standard_recursion_config_kb()`, `fri_params.config == config.fri_config`, the expected `degree_bits` and `num_public_inputs`, and a gate list drawn only from the production gate set. Call it in `init.cpp` next to `CheckFoldVkDigest` whenever a VK would be consumed, and refuse to start on mismatch. This catches every recursion-profile change (the class now pending) without a 40-minute rebake.
- Run `fold_vk_pin` in the circuit/fast tier, or at least make `ci/test_map.txt` route `prover/validity/` changes through the rebake flow, so that pin and source cannot diverge on the main branch for long.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
