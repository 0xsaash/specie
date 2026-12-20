# The fold VK pin does not commit to gate constraint semantics, so "VK-neutral" (byte-identical VK) does not mean "circuit-neutral" for vendored proof-system changes

**Severity**: Info
**Impact**: No disagreement is shown. A change to vendored plonky2 gate evaluation code (or to the native plonky2/FRI verifier) can change which aggregates the node accepts. If it keeps the gate count, constraint count and constants unchanged, it leaves `fold_vk.bin`, its SHA-256 and every runtime and gate VK check unchanged. Two node releases with identical "designated" fold keys could then accept different proof sets, and the documented test for VK-neutrality would pass.
**Validation Status**: Plausible
**Location**: `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/circuit_builder.rs:1343-1354` (`circuit_digest`, upstream `TODO: This should also include an encoding of gate constraints`); `prover/fold/vendor/plonky2_goldibear/plonky2/src/util/serialization/mod.rs:1863-1903, 2049-2084` (VK serialization); `prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/poseidon2_koalabear.rs:164-177`, `gates/poseidon2_internal_permutation_koalabear.rs:60-72`, `gates/arithmetic_subext.rs:97-110` (gate `serialize` writes no constraint data); `prover/fold/specie-fold/src/vk.rs:312-323` (`fold_vk_digest` = SHA-256 of those bytes); `prover/fold/vendor/PLONKY2-MODIFICATIONS.md:13-16, 37-40`; `prover/validity/vendor/PLONKY3-MODIFICATIONS.md:8-9, 98-122`; `docs/spec/tools/refresh_verifier_profile.py:164-165`; `ci/circuit.sh` (`finish`); `conformance/{mainnet,regtest}/aggregate_kats/vectors.json`; `node/src/consensus/fold/fold_vk.hpp:43-61`; `node/src/consensus/fold/prover_client.cpp:805-845`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#mirror-and-reference-faithfulness/verifier-profile-and-key-designation` (lines 193-194)
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/verifier-profile-and-key-designation/keys-track-vendored-proof-system-changes` (line 193). This is a verification gap.
**In scope of audit?** Yes. The out-of-scope paragraph keeps in scope "vendored proof-system code that decides which circuit's constraints those are or what they constrain: the designated preprocessed-commitment and verifying-key pins ... and gadgets ... that consensus circuits call". Proof-system soundness itself is not claimed broken here.

## Description

Sub-property 193 requires that every change to vendored proof-system code is either VK-neutral or comes with a lockstep re-pin of the node's baked keys and conformance pins. The project's own rule assumes that VK-neutral means the change does not alter the circuit, the proof or verification. `PLONKY2-MODIFICATIONS.md:13-16` says:

> Before landing a plonky2 change, confirm it is VK-neutral, unless a VK change is intended and the consumers' pinned verification keys ... are re-pinned in lockstep. Prover-only changes ... do not alter the circuit, the proof or verification, and are VK-neutral.

Entry #1 establishes neutrality empirically by VK byte-identity (`:37-40`: "regenerating the full production fold VK ... gave a `fold_vk_sha256` identical to the pinned one ... VK-neutrality is empirical, not only argued").

VK byte-identity cannot establish that the circuit is unchanged, because the plonky2 VK format does not encode gate constraint semantics:

1. `VerifierOnlyCircuitData` serializes `constants_sigmas_cap` and `circuit_digest` (`serialization/mod.rs:2049-2069`). The digest is a hash of the constants/sigmas cap, the domain separator and `degree_bits`. The vendored builder still carries the upstream note `// TODO: This should also include an encoding of gate constraints.` (`circuit_builder.rs:1345`).
2. `CommonCircuitData` serializes the config, FRI params, selector info, `quotient_degree_factor`, `num_gate_constraints`, `num_constants`, `num_public_inputs`, `k_is` and so on, plus each gate as a serializer tag and its own `serialize` payload (`serialization/mod.rs:1863-1903, 2292-2304`).
3. The gate payloads carry no constraint data. `Poseidon2KoalaBearGate::serialize` writes nothing, and `deserialize` rebuilds the gate from `config` (`poseidon2_koalabear.rs:164-177`). Its round constants (`hash/poseidon2_koalabear.rs:36-54`) and its `eval_unfiltered`/`eval_unfiltered_circuit` formulas live in Rust code. The internal-permutation gate is the same (`poseidon2_internal_permutation_koalabear.rs:60-72`). The new `ArithmeticSubextGate` writes only `num_ops` (`arithmetic_subext.rs:97-110`).
4. `fold_vk_digest` is SHA-256 of exactly these bytes (`vk.rs:312-323`). Every check the node and daemon run compares these bytes or this digest: `CheckFoldVkDigest` (`fold_vk.hpp:43-49`), `FoldVkFor` (`:52-61`), `CheckVerifyVk` and `PreflightVkDigest` (`prover_client.cpp:805-845`), the durable-cache anchor (`fold_cache.rs:63-69`), `fold_vk_pin` (full tier) and `check_vk_fresh.sh` (prelaunch).

As a result, an edit to a gate's evaluation that keeps `num_gate_constraints`, `quotient_degree_factor`, the gate list and the constant columns unchanged produces a byte-identical fold VK. This covers a changed coefficient, a dropped term, or a constraint made weaker in only one of `eval_unfiltered` / `eval_unfiltered_base_packed`. The same holds for edits to the native plonky2 verifier or the FRI verifier code. The circuit the node actually checks has changed, and every VK-based check still reports "fresh" and "pinned".

One more binding exists, but it is not independent of the change. `verifier-profile.json` pins the Git tree objects of `prover/fold` and `prover/validity`, vendor included, and `check_release_profile.py` fails on any production change. The remedy that `docs/changes.md` prescribes is `ci/circuit.sh finish`, which runs `refresh_verifier_profile.py`. That script rewrites `source_tree_objects` to the new trees (`refresh_verifier_profile.py:164-165`). `finish` also replays the C-ABI acceptance cases. The aggregate negative cases are `flipped_agg_byte`, `wrong_stateroot`, `wrong_height`, `truncated_vk` and `bad_magic` (`aggregate_kats/vectors.json`). None targets gate soundness, and old honest proofs still verify under a weakened gate. So `finish` re-designates the edited source automatically, and the only remaining check on the edit is human review of whether it was "VK-neutral".

The change logs do not consistently carry a VK classification either. `PLONKY3-MODIFICATIONS.md:8-9` says "None changes an AIR, a circuit or a baked verifying key". Yet #7 "changes the FRI transcript" (`:98-103`) and is replayed in-circuit by `specie-fold/src/wrap.rs`. #8 supplies the production degree-8 challenge field (`:105-108`), and #10 adds preprocessed columns to the production proof format (`:115-122`). None of #6-#10 has a "VK impact" line. In `PLONKY2-MODIFICATIONS.md`, #11 (the production recursion profile), #12 and #13 have none. #11 is the known pending rebake and is recorded here only as context.

## Attack Scenario and Steps

This is a verification gap. It needs a defective or malicious vendored edit, which this audit has not found:
1. A vendored plonky2 change edits `Poseidon2KoalaBearGate::eval_unfiltered`. It could, for example, drop one S-box term or use a different internal-diagonal constant in the constraint while the native hash is unchanged. The change keeps the constraint count and gate set.
2. `gen_fold_vk` reproduces the pinned `fold_vk_sha256`, because the native hash, the constants and sigmas, and the common data are unchanged. The author records the change as VK-neutral, following the documented procedure.
3. `circuit.sh finish` re-records the source trees, the acceptance replay passes, and the release ships with the same `fold_vk.bin`.
4. Nodes on the new release accept fold proofs whose in-circuit Poseidon2 rows satisfy the weakened constraint. Nodes on the previous release, with the same pinned key, reject them. A prover that exploits the weakened gate gets an aggregate the new nodes cover and the old nodes refuse. The circuit and the node rules now disagree, and the key pins report no change.

**Attack Requirements and Assumptions:**
- A vendored-code change of this shape has to land: a defect, or an insider. The adversary in the property paragraph is a block producer or prover, who then exploits it.
- Equivalently, operators run node builds from different source revisions (`SPECIE_FOLD_PREBUILT`, or mixed releases) with identical fold VK pins. The build-identity half of this is already filed as `linked-fold-verifier-build-not-bound-to-designated-profile-build`. This issue is the source-change half: the key pin is not a commitment to the constraint system.

## Impact on Users

None today. The risk is a false assurance: the project's VK-neutrality test, its rebake freshness checks and the node's startup key checks are all blind to this class of change.

## Technical Details / Code Analysis

`prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/circuit_builder.rs:1342-1354`:
```rust
        let constants_sigmas_cap = constants_sigmas_commitment.merkle_tree.cap.clone();
        let domain_separator = self.domain_separator.unwrap_or_default();
        let domain_separator_digest = C::Hasher::hash_pad(&domain_separator);
        // TODO: This should also include an encoding of gate constraints.
        let circuit_digest_parts = [
            constants_sigmas_cap.flatten(),
            domain_separator_digest.to_vec(),
            vec![
                F::from_canonical_usize(degree_bits),
                /* Add other circuit data here */
            ],
        ];
```

`prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/poseidon2_koalabear.rs:164-177`:
```rust
    fn serialize(
        &self,
        _dst: &mut Vec<u8>,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<()> {
        Ok(())
    }

    fn deserialize(
        _src: &mut Buffer,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<Self> {
        Ok(Poseidon2KoalaBearGate::new(&_common_data.config))
    }
```

`prover/fold/specie-fold/src/vk.rs:312-323`:
```rust
pub fn fold_verifier_bytes(data: &CircuitData<KoalaBear, C, D, NHO>) -> Vec<u8> {
    data.verifier_data()
        .to_bytes(&SpecieGateSerializer)
        .expect("fold verifier circuit data must serialize")
}

/// The pinned consensus constant: sha256 of the fold verifier bytes.
pub fn fold_vk_digest(data: &CircuitData<KoalaBear, C, D, NHO>) -> [u8; 32] {
```

`docs/spec/tools/refresh_verifier_profile.py:164-165` (run by `ci/circuit.sh finish`):
```python
    for path in profile['source_tree_objects']:
        profile['source_tree_objects'][path] = tree_id(path)
```

Contrast this with the earlier entry #7 (`PLONKY2-MODIFICATIONS.md:96-114`). That fix changed a constant passed to `add_const`, which lands in the constants polynomial, so the VK moved and the re-bake was forced. A fix or regression inside a gate's evaluation would not move it.

## Reproduction

None (no toolchain in this container). Confirming experiment: in a throwaway copy, change one coefficient in `Poseidon2KoalaBearGate::eval_unfiltered` and the matching `eval_unfiltered_circuit` and `eval_unfiltered_base_packed`, leaving `num_constraints()` unchanged. Then run `SPECIE_FOLD_PROD=1 cargo run --release -p specie-fold --bin gen_fold_vk -- --full` and compare `fold_vk_sha256` with `conformance/mainnet/fold_vk.json`. The prediction is that the digest is identical, while `cargo test --release --test consensus_gate` or a gate `test_eval_fns` run shows that the circuit's accept set changed. A cheaper static check is to serialize `VerifierCircuitData` and confirm that no byte depends on gate evaluation code.

## Recommendations

- Treat any edit under `prover/fold/vendor/` or `prover/validity/vendor/` to a gate's `eval_*`, to a gadget, or to a native verifier as a circuit change, whatever the VK digest says. Replace "confirm VK byte-identity" with a constraint-semantics check, for example a hash of every gate's constraint evaluations at fixed random points (a constraint fingerprint, like the block AIR's `block_tx24_full_fingerprint`). Pin that hash next to `fold_vk_sha256` and check it in `fold_vk_pin` and `check_vk_fresh.sh`.
- Do not let `refresh_verifier_profile.py` re-designate a changed vendored tree silently. Require an explicit entry in the modification log with a "VK impact" and a "constraint impact" line, and have `check_release_profile.py` require such an entry for each changed vendored path.
- Fix the stale header in `PLONKY3-MODIFICATIONS.md:8-9` and add VK-impact lines to PLONKY3 #6-#10 and PLONKY2 #11-#13.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
