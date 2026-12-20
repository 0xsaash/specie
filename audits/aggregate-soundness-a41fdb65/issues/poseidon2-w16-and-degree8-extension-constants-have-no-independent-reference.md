# Width-16 proof-system Poseidon2 and degree-8 extension constants are checked only against vectors generated from their own shared tables

**Severity**: Info
**Impact**: Verification gap only. No forged proof is possible today: the constants are correct by first-principles checks. But a wrong round constant, internal-diagonal entry or extension constant would be copied consistently into the native verifier, the in-circuit gates and the C++ port, and every in-tree test would still pass. The FRI/Merkle/Fiat-Shamir hash or the challenge field of every proof layer could then be weakened with no gate noticing.
**Validation Status**: Plausible
**Location**: `prover/validity/src/poseidon2.rs` (`Consts::frozen`, the source table); `prover/validity/src/bin/dump_constants.rs:38-89` (generates the "truth" vectors from that table); `prover/validity/vendor/koalabear_poseidon2_v3_truth.json`; `node/consensus/gen_constants.py` and `node/consensus/Makefile:28-31,40-48` (the C++ header is generated from the truth JSON); `node/test/consensus/reference/check_poseidon2.cpp`; `prover/validity/tests/poseidon2_dep_independent.rs`; `prover/fold/specie-fold/tests/perm_diff.rs`, `tests/consensus_gate.rs:51-63`; `prover/fold/vendor/plonky2_goldibear/plonky2/src/hash/poseidon2_koalabear.rs:1-44`, `gates/poseidon2_koalabear.rs`, `gates/poseidon2_internal_permutation_koalabear.rs`; `prover/validity/vendor/plonky3/koala-bear/src/koala_bear.rs:89-103` and `extension.rs:1-15`
**Found by agent:** sub-property-auditor, batch = security-properties.md#soundness-regression-guards-fail-closed/independent-normative-reference-for-shared-definitions
**Violates security property:** `security-properties.md#soundness-regression-guards-fail-closed/independent-normative-reference-for-shared-definitions` ("native and in-circuit hashes, gates and constant tables are each checked against normative vectors independent of their shared constant source"). This is a gap in the evidence, not a known violation.
**In scope of audit?** Yes

## Description

Specie has two Poseidon2 instances. They are treated very differently.

The width-24 consensus hash has an independent anchor. Its profile `docs/spec/poseidon2-w24-profile.json` carries `plonky3_width24_random`, the upstream Plonky3 test vector (its source comment cites a Sage reference). An independent Python implementation (`docs/spec/tools/check_poseidon2_w24_profile.py`, run by `ci/spec_lint.sh:35`) and the Rust test `w24_reproduces_upstream_plonky3_kat` (`prover/validity/tests/pq_w24_primitives.rs:37-46`) both reproduce that vector. The internal matrix is derived from the published upstream diagonal and tested for distinctness, invertibility and non-derogatory minimal polynomial (`pq_w24_diagonal_validation.rs`). The C++ and in-circuit copies are tied to it transitively (`check_poseidon2_w24.cpp`, `perm24_gadget_vs_native.rs`).

The width-16 proof-system hash has no independent anchor. It is the STARK MMCS hash, the FRI and Fiat-Shamir challenger permutation, and the plonky2 `Poseidon2KoalaBearHash` used for every outer Merkle cap and transcript.

- The only "normative" vectors are in `koalabear_poseidon2_v3_truth.json`. `dump_constants.rs` writes them by running `specie_prover::poseidon2::perm_block` with `Consts::frozen()`, the very table they are meant to check. The file's comment says the constants are "the vendored canonical NUMS round constants". No vendored source contains them: the vendored Plonky3 `koala-bear` crate has no width-16 table with these values, and `poseidon2_koalabear.rs:6-8` says cf7bd91 "ships no `Poseidon2KoalaBear`" and has a different diagonal.
- The C++ round constants are generated from that JSON (`gen_constants.py`), and `check-constants-fresh` only checks that the header matches the JSON.
- `poseidon2_dep_independent.rs` re-implements the linear layers but uses `Consts::frozen()` and a hand-copied `INTERNAL_DIAG`. `perm_diff.rs` and `consensus_gate.rs:51-63` compare the plonky2 copy with the Rust copy. Every check compares copies of one table with each other.
- No test checks the width-16 internal matrix `J + Diag(V)` against the Poseidon2 criteria, as `pq_w24_diagonal_validation.rs` does for width 24. Nor is it derived from a published diagonal. The values match the documented list only because they were copied that way.

The degree-8 binomial extension `x^8 - 3` (`koala_bear.rs:89-103`: `W`, `DTH_ROOT`, `EXT_GENERATOR`, `EXT_TWO_ADICITY = 27`, `TWO_ADIC_EXTENSION_GENERATORS`) is the inner and outer challenge field (verifier profile: "Both extension degrees are 8"). It is a Specie modification (#8). The upstream field-test macros (`test_field!`, `test_two_adic_extension_field!`) are instantiated only for the degree-4 extension (`extension.rs:1-15`). No test checks that `x^8 - 3` is irreducible or that the two-adic generators have the claimed orders. The plonky2 subext gates and the p3 `BinomialExtensionField<_, 8>` share these constants. `subext_algebra.rs` compares them with each other and with degree-4 arithmetic only.

I checked the current values from first principles (Reproduction). The w16 diagonal equals the documented list, its entries are distinct and nonzero, `M_I` is invertible, and its minimal polynomial has degree 16. `W = 3` is a non-residue, so `x^8 - 3` is irreducible because 8 divides p - 1. `DTH_ROOT = 3^((p-1)/8)`, and the generators have orders 2^25, 2^26 and 2^27. So nothing is wrong today. The gap is that a shared error would be invisible.

## Attack Scenario and Steps

There is no attack on the current tree. Failure scenario: an edit to `Consts::frozen()` (a typo in one partial-round constant, or a diagonal entry that makes `M_I` derogatory or admits an invariant subspace) is mirrored into `poseidon2_koalabear.rs`, followed by `dump_constants` and `gen_constants.py`. All w16 tests pass and the keys re-bake. Every proof layer's Merkle and transcript hash is now a permutation outside its analysed parameter set. Likewise, an edit to `W` or the generators in `koala_bear.rs` that makes the challenge "field" a ring with zero divisors, or puts FRI domains at the wrong orders, passes every extension test, because none instantiates degree 8.

**Attack Requirements and Assumptions:**
- Requires a developer change, accidental or a malicious contribution. The exploit is then open to any prover, at a cost that depends on how weak the result is.

## Impact on Users

None today. Assurance: the soundness argument assumes width-16 Poseidon2 is the analysed instance and the challenge field is a degree-8 field. Neither is anchored to a reference outside the code that uses it.

## Technical Details / Code Analysis

- `dump_constants.rs:38-41`: `let c = Consts::frozen(); … File::create("vendor/koalabear_poseidon2_v3_truth.json")`, and `vec_io` computes every output with `perm_block(c, &input)`.
- `node/consensus/Makefile:28-29` (`check-hash`) runs `check_poseidon2.cpp` against those vectors. `check-constants-fresh` (l.40-48) regenerates the header from the same JSON.
- `poseidon2_dep_independent.rs` header: "Run with the same frozen round constants, they must match `perm_block`".
- Contrast `pq_w24_primitives.rs:20-30`: `UPSTREAM_KAT_IN/OUT` are copied from `plonky3/koala-bear/src/poseidon2.rs:154-173` (`test_poseidon2_width_24_random`), which is present in the vendored tree.
- `grep -rli 'grain'` over the tree finds no Grain-LFSR derivation of the w16 constants. The zero-input w16 output `57779144` appears only in the truth JSON and the generated C++ header.

## Reproduction

`audits/aggregate-soundness/poc/poseidon2-w16-and-degree8-extension-constants-have-no-independent-reference/`: `w16_internal_diagonal.py` and `ext8_constants.py` are pure-Python checks of the shipped values (`output.txt`: all pass). The README describes the fault-injection test that would confirm the gap: change one w16 constant identically in both copies, regenerate the JSON and the C++ header, and watch every w16 test still pass. That has not been run (no toolchain here).

## Recommendations

- Anchor width-16 Poseidon2 to an external reference. Either derive its round constants in-tree with the Poseidon2 Grain-LFSR procedure (as an independent Python checker, in the style of `check_poseidon2_w24_profile.py`), or import an upstream Plonky3 KoalaBear-16 test vector with recorded provenance and test the Rust, C++ and in-circuit copies against it. Add a width-16 version of `pq_w24_diagonal_validation.rs`.
- Instantiate `test_field!` and `test_two_adic_extension_field!` for `BinomialExtensionField<KoalaBear, 8>`, and add an explicit check that `W` is a non-residue, that `DTH_ROOT = W^((p-1)/8)`, and that the generators have the stated orders.
- Correct the truth-file comment ("vendored canonical NUMS constants") to name the real source, or vendor that source.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
