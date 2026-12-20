# Sub-property Audit Run: recursive (plonky2_goldibear) verifier children (FRI/caps, canonical bits, extension arithmetic, Poseidon2)

**Batch**: security-properties.md#recursive-plonky2-goldibear-verification-soundness/{recursive-fri-and-merkle-cap-verification, canonical-bit-decomposition-of-in-circuit-challenges, extension-and-subextension-arithmetic-correctness, in-circuit-poseidon2-correctness}

**Items audited**:
- A (Recursive FRI and Merkle-cap verification): the argument closes. The native `fri/verifier.rs` and in-circuit `fri/recursive_verifier.rs` take every FRI parameter from pinned or built common data. That is the node's pinned fold VK bytes, `canonical_*_common` for supplied wraps, built `goal_common_data`, or class commons gated by `sample_cache::decode` (`config == standard_recursion_config_kb()`). The proof never supplies them. I decoded the pinned VKs: rate 4, cap 4, PoW 22, arity [2;6] (release [2;5]), final_poly_bits 5, hiding off. These match the profile's reduction strategy. The only mismatch is the known pending rebake (54 queries, 21 challenges). Opened leaves are authenticated against the cap on both sides, with the cap index taken from range-bound top bits.
- B (Canonical bit decomposition of in-circuit challenges): the argument closes. Every in-circuit decomposition of a challenge is canonical:
  - plonky2 recursive FRI query index: `low_bits(.., are_noncanonical_indices_ok = false for KoalaBear, 31)` → `assert_canonical_bits`.
  - plonky2 PoW: `range_check(x, 31 - 22 = 9)`.
  - wrap.rs PoW sample and query index: `low_bits(.., false, EXP0 = 31)`.
  - Selectors and random-access indices: ≤ 16-bit `BaseSum`/`RandomAccess` bits, and `le_sum` is capped at 30 bits.

  The `assert_canonical_bits` logic is correct for p = 2^31 − 2^24 + 1 (derivation below).
- C (Extension and subextension arithmetic correctness): the argument closes.
  - X^8 − 3 is irreducible over KoalaBear (3 is a non-residue and p ≡ 1 mod 8). `DTH_ROOT` equals 3^((p−1)/8) for degree 8 and 3^((p−1)/4) for degree 4.
  - The three degree-8 two-adic extension generators chain correctly (each squares to the previous) up to `EXT_TWO_ADICITY = 27`. I checked this by computation.
  - Native p3 multiplication at D = 8 (generic schoolbook), `ExtensionAlgebra::mul`, `SubextAlgebra::mul`, `mul_add_ext_algebra` and `mul_add_subext_algebra` all apply the same convolution mod X^D − W, with W taken from `BinomiallyExtendable<D>`. W is 3 for both D = 4 and D = 8.
  - The Mul/Arithmetic Ext and Subext gates agree native vs circuit. Subext division is `y·q = x`, with a generator that panics on y = 0.
- D (In-circuit Poseidon2 correctness): the argument closes.
  - `Poseidon2KoalaBearGate::eval_unfiltered`, `eval_unfiltered_circuit` and its generator follow the same structure as `hash::poseidon2_koalabear::permute16`. That is: initial external layer, 4 full rounds, 20 partial rounds, 4 full rounds, S-box x^3, the same `EXTERNAL_CONSTANTS`/`INTERNAL_CONSTANTS`, and the internal layer `J + diag`. Every non-routed wire is pinned by an equality constraint and the swap bit is boolean-constrained.
  - I re-implemented `permute16` independently in Python from the Rust constant tables. It reproduces all 4 permutation vectors and 3 `hash_two` vectors in `koalabear_poseidon2_v3_truth.json`. The constant tables equal the JSON's.
  - `INTERNAL_DIAG` equals its documented rational values.
  - The native inner-STARK verifier (`SpeciePerm16`) and the native plonky2 hasher both call this same `permute16`.

**Items deferred**: none.

**Items skipped with reason**: none.

**Known (operator), recorded once, not filed**: the pinned `conformance/{mainnet,regtest}/fold_vk.bin` and `docs/spec/verifier-profile/release-common.bin` decode to `num_challenges = 21`, `num_query_rounds = 54`. `docs/spec/verifier-profile.json` also says 54. The source profile (`SPECIE_*` in `circuit_data.rs`) says 23/59. This is the pending rebake. All other FRI fields agree with the source.

**Sub-leaves identified**:
- Inside A: `Pinned-VK FRI-param internal consistency`: the decoded `fri_params.config == config.fri_config`. `reduction_arity_bits` equals `ConstantArityBits(2,5).reduction_arity_bits(degree_bits, rate, cap)` (17→5 in 6 steps; release 15→5 in 5 steps). The final polynomial has 32 coefficients. The argument closes for the checked-in bytes.
- Inside A: `Proof-shape fixation by decoder`: `read_fri_proof` reads exactly `reduction_arity_bits.len()` caps, `num_query_rounds` rounds and `final_poly_len()` coefficients from the pinned common data. `decode_proof_canonical` rejects any non-canonical re-encoding. So the native `validate_fri_proof_shape` not checking the commit-cap count is unreachable from wire bytes. The argument closes.
- Inside A: `PoW threshold field-width`: native `leading_zeros(canonical_u64) ≥ pow + (64 − 31)` and in-circuit `range_check(x, 64 − (pow + 33))` both mean x < 2^(31−pow) = 2^9. The 64-bit-field threshold failure mode does not apply. The argument closes.
- Inside B: `Recursive-FRI canonicity switch`: `are_noncanonical_indices_ok` gives p_ambiguous = (2^24 − 1)/p ≈ 2^-7, against a budget of `rate·1e-5` ≤ 1e-5. So it is false for KoalaBear under any rate. The upstream comment calling the ambiguity "negligible" is false for 31-bit fields, but the function makes the right decision. The argument closes.
- Inside C: `Degree-8 binomial constants`: irreducibility, `DTH_ROOT` and the two-adic extension generators were all checked numerically. The argument closes.
- Inside D: `Gate determinism`: each of the 173 wires of the single op (`num_ops = min(174/173, 64/33) = 1`) is constrained: delta (8), sbox_full_0 (3×16), partial (20), sbox_full_1 (4×16) and output (16). That gives 157 constraints, matching the decoded `num_gate_constraints`. Degree 3. The argument closes.

**Context loaded**: `docs/AUDIT-GUIDE.md`, `SECURITY-ISSUE-TEMPLATE.md`, the head of `AVOIDING-FALSE-POSITIVES.md`, `security-properties.md` (header and recursive subtree), `context/specie/TARGET.md`, `missing.md`, the prior run `recursive-verifier-children-transcript-perm-gates-lookup-A-B-C-D.md`, and the filed-issue list (headers of the related wrap/VK/ApplyMat4 issues). `failure-modes.md` lines 6–154 (grinding, canonical bits, extension constants, Poseidon2 divergence, subext division, recursive FRI). Vendor docs: `prover/fold/vendor/PATCHES.md`, `PLONKY2-MODIFICATIONS.md` #7, #10–#13.

Code read:
- fork: `gadgets/{range_check, split_join, split_base (assert_leading_zeros, le_sum), arithmetic_extension (subext family, mul_add_ext_algebra), subext_quotient, select}.rs`, `gates/{base_sum, multiplication_extension, multiplication_subext, arithmetic_subext (num_ops), poseidon2_koalabear (full), }.rs`, `hash/{poseidon2_koalabear, merkle_proofs, hash_types (EXP0/EXP1)}.rs`, `fri/{recursive_verifier, verifier, validate_shape, challenges, reduction_strategies, mod}.rs`, `plonk/{circuit_data (profile), vars}.rs`, `iop/ext_target.rs`, `util/serialization/mod.rs` (read_fri_proof, config layout), `field/src/{types, extension_algebra}.rs`.
- p3: `field/src/extension/binomial_extension.rs`, `field/src/field.rs::bits`, `koala-bear/src/koala_bear.rs` (BinomialExtensionData 4/8), `monty-31/src/extension.rs`, `challenger/src/{grinding_challenger, duplex_challenger}.rs`.
- specie-fold: `abi.rs::verify_aggregate_impl`, `encoding.rs::decode_aggregate`, `vk.rs` (supplied-wrap paths), `sample_cache.rs::decode`, `config.rs` (Perm, D, D_INNER, fri_params), `wrap.rs` 178–600, `canonicity.rs` 676–720, 1015–1035, `gadgets.rs` 386–434, `tests/poseidon2_koalabear_gate.rs`, `tests/consensus_gate.rs` (perm check), `ci/prover-gate.sh` test list.

Scripts (in `/tmp`, not kept): a Python re-implementation of `permute16` checked against the truth JSON, a decoder for FRI params from the VK bytes, and the field-constant checks.

## Argument summary

### A: Recursive FRI and Merkle-cap verification
Claim (strongest reading): every plonky2 FRI verification that gates acceptance of a proof on the aggregate path uses exactly the designated profile's rate, cap height, query count, PoW bits, reduction arity and final-poly length, never values the prover chose. This covers the native aggregate verify, supplied-wrap verification, the fold's in-circuit predecessor and class-wrap verification, and the release wrapper. Each opened leaf (initial oracles and commit-phase cosets) is authenticated against its cap at the challenge-derived index.

1. **Parameter provenance.**
   - Native aggregate: `verify_aggregate_impl` (abi.rs 113-133) decodes `VerifierCircuitData` from the node's pinned VK bytes. The C++ startup check `CheckFoldVkDigest` pins those bytes; it is filed elsewhere and not re-argued here.
   - `vk.verify` → `verify_fri_proof(.., &common_data.fri_params)`.
   - Supplied wraps: `vk.rs::verify_supplied_wrap` uses `canonical_common` and accepts only the verifier-only part from the chain.
   - In-circuit: `add_virtual_proof_with_pis(common)` and `verify_proof(.., common)` with constant common data. That data is the fold's own built common (`conditionally_verify_cyclic_proof_or_dummy`, `build` asserts `goal_common_data`) and the class commons. `sample_cache::decode` requires `common.config == standard_recursion_config_kb()` and `fri_params.config == config.fri_config`, and the fold-VK digest binds the resulting circuit.
2. **Designated values.**
   - `circuit_data.rs` `SPECIE_OUTER_*`: rate 4, cap 4, PoW 22, queries 59, `ConstantArityBits(2,5)`.
   - `verifier-profile.json` `aggregate.outer_fri` and `reduction_strategy` agree except queries = 54 (known rebake).
   - Decoded pinned bytes agree with the profile JSON (see sub-leaf).
3. **Checks applied** (native `fri/verifier.rs`, in-circuit `fri/recursive_verifier.rs`):
   - PoW: the threshold is equivalent on both sides (sub-leaf).
   - Query count: native `ensure!` equality. In-circuit, the targets are allocated from `num_query_rounds`.
   - Final poly: native `validate_fri_proof_shape` requires `final_poly.len() == final_poly_len()`. In-circuit it is allocated with that length, so the `debug_assert` is redundant.
   - Per-round evals length = arity, and Merkle path length + cap height = the remaining codeword bits (native shape check; in-circuit allocation).
   - Consistency `evals[x_index_within_coset] == old_eval`. In-circuit this is `random_access_extension` plus `connect`.
   - Final `final_poly.eval(x) == old_eval`.
4. **Leaf authentication.**
   - Native `verify_merkle_proof_to_cap`: `hash_or_noop(leaf)`, then `two_to_one` ordered by the index bit, then `cap[index >> path_len]`.
   - In-circuit: `verify_merkle_proof_to_cap_with_cap_index`. It uses the same `hash_or_noop` and `permute_swapped(state = [cur ‖ sib], bit)`, with the swap semantics argued in D. `cap_index = le_sum(top cap_height bits of the canonical x_index_bits)` selects through a `RandomAccessGate` with 4 bits. The cap index stays the same top bits across folding steps, and the per-step paths use `coset_index_bits`.
   - Initial oracles: one proof per oracle, against the caps `[constants_sigmas (VK), wires, zs_pp, quotient]`. The leaf length is shape-checked natively and fixed by allocation in-circuit.
5. **Query index derivation.** Native: `get_challenge().as_canonical_u64() % lde_size`. In-circuit: the low `n_log` canonical bits of the same challenge. These are equal because `lde_size` is a power of two.

Gap: none beyond the known rebake.
Confirm/refute: (i) after the rebake, re-run my decode (or add the fields to `fold_vk_pin`). Assert that `fri_params` of every pinned/baked common equals `standard_recursion_config_kb().fri_config` plus `ConstantArityBits(2,5)`-derived arities. (ii) A mutation that passes a different `FriParams` (e.g. `num_query_rounds − 1`) into `verify_fri_proof` must fail `fold_vk_pin` / `aggregate_kats`.

### B: Canonical bit decomposition of in-circuit challenges
1. **Gadget correctness.**
   - `split_le(x, 31)` uses two `BaseSum<2>` gates with 30 limbs each. `num_limbs = min(log_floor(p−1, 2) = 30, routed−1)`, so a single gate cannot wrap.
   - The upper limbs beyond 31 are `assert_zero`, so Σ b_i 2^i < 2^31 < 2p, and only Σ ∈ {x, x+p} is possible.
   - `assert_canonical_bits` (range_check.rs 44-66) splits off 24 low and 7 high bits. It computes h = Σhi − 7, y = inverse_or_zero(h) and `maybe_0 = h·y − 1`, then requires `maybe_0 · Σlo = 0`.
   - If all 7 high bits are 1, then h = 0, so maybe_0 = −1 regardless of y, which forces Σlo = 0. That makes the value 127·2^24 = p − 1 ≤ canonical.
   - Otherwise a prover choosing y can only make the constraint stricter.
   - Values ≥ p are exactly "hi = 127 ∧ lo ≥ 1", so the alias is excluded. This is the #7 fix and is tested in CI (`canonical_bits_check`).
2. **Call sites over challenges** (grep of `low_bits|split_le|range_check|le_sum` in `prover/fold`):
   - (a) `fri/recursive_verifier.rs:274`: `low_bits(x_index, n_log, are_noncanonical_indices_ok(cfg) = false, F::bits() = 31)`.
   - (b) `fri_verify_proof_of_work` → `assert_leading_zeros` → `range_check(x, 9)`. 9 < 31, so canonical.
   - (c) `wrap.rs:320`: `low_bits(pow_sample, pow_bits, false, 31)` with every returned bit `assert_zero`. This matches p3 `check_witness`: `sample_bits(bits) == 0` on the canonical value.
   - (d) `wrap.rs:384`: `low_bits(idx_sample, log_max_height, false, 31)`. This matches p3 `sample_bits`. The bits drive both the Merkle swaps and the domain-point selection.
   - (e) Selector-like decompositions: `RandomAccessGate` index bits (≤ 16), `x_index_within_coset` / `cap_index` via `le_sum` (asserted ≤ 30 bits) and the class one-hot (`add_virtual_bool_target_safe` with Σ = 1). These are not challenge decompositions, but they could not alias anyway.
3. Non-challenge 31-bit splits (`gadgets.rs` 388, 421) carry their own `c_assert_lt_p_band`, which is correct: is_max = Πbits[24..31] and band = is_max·Σbits[0..24] = 0. That is outside this item; noted for completeness.

Gap: none. Confirm/refute: the existing `canonical_bits_check` covers the gadget. To pin the call-site choice, add a test that builds a recursive verifier over `standard_recursion_config_kb()` and asserts `are_noncanonical_indices_ok == false`. Alternatively, mutate `range_check.rs:37` to skip `assert_canonical_bits` and confirm `fold_vk_pin` fails (the VK moves).

### C: Extension and subextension arithmetic correctness
1. **Field.** `HasExtension<D>::Extension = p3 BinomialExtensionField<KoalaBear, D>` (field/src/types.rs 20-30). D = D_INNER = 8 (config.rs 69, 156). W = 3 for both <4> and <8> (koala_bear.rs 88-114, Specie modification #8).
   - Python checks: 3 is a quadratic non-residue (3^((p−1)/2) = −1), so X^8 − 3 is irreducible (p ≡ 1 mod 8; and −4F^4 ⊂ squares while 3 is not a square).
   - `DTH_ROOT` equals 1748172362 = 3^((p−1)/8) and 2113994754 = 3^((p−1)/4).
   - The `TWO_ADIC_EXTENSION_GENERATORS` chain: (g·X^4)^2 = two_adic_generator(24), (g'·X^6)^2 = g·X^4, (g''·X^7)^2 = g'·X^6.
2. **Native arithmetic.** p3 `Mul` for D = 8 is the generic branch, `res[i+j−D] += a_i·W·b_j`. `try_inverse` uses `frobenius_inv`, which depends on `DTH_ROOT` (verified above). `ExtensionAlgebra::mul` and `SubextAlgebra::mul` use the same convolution with W = `BinomiallyExtendable<D|DS>::w()`.
3. **In-circuit arithmetic.**
   - `mul_add_ext_algebra` / `mul_add_subext_algebra` split the pairs into i+j < D (coefficient 1) and i+j ≥ D (coefficient W) via `inner_product_extension`, which is the same bilinear form.
   - `MulExtensionGate` / `MulSubextGate`: the native form `(m0·m1).scalar_mul(c0)` matches the circuit form `scalar_mul(c0, mul_ext_algebra(m0, m1))`. The output-minus-computed order is the same, and so is the coefficient order (`to_basefield_array`/`to_coeffs` versus `to_ext_target_array`).
   - The subext gates have `num_ops` = 64/24 = 2 (Mul) and 64/32 = 2 (Arith), matching the decoded VK.
   - `div_subext` adds the constraint `y·q = x`. `QuotientGeneratorSubext` computes q in `BinomialExtensionField<F, DS>` (same W) and panics if y = 0.
   - The wrap's denominators are `−2·xs0` (structurally non-zero), `x − ζ`, `x − ζg`, `ζ − 1`, `ζ − g^{-1}` and `Z_H(ζ)`. Each is non-zero except with probability ~1/p^8, so the x = y = 0 failure mode needs a challenge collision.
   - `inverse_subext` has numerator 1, so y = 0 is unsatisfiable.
   - `select_subext` selects limb by limb with a `BoolTarget`.
4. **Two-adic generators** used in-circuit: `Challenge2::two_adic_generator(bits ≤ 24)` returns the base generator (monty-31 `ext_two_adic_generator`), the same as native p3. The plonky2 FRI uses base-field `F::two_adic_generator`.

Gap: none. Upstream generic gates (ArithmeticExtension, ReducingExtension, CosetInterpolation) are generic in D and were not re-derived line by line. Their coherence at D = 8 rests on the shared `ExtensionAlgebra`/`F::w()` source. Confirm/refute: the existing CI tests `subext_algebra` and `arithmetic_subext_gate`. A D = 8 `test_eval_fns` for `MulExtensionGate`/`ArithmeticExtensionGate` (none exists in specie-fold/tests) would close the upstream-gate residue.

### D: In-circuit Poseidon2 correctness
1. **Which native permutation.** The native plonky2 hasher `Poseidon31Permutation<F>::permute` → `permute16` (hash/poseidon2_koalabear.rs 95-116). The inner-STARK native verifier's `Perm = Perm2 = SpeciePerm16` → the same `permute16` (specie-fold/config.rs 43-48). MMCS: `PaddingFreeSponge<Perm,16,8,8>` and `TruncatedPermutation<Perm,2,8,16>`. Challenger: `DuplexChallenger<Val, Perm, 16, 8>`.
2. **Gate equals permute16.** I compared `eval_unfiltered` (226-311), `eval_unfiltered_circuit` (406-498) and the generator (583-686) with `permute16`:
   - initial `permute_external_mut` (`apply_mat4` per 4-block, then the column-sum circulant, identical to `external_linear_layer`);
   - rounds 0-3: `add_rc(r)` = `EXTERNAL_CONSTANTS[r]`, cube, external;
   - 20 partial rounds: `state[0] += INTERNAL_CONSTANTS[r]`, cube, `full_sum + s_i·INTERNAL_DIAG[i]`;
   - rounds 4-7: `EXTERNAL_CONSTANTS[r]`, cube, external;
   - outputs.

   The circuit form `sbox_circuit = x·x²` is x³, and `mul_const_add_extension(diag, s_i, full_sum)` = diag·s_i + full_sum. All three evaluate the same constant tables imported from `hash::poseidon2_koalabear`. x³ is a permutation because gcd(3, p−1) = 1.
3. **Constants and structure against an independent check.** My Python re-implementation (parsing the Rust tables) reproduces all `permutation_vectors` and `hash_two` vectors in `prover/validity/vendor/koalabear_poseidon2_v3_truth.json`. The table values equal the JSON `rc_*` arrays, and `INTERNAL_DIAG` equals the documented rationals.
4. **Swap and Merkle semantics.** The gate's `delta_i = swap·(rhs − lhs)` gives [rhs ‖ lhs] when swap = 1. This matches p3 MMCS (`index & 1 == 1` → (sibling, node)) for the wrap paths, and plonky2 `verify_merkle_proof_to_cap` (`bit == 1` → `two_to_one(sibling, current)`). The wrap's `hash_row_in_circuit` implements the overwrite-mode `PaddingFreeSponge` (8-element chunks, permute after each chunk, zero state for an empty row), matching p3.
5. **Determinism.** Covered in the sub-leaf above: no free wire, so the outputs are a function of the inputs.
6. **Evidence in CI.** `poseidon2_koalabear_gate` (eval coherence at D = 8, in `ci/prover-gate.sh`) and `consensus_gate::specie_perm_block_matches_permute16` (validity `perm_native` = plonky2 `permute16`). `generated_output` and `permute16_matches_consensus_kat` sit in the vendored crate's `#[cfg(test)]` and do not run in CI. A gate/permute16 divergence would break completeness of every honest fold (the prover's native transcripts would not satisfy the in-circuit ones), so the e2e lanes would catch it. The ApplyMat4 sub-gate coherence gap is already filed.

Gap: none new. Confirm/refute: a mutation of one `INTERNAL_DIAG` entry inside `permute_internal_mut_circuit` only must make `poseidon2_koalabear_gate` fail. Moving `generated_output` into `specie-fold/tests` would pin gate = native directly.

**Issues filed**: none. Every gap I found was either closed on further reading or already filed (`apply-mat4-gate-eval-coherence-untested`, `wrap-builder-emits-vacuous-fri-for-zero-round-inner-proof`, `wrap-builder-omits-native-row-width-and-quotient-chunk-checks`, `native-cyclic-vd-pin-check-has-no-negative-evidence`).

**Unanchored findings**: none.

**Out-of-scope observations** (not filed):
- The doc comment on `are_noncanonical_indices_ok` (fri/recursive_verifier.rs 345-355) claims non-canonical indices are negligible. For KoalaBear p_ambiguous ≈ 2^-7, so the claim is false here. The function still returns false and the circuit enforces canonicity. It is misleading documentation only.
- `PATCHES.md` describes `koalabear_poseidon2_v3_truth.json` as an "independent reference". It is generated by `prover/validity/src/bin/dump_constants.rs` from the validity prover's own permutation, so it is a regression pin, not an independent derivation. The NUMS provenance of the round constants is not verifiable from the repo. This bears on documentation fidelity, not on native/in-circuit equality.

**Items to add to enumeration lists**:
- To `security-properties.md` (under recursive-fri-and-merkle-cap-verification): `Pinned-VK FRI-param consistency: every pinned or baked common data has fri_params.config == config.fri_config and reduction_arity_bits equal to the designated strategy's derivation at its degree_bits, checked by a test over the decoded bytes.`
- To `failure-modes.md`: `Native FRI shape check omits the commit-phase cap count; harmless only while every proof is decoded against pinned common data (read_fri_proof fixes the count) — a verifier fed a structurally constructed FriProof (not from bytes) would observe extra caps.`
- To `failure-modes.md`: `Known-answer vectors for a hash are generated by one of the implementations they are meant to cross-check, so a shared constant error is not caught.`
- To `code-locations.md`: `plonky2/src/gadgets/split_join.rs` (split_le), `gadgets/split_base.rs` (assert_leading_zeros, le_sum bound), `gates/base_sum.rs` (num_limbs), `fri/reduction_strategies.rs`, `fri/validate_shape.rs`, `util/serialization/mod.rs::read_fri_proof`, `prover/validity/vendor/plonky3/koala-bear/src/koala_bear.rs` (BinomialExtensionData<8>), `monty-31/src/extension.rs`, `field/src/extension/binomial_extension.rs`, `specie-fold/src/gadgets.rs::c_assert_lt_p_band`, `prover/validity/vendor/koalabear_poseidon2_v3_truth.json`, `prover/validity/src/bin/dump_constants.rs`.
- To `spec-statements.md`: `verifier-profile.json aggregate.reduction_strategy {constant_arity_bits, arity_bits 2, final_poly_bits 5}` and `PLONKY2-MODIFICATIONS.md #7` ("Every pinned fold VK was baked with the corrected check").

**Missing from targets**: none new. A cargo toolchain would let the mutation tests named above run. That requirement is already recorded in missing.md.

**Ambiguities / uncertainties**:
- PLONKY2-MODIFICATIONS #7 says every pinned fold VK was baked with the corrected canonical-bit check. I cannot confirm statically whether the stale checked-in VKs (pre-raise) include it, because I cannot re-bake. The pending rebake will produce VKs from the current source, which does include it.
- For A, I read "designated profile" as `verifier-profile.json` plus the `SPECIE_*` source constants. They differ only in the known rebake fields.
