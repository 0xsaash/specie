# plonky2 build-time soundness assertions are calibrated to 100 bits with conjectured FRI and no routed-wire term, so they do not enforce the documented 137.32-bit target

**Severity**: Info
**Impact**: If the challenge count, query count or a circuit's size regresses, a recursive key can be built and baked with permutation or FRI soundness tens of bits below the documented target, and no production-path assertion fails. Today only the hard-coded constants, a test-only pin and the 2^19/2^17 row caps keep the parameters adequate.
**Validation Status**: Plausible
**Location**: `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/circuit_builder.rs` 247-273 (`check_fri_security_bits`) and 1226-1234 (`try_build_with_options` degree and challenge assertions); `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/circuit_data.rs` 121-133 (`SPECIE_SECURITY_BITS = 100` and the SPECIE_* profile); `prover/fold/specie-fold/tests/specie_profile_pin.rs` 27-41
**Found by agent:** sub-property-auditor, batch = security-properties.md#proof-system-soundness/soundness-parameter-adequacy (children A-D; this finding from A and B)
**Violates security property:** `security-properties.md#proof-system-soundness/soundness-parameter-adequacy/challenge-entropy-adequacy` (also `.../fri-parameter-adequacy-per-layer`)
**In scope of audit?** Yes

## Description

The vendored plonky2 builder has three soundness assertions. All three run against `security_bits`, which the Specie profile sets to 100. The pin test labels that value "configured floor; not a security bound". The documented criterion is different: 137.32 classical bits for every term (paper §"First rung"), or at least ≈124 bits classical (spec §"Cryptographic security"). The assertions also use formulas that overstate soundness relative to the analysis:

```rust
// circuit_builder.rs 266-273 — FRI, ethSTARK conjecture
// Conjectured FRI security; see the ethSTARK paper.
let fri_field_bits = <F::Extension as Field>::order().bits() as usize;
let fri_query_security_bits = num_query_rounds * rate_bits + proof_of_work_bits as usize;
let fri_security_bits = fri_field_bits.min(fri_query_security_bits);
assert!(fri_security_bits >= security_bits, "FRI params fall short of target security");

// circuit_builder.rs 1229-1234 — zeta and permutation/gate-combination challenges
assert!(F::Extension::bits() - degree_bits >= self.config.security_bits, ...);
let soundness_bits = F::bits() - degree_bits;
assert!(soundness_bits * self.config.num_challenges >= self.config.security_bits, ...);
```

- **FRI.** The analysis credits `log2(1/sqrt(ρ)) = rate_bits/2` per query (Johnson regime), not `rate_bits` per query. The guard passes 59·4 + 22 = 258 for the deployed profile, where the analysis gives 139.65. It would also pass 20 queries (102 ≥ 100), where the analysis gives about 62 bits.
- **Permutation.** The guard uses `(31 − degree_bits)·C` and omits the `log2(w)` = 6-bit routed-wire term in `C·log2(p/(w·n))` (paper Proposition 1). At 2^20 rows it passes (11·23 = 253), but the documented formula gives 114.74. At 2^17 with 8 challenges it passes (14·8 = 112), but the documented formula gives about 64.
- **Zeta.** `248 − degree_bits ≥ 100` is vacuous for any feasible size.

For the parameters that actually ship, the positive argument holds through other means. The constants are 23 / 59 / 22 / rate 4. `assert_wrapper_rows_bounded` caps the class, work, ring, compressed-bridge and batch-burn wrappers at 2^19 (`fold_core.rs` 232-236, 299-305). A local `MAX_DEGREE_BITS = 17` caps the fold (`canonicity.rs` 1189-1203). `specie_profile_pin.rs` pins the constants, but only in `cargo test`. Nothing in a production build ties the challenge or query count to the documented target. The library guard that appears to do this is satisfied by profiles that miss the target by 20–75 bits.

## Attack Scenario and Steps

This is a fragility, not an exploit.

1. A future change lowers `SPECIE_NUM_CHALLENGES` or `SPECIE_OUTER_NUM_QUERY_ROUNDS`, for example to cut proof size, or a circuit outside the row-cap list grows to 2^20.
2. `try_build_with_options` and `check_fri_security_bits` both pass. Keys are baked and pinned (`gen_fold_vk`, `export_verifier_profile`), and no production assertion fires.
3. The shipped aggregate verifier then accepts forgeries with probability far above the documented target.

**Attack Requirements and Assumptions:**
- Requires a parameter or size regression by the developers, plus the test-only pin not being run or being updated alongside it.

## Impact on Users

None with the current constants. The checks that look like they defend the soundness target do not defend it.

## Technical Details / Code Analysis

See the excerpts above. `F::bits()` is `order().bits()` = 31 for KoalaBear (`validity/vendor/plonky3/field/src/field.rs` 234-236). `SPECIE_SECURITY_BITS = 100` (`circuit_data.rs` 127) feeds `standard_recursion_config_kb()`. Every wrapper, the release wrapper and the fold use that config (`pipeline.rs` 111, 153, 350, 553, 668, 688, 1124, 1473, 1538, ...). The FRI guard's comment names the ethSTARK conjecture, which the soundness paper deliberately does not use.

## Reproduction

None run (no cargo). Fault injection to confirm: set `SPECIE_NUM_CHALLENGES = 8` and build the fold (`FoldCore::new(0, 3)`). The degree-17 assertion `(31−17)·8 = 112 ≥ 100` passes, and only `specie_profile_pin.rs` fails. Likewise, `SPECIE_OUTER_NUM_QUERY_ROUNDS = 20` passes `check_fri_security_bits`.

## Recommendations

Set `security_bits` to the documented criterion (138), and change the two plonky2 assertions to the analysis's formulas: `num_query_rounds·rate_bits/2 + pow` for FRI, and `C·(F::bits − log2(num_routed_wires) − degree_bits)` for the permutation term, preferably with the list-size charge from the companion finding. Alternatively, add Specie-side assertions at key bake time (`FoldCore::new`, `export_verifier_profile`) that recompute the calculator's terms from `common.config` and `common.degree_bits()` for every circuit in the recursion tree.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
