# The 2^19 wrapper row-count guard skips the bridge stage-1 and stage-2 circuits, whose permutation term is the binding soundness term

**Severity**: Info
**Impact**: The aggregate's documented soundness target (permutation and FRI error exponents above 137.32 bits at every recursive layer) is only guaranteed for circuits whose rows are bounded at 2^19. The stage-1 bridge-block wrapper and the stage-2 bridge uniform circuit sit inside the aggregate's recursion tree and are not bounded or listed in the calculator, so one doubling to 2^20 rows would put the aggregate at a 114.74-bit permutation term without any check failing.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/fold_core.rs` 225-236 (`MAX_WRAPPER_ROWS_LOG2`, `assert_wrapper_rows_bounded`) and 296-305 (the circuits it is applied to); `prover/fold/specie-fold/src/pipeline.rs` 818-837 (`bridge_block_stage1_data`), 839-927 (`bridge_block_uniform_circuit`), 1030-1048 (`bridge_block_compressed_circuit`); `docs/security/soundness-calc.py` `DEPLOYED_LAYERS`; `docs/papers/specie-soundness-analysis.tex` §"First rung" (lines ~230-253)
**Found by agent:** sub-property-auditor, batch = security-properties.md#proof-system-soundness (labels A-D; this finding from D)
**Violates security property:** `security-properties.md#proof-system-soundness/soundness-parameter-adequacy` (children `challenge-entropy-adequacy` and `soundness-calculator-and-documentation-fidelity`)
**In scope of audit?** Yes

## Description

The recursive layers use base-field PLONK permutation challenges: `num_challenges = 23` and `num_routed_wires = 64` (`plonky2/src/plonk/circuit_data.rs` 123-125, `standard_recursion_config_kb`). The soundness analysis gives the permutation error exponent as `C * log2(p / (w * n))`. With 23 pairs and 64 wires this is:

- 2^19 rows: 23 × (30.99 − 25) = **137.74 bits**
- 2^20 rows: 23 × (30.99 − 26) = **114.74 bits**

The documented criterion is that every layer's permutation and FRI exponents exceed **137.32 bits** (the leading-term extraction threshold for the 64-bit quantum target; `soundness-calc.py` "s= 64: exponent > 137.32193", paper §"First rung"). At 2^19 the margin is 0.42 bits. Any plonky2 circuit in the recursion tree with 2^20 rows therefore misses the target by about 22.6 bits.

The code enforces the 2^19 bound with a bake-time assertion:

```rust
// prover/fold/specie-fold/src/fold_core.rs 225-236
/// Wrapper row-count bound: 23 challenges give 137.74 bits at 2^19 rows (the
/// soundness analysis computes the wrapper terms at the block wrapper's real
/// row count), so no wrapper or component circuit the fold verifies may exceed
/// it. Asserted at key build.
pub const MAX_WRAPPER_ROWS_LOG2: usize = 19;
```

It is applied only to these circuits (fold_core.rs 299-305):

```rust
for (i, common) in class_commons.iter().enumerate() {
    assert_wrapper_rows_bounded(&format!("block-wrap class {}", classes[i]), common.degree_bits());
}
assert_wrapper_rows_bounded("work wrap", work_data.common.degree_bits());
assert_wrapper_rows_bounded("ring wrap", ring_data.common.degree_bits());
assert_wrapper_rows_bounded("bridge block wrap", uniform_bridge.data.common.degree_bits());
assert_wrapper_rows_bounded("batch burn", burn_common.degree_bits());
```

`uniform_bridge` is `bridge_block_compressed_circuit()` (fold_core.rs 286), the last of three bridge circuits. The production bridge path, and the only bridge path the fold's constant `agg_vd` accepts, is:

1. **Stage 1**: `bridge_block_stage1_data()` (pipeline.rs 818). This is the in-circuit p3 verifier for the `BridgeBlock24Air` STARK.
2. **Stage 2**: `bridge_block_uniform_circuit()` (pipeline.rs 839-927). It verifies the stage-1 proof under a constant VD and up to four release-batch proofs under virtual VDs, and computes four in-circuit VK commitments.
3. **Compressed**: `bridge_block_compressed_circuit()` (pipeline.rs 1030). It verifies the stage-2 proof under a constant VD. This is the only stage the guard checks.

Stage 1 and stage 2 are not bounded anywhere. The only place their degree appears is an `eprintln!` in `tests/bridge_block_wrap.rs` 219-233. Neither circuit is in `soundness-calc.py`'s `DEPLOYED_LAYERS` (inner block, block wrapper, aggregate fold, release wrapper). The paper's rung-1 text lists the same four layers and states that every layer reaches the 137.32-bit criterion. The only size it reports for the bridge uniform wrapper is for the Cat-3 configuration (160 routed wires): 2^19 rows. The deployed Cat-1 configuration has 64 routed wires.

The cyclic fold circuit itself is not bounded either. Its degree is fixed by the pinned VK (profile `degree_bits: 17`, which predates the 23/59 raise), so the risk is smaller there.

## Attack Scenario and Steps

This is a verification gap. I have no measured exceedance.

1. Suppose that, in the deployed rung-1 configuration (64 routed wires, 23 challenges, 59 queries), stage 2 (five recursive verifications plus four width-24 VK-commitment hashes) or stage 1 builds to 2^20 rows. That could happen now or after a later change, such as more release slots, more queries, or a wider bridge AIR.
2. `FoldCore::new` still bakes. No assertion covers these circuits, the calculator does not model them, and the fold VK pins the compressed circuit's key, which embeds the stage-2 key as a constant.
3. A prover building an aggregate may forge the stage-2 proof (or stage-1 proof) inside its own pipeline. It then honestly proves the compressed and fold steps on top of it. The aggregate's soundness against that forgery is the stage-2 circuit's permutation term: 114.74 bits, below the documented 137.32-bit criterion. That leading term is 320·t²·κ, about 2^23 at t = 2^64 instead of below 1/2.

**Attack Requirements and Assumptions:**
- Requires one of the unguarded circuits to exceed 2^19 rows in the deployed configuration. This is not shown, so the finding is Info.
- An adversary would still need about 2^57 classical work against a 114.74-bit term. The documented target is broken, not practical soundness.

## Impact on Users

None today unless a stage circuit already exceeds 2^19 rows. The guard the code and paper rely on to keep the binding term at or above 137.32 bits does not cover every plonky2 circuit whose soundness the aggregate composes, so a regression in those circuits ships silently.

## Technical Details / Code Analysis

- `pipeline.rs` 848-913: stage 2 runs `b.verify_proof::<C>` five times (stage-1 plus `MAX_BATCHES = 4` batch slots) and `c_vk_commit_field` four times (each 12 width-24 Poseidon2 permutations over 136 elements: 16 cap digests plus the circuit digest). It is the largest circuit in the bridge path.
- `pipeline.rs` 1040-1043: the compressed circuit verifies stage 2 under `constant_verifier_data(&stage2.data.verifier_only)`. Stage-2 soundness is therefore a direct premise of the compressed proof's statement.
- `canonicity.rs` 820-822: the fold verifies the compressed proof under `constant_verifier_data(bi.agg_vd)`.
- `soundness-calc.py` `permutation_term(lr, 23, 64)` is evaluated only at `lr ∈ {15, 17, 18, 19}`.

## Reproduction

None run (no cargo in this container). To confirm or rule out:
- Run `SPECIE_FOLD_PROD=1 cargo test -p specie-fold --release --test bridge_block_wrap -- --nocapture` and read the `Stage-1 ... (deg=2^N)` and `Stage-2 uniform circuit ... (deg=2^N)` lines. Either at N = 20 confirms the shortfall.
- Fault-injection check of the guard: add `assert_wrapper_rows_bounded("bridge stage-1", bridge_block_stage1_data().common.degree_bits())` and the same for `bridge_block_uniform_circuit().data.common.degree_bits()` in `FoldCore::new`. With Noop padding of stage 2 to 2^20, the bake should fail. Today it does not.

## Recommendations

- Apply `assert_wrapper_rows_bounded` to every plonky2 circuit in the aggregate's recursion tree: stage 1, stage 2, compressed, every class wrapper, and the cyclic fold's own `common.degree_bits()`.
- Add the bridge stage circuits to `DEPLOYED_LAYERS` in `soundness-calc.py`, and to the rung-1 paragraph of the paper, with their measured row counts.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
