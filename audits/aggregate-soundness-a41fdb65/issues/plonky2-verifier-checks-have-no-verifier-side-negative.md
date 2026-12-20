# No test gives a plonky2 verifier, native or in-circuit, a proof that violates its constraint, PoW or final-polynomial check, so a deleted check survives the routine rebake with every gate green

**Severity**: Info
**Impact**: If the in-circuit plonky2 verifier's vanishing/quotient identity, FRI PoW or final-polynomial check were removed from the vendored recursion code (by mistake or a malicious patch), and the change went through the documented `ci/circuit.sh` rebake, the fold would accept component and predecessor proofs of false statements. The node would then accept false aggregates, and no existing gate or release lane would turn red. Nothing is broken today. This is a gap in the evidence that the regression guards fail closed.
**Validation Status**: Plausible
**Location**: `prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion/recursive_verifier.rs:106-117` (in-circuit vanishing/quotient identity); `prover/fold/vendor/plonky2_goldibear/plonky2/src/fri/recursive_verifier.rs:97-101, 367-371` (in-circuit PoW and final-polynomial checks); `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/verifier.rs:107` and `fri/verifier.rs:50-60` (native counterparts); `prover/fold/Cargo.toml:5-8` (`exclude = ["vendor"]`); `ci/mutants_*.py` (`SRC` targets); `ci/test_map.txt:34`; `ci/circuit.sh` (bake/finish); `prover/fold/specie-fold/tests/*` (negatives fail in the prover)
**Found by agent:** sub-property-auditor, batch = security-properties.md#soundness-regression-guards-fail-closed/negative-evidence-per-check-class (with .../generator-independent-pin-checks)
**Violates security property:** `security-properties.md#soundness-regression-guards-fail-closed/negative-evidence-per-check-class` ("each acceptance-relevant check class has a rejecting test or vector that fails if the check is removed"). Also bears on `security-properties.md#soundness-regression-guards-fail-closed/generator-independent-pin-checks`.
**In scope of audit?** Yes

## Description

The fold circuit verifies each component proof (block wrapper per class, work and ring wraps, bridge aggregate) and the predecessor fold with plonky2's in-circuit verifier: `verify_proof` and `conditionally_verify_cyclic_proof_or_dummy` (`specie-fold/src/canonicity.rs`). Three checks in the vendored plonky2 recursion code give that verifier its soundness:

1. **Vanishing/quotient identity at ζ**: `recursion/recursive_verifier.rs:106-117`, `self.connect_extension(vanishing_polys_zeta[i], computed_vanishing_poly)`. This is the only place a component proof's openings are tied to the component circuit's constraints.
2. **FRI grinding**: `fri/recursive_verifier.rs:97-101`, `assert_leading_zeros(..., proof_of_work_bits + (64 - F::order().bits()))`. This supplies 22 bits of the outer soundness budget.
3. **FRI final-polynomial consistency**: `fri/recursive_verifier.rs:367-371`, `connect_extension(eval, old_eval)`.

The native verifier the node runs on the outer aggregate has the same three checks (`plonk/verifier.rs:107` `ensure!(vanishing_polys_zeta[i] == z_h_zeta * …)`, `fri/verifier.rs:50-60`).

For any of these checks, the only evidence that a removal would be caught would be a test that gives the verifier a proof that violates exactly that check while passing the others. No such test exists. In detail:

- **Every "unprovable" negative fails in the prover.** The fold and wrap negatives (`fold_step_weld_negatives`, `bundle_entry_negatives`, `preprocessed_pin_negative`, `indexed_insert_obligations`, `consensus_gate`, the bridge weld suites) classify their outcome as a *witness conflict* when the fold is proved (`fold_step_weld_negatives.rs:5-7`, `preprocessed_pin_negative.rs:68`). The plonky2 prover also refuses to emit a proof for unsatisfied constraints (`plonk/prover.rs:368-369`, `trim_to_len(...).expect("Quotient has failed, the vanishing polynomial is not divisible by Z_H")`). So no test ever *verifies* a constraint-violating plonky2 proof. There is no plonky2 forge seam: the vendored plonky2 prover has no `test-forge` / `FORGE_*` hook. The only forge seam is Plonky3's `p3-fri/test-forge`, which exercises the in-circuit *Plonky3* verifier in `wrap.rs`, not the plonky2 recursion.
- **Byte-level negatives stop at FRI/Merkle first.** The aggregate KATs (`gen_aggregate_kats.rs:63-68`, consumed by `node/test/consensus/fold_aggregate_kat_test.cpp:183-187`, check at line 186) flip one byte in the middle of the aggregate and expect rc 4. That rejection comes from Merkle/FRI. It would still happen with any one of the three checks removed. `vd_pinning_adversarial::pinned_vd_rejects_foreign_identity` uses a foreign proof under a pinned VD, which fails at the constants/sigmas cap Merkle check, so it does not isolate the vanishing identity either.
- **No mutation runner reaches the vendored verifier.** The seven runners the release record requires (`release_record.py:53` `RUNNERS`) mutate only `specie-fold/src/{wrap,canonicity,gadgets,testkit,screen,abi,fold_core}.rs` and validity sources (`ci/mutants_fold_wrap.py:24`, `mutants_fold_step.py:17`, `mutants_fold_bridge.py:16`, `mutants_fold_release.py:19-22`). No source scan names `recursive_verifier.rs` or its checks (a search of `ci/`, `specie-fold/tests`, `specie-fold/src` and `node/test` found none).
- **The vendored crate's own tests never run.** `prover/fold/Cargo.toml` sets `exclude = ["vendor"]`, and no gate or release step runs tests in `vendor/plonky2_goldibear`.

The pins do not close this either (the generator-independence half). An edit under `prover/fold/` routes to the circuit flow (`ci/test_map.txt:34`, `prover/fold/  circuit`). `ci/circuit.sh bake` runs `rebake.sh` and `rebake_land.sh`. These regenerate the fold VK, the aggregate KATs, `fold_vk.gen.h`, `spec-artifacts.json` and the vendor manifest from the edited circuit. `circuit.sh finish` then regenerates the verifier profile (`refresh_verifier_profile.py`) and the prover pin (`prover_pin.sh --regen`). After that, `fold_vk_pin` (current circuit vs regenerated pin), `check_release_profile.py` (source tree vs refreshed profile), `vendor_integrity.sh`, the CMake drift checks and the startup digest check all compare the artifact against output of its own generator. The values that *are* pinned independently do not move for this edit:
- recursion config: `specie_profile_pin.rs`;
- inner FRI floor: `fri_soundness_floor.rs`;
- class-key mux source scan: `fold_step_pi_weld_gate.rs:186-197`;
- hard-coded node verdict codes: `fold_aggregate_kat_test.cpp:140-145`.

So a release record can be COMPLETE for such a build.

Related filings, and why this is not a duplicate:
- `vendored-proof-system-forks-have-no-content-pin.md` point 3 says edits to the *native* verifier move no pin, and that in-circuit verifier edits are "caught indirectly" because the fold VK moves. This issue shows the in-circuit case is not caught once the documented rebake flow has regenerated every pin, and it anchors the absence of verifier-side negatives (native and in-circuit) under the negative-evidence property. Its recommendation to add per-check native negatives also applies here.
- `native-cyclic-vd-pin-check-has-no-negative-evidence.md` covers one Specie-side native check (`abi.rs` cyclic VD), not the plonky2 verifier's own checks.

## Attack Scenario and Steps

There is no remote attack on the current tree. The path is a mistaken or malicious change that the guards are meant to stop:

1. A commit deletes `self.connect_extension(vanishing_polys_zeta[i], computed_vanishing_poly);` at `recursion/recursive_verifier.rs:116`, or weakens the bound at `fri/recursive_verifier.rs:100`. Either would plausibly be presented as a "performance" or "KoalaBear port" cleanup.
2. The author follows `ci/circuit.sh bake` / `finish` as `docs/changes.md` requires. All pins, KATs, the profile and the manifests are regenerated. `EXPORT_VERSION` is bumped as `rebake_land.sh` demands.
3. `ci/gate.sh` (full tier, `GATE_HEAVY=1`), the prover suite, release acceptance and all seven mutation matrices pass. Every honest proof still verifies, and every negative still fails, either in the prover (witness conflict) or at FRI/Merkle. `release.sh` writes a COMPLETE record.
4. Nodes built from that release accept an aggregate whose block-wrapper component proof has openings consistent with its commitments but satisfies no constraint of the wrapper circuit. The prover can make this proof with a modified prover that skips the quotient divisibility check. The result is a false aggregate (arbitrary state root, bridge root and so on), accepted, relayed and served.

**Attack Requirements and Assumptions:**
- A change to the vendored recursion code passes review. The repository already shows vendored edits that the records do not describe (see the two related filings), so reliance on review is the point at issue.
- No remote capability is needed for the guard failure. Exploiting the weakened build then needs only a modified prover.

## Impact on Users

None today. The sub-property "each acceptance-relevant check class has a rejecting test" fails for the plonky2 verifier's core checks, the very checks that make an aggregate attest anything. A regression there would ship with all gates green. Downstream it would let false aggregates through, breaking the main property for every node, light client and bridge consumer.

## Technical Details / Code Analysis

`prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion/recursive_verifier.rs:106-117`:

```rust
        with_context!(self, "check vanishing and quotient polynomials.", {
            let quotient_polys_zeta = &proof.openings.quotient_polys;
            let mut scale = ReducingFactorTarget::new(zeta_pow_deg);
            let z_h_zeta = self.sub_extension(zeta_pow_deg, one);
            for (i, chunk) in quotient_polys_zeta
                .chunks(inner_common_data.quotient_degree_factor)
                .enumerate()
            {
                let recombined_quotient = scale.reduce(chunk, self);
                let computed_vanishing_poly = self.mul_extension(z_h_zeta, recombined_quotient);
                self.connect_extension(vanishing_polys_zeta[i], computed_vanishing_poly);
            }
        });
```

`prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/prover.rs:368-369` (the prover refuses, so prover-side negatives never reach a verifier):

```rust
                quotient_poly.trim_to_len(quotient_degree).expect(
                    "Quotient has failed, the vanishing polynomial is not divisible by Z_H",
```

`prover/fold/Cargo.toml:5-8`:

```toml
[workspace]
members = ["specie-fold"]
resolver = "2"
exclude = ["vendor"]
```

`ci/test_map.txt:33-35`:

```
prover/fold/specie-fold/tests/          cmd:prover-fast
prover/fold/                            circuit
prover/validity/                        cmd:prover-fast
```

Mutation targets (`ci/mutants_fold_wrap.py:24`, `mutants_fold_step.py:17`, `mutants_fold_bridge.py:16`, `mutants_fold_release.py:19-22`): `src/wrap.rs`, `src/canonicity.rs`, `src/gadgets.rs`, `src/testkit.rs`, `src/screen.rs`, `src/abi.rs`, `src/fold_core.rs`. None of them is under `vendor/`.

The only outer-proof tamper vectors are in `prover/fold/specie-fold/src/bin/gen_aggregate_kats.rs:63-68`:

```rust
    let flip_offset = f.agg.len() / 2;
    ...
    agg_flip[flip_offset] ^= 1;
    let rc_flip = call(&f.vk_bytes, &f.tip_header, f.height, &f.cum_work_be, &agg_flip);
```

A single flipped byte in the FRI/Merkle region is rejected regardless of the three checks above.

## Reproduction

None (no cargo toolchain in this container). The confirming fault injection, on a machine with `nightly-2026-10-08`:
1. Delete line 116 of `recursion/recursive_verifier.rs`.
2. Run `ci/circuit.sh bake --test 'true'`, commit, then run `ci/circuit.sh finish`.
3. Run `GATE_TIER=full GATE_HEAVY=1 ci/gate.sh` and all seven mutation runners.

Expected under this hypothesis: everything green. Repeat with `fri/recursive_verifier.rs:100` changed to `config.proof_of_work_bits.saturating_sub(22) + …`. For the native side, delete the `ensure!` at `plonk/verifier.rs:107` without any rebake (it moves no pin), then rerun the full gate and the node CTest.

## Recommendations

- Add a test-only plonky2 forge seam, for example under `specie-fold/test-seams`, forwarded to a `plonky2/test-forge` feature. It should let a test emit a proof whose quotient is not divisible by Z_H (skipping the `trim_to_len` expect), one with a bad PoW witness, and one with a perturbed final polynomial. Then add negatives that (a) verify each natively and expect rejection, and (b) feed each as a component and as a predecessor proof to the production classed fold and expect a witness conflict.
- Add rows to a release-required mutation runner (or a new `plonky2_verifier` runner) that delete each of the three checks, natively and in-circuit, and expect the negatives above to kill them.
- Until then, add a source scan, like `fold_step_pi_weld_gate.rs:186-197`, that pins the presence of the three checks in the vendored files.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
