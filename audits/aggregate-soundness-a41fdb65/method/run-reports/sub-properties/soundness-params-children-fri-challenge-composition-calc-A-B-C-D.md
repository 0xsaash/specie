# Sub-property Audit Run: Soundness parameter adequacy, children A-D

**Batch**: `security-properties.md#proof-system-soundness/soundness-parameter-adequacy` children (lines 44-47): FRI parameter adequacy per layer, challenge-entropy adequacy, commitment-hash and composition budget, soundness calculator and documentation fidelity.

**Items audited** (aviation-style readback):
- A (FRI parameter adequacy per layer): the argument closes for the deployed source parameters. Inner (log blowup 4, 62 queries, PoW 16, arity 2, D_INNER = 8), block/work/ring/bridge-compressed/batch-burn wrappers, fold and release (rate 4, 59 queries, PoW 22, arity 4, final 2^5, D = 8) give 139.29-139.97 bits under the paper's Johnson-regime model at every feasible row count (≤ 2^20 by two-adicity). The result does not depend on row count and survives a 4000x omitted batching multiplier. The library's own FRI guard is conjectured-formula and 100-bit only; filed Info `plonky2-build-time-soundness-guards-below-documented-target`.
- B (Challenge-entropy adequacy): **the argument does not close at 2^19.** The base-field permutation pairs are budgeted without the Johnson list-size factor that the FRI terms' decoding regime forces on every pre-ζ challenge round. At 2^19 rows with 23 pairs, no multiplicity reaches 137.32 bits (best 132.84; 120.3 at the calculator's m). At 2^18 and below it closes. Filed Low `permutation-term-omits-johnson-list-size-factor`. Gate-combination alphas, ζ, FRI α/β and the inner ALI/DEEP challenges all close with hundreds of bits of margin.
- C (Commitment-hash and composition budget): the argument closes as a statement about what is *claimed*, with one exception. Digest width (8 elements → 123.95 classical / 82.64 quantum collision) is stated as the cap. Omitted per-fold batching and two-point (ζ, ζg) DEEP terms cost < 0.01 bits and about 2^-200 respectively. Multi-layer and full-history composition is explicitly declared open in both papers. The exception is the list-size omission above, which belongs to the per-component terms and is filed under B/C.
- D (Soundness calculator and documentation fidelity): calculator `DEPLOYED_LAYERS` = source constants (23/64/59/62/22/16/rate 4/arity 2-4/D 8) and the row caps the code enforces (wrappers ≤ 2^19, fold ≤ 2^17 via `canonicity.rs` MAX_DEGREE_BITS, release 2^15). The baked keys/profile/spec carry 21 challenges / 54 / 57, which is the known pending rebake (recorded once, not filed). Beyond it: the validity crate's "production" inner triple (blowup 2/216/16) and the exported ENV_MIN_* constants describe a configuration no verifier uses, at about 123.9 bits (filed Info `validity-production-fri-triple-not-the-verified-inner-config`), plus minor paper drift (noted).

**Items deferred**: none.

**Items skipped with reason**: none.

**Sub-leaves identified**:
- Inside B: `Decoding-regime consistency: every challenge round drawn before the out-of-domain point (permutation pairs, gate-combination alphas, inner constraint alpha) is budgeted with the list size of the decoding radius the FRI terms use` — **gap** (permutation term at 2^19), filed.
- Inside A: `Build-time/bake-time enforcement of the soundness target: some production-path check recomputes the budgeted terms from the built common data` — **gap** (only constants, a test pin and row caps); filed Info.
- Inside A: `Inner-layer configuration identity: the inner FRI triple the wrap circuits verify is the one the calculator budgets` — closes (`fri_params()` in FRI mode 0 → 4/62/16; every inner prove uses `make_config2()`). The confusingly named validity triple was filed under D.
- Inside B: `Grinding-test probability matches the modelled factor` — closes. Outer: leading-zero test on the 31-bit canonical value, `pow_bits + (64 − 31)`, probability 2^9/p, exactly the calculator's 2^(31−b)/p. Inner: low 16 bits, ceil(p/2^16)/p ≤ the modelled factor.
- Inside C: `Per-fold union over component proofs`. Classically, state-restoration queries split across components, so the bound is t·max κ and not t·Σκ. This holds as the paper states it. Across chain depth it is open (declared).

**Context loaded**:
- Docs: AUDIT-PROCESS, AUDIT-GUIDE, AVOIDING-FALSE-POSITIVES, issue template; `security-properties.md`; `context/specie/TARGET.md`; `missing.md`; prior run `proof-system-children-A-B-C-D.md` (parent D) and existing plausible issue `wrapper-row-bound-omits-bridge-stage-circuits.md`.
- Spec statements: `#fpi-designated-profile-table`, `#fpi-soundness-figures`, `#sa-ladder-table`, `#sa-four-layers-params`, `#sa-rung1-deployed-claims`, `#sa-permutation-proposition`, `#sa-gate-combination-challenge`, `#sa-recursive-transcript-order`, `#sa-fri-fold-error-model`, `#sa-fri-query-grinding-term`, `#sa-fri-layer-exponents-caveat`, `#sa-digest-collision-and-oracle-assumption`, `#sa-extraction-threshold`, `#sa-full-history-open`, spec §verifier profile (spec.tex 2263-2299) and §Cryptographic security, Def. envelope (681-704).
- Failure modes: the "Challenge entropy below the claimed soundness target" subtree (l.42-55), "Claimed soundness bound does not cover the deployed verifier" (l.141-147), the envelope-minimums item (l.279), non-production constructors (l.327) and parameter disagreement (l.330-332).
- Code: `docs/security/soundness-calc.py` (run here); `specie-soundness-analysis.tex` (full); `specie-security.tex` §soundness and tables; whitepaper l.405-420; `prover/fold/docs/fold-prover-interface.md` §8; `docs/spec/verifier-profile.json`; `conformance/*/fold_vk.{json,bin}` and `release-common.bin` (config decoded); fold `config.rs` (FRI modes, `fri_params`, `make_config2*`), `fold_core.rs` 226-305, `canonicity.rs` 1185-1203, `pipeline.rs` 1115-1150 and config users, `wrap.rs` 210-330, `native.rs` header, `tests/specie_profile_pin.rs`, `bin/gen_fold_vk.rs`; plonky2 `circuit_data.rs` 60-200, `circuit_builder.rs` 247-273 and 1215-1235, `get_challenges.rs`, `fri/verifier.rs` and `recursive_verifier.rs` PoW, `config.rs` ext8, `serialization/mod.rs` config reader; validity `config.rs`, `bridge_register.rs`, `bridge_verify.rs` test; `consensus_constants.h`, `gen_consensus_constants.py`, `spec-artifacts.json` scopes.

## Argument summary

### A — FRI parameter adequacy per layer

Claim, strongest reading: for each layer whose proof an untrusted prover supplies, the deployed FRI parameters, at the largest size that layer can have when verified, give query and fold error exponents ≥ 137.32 bits (the paper's per-component criterion), using the analysis's Johnson-regime model.

1. *Which parameters are verified (anchor).* Outer: the aggregate verifier uses common data from the pinned fold VK bytes (config serialized inside; `serialization/mod.rs` `read_circuit_config`). The release screen uses pinned `release-common.bin` (`pipeline.rs` 1130-1146). In-circuit component verification uses common data built with `standard_recursion_config_kb()` (`circuit_data.rs` 121-158; every `CircuitBuilder::new` in `pipeline.rs` uses it, and `specie_profile_reference()` is unused). Inner: the in-circuit p3 verifier reads `fri_params()` (`wrap.rs` 217-222, 335). In FRI mode 0 that returns `(4, 62, 16)` (`config.rs` 169-171, 212-228). Every inner proof is produced with `make_config2()`. The validity crate's 1/216/16 triple is not on any verifying path (see D).
2. *Extension degree.* Outer `D = 8` (`specie-fold/src/config.rs` 69; `GenericConfig<8>` behind `koalabear-ext8`). Inner `D_INNER = 8` (`config.rs` 156). Both use `X^8 − 3`, which is irreducible because 3 is a non-residue mod p (p ≡ 2 mod 3, p ≡ 1 mod 4), so |K| = p^8 ≈ 2^247.9, as the calculator uses.
3. *Arity/final degree.* `ConstantArityBits(2, 5)` = arity 4 to 2^5, the same loop as the calculator. Inner p3 folds by 2 to a constant. The calculator takes the max over rounds, so its stopping at 2^4 does not matter.
4. *Query term.* `grind·((s+η)·bias)^q` with s = 1/4. The grinding factor 2^(31−b)/p exactly matches the outer leading-zero test (`fri/verifier.rs` 56-59: `leading_zeros ≥ pow + (64 − 31)`). It is ≥ the inner low-bits probability (`wrap.rs` 318-323). Bias ceil(p/N)·N/p matches `% lde_size` and low-bit index extraction. Ceiling values: 139.65 (outer, 2^23 domain), 139.81 (inner, 2^22).
5. *Real sizes.* Wrappers ≤ 2^19 (`assert_wrapper_rows_bounded`, but the bridge stage-1/2 circuits are not covered; known issue). Fold ≤ 2^17 (`canonicity.rs` 1189-1203). Release 2^15 (pinned common). Inner rows ≤ 2^20 (two-adicity 24 at blowup 16). Evaluated: inner 139.81/139.64/139.29 at 2^18/19/20, outer 139.97…139.32 at 2^15…2^20 (`.scratch` evaluation of the target calculator). All clear 137.32.
6. *Failure-mode cross-check.* "Build-time security assertions use the conjectured formula" is present: `check_fri_security_bits` is ethSTARK-conjectured and 100-bit (gap, filed Info). "Deployed FRI parameters below budget for some layer": not present in source; present in baked keys (54/57, known). "Trace larger than budgeted": FRI is insensitive up to the 2^20 ceiling.

### B — Challenge-entropy adequacy

Claim: every base-field challenge round has error ≤ 2^-137.32 at the largest circuit verified, with 23 repetitions, and every extension challenge has negligible error.

1. *Order and count (anchor: `get_challenges.rs` 51-79, and the in-circuit twin ticked under "Recursive Fiat-Shamir transcript").* Wires cap → 23 β, 23 γ (base). Z/partial-products cap → 23 α (base). Quotient cap → ζ ∈ K. Openings → FRI α, β ∈ K. Then PoW and queries. `num_challenges` comes from pinned common data, so the prover cannot choose it.
2. *Gate combination.* k ≈ 23·9 permutation terms plus gate constraints, so k is at most about 10^3. Per α, (k−1)/p ≈ 2^-21, and ^23 ≈ 2^-500. Closes at any size.
3. *Extension challenges.* ζ: deg·8·2^19/2^248. FRI α/β: in the fold term. Inner α/ζ/PCS-α/β in K = p^8. All negligible.
4. *Permutation pairs.* Budgeted as `23·log2(p/(64·n))` = 137.74 at 2^19 (calculator `permutation_term`; paper Prop. 1). **Gap:** Prop. 1 is for a fixed assignment. The FRI terms are evaluated at δ = 1 − √ρ − η (Johnson regime), where the wires oracle can be near L = (m+½)/√ρ codewords. The β, γ round precedes ζ, so the round error is L·(wn/p)^23. I jointly re-optimized m (PoC `permutation-term-omits-johnson-list-size-factor/listperm.py`): 2^19 gives a best of 132.84 bits (m = 6), and at the calculator's m = 43,440 the permutation term is 120.3. 2^18 gives 139.82 and closes. The code allows 2^19, and the calculator and both papers present 2^19 as the deployed binding size. Filed Low.
5. *Guard.* `try_build_with_options` asserts `(31 − degree_bits)·C ≥ 100`, which omits log2 w and the target. It would pass 2^20 (true value 114.74) or 8 challenges at 2^17 (about 64). Filed Info (same issue as A's guard).
6. *Largest size.* The fold is pinned at ≤ 2^17 and the release at 2^15. Wrappers ≤ 2^19 except the bridge stage circuits (known issue `wrapper-row-bound-omits-bridge-stage-circuits`, not re-filed).

### C — Commitment-hash and composition budget

Claim: the documented overall bound is not exceeded by any term the documents omit.

1. *What is claimed.* Spec §Cryptographic security: "classical soundness bounded above by approximately 124 bits through its commitment hash". Papers: component exponents plus an explicit open list ("two-point rational opening-batching", "formal recursive composition across all four layers", "QROM constants", security.tex l.296-300 and §Open obligations; soundness-analysis §8, Appendix A). Whitepaper and security abstract: "≈124 bits classical, ≈63 bits quantum".
2. *Digest.* NHO = 8 KoalaBear elements, both for plonky2 caps and for the inner MMCS. Sponge capacity is 8 elements (width 16, rate 8). Collision 123.95/82.64 bits, stated as the cap. Consistent.
3. *Omitted batching.* The FRI fold term carries only M = 7. Batching about 650 plonky2 polynomials by α-powers would multiply by about 2^9.3. Re-optimizing m absorbs this: M ×700 costs 0.003 bits, M ×4096 costs 0.004 bits. Not material.
4. *Two-point DEEP.* L·deg/|K| ≈ 2^17·2^22/2^248, negligible. Declared open, harmless.
5. *Rounds.* The Theorem 6.10 extra term `(t+k+1)k·2^{-r_min}`: rounds k ≈ 10-25, and r_min is at least 248 bits per extension round and 23·31 per base round. Negligible.
6. *Composition across components per fold.* Classical state restoration gives t·max κ. Across depth, the paper declares it open (two-block conditional bound only). No undeclared omission.
7. **Gap:** the list-size omission (B.4) is an omitted term that lowers the binding component below both 137.32 and, at the calculator's m, the 124-bit classical headline. Filed once, under B/C.

### D — Calculator and documentation fidelity

Anchors compared: source constants, baked VK bytes (decoded here), `verifier-profile.json`, spec §verifier profile, calculator, soundness paper, security paper, whitepaper, `fold-prover-interface.md` §8.
- Source = calculator `DEPLOYED_LAYERS` = soundness paper §3.1 deployed paragraph = security paper tables = fold-prover-interface §8: 23 pairs / 64 routed / 59 outer / 62 inner / PoW 22/16 / rate 1/16 / arity 4/2 / D 8 / wrappers ≤ 2^19, fold 2^17, release 2^15. Matches. Error model: Johnson-regime proximity gaps (BCHKS25 via soundcalc), with conjecture not used, as the papers claim. The grinding factor is conservative for the inner low-bits test, as the paper says.
- Known (not filed): `fold_vk.bin` (mainnet and regtest) and `release-common.bin` decode to `174w/64rw/21ch/sec100`, rate 4, cap 4, 54 queries, PoW 22. `fold_vk.json`, `verifier-profile.json` and spec l.2272-2273 say 57/54. This is the pending 23/59/62 rebake. Under these baked keys the 2^19 permutation term would be 125.76 and outer FRI 129.9. Both are below 137.32 until the rebake ships.
- Filed (Info): validity `make_config_production` 1/216/16 ("mainnet proving must use it") and the exported `ENV_MIN_*` = 1/216/16 versus the budgeted inner 4/62/16. Model value about 123.9 bits.
- Noted, not filed: (i) The paper's list-size example "229,094 at the first-rung block-wrapper optimum m = 57,273" does not match the calculator's current optima (48,756 at 2^18, 43,440 at 2^19). (ii) The paper's `tab:params` uses Cat-1 target sizes (wrapper 2^18, release 2^16) while the text uses deployed sizes (2^19, 2^15). This is reconciled in the text. (iii) Whitepaper l.415 and security abstract l.59/threat table l.497 say "≈63 bits quantum", which equals the pre-raise 21-pair figure (125.76/2). The security paper body says 68.87/69. This follows from the same pending raise. (iv) Spec §verifier profile names toolchain `nightly-2026-08-16`, while the profile JSON and TARGET give `nightly-2026-10-08` (build designation, not a soundness parameter). (v) `tests/specie_profile_pin.rs` two-adicity check lists "fold aggregate 18" while the code pins 17 (harmless). (vi) PLONKY2-MODIFICATIONS #10 measures at D_INNER = 4 (already noted by the parent run).

**Issues filed**:
- `audits/aggregate-soundness/issues/plausible/permutation-term-omits-johnson-list-size-factor.md` (Low)
- `audits/aggregate-soundness/issues/plausible/plonky2-build-time-soundness-guards-below-documented-target.md` (Info)
- `audits/aggregate-soundness/issues/plausible/validity-production-fri-triple-not-the-verified-inner-config.md` (Info)

PoC: `audits/aggregate-soundness/poc/permutation-term-omits-johnson-list-size-factor/` (model of the error accounting using the target's calculator; README and output).

**Unanchored findings**: none.

**Out-of-scope observations**:
- Spec toolchain string `nightly-2026-08-16` versus the profile's `nightly-2026-10-08` (designation and build fidelity, not this batch). It belongs to "Verifier designation and build integrity".

**Items to add to enumeration lists**:
- **To `security-properties.md`** (under Challenge-entropy adequacy): `Decoding-regime consistency — every challenge round drawn before the out-of-domain point is budgeted with the list size of the proximity radius the FRI terms use.` Under Soundness parameter adequacy: `Production-path enforcement — key bake recomputes the budgeted error terms from the built common data of every circuit in the recursion tree and refuses keys below target.`
- **To `failure-modes.md`**: `Pre-DEEP challenge rounds (permutation pairs, gate/ALI combination) budgeted for a fixed assignment while FRI is budgeted in the list-decoding regime, omitting the list-size factor.` `Multiplicity m chosen to balance FRI terms alone, maximizing the list size charged to other rounds.` `Two "production" parameter sets for the same layer in different crates, with the weaker one exported as consensus/envelope constants.`
- **To `code-locations.md`**: `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/get_challenges.rs get_challenges() — native challenge order and counts (betas/gammas after wires cap, alphas after Z cap, zeta ext).` `prover/fold/specie-fold/src/canonicity.rs ~1189-1203 MAX_DEGREE_BITS = 17 — the fold's own row cap that the calculator's 2^17 relies on.` `prover/fold/specie-fold/tests/specie_profile_pin.rs — test-only pin of the recursion profile constants (the only check tying them to the target).` `cmake/gen_consensus_constants.py ENV_* emission and docs/spec/spec-artifacts.json normative_scope for envelope_conformance.min_*.` `prover/fold/docs/fold-prover-interface.md §8 designated profile table.`
- **To `spec-statements.md`**: `specie-soundness-analysis.tex §6 l.512-519 list-size estimate L = (m+½)/√ρ and its stated use only in the opening reduction` (#sa-fri-list-size). `specie-security.tex l.56-59 and whitepaper l.413-417 headline "≈124 classical, ≈63 quantum".` `spec-artifacts.json: envelope_conformance.min_* informative scope.`

**Missing from targets**: the external papers the analysis cites (soundcalc @ b325e30, BCHKS25 ECCC TR25-169, Chiesa et al. 2025/2166, Block et al. 2023/1071) are already recorded in `missing.md`. Block et al.'s plonky2 round-by-round analysis in particular would settle whether the list-size factor applies to the permutation round in their accounting. Also missing: a record of measured production row counts per wrapper after the 62-query / D_INNER = 8 raise (the bake prints them with `SPECIE_FOLD_DEBUG_ROWS`, but no artifact keeps them). This decides whether the B gap is live at 2^19 or academic at 2^18.

**Ambiguities / uncertainties**:
- "Documented soundness target" is read as the paper's per-component 137.32-bit criterion (with ≈124 classical as the hash cap). If the reader takes the spec's "≈124 bits classical" as the target, the list-adjusted permutation term at the calculator's m (120.3) still falls short, but the re-optimized one (132.8) does not.
- Whether the real production wrappers reach 2^19 is not determinable statically. The paper's measured Cat-1 figure is 2^18. The deployed figures and the code cap use 2^19.
- The list-size argument is standard RBR reasoning (as for ethSTARK's ALI term). The validator should confirm it against [fsfri] once it is available.

---
**Coordinator note (2026-12-20)**: readback A–D matched the dispatch; the four children of "Soundness parameter adequacy" (security-properties.md lines 44–47) were ticked. The proposed additions under "Items to add to enumeration lists" above were **not applied** to the list files, per the operator's instruction for this run; they are recorded here only. Two missing-target entries (Block et al. 2023/1071; measured production wrapper row counts) were appended to `missing.md`.
