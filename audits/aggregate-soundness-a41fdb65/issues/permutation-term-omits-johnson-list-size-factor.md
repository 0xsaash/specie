# The binding permutation term is budgeted without the Johnson list-size factor that the FRI terms' decoding regime requires, so the 2^19 wrapper misses the 137.32-bit criterion

**Severity**: Low
**Impact**: At the 2^19-row wrapper size that the code allows and the papers call deployed, the recursive verifier's false-acceptance bound is about 133 bits at best (about 120 bits at the calculator's own m). The documented aggregate soundness target (every component above 137.32 bits, quoted as ≈69 quantum bits) is not supported, although no concrete forgery is known.
**Validation Status**: Plausible
**Location**: `docs/security/soundness-calc.py` (`permutation_term`, `folding_and_query`, `DEPLOYED_LAYERS`, `__main__` "Deployed verifier profile" block); `docs/papers/specie-soundness-analysis.tex` §"First rung" (lines 230-253), §"Copy constraints" Proposition 1 (lines 360-404), §"Reed--Solomon proximity testing" (lines 491-546); `docs/papers/specie-security.tex` lines 221-238 and Table `tab:soundness`; `prover/fold/specie-fold/src/fold_core.rs` 226-236 (`MAX_WRAPPER_ROWS_LOG2 = 19`); `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/circuit_data.rs` 121-125 (`SPECIE_NUM_ROUTED_WIRES = 64`, `SPECIE_NUM_CHALLENGES = 23`); `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/get_challenges.rs` 55-57 (betas/gammas drawn right after the wires cap)
**Found by agent:** sub-property-auditor, batch = security-properties.md#proof-system-soundness/soundness-parameter-adequacy (children A-D; this finding from B and C)
**Violates security property:** `security-properties.md#proof-system-soundness/soundness-parameter-adequacy/challenge-entropy-adequacy` (also `.../commitment-hash-and-composition-budget`)
**In scope of audit?** Yes. The scope covers "parameter choices and the soundness the target claims for them". The proximity-gap theorems themselves are taken as given; this finding concerns how their list-size consequence is (not) charged to another term.

## Description

The soundness analysis evaluates the FRI query and folding terms in the **list-decoding (Johnson) regime**. The calculator's query term uses agreement `s + η` with `s = sqrt(ρ)` and `η = s/(2m)`, i.e. distance `δ = 1 − sqrt(ρ) − η` (`soundness-calc.py` `folding_and_query`; paper lines 521-529). At rate 1/16 that is δ ≈ 0.75, far past the unique-decoding radius (1 − ρ)/2 ≈ 0.47. That regime is what gives roughly 2 bits per query, and so the 139.65–139.97-bit FRI terms. The paper itself notes that at this radius a committed word may be close to up to `L = (m + 1/2)/sqrt(ρ)` codewords (lines 512-517: "229,094 at the first-rung block-wrapper optimum"). It adds only that the list size must be retained "in the two-point opening reduction" (lines 518-519, 480).

The permutation challenges are drawn **before** that list collapses. In plonky2 the verifier absorbs the wires cap and immediately draws all 23 base-field pairs (`get_challenges.rs` 55-57). The out-of-domain point ζ, the step that pins the prover to a single codeword, comes two rounds later. In a round-by-round analysis (the framework the paper adopts, citing [fsfri] and [cdhz]), the state after (β, γ) is viable if *any* codeword in the wires oracle's list satisfies the copy constraints for those (β, γ). The prover can later choose which list element to stay consistent with at ζ. The round error is therefore bounded by

    L · (w·n / p)^C,

not by `(w·n/p)^C` alone. This is the same `ℓ ×` factor ethSTARK-style analyses apply to the ALI (constraint-composition) round. Proposition 1 bounds only a *fixed* assignment (paper line 375: "the wire assignment is fixed"). The paper says that applying it "also requires binding the wire commitment" (lines 397-400) but never prices that binding.

The calculator subtracts nothing:

```python
# docs/security/soundness-calc.py (permutation_term)
def permutation_term(log_rows, reps, routed_wires=ROUTED_WIRES, extension_degree=1):
    L = routed_wires * (2 ** log_rows)
    per_rep = extension_degree * log2(P) - log2(L)
    return reps * per_rep
```

(`L` here is w·n, not the list size.)

At the deployed parameters the margin is tiny: 137.74 bits against a 137.32-bit criterion, a 0.42-bit margin (paper line 253; `specie-security.tex` 234-238 calls it "the binding layer"). Any list factor ≥ 2 erases it, and the factor at the calculator's chosen m is far larger:

| rows | pairs | perm term (as budgeted) | best over m of min(query, fold, perm − log2 L(m)) |
|---|---|---|---|
| 2^19 | 23 | 137.74 | **132.84** (m = 6) |
| 2^19, at the calculator's m = 43,440 | 23 | 137.74 | perm − log2 L = **120.3** |
| 2^18 | 23 | 160.74 | 139.82 (criterion met) |
| 2^17 (fold) | 23 | 183.74 | 139.90 (met) |
| 2^19 | 26 | 155.71 | 139.65 (met) |

(`audits/aggregate-soundness/poc/permutation-term-omits-johnson-list-size-factor/output.txt`.)

There is a genuine trade-off. Small m makes L small but costs query bits (η grows). Large m maximizes the query term but makes L ≈ 2^17.4. At 2^19 rows and 23 pairs, no m reaches 137.32. Unique decoding (L = 1) is not an escape either: the query term drops to about 59·0.91 + 22 ≈ 76 bits.

2^19 is not hypothetical in the documents. The calculator's `DEPLOYED_LAYERS` and the "Deployed verifier profile" block use `Block wrapper (2^19, arity 4)`. The paper (lines 247-254) and `specie-security.tex` (Table `tab:soundness`, "Permutation argument (23 reps, 2^19 wrapper) 137.74") present the 2^19 figure as the deployed binding term. The code admits every class, work, ring, bridge-compressed and batch-burn wrapper up to 2^19 (`fold_core.rs` 232-236, 299-305). The paper's Table 1 reports a *measured* 2^18 block wrapper, where the corrected term still clears the criterion. Which size production wrappers actually reach after the 62-query / D_INNER = 8 raise is not recorded in the tree.

The gate-combination round (23 base-field alphas over ~10^2–10^3 constraints) and the inner STARK's extension-field challenges also need the list factor, and squared for rounds after two oracles. They keep hundreds of bits of margin. Only the permutation term is affected.

## Attack Scenario and Steps

This is an accounting gap, not a demonstrated forgery.

1. A wrapper in the aggregate's recursion tree (block class wrapper, work, ring, compressed bridge or batch-burn) is at 2^19 rows. The code permits this, and the deployed calculator figures assume it.
2. A prover commits a wires oracle that lies within δ ≈ 0.75 of many codewords, which the Johnson-regime FRI analysis does not exclude. It hopes that for the drawn (β, γ) at least one of them satisfies the copy-constraint product identity while encoding a false statement.
3. Under state restoration (classical: ≈ t·ε; quantum: the 320·t²·κ leading term the paper uses), the bound on that event is L·2^-137.74. At L ≈ 2^17.4 this is ≈ 2^-120.3, below the ≈124-bit classical figure in the spec (`specie-data-structures-spec.tex` §"Cryptographic security") and well short of the 137.32-bit extraction criterion. With the leading-term formula at t = 2^64, 320·t²·κ ≈ 2^16 rather than < 1/2.

**Attack Requirements and Assumptions:**
- Requires a 2^19-row wrapper in the deployed key (allowed and assumed by the documents; the size actually reached is not recorded).
- No efficient construction of a word with a large list that passes the product identity is known. The finding is that the documented bound does not follow, not that a forgery is practical.

## Impact on Users

None demonstrated. Light clients, bridge consumers and the release screen rely on the documented ≈69-quantum-bit (Cat-1) and ≈124-bit classical figures. Under the analysis's own decoding regime, the binding term is about 5 bits (best case) to 17 bits (as computed) weaker than claimed at the 2^19 size the documents present as deployed.

## Technical Details / Code Analysis

- `plonky2/src/plonk/get_challenges.rs` 55-57: `observe_cap(wires_cap)`, then `get_n_challenges(num_challenges)` twice (betas, gammas). ζ is drawn only after the Z/partial-product and quotient caps (lines 74-79).
- `plonky2/src/plonk/circuit_data.rs` 121-125: 64 routed wires, 23 challenges.
- `fold_core.rs` 226-236: `MAX_WRAPPER_ROWS_LOG2 = 19`, with the comment "23 challenges give 137.74 bits at 2^19 rows". The bound the code enforces is exactly the one where the uncharged factor bites.
- `soundness-calc.py`: `folding_and_query` (Johnson-regime agreement `s + eta`) and `permutation_term` (no list factor). `best_partial` chooses m only from the FRI terms, so the m it reports (43,440 at 2^19) is the one that maximizes L.
- Paper lines 375-400 (Proposition 1 for a fixed assignment; binding of the wire commitment left to the full verifier) and 512-519 (list size noted, applied only to the opening reduction).

## Reproduction

`python3 -I audits/aggregate-soundness/poc/permutation-term-omits-johnson-list-size-factor/listperm.py`. It imports the target's own calculator and re-optimizes m jointly over the FRI terms and the list-adjusted permutation term (output in `output.txt`). This is a model of the error accounting, not of verifier code. To settle the row-count premise, run `SPECIE_FOLD_PROD=1` with `SPECIE_FOLD_DEBUG_ROWS=1` while baking `FoldCore::new` in production FRI mode, and read the class, work, ring and bridge wrapper `degree_bits`. Any wrapper at 19 is affected.

## Recommendations

- Charge the list size to every challenge round that precedes ζ: the permutation pairs, the gate-combination alphas and the inner ALI. Choose m jointly with these terms, not from the FRI terms alone, and add this to `soundness-calc.py` and the paper.
- Restore margin at 2^19 by raising `SPECIE_NUM_CHALLENGES` to about 26-27 (the model gives ≥ 139.65 with 26-27 pairs), or by lowering `MAX_WRAPPER_ROWS_LOG2` to 18 if every wrapper fits.
- Record the measured production row count of every wrapper next to the calculator figures.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
