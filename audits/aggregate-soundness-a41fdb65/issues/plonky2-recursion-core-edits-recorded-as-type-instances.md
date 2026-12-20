# Vendored plonky2 recursion-core edits are recorded as "type instances only", which neither the other record nor the code supports

**Severity**: Info
**Impact**: Pre-import logic edits to the cyclic-recursion core went unreviewed, and the code no longer shows them. Those edits decide which public inputs the fold treats as its own verifier data. A future re-vendor or upstream sync could drop or mis-apply one, and no record would flag it. No forged aggregate is possible today.
**Validation Status**: Plausible
**Location**: `prover/fold/vendor/PATCHES.md` (category A, "Modified core files" and "Soundness note"); `prover/fold/vendor/VENDOR-README.md` (Provenance); `prover/fold/vendor/PLONKY2-MODIFICATIONS.md` (header and #13); `prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion/{cyclic_recursion.rs,dummy_circuit.rs,conditional_recursive_verifier.rs}`
**Found by agent:** sub-property-auditor, batch = security-properties.md#vendored-proof-system-fork-integrity (with #cyclic-ivc-fold-soundness, #block-statement-binding, #header-field-binding)
**Violates security property:** `security-properties.md#vendored-proof-system-fork-integrity/documented-divergence-completeness`
**In scope of audit?** Yes

## Description

The sub-property asks two things. Every soundness-relevant edit to the vendored forks must be recorded, including recursion-core changes such as cyclic-recursion fixes. Records that claim "type instances only" must match the code. For the plonky2_goldibear recursion core, the two in-tree records contradict each other, and the code matches neither literally.

- `VENDOR-README.md` (Provenance) says the tree was imported with "the NHO=8 cyclic-recursion fixes in `recursion/`" already applied. That describes behavioural fixes.
- `PATCHES.md` (category A) lists `recursion/cyclic_recursion.rs` and `recursion/dummy_circuit.rs` as "KoalaBear type-parameter instances in the recursion (using the new config), not changes to the recursion algorithm". Its Soundness note says: "The generic recursion core (the `cyclic_recursion`/`dummy_circuit` algorithm) is upstream Telos; the import's edits there are KoalaBear type instances, not logic changes."
- `PLONKY2-MODIFICATIONS.md` excludes pre-import edits by design ("Only deltas made after the initial vendored state are listed"). No numbered entry covers `recursion/`, and none of the 16 `SPECIE LOCAL MODIFICATION` markers in the plonky2 tree is under `recursion/`.
- The recursion files have no KoalaBear type instances. `grep -i koala` over `plonky2/src/recursion/*.rs` finds nothing. The code is generic over `NUM_HASH_OUT_ELTS`. That genericity is where an "NHO=8 fix" would live: the slice offsets that locate the circuit digest and the constants/sigmas cap in the public inputs.

So the "fixes" VENDOR-README names are not listed or described anywhere. The record that does mention the recursion files calls them type instances and denies any logic change.

The same PATCHES.md (validity side) says the intermediate forks' own divergence from Polygon is "not documented here". The plonky2 record also shows the GoldiBear fork has already introduced one soundness bug: the vacuous canonical-bit check, corrected as PLONKY2-MODIFICATIONS #7 ("The fork as vendored added the term ... so the assertion was vacuous"). Edits made at the fork layer, or at import, without review are a demonstrated source of soundness defects in this stack.

## Attack Scenario and Steps

There is no concrete attack against the current tree. I read the logic these edits control, and today it is consistent:

1. `CircuitBuilder::add_verifier_data_public_inputs` (`plonk/circuit_builder.rs:465-480`) registers the circuit digest (NHO elements) and then `num_cap_elements()` cap hashes (NHO elements each) as the last public inputs.
2. `VerifierOnlyCircuitData::from_slice` and `VerifierCircuitTarget::from_slice` (`recursion/cyclic_recursion.rs:28-110`) read the cap from the last `NHO*cap_len` elements and the digest from the `NHO` elements before them. That matches step 1 for NHO = 8.
3. `conditionally_verify_cyclic_proof` (`cyclic_recursion.rs:128-185`) connects the inner proof's digest and cap to the current circuit's verifier-data PIs unconditionally. `check_cyclic_proof_verifier_data` (`cyclic_recursion.rs:210-231`) compares both against the pinned key natively. This is upstream plonky2 behaviour.
4. In `specie-fold`, the classed fold registers no public input after `add_verifier_data_public_inputs` (`canonicity.rs:1025`). The verifier-data tail is therefore where the helper expects it.

The risk is a maintenance-path regression. Suppose an upstream sync or re-vendor of plonky2_goldibear replaces `recursion/` with upstream files. If the upstream files hard-code 4-element hash outs, or slice differently, the cyclic verifier-data binding would read a different slice of the public inputs. Nothing in the records tells the maintainer the files carry local logic that must be re-applied, because the records call them type instances. At NHO = 8, the result would be either an unprovable fold (caught) or a partial digest/cap comparison (a soundness break).

**Attack Requirements and Assumptions:**
- No external attacker today. The gap is in the provenance and review records the sub-property requires.
- The scenario becomes realistic only through a re-vendor, an upstream sync or a refactor that relies on these records.

## Impact on Users

No current impact on users. The sub-property exists so that the vendored proof-system code is known to equal upstream plus reviewed changes. For the cyclic-recursion core, which decides whether a fold's predecessor is bound to the pinned circuit, the records cannot support that claim. They contradict each other, and the edits they allude to are not listed.

## Technical Details / Code Analysis

`prover/fold/vendor/VENDOR-README.md` (Provenance paragraph):

> with the KoalaBear port already applied: `RichField` for KoalaBear, `Poseidon2KoalaBearHash` and its gates, `standard_recursion_config_kb` (...), the NHO=8 cyclic-recursion fixes in `recursion/`, and the gate serializer.

`prover/fold/vendor/PATCHES.md` (category A, "Modified core files"):

> `plonky2/src/recursion/cyclic_recursion.rs`, `plonky2/src/recursion/dummy_circuit.rs` — KoalaBear type-parameter instances in the recursion (using the new config), not changes to the recursion algorithm

`prover/fold/vendor/PATCHES.md` ("Soundness note"):

> The generic recursion core (the `cyclic_recursion`/`dummy_circuit` algorithm) is upstream Telos; the import's edits there are KoalaBear type instances, not logic changes.

`prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion/cyclic_recursion.rs:34-56` (native verifier-data slice; the logic an "NHO=8 fix" would touch):

```rust
        let cap_len = common_data.config.fri_config.num_cap_elements();
        let len = slice.len();
        ensure!(
            len >= NUM_HASH_OUT_ELTS + NUM_HASH_OUT_ELTS * cap_len,
            "Not enough public inputs"
        );
        let constants_sigmas_cap = MerkleCap(
            (0..cap_len)
                .map(|i| HashOut {
                    elements: core::array::from_fn(|j| {
                        slice[len - NUM_HASH_OUT_ELTS * (cap_len - i) + j]
                    }),
                })
                .collect(),
        );
        let circuit_digest = HashOut::from_partial(
            &slice[len - NUM_HASH_OUT_ELTS - NUM_HASH_OUT_ELTS * cap_len
                ..len - NUM_HASH_OUT_ELTS * cap_len],
        );
```

The in-circuit twin `VerifierCircuitTarget::from_slice` (`cyclic_recursion.rs:82-110`) uses the same offsets. Neither file contains a KoalaBear-specific instance. `grep -rn "SPECIE LOCAL MODIFICATION" prover/fold/vendor/plonky2_goldibear` finds no marker under `recursion/`.

Two smaller record/code mismatches of the same kind (not soundness-relevant, noted for completeness):
- PLONKY2-MODIFICATIONS #2 (`gadgets/arithmetic.rs` generator id) and #3 (`util/serialization/mod.rs`) have no `SPECIE LOCAL MODIFICATION` marker at the edit site, although the file's rule requires one.
- `prover/validity/vendor/PATCHES.md` lists Plonky3 verifier checks that have no numbered entry in PLONKY3-MODIFICATIONS.md and no marker: in `fri/src/verifier.rs`, the query-count and commit-opening-count checks before `zip_eq`, descending reduced-opening order, and the terminal index; in `two_adic_pcs.rs`, fold-count derivation and batch/matrix counts. The code does perform them (`fri/src/verifier.rs:36-40, 63-65, 148-150`).

## Reproduction

Static only; this container has no toolchain and no network. Two things would confirm or refute it:
1. Fetch `telosnetwork/plonky2_goldibear` at `3244adf73897aad38a038531fe2d00168ded50d8`, then run `diff -r <upstream>/plonky2/src/recursion prover/fold/vendor/plonky2_goldibear/plonky2/src/recursion`. Any hunk that is not a pure type-instance change confirms the record mismatch, and that hunk needs a soundness review.
2. Fault injection: change `from_slice` (both copies) to the upstream plonky2 4-element layout (`len - 4 - 4*cap_len`), rebuild, and run `specie-fold`'s `prove_roundtrip` / `consensus_gate`. If the fold still proves and verifies, the binding is weaker than intended. If it fails, the local edit is load-bearing and must be recorded.

## Recommendations

- Add a numbered PLONKY2-MODIFICATIONS entry for each pre-import edit under `recursion/`, with markers at the edit sites. Say exactly what changed relative to GoldiBear @ 3244adf7 (offsets, `from_partial` use, hash-out width), and record its soundness review.
- Correct the PATCHES.md "type-parameter instances / not logic changes" wording, or remove the "NHO=8 fixes" claim from VENDOR-README, whichever the upstream diff supports.
- Add the missing markers for #2 and #3. Add numbered entries for the Plonky3 FRI verifier shape checks listed only in the PATCHES.md table.
- Check pristine upstream bases into `targets/` (or the repo) so these records can be checked mechanically.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
