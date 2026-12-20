# `FoldProver::verify`, the crate's public fold-proof verify method, omits the cyclic verifier-data check

**Severity**: Info
**Impact**: Any caller that treats `FoldProver::verify` as an aggregate verifier would accept a fold proof whose predecessor chain was verified under verifier data the prover chose. Such a proof can attest a chain with no valid predecessor. No production caller does this today.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/prove.rs:487-491` (`FoldProver::verify`); compare `prover/fold/specie-fold/src/abi.rs:127-133` (`verify_aggregate_impl`) and `prover/fold/specie-fold/src/fold_core.rs:661-662` (the prover's post-prove self-check)
**Found by agent:** sub-property-auditor, batch = security-properties.md#aggregate-statement-binding/cyclic-ivc-fold-soundness/cyclic-verifier-data-binding (with base-case selection and the vendored-fork children)
**Violates security property:** `security-properties.md#aggregate-statement-binding/cyclic-ivc-fold-soundness/cyclic-verifier-data-binding` ("the verifier data carried in the fold's public inputs is checked against the pinned fold VK by every consumer")
**In scope of audit?** Yes. The scope names every native verifier path that accepts fold proofs. This is a public verify entry point of the linked fold library (`pub use prove::*` in `lib.rs`). Its only callers today are tests, so this is a hint-quality finding.

## Description

The fold is a cyclic proof. In the circuit, the predecessor is verified under the verifier data (circuit digest followed by the constants/sigmas cap) that the fold carries in its own last 136 public inputs. Those public inputs are a witness. At the base step (`condition = 0`) they are tied only to the unverified dummy-branch proof (`cyclic_recursion.rs:153-165`). So they are anchored to the pinned key only by the native check `check_cyclic_proof_verifier_data`. The vendored plonky2 states this requirement (`cyclic_recursion.rs:122-126`: "Verifiers must separately call `check_cyclic_proof_verifier_data`, in addition to verifying a recursive proof"). So does the fold-prover interface spec (§6.2, `#fpi-consumers-pin-fold-vk`).

The crate has three native "verify a fold proof" sites:

| Site | Cyclic VD check | `verify` |
|---|---|---|
| `abi.rs:127-133` `verify_aggregate_impl`, used by the C ABI, the daemon `OP_VERIFY` and history receipts | yes | yes |
| `fold_core.rs:661-662`, prover self-check after `prove` | yes | (proof was just produced) |
| `prove.rs:487-491` `FoldProver::verify` | **no** | yes |

`FoldProver::verify` is documented as "Verifies a fold proof under this circuit". It is `pub` on the production prover type that `specie-proverd` and the C ABI construct, and it is re-exported at the crate root. It calls only `self.core.cyc.verify(proof)`. That checks that the outer proof is a proof of the fold circuit, but not which circuit the fold verified as its predecessor.

## Attack Scenario and Steps

There is no live attack. The production verifiers do not call this method: `specie_verify_aggregate`, `specie_verify_history_receipt` and both daemon `OP_VERIFY` loops go through `verify_aggregate_impl`. The risk comes from how the code would be maintained:

1. A new consumer (a light-serve pre-check, a relay filter, a Rust-side fold-input validator) or a refactor of the daemon calls the obvious `prover.verify(decoded)` instead of `verify_aggregate_authenticated_pis`.
2. An attacker proves a base step (`condition = 0`, height 1) of the honest fold circuit with the verifier-data tail set to the key of a different cyclic circuit that shares its common data. At `condition = 0` the tail is a free witness. At height 2 the honest circuit then verifies an arbitrary "predecessor" under that foreign key.
3. `FoldProver::verify` accepts the result, so a false aggregate passes that consumer.

The test suite also uses this method as its acceptance oracle. `fold_step_weld_negatives.rs`, `preprocessed_pin_negative.rs`, `stateless_reorg_behavioral.rs`, `bridge_ramp_release_noop.rs`, `bundle_entry_negatives.rs` and `prove_after_churn_repro.rs` all call `prover.verify(...)`. A test-level "this aggregate verifies" assertion therefore never exercises the VD pin. This compounds the gap filed in `native-cyclic-vd-pin-check-has-no-negative-evidence.md`.

**Attack Requirements and Assumptions:**
- A future caller must use `FoldProver::verify` on untrusted proof bytes. After that, only prover compute is needed.
- This is realistic because the method's name and doc comment present it as the fold verifier, and nothing on it says it is incomplete.

## Impact on Users

None today. If a consumer adopted it, that consumer would accept false aggregates (forged predecessor chain). Those aggregates would then be relayed, served or used as fold inputs, which is exactly what the main property forbids.

## Technical Details / Code Analysis

`prover/fold/specie-fold/src/prove.rs:487-491`:

```rust
    /// Verifies a fold proof under this circuit.
    pub fn verify(&self, proof: ProofWithPublicInputs<KoalaBear, C, D, NHO>) -> bool {
        self.core.cyc.verify(proof).is_ok()
    }
```

`prover/fold/specie-fold/src/abi.rs:127-133` (the complete check):

```rust
    let verified = catch_unwind(AssertUnwindSafe(|| {
        check_cyclic_proof_verifier_data(&proof, &vk.verifier_only, &vk.common).is_ok()
            && vk.verify(proof.clone()).is_ok()
    }));
```

`prover/fold/specie-fold/src/fold_core.rs:661-662` (the prover's own self-check does the VD check):

```rust
        check_cyclic_proof_verifier_data(&proof, &self.cyc.verifier_only, &self.cyc.common)
            .map_err(|_| ProveError::BindingFailed)?;
```

Why `cyc.verify` alone is insufficient: `canonicity.rs:1025` registers the VD public inputs, and `conditionally_verify_cyclic_proof` (`cyclic_recursion.rs:153-175`) connects them to the inner cyclic proof's tail and then verifies `select(cond, inner, dummy)` under `select(cond, own VD, dummy VD)`. At `cond = 0` neither the inner proof nor the VD tail is constrained by any verification. The outer `verify` uses the real circuit digest and cap from `cyc.verifier_only` for the outer transcript, but it never compares them with the PI tail.

## Reproduction

Not executed: this container has no cargo. To confirm, add a test in `consensus_gate.rs` that proves a base step with `pw.set_verifier_data_target(&t.verifier_data_target, &foreign_vo)`, where `foreign_vo` is `cyc.verifier_only` with one cap element changed and the dummy inner is `cyclic_base_proof(&t.common, &foreign_vo, …)`. Then assert that `prover.verify(p)` returns `true` while `specie_verify_aggregate` returns 4. The first assertion demonstrates the gap.

## Recommendations

- Make `FoldProver::verify` call `check_cyclic_proof_verifier_data(&proof, &self.core.cyc.verifier_only, &self.core.cyc.common)` before `verify`. Alternatively, rename it (for example `verify_outer_only_for_test`), restrict it to `#[cfg(test)]`, and document it as not an aggregate verifier.
- Switch the tests' acceptance oracle to `verify_aggregate_authenticated_pis`, or to the corrected method, so the VD pin is exercised by every positive assertion.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
