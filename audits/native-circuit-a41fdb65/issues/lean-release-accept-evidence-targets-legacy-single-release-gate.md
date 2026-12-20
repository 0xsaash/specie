# Lean release-acceptance evidence is pinned to a legacy single-release gate that production never calls

**Severity**: Info
**Impact**: The formal and KAT evidence cited for "the node's release-accept decision equals the modelled `ReleaseAcceptedM`" does not cover the gate production uses. Drift between the model and the production batch gate (fee rule, batch digest binding, cfg-word check) would go undetected. No verdict disagreement is shown today.
**Validation Status**: Plausible
**Location**: `prover/fold/specie-fold/src/screen.rs:1-10, 88-173, 214-283`; `prover/fold/specie-fold/src/abi.rs:670-740` (`specie_accept_batch_release_stateless`); `prover/fold/specie-fold/tests/lean_accept_export.rs:1-20`; `formal/kat/gen_acceptkat.py:1-12`; `formal/kat/AcceptKat.lean:470-490`; `formal/Specie/Machines/BridgeModel.lean:177-183`; `formal/docs/nativechecks-inventory.md:128-131`; `node/src/consensus/fold/release_verifier.hpp:59`
**Found by agent:** sub-property-auditor, batch = `security-properties.md#mirror-and-reference-faithfulness` (with `#arithmetic-and-encoding-agreement`, `#reject-reason-agreement-where-it-changes-acceptreject`, `#native-entry-points-apply-one-rule-set`)
**Violates security property:** `security-properties.md#mirror-and-reference-faithfulness/agreement-evidence-establishes-what-it-is-cited-for/evidence-targets-the-production-artifact` (and `.../lean-model-and-premise-inventory/model-bindings-and-residual-hypotheses-discharged`)
**In scope of audit?** Yes. The scope covers components that claim to mirror one side, including the Lean `formal/` model and its KATs.

## Description
Production release acceptance runs one path on both the node and the fold side:
- `specie_accept_batch_release_stateless` (C ABI, called by `FoldReleaseVerifier::VerifyBatch` from `BridgeState::ApplyBlock` at connect) calls
- `screen::accept_batch_release_inner`, which calls
- `vk::verify_batch_burn_wrap`.

This gate checks a 57-PI batch wrap. It binds a batch statement digest over every `(gross, dest, nf)` item and the network/fork domain limbs, and checks the `cfg` parameter word (`ENVELOPE_VERSION_V1`, zero tail). It also applies the ad-valorem fee rule `state_machine::check_release_amount` (`fee = max(F_FEE, gross*release_fee_bps(h)/10000)`).

The Lean accept evidence is generated from a different function, `screen::accept_release_stateless`. That function is a single-release gate over the one-to-one burn wrap:
- It reconstructs the amount as `net + F_FEE`, a flat fee.
- It binds per-release PIs (`PI_AMOUNT`, `PI_DEST`, `PI_NF`, ...), not a batch digest.
- It has no `cfg`-word check and no domain binding.

The source says plainly that this function is not production. `screen.rs:8-10` reads: "`accept_release_stateless` is the single-release gate over the one-to-one burn wrap; it serves only the tests that export the Lean accept vectors ... and must not gain callers."

The evidence chain still describes it as production:
- `formal/kat/gen_acceptkat.py:1-6`: "Generate ... from the production accept verdicts ... `screen::accept_release_stateless`, the decision behind the C-ABI `specie_accept_release_stateless`." That C ABI no longer exists. A repo-wide grep finds the symbol only in this generator's docstring and a stale comment at `node/src/consensus/fold/release_verifier.hpp:59`.
- `formal/kat/AcceptKat.lean:474-481` proves `accept_pi_bound`. It states that the accept gate's PI binding is "exactly `ReleaseAcceptedM`'s six π conjuncts". Those conjuncts (`BridgeModel.lean:177-183`: `π.amount = amountWord r.gross`, `π.dest = r.dest`, `π.nf = r.nf`, ...) describe per-release PIs. The production batch wrap carries no such PIs. It binds `BATCH_PI_DIGEST = batch_statement_digest(items, domain)` and `BATCH_PI_COUNT`.
- `AcceptKat.lean:432` fixes `F_FEE := 2` as the fee. Production's fee is height- and amount-dependent.
- `formal/docs/nativechecks-inventory.md:128-131` cites `formal/kat/AcceptKat.lean` as evidence for the `register_chain` premise. It also names a reject `Reject::RegParamsChainId` that does not exist in either reject enumeration (`node/consensus/ledger.hpp:223-260`, `prover/validity/src/state_machine.rs:499-536`).

So the modelled acceptance predicate and its KATs establish facts about a gate production does not run. The properties that matter for agreement are not modelled:
- the batch digest binding;
- the domain limbs in the batch statement;
- the ad-valorem fee and floor computed per item;
- the `cfg` word.

## Attack Scenario and Steps
This is a verification gap. No concrete exploit is shown. It would matter as follows:
1. A later change alters `accept_batch_release_inner` or `verify_batch_burn_wrap`, for example the batch digest preimage, the domain limbs or the fee rule. The in-circuit `BridgeBlock24Air` / fold release check is not changed to match, or the reverse.
2. `lean_accept_export.rs` and `AcceptKat.lean` keep passing, because they exercise `accept_release_stateless` and its per-release PI layout.
3. The divergence ships while the formal evidence is still cited as covering release acceptance. The node then rejects at connect (`BadReleaseProof` → `VALUE_FAIL`) a release batch the fold proves, or accepts one the fold cannot prove.

**Attack Requirements and Assumptions:**
- No attacker capability today. The gap is in the evidence, not the code.
- `tests/release_native_fold_parity.rs` is the actual native-versus-fold parity check (per `screen.rs:5-6`). Whether it covers the batch gate across heights, fee eras and networks was not established here.

## Impact on Users
None directly. Reviewers and users relying on "release acceptance is formally checked against the model" get assurance about a different function. The fee rule and batch binding, where native/circuit drift would cause a verdict split at connect, are outside that assurance.

## Technical Details / Code Analysis
`prover/fold/specie-fold/src/screen.rs:228-283`, the legacy gate that the Lean vectors are exported from:
```rust
let amount = match release.net.checked_add(F_FEE) { ... };          // flat fee
...
let eq = |off: usize, want: &Word12| (0..12).all(|i| pis[off + i]... == want[i]...);
if !(suffix_ok && eq(PI_AMOUNT, &want_amount) && eq(PI_DEST, &release.dest) && eq(PI_NF, &release.nf)
     && eq(PI_CHAIN, &release.chain_id) && eq(PI_ANCHOR, reg_anchor) && eq(PI_BURN, reg_burn_contract)) { return PiUnbound; }
```
`prover/fold/specie-fold/src/screen.rs:110-170`, the production batch gate:
```rust
match check_release_amount(height, r.gross) { ... }                 // ad-valorem fee, floor
let cfg_ok = cfg[0] == ENVELOPE_VERSION_V1 && cfg[2..].iter().all(|&x| x == 0);
...
crate::vk::verify_batch_burn_wrap(c, canonical_common, ..., &items, network.domain_limbs(height), &witness.vk_bytes, &proof)
```
`prover/fold/specie-fold/src/vk.rs:213-219` binds `BATCH_PI_DIGEST` to `batch_statement_digest(c, items, domain)` and `BATCH_PI_COUNT` to `items.len()`. Neither has a counterpart in `ReleaseAcceptedM`.

## Reproduction
None (static reading; no toolchain in the container). To confirm, change `release_fee` (for example, raise the bps for one era) in `state_machine.rs` only. Then run `cargo test -p specie-fold --test lean_accept_export` and `formal/kat/gen_acceptkat.py --check`. Both are expected to still pass, while `release_native_fold_parity` (if it covers that era) or a connect-level test fails.

## Recommendations
- Re-target the Lean accept export at `accept_batch_release_stateless`, and model the batch statement (digest preimage, count, domain limbs, per-item fee and floor) in `ReleaseAcceptedM`. Otherwise, mark AcceptKat explicitly as legacy and stop citing it as evidence for production release acceptance.
- Fix the stale references to `specie_accept_release_stateless` (`gen_acceptkat.py`, `release_verifier.hpp:59`) and the nonexistent `Reject::RegParamsChainId` in `nativechecks-inventory.md`.

## Validation Information
[This section is to be filled in only by the issue-validator agent]
