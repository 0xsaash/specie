# The validity crate's "production" block-proof FRI triple (blowup 2, 216 queries) and the exported release-envelope minimums describe a configuration no verifier uses, below the documented target

**Severity**: Info
**Impact**: Reviewers, independent implementers and future code see two different "production" inner FRI configurations. The one named production in the validity crate and exported to node constants (log blowup 1, 216 queries, 16 PoW) gives about 123.9 bits under the analysis's Johnson-regime model, below the 137.32-bit criterion. Any verifier or envelope floor built from those constants would accept weaker inner proofs than the soundness budget covers.
**Validation Status**: Plausible
**Location**: `prover/validity/src/config.rs` 155-185 (`make_config`, `PROD_LOG_BLOWUP = 1`, `PROD_NUM_QUERIES = 216`, `PROD_POW_BITS = 16`, `make_config_production`, `make_config_blowup`); `prover/validity/src/bridge_register.rs` 199-207 and `src/bin/gen_conformance.rs` 278-280 (export of these as `envelope_conformance.min_*`); `conformance/consensus_constants.json` (`registration.envelope_conformance`); `node/src/consensus/consensus_constants.h` 98-100 (`ENV_MIN_LOG_BLOWUP/NUM_QUERIES/POW_BITS`); versus `prover/fold/specie-fold/src/config.rs` 163-171 (`PROD_LOG_BLOWUP = 4`, `PROD_NUM_QUERIES = 62`, `PROD_POW_BITS = 16`), `docs/security/soundness-calc.py` `DEPLOYED_LAYERS["Inner block"]`, `docs/papers/specie-security.tex` Table `tab:params` ("Block STARK FRI: Log blowup 4, 62 queries, 16 grinding bits")
**Found by agent:** sub-property-auditor, batch = security-properties.md#proof-system-soundness/soundness-parameter-adequacy (children A-D; this finding from D)
**Violates security property:** `security-properties.md#proof-system-soundness/soundness-parameter-adequacy/soundness-calculator-and-documentation-fidelity`
**In scope of audit?** Yes

## Description

The block STARK configuration that is actually verified is the fold crate's `MyConfig2` with `fri_params()`. In production mode that is (log blowup 4, 62 queries, 16 PoW). Every inner proof the wrap circuits verify is proven with `make_config2()` (`pipeline.rs` 76, 314, 369, ...; `fold_core.rs` 850; `prove.rs` 1157). The in-circuit verifier fixes `num_queries`/`pow_bits`/`log_blowup` from `fri_params()` (`wrap.rs` 217-222, 335). The calculator and both papers budget this configuration.

The validity crate defines a different triple and calls it production:

```rust
// prover/validity/src/config.rs 159-168
pub const PROD_LOG_BLOWUP: usize = 1;
// Blowup 2 with 216 queries keeps the proven soundness of blowup 4 with 108 queries,
// at about half the prover cost; extra queries cost proof size, not prove time.
pub const PROD_NUM_QUERIES: usize = 216;
pub const PROD_POW_BITS: usize = 16;

/// The production block-proof FRI config; mainnet proving must use it.
pub fn make_config_production() -> V3Config {
    make_fri_config(PROD_LOG_BLOWUP, PROD_NUM_QUERIES, PROD_POW_BITS)
}
```

These values are exported as `envelope_conformance.min_log_blowup/min_num_queries/min_pow_bits` = 1/216/16 into `conformance/consensus_constants.json` and `registration_kats.json`. They are compiled into the node as `ENV_MIN_*` with the description "release envelope verifier minimums". `docs/spec/spec-artifacts.json` marks them informative ("describe the standalone prover configuration and do not select the recursive release envelope").

Under the analysis's model (Johnson regime, `soundness-calc.py` `folding_and_query`), this triple gives about 216·0.5 + 16 ≈ **123.9 bits** at 2^18–2^20 rows. That is below the 137.32-bit per-component criterion, and the source comment itself equates it with "blowup 4 with 108 queries" (108 + 16 = 124). Its D = 8 `V3Config` is otherwise identical to `MyConfig2`. No production verifier consumes either the triple or the `ENV_MIN_*` constants: the only `p3_uni_stark::verify` on `V3Config` is in a unit test, and `ENV_MIN_*` is read only by `bridge_register_gate_tests.cpp`. So there is no live soundness loss. The audit's own code-locations entry for these constants calls them "the inputs to the inner-layer soundness budget", which shows that the naming misleads reviewers.

## Attack Scenario and Steps

Latent, no current exploit.

1. An independent verifier implementation (the spec requires that independent implementations reproduce acceptance), or a future node-side release-envelope screen, takes the exported `ENV_MIN_*` / `make_config_production` as the inner-proof floor.
2. It then accepts inner block or burn proofs at blowup 2 / 216 queries, about 124 bits, rather than the 139.8 bits the documentation budgets.

**Attack Requirements and Assumptions:**
- Requires a consumer to treat the informative constants as normative, or a code change that routes a verifier through `make_config_production`.

## Impact on Users

None today. The parameter set designated "production" by name and by exported constant is not the budgeted one, and it is weaker.

## Technical Details / Code Analysis

- `prover/fold/specie-fold/src/config.rs` 163-171 and 212-228: the dev triple 2/28/8 and the production triple 4/62/16 that `fri_params()` returns.
- `prover/validity/src/config.rs` 155-157 and 171-173: `make_config()` = blowup 2 with 100 queries, and `make_config_blowup(lb)` with 100 queries. Both are public and also non-budgeted.
- `cmake/gen_consensus_constants.py` 141-144 emits `ENV_MIN_LOG_BLOWUP` etc. from `envelope_conformance`.
- Calculator model at blowup 2: `best_partial(dict(rate_bits=1, num_queries=216, pow_bits=16, log_domain=lr+1, arity_bits=1, final_poly_bits=0, M=7, extension_degree=8))` from `soundness-calc.py` gives 123.91 at lr = 18 and 123.68 at lr = 20.

## Reproduction

None (static). To confirm that nothing in a production build consumes these constants: `rg 'make_config_production|ENV_MIN_|min_num_queries'` outside `tests/` and `conformance/` generators. The only hits are the definitions and exporters.

## Recommendations

Rename the validity triple (for example `STANDALONE_*`) or set it to the fold's 4/62/16. Drop or relabel the `ENV_MIN_*` constants, or derive them from `specie_fold::config::PROD_*`, so that the only "production" inner configuration is the one the calculator budgets.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
