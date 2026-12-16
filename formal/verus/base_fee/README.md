# Verus Pilot: `state_machine::base_fee_next`

Isolated feasibility pilot evaluating [Verus](https://verus-lang.github.io/verus/) on the unmodified executable Rust body of `prover/validity/src/state_machine.rs::base_fee_next`, without modifying any file under `prover/` (keeping `ci/prover_pin.manifest` and `docs/spec/verifier-profile.json` untouched).

## Verdict

**PASS (reproducible proof on the exact Rust body, 0 trusted escapes, 3.2 s verification time).**

Verus cleanly proves total arithmetic safety (zero overflow, underflow, divide-by-zero, or truncation) and exact functional equivalence across the entire `u64 × u64 × u64` domain under `--no-cheating`. It earns progression to a production-path parser in `prover/validity/src/tx_wire.rs` or C-ABI verifier boundary checks in `prover/fold/specie-fold/src/{abi.rs,encoding.rs}`.

## Pinned environment and evidence

| Field | Value |
|---|---|
| Repository baseline | `6a756b76` |
| Target source | `prover/validity/src/state_machine.rs` (`sha256: afa64d4ca290792152ec904073d3b1eecf464177540116a127d2278b7786faea`) |
| Extracted function body | `base_fee_next` (`sha256: 6973afb750e792a25848e882e54123a9799580516517e85af545b0e6d100fede`) |
| Verus release | `0.2026.12.13.c2ee748` (`c2ee7483d80a0141c54b29955b53c1b4f8774bf6`) |
| Verus rustc toolchain | `1.100.1-aarch64-apple-darwin` (`rustc 1.100.1`, `20ddd0171 2026-11-25`) |
| Production rustc toolchain | `nightly-2026-10-08` (pinned in `rust-toolchain.toml`; unaffected) |
| SMT solver | Z3 `4.16.0` (64-bit, bundled with Verus release) |
| Verification command | `verus --no-cheating --time formal/verus/base_fee/base_fee_next_verus.rs` |
| Verification result | `17 verified, 0 errors` in `3.21 s` (`2.86 s` SMT/verify, `0.07 s` rustc) |
| Production-toolchain build | `cargo test --manifest-path prover/validity/Cargo.toml --lib state_machine` (`15 passed, 0 failed`) |

## What is proved (and what is NOT)

- **Preconditions:** None (`requires true`). The proof holds for all `(b, payload_len, load) : (u64, u64, u64)`, strictly stronger than the consensus domain (`2 <= b <= 2^32 - 1`, `payload_len <= MAX_PAYLOAD`, `load <= TOP_SIG_CLASS`).
- **Arithmetic safety:** Zero overflow/underflow in `u128` widening, products, subtraction, division, addition, `.max(1)`, `.min(BASE_FEE_MAX)`, `b.saturating_sub(delta as u64)`, and `.clamp(F_FEE, BASE_FEE_MAX)`.
- **Functional specification:** `base_fee_next(b, payload_len, load) as nat == spec_base_fee_next(b as nat, payload_len as nat, load as nat)` and `F_FEE <= ret <= BASE_FEE_MAX`.
- **Lean correspondence status:**
  - `spec_base_fee_next` is a direct review-checked transcription of `Specie.BaseFeeNext.baseFeeNext PP` (`formal/Specie/Machines/BaseFeeNextRelation.lean`), and `lemma_agrees_with_lean_native_eq` proves equivalence to the signed-integer circuit expression `bfE` from `formal/Specie/Block/BaseFeeRows.lean::native_eq` for all `2 <= b` (matching `BaseFeeRows.lean`'s `hb : 2 ≤ b` lower bound).
  - Cross-tool equivalence between the Verus `spec fn` and Lean's `def baseFeeNext` is **reviewed, not machine-checked** (separate provers).
- **Caller scope (honest boundary):** `prover/validity/src/state_machine.rs::base_fee_next` is the Rust differential reference and test/fixture helper (used by conformance vector generation, `specie-fold` synthetic chain builders in `testkit.rs`/`pipeline.rs`, and unit tests). Production base-fee enforcement lives in the C++ node (`RequiredBaseFee`) and the block AIR (`base_fee_next_model.rs` / `block_tx24.rs`, proved in Lean).
- **Trusted dependencies:** Verus + Z3 4.16.0 + `vstd` stdlib specifications for `u64`/`u128` `Ord::max`/`min`/`clamp` and `saturating_sub`, plus `verify.sh`'s byte-exact source binding check. Zero `assume`, `admit`, `external_body`, or `assume_specification` directives (enforced by `--no-cheating` and static audit).

## Technical findings from the pilot

1. **Toolchain split:** Verus requires its own pinned stable toolchain (`1.100.1`), incompatible with the repository's `nightly-2026-10-08` (`specialization` in `plonky2_goldibear`). Running Verus in an isolated verification directory outside `prover/` with a mechanical byte-equality check avoids both toolchain conflict and prover-pin churn.
2. **Const array indexing:** Verus does not evaluate `SIG_CLASSES[SIG_CLASSES.len() - 1]` or `(1 << 32) - 1` inside `verus!{}` const items without hints; the isolated file binds the resolved literals (`TOP_SIG_CLASS = 512`, `BASE_FEE_MAX = 4_294_967_295`), verifies `(1u64 << 32) - 1 == BASE_FEE_MAX` via `bit_vector`, and `verify.sh` checks all 9 constant definitions against `prover/validity/src/state_machine.rs`.
3. **Payload/load tie invariance (discovered by mutation testing):** Flipping `>=` to `>` in the payload-vs-load selector is a **provably equivalent mutant** because `TARGET_PAYLOAD = 65_408 * TARGET_LOAD` cancels identically in integer floor division (`(b * (65_408 * diff)) / (65_408 * 2048) == (b * diff) / 2048`). Proved explicitly in `lemma_payload_load_tie`.
4. **Negative mutation controls (6/6 killed):** `drop_min_step_up`, `drop_min_step_down`, `ceil_instead_of_floor`, `invert_selector`, `weaken_floor_clamp`, and `weaken_ceiling_clamp` all fail `verus --no-cheating`.

## Reproducing

```sh
VERUS=/path/to/verus bash formal/verus/base_fee/verify.sh --with-prod-build
```
