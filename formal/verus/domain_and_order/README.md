# Verus Verification: Signing Domains, Genesis Pins, `Word12` Order & Maturity Ring

Isolated, zero-trust (`verus --no-cheating`) verification covering `prover/validity/src/{signing_domain.rs, nullifier_w24.rs, ring_w24.rs}` and `prover/fold/specie-fold/src/network_pins.rs`.

## Assurance Tier & Binding Scope

- **Byte-exact whole-body bound (5 functions):** `Network::{fork_schedule, fork_id_at, domain_limbs}` (in `signing_domain.rs`) and `CoinbaseRing::{slots, slot_of}` (in `ring_w24.rs`), mechanically verified for verbatim body equality by `verify.sh`.
- **Verified models:** `Network::from_id`, `fork_id_at_in`, genesis pin table validation & resolution (`network_pins.rs`), `word_lt_12` strict total order & low-leaf non-membership soundness (`nullifier_w24.rs`), and full `1..=32` maturity-window collision freedom (`ring_w24.rs`). Checked against production via enforced file SHA-256 pins and `formal/verus/diff_tests/tests/diff_all.rs::diff_10_domain_and_order`.
- **Caller / enforcement scope:** `network_pins.rs` is live fold-crate code; `signing_domain.rs`, `nullifier_w24.rs`, and `ring_w24.rs` are Rust references cross-checked against the AIR circuits and C++ node.
- **Explicit preconditions:** Byte-exact `CoinbaseRing::{slots, slot_of}` require `1 <= self.depth <= 31` for target-width-portable `1usize << depth` under `--no-cheating` (the companion `ring_slot_of` model proves `1..=32` on 64-bit `u64`).

## Proved Properties

1. **Signing domain separation:** `Network::from_id` bijection over `{1, 2, 3}`, `domain_limbs` injectivity (distinct `(network_id, fork_id)` pairs never collide), deterministic `fork_id_at_in`.
2. **Genesis network pins (verified model):** well-formedness rejects duplicate networks, missing networks, or shared genesis IDs -> `resolve_network_of_genesis` is injective and fail-closed.
3. **`Word12` ordering (verified model):** `word_lt_12` is a strict total order with `ZERO12` minimal; low-leaf interval exclusion proves key absence.
4. **Coinbase maturity ring:** `slot_of` in-bounds, `2^depth`-periodic, and collision-free across every window of `< 2^depth` consecutive blocks.

## Running

```bash
VERUS=/path/to/verus bash formal/verus/domain_and_order/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_10_domain_and_order
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pins:
  - `signing_domain.rs`: `ff2fbef3c93e561e1df1f5fb9716b64e2700c291c6898c64f6cbb79082c27059`
  - `network_pins.rs`: `96d3536106b073ac6df1d2a8eccc4179364e9c317afe9ea55a2229c5e219d403`
  - `nullifier_w24.rs`: `eb2946e4729eba33af3401020db212bfbba1bc83df26a723662709e085f5e735`
  - `ring_w24.rs`: `d2bd4eecbde9adc882d6140349f61950e755696e1074ced81d96c1134c26e82a`
- Result: `47 verified, 0 errors` (`~0.70 s`), `6/6` mutants killed (`1` on byte-exact `slot_of`, `5` on verified model functions), `0` trusted directives.
