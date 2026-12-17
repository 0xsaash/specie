# Verus Verification: `specie-fold/src/screen.rs` Batch Release Accept Gate

Isolated, zero-trust (`verus --no-cheating`) verification covering `prover/fold/specie-fold/src/screen.rs` (live Rust production path for fold and C-ABI release screening) and its release-amount helpers from `prover/validity/src/state_machine.rs`.

## Assurance Tier & Binding Scope

- **Byte-exact whole-body bound (6 functions):** `ReleaseScreenVerdict::code`, `ReleaseScreenVerdict::from_code` (in `screen.rs`), plus `sec_fee_bps`, `release_fee_bps`, `release_fee`, and `check_release_amount` (in `state_machine.rs`). `verify.sh` checks verbatim whole-body equality and enforces stored SHA-256 pins on all 5 referenced source files.
- **Verified model (batch gate control flow):** `accept_batch_release_{inner, self_cert, stateless}` abstract over `CommonCircuitData`, `KoalaBear`, `chain_id_12`, proof deserialization, and `verify_batch_burn_wrap` as explicit inputs (`chain_id_hash`, `proof_deserialized`, `wrap_result`). Checked against production via enforced file SHA-256 pins and `formal/verus/diff_tests/tests/diff_all.rs::diff_04_fold_screen`.
- **Explicit preconditions:** `height / HALVING_INTERVAL <= usize::MAX as u64` (vacuous for all `u64` on 64-bit targets). Cryptographic soundness of `chain_id_12` and `verify_batch_burn_wrap` is out of Verus scope (assumed as modeled oracle inputs).

## Proved Properties

1. **Verdict bijection (`code` <-> `from_code`, byte-exact):** exact bijection between the 10 variants and `0u8..=9u8`, rejecting `>= 10`, with `code == 0 <==> Foldable`.
2. **Release amount partition (`check_release_amount`, byte-exact):** exact overflow-free partition into `AmountRange`, `AmountLimitExceeded`, `BelowFloor`, and `Ok((fee, net))`.
3. **Batch accept gate (verified model):** fail-closed `Foldable` iff theorem, DoS-bound pre-crypto rejection (cheap checks including `BelowFloor` return before proof deserialization or wrap verification), and non-emission of reserved verdicts (`Unregistered`, `StateRejected`).

## Running

```bash
VERUS=/path/to/verus bash formal/verus/fold_screen/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_04_fold_screen
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pins:
  - `screen.rs`: `4ab25e9e460c1f7ccc8660e67fd18a6125e27d34cd5e4d38432e132fad091b30`
  - `state_machine.rs`: `afa64d4ca290792152ec904073d3b1eecf464177540116a127d2278b7786faea`
  - `bridge_verify.rs`: `574f7f43d96bdf2ad52a4f2c2b37284cb72a1af406f39cfff73f0175f52d2cd7`
  - `tx_wire.rs`: `16a887256a736c9e5ef9b50fcef95a248eece262e4a435123cd623c56d8ff651`
  - `registry_w24.rs`: `8af676e04448597e21f0bda33832b06d62e0eb34c7cbc0f7927197d8180c9521`
- Result: `35 verified, 0 errors` (`~0.66 s`), `6/6` mutants killed (`1` on byte-exact `from_code`, `5` on verified model gate), `0` trusted directives.
