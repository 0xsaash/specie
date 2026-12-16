# Verus Verified Model: WOTS+ Anti-Forgery Checksum & 7,192-Byte XMSS Codec

Isolated, zero-trust (`verus --no-cheating`) **verified model** of Specie's post-quantum signature encoding across `prover/validity/src/{digest_w24.rs, wots_w24.rs, xmss_w24.rs, sig.rs, xmss_sig.rs}`.

## Assurance Tier & Binding Scope

- **Tier: Verified model (NOT byte-exact bound).** Production files use `KoalaBear`, `Vec`, `try_into()`, and loops without Verus invariants. `xmss_wots_verus.rs` models the 133-digit base-4 WOTS+ checksum encoding and the 7,192-byte XMSS wire codec over fixed `[u32; ...]` and `[u8; 7192]` arrays.
- **Link to production:**
  - Enforced file SHA-256 pins + constant/guard anchors in `verify.sh` across all 5 production files.
  - Automated differential test `formal/verus/diff_tests/tests/diff_all.rs::diff_09_xmss_wots` checking WOTS+ checksum incomparability across 200 distinct message pairs via real `digest_w24::message_digits` and 7,192-byte round-trip / strict rejection via real `xmss_sig::{serialize, deserialize}`.
- **Caller / enforcement scope:** Rust signature codec used by wallet, prover, and tests; consensus signature verification runs in both the C++ node and the WOTS/XMSS AIR circuits.
- **Mutant scope:** The 6 negative mutation controls mutate the Verus model and verify specification strength; agreement with production is checked by `diff_09_xmss_wots`.

## Proved Properties (of the Verified Model)

1. **WOTS+ anti-forgery checksum incomparability theorem:** for any two distinct 16-limb messages `m1 != m2`, there exists a chain index `i in 0..133` with `digits(m2)[i] < digits(m1)[i]` (so no adversary can forge a signature on `m2` by advancing hash chains from a signature on `m1`).
2. **7,192-byte XMSS wire bijection & injectivity:** exact length `7,192`, `leaf_index < 2^16` (no mod-`2^16` aliasing), canonical KoalaBear limbs `< P` across all 4 sections (`sigma`, `wots.kp`, `auth`, `kp_tree`), and lossless round-trip.

## Running

```bash
VERUS=/path/to/verus bash formal/verus/xmss_wots/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_09_xmss_wots
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pins:
  - `digest_w24.rs`: `242c05d378abcd7398f9ff9ffd41388ae9358d551f2e8c5b442c9de1d039cb0d`
  - `wots_w24.rs`: `e8b9582f5674405f2719b8cff9cf6279a0877cdae064b00396630e5332c391d7`
  - `xmss_w24.rs`: `77ddfe7854e8beeee4c6e9de9f5bb0cf9f6074c515fd340868cfb95e44b80bc2`
  - `sig.rs`: `0d84ed228f7de4207eb99ff7cfdfd62c55e1d823273c2830f59fb96114859544`
  - `xmss_sig.rs`: `e7db2b9507306ea0bb570005dd50236e88bbac4ef07dd33eda84d7f023a1974d`
- Result: `60 verified, 0 errors` (`~0.9 s`), `6/6` model mutants killed, `0` trusted directives.
