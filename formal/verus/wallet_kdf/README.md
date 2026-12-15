# Verus Verified Model: `wallet_kdf.rs` Wallet Domain Separation, HD Path & Bech32m Codec

Isolated, zero-trust (`verus --no-cheating`) **verified model** of `prover/validity/src/wallet_kdf.rs`: wallet/consensus domain-tag separation, HD path anti-aliasing, BIP-350 Bech32m polymod checksum soundness, 48-byte <-> 77-quintet `convertbits` bijection, and full `encode_address` <-> `decode_address` round-trip & injectivity.

## Assurance Tier & Binding Scope

- **Tier: Verified model (NOT byte-exact bound).** Production `wallet_kdf.rs` uses `String`, `KoalaBear`, `Vec::extend`, and loops without Verus invariants. `wallet_kdf_verus.rs` models the Bech32m codec, `hrp_expand`, `bech32_polymod`, `convertbits`, `Word12` canonical check, and HD path guards over byte/array slices with explicit Verus invariants.
- **Link to production:**
  - Enforced file SHA-256 pin + constant/guard anchors in `verify.sh`.
  - Automated differential test `formal/verus/diff_tests/tests/diff_all.rs::diff_13_wallet_kdf` directly exercising `specie_prover::wallet_kdf::{encode_address, decode_address, derive_address_seed}` across 100+ canonical owners, all 3 HRPs (`spc`, `tspc`, `rspc`), uppercase/mixed-case inputs, 1-char corruptions, non-zero trailing pad bits, non-canonical `Word12` limbs, and BIP-350 boundaries.
- **Caller / enforcement scope:** `wallet_kdf.rs` is non-consensus wallet interop code (address & key derivation); bugs here do not break consensus but can burn or strand user funds.
- **Mutant scope:** The 6 negative mutation controls mutate the Verus model and verify specification strength; agreement with production is checked by `diff_13_wallet_kdf`.

## Proved Properties (of the Verified Model)

1. **Wallet & consensus domain-tag separation (`lemma_wallet_domain_tags_disjoint_and_canonical`):** all 7 wallet tags (`DOM_WSK`..`DOM_VLT`) are canonical `< P`, pairwise distinct, and disjoint from all 7 consensus domain tags.
2. **HD path anti-aliasing (`build_hd_path_word`, `lemma_hd_path_injective`):** enforces `account < P`, `address_index < P`, `change <= 1`, proving no two distinct valid HD paths alias modulo `P`.
3. **BIP-350 Bech32m polymod linearity & checksum soundness (`lemma_bip350_checksum_always_verifies`, `lemma_bip350_canonical_kats`):** proves GF(2)-linearity of `polymod_step`, proves that appending the 6-symbol checksum from `polymod(prefix || 0^6) ^ BECH32M_CONST` ALWAYS verifies to `BECH32M_CONST` for every 5-bit prefix, and proves both BIP-350 empty-payload KATs (`"a1lqfn3a"`, `"?1v759aa"`).
4. **48-byte <-> 77-quintet `convertbits` bijection (`convertbits_8to5_48`, `convertbits_5to8_77`):** proves 8->5 with `pad=true` always succeeds on 48-byte owners (discharging `.expect("8->5 with pad never fails")` at `wallet_kdf.rs:268`), proves strict rejection of non-zero trailing pad bits (`(data[76] & 1) != 0`), and proves exact two-sided inverse over all $2^{384}$ payloads.
5. **Full address round-trip & injectivity (`encode_address`, `decode_address`, `lemma_encode_address_injective`, `exec_address_roundtrip`):** decoding any encoded address recovers the exact `(hrp, owner)` and distinct `(hrp, owner)` pairs never share an address string.

## Running

```bash
VERUS=/path/to/verus bash formal/verus/wallet_kdf/verify.sh
cargo test --locked --manifest-path formal/verus/diff_tests/Cargo.toml diff_13_wallet_kdf
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pin: `wallet_kdf.rs`: `60f7dae998ed0df233e3b1d8002fb233a9ae1f962bde89aa21c34417e0d252bb`
- Result: `92 verified, 0 errors` (`~7.4 s`), `6/6` model mutants killed, `0` trusted directives.
