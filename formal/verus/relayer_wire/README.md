# Verus Verified Model: `relayer/src/wire.rs` (`RELBATCH` Codec)

Isolated, zero-trust (`verus --no-cheating`) **verified model** of `relayer/src/wire.rs` (`encode_unplaced`, `Word12` canonicality, and `RELBATCH` wire framing).

## Assurance Tier & Binding Scope

- **Tier: Verified model (NOT byte-exact bound).** Production `relayer/src/wire.rs` uses `Word12` (`[KoalaBear; 12]`), `Vec::extend_from_slice`, `hex`, and `Sha256`. `relayer_wire_verus.rs` models the wire encoder/decoder over `[u32; 12]` and `Vec<u8>` with explicit Verus loop invariants.
- **Link to production:**
  - Enforced file SHA-256 pin + formula anchors in `verify.sh` (fails on any edit to `relayer/src/wire.rs`).
  - Automated differential test `formal/verus/diff_tests/tests/diff_all.rs::diff_01_relayer_wire` against live `specie_relayer::wire::encode_unplaced`, `compute_batch_id`, `word_to_hex`, and `hex_to_word`.
- **Caller / enforcement scope:** `relayer/src/wire.rs` is live production code for the `specie-relayer` daemon.
- **Noted static boundary:** Production `encode_unplaced` in `relayer/src/wire.rs` computes `total = 4 + items.len() * 152 + 4 + proof.len() + 4 + vk.len() + 5 * WORD_BYTES` without `checked_add` (safe for realistic byte slices on 64-bit, while the Verus model checks bounded `proof.len()` / `vk.len()`).
- **Mutant scope:** The 4 negative mutation controls mutate the Verus model and verify specification strength; agreement with production is checked by `diff_01_relayer_wire`.

## Proved Properties (of the Verified Model)

1. **48-byte LE `Word12` canonicality:** exact bijection between canonical `[u32; 12]` (`< P = 0x7F00_0001`) and 48-byte LE slices.
2. **Framing & caps:** `1 <= items.len() <= 32`, `out.len() == total <= MAX_RELEASE_BATCH_WIRE_BYTES (2_364_412)`, strict trailing-byte rejection.
3. **Round-trip & wire injectivity:** lossless decode-encode round-trip and injectivity (no batch-id aliasing across distinct unplaced batches).

## Running

```bash
VERUS=/path/to/verus bash formal/verus/relayer_wire/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_01_relayer_wire
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pin: `relayer/src/wire.rs`: `efdb4155c43377cd7c8040fb96e698cae93e7d5ac57d5c109704677c53ca1d7a`
- Result: `45 verified, 0 errors` (`~3.0 s`), `4/4` model mutants killed, `0` trusted directives.
