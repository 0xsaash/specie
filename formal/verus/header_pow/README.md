# Verus Verification: `header.rs` Codec, `pow_words`, and `nBits` / PoW Target

Isolated, zero-trust (`verus --no-cheating`) verification of `prover/validity/src/header.rs`.

## Assurance Tier & Binding Scope

- **Byte-exact whole-body bound (1 function):** `target_from_nbits` (in `header.rs`), mechanically verified for verbatim body equality by `verify.sh` with zero preconditions (`requires true` across all `u32`).
- **Verified models:** 292-byte `Header::{serialize, deserialize}`, 99-limb `pow_words` layout & canonicality check, `nbits_from_target`, and `meets_target` are rewritten with explicit loop invariants and checked against production via enforced file SHA-256 pin and `formal/verus/diff_tests/tests/diff_all.rs::diff_07_header_pow`.
- **Caller / enforcement scope:** `prover/validity/src/header.rs` is the Rust reference implementation used by the prover/fold and conformance KATs; consensus PoW verification also runs in the C++ node and work/canonicity circuits.
- **Noted static boundary:** `nbits_from_target` produces `exp = 33` when `target[0] >= 0x80` (above any network's `MAX_TARGET`), which `target_from_nbits` rejects as `None`.

## Proved Properties

1. **`target_from_nbits` (byte-exact):** panic-free for all `u32`, rejects sign-bit (`0x0080_0000`) and `exp > 32`, exact big-endian byte placement.
2. **292-byte header bijection & `pow_words` (verified model):** disjoint field layout `0..292`, lossless round-trip and injectivity, `POW_LIMBS == 99`, canonical KoalaBear limbs `< P`, and zero-padding `99..108`.
3. **`nbits_from_target` & `meets_target` (verified model):** round-trip for canonical targets with `target[0] < 0x80`, exact 256-bit byte-reversed comparison.

## Running

```bash
VERUS=/path/to/verus bash formal/verus/header_pow/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_07_header_pow
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pin: `header.rs`: `506c33ef897aa5141c49adb31936c6c4dc2edb61e02b33f7cfd5c4648094d4a4`
- Result: `86 verified, 0 errors` (`~1.89 s`), `6/6` mutants killed (`2` on byte-exact `target_from_nbits`, `4` on verified model functions), `0` trusted directives.
