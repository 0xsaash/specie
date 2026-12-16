# Verus Verification: `difficulty.rs` ASERT Difficulty Adjustment

Isolated, zero-trust (`verus --no-cheating`) verification of `prover/validity/src/difficulty.rs`.

## Assurance Tier & Binding Scope

- **Byte-exact whole-body bound (self-contained, 1 function):** `cubic_factor` (in `difficulty.rs`), mechanically verified for verbatim body equality by `verify.sh`.
- **Bound body over modeled helpers (1 function):** `asert_target` (in `difficulty.rs`) matches `difficulty.rs` verbatim, but calls the modeled `U256`/`U512` limb-loop helpers (`from_be_bytes`, `to_be_bytes`, `widen`, `narrow`, `mul_u32`, `shl`, `shr`, `gt`, `is_zero`) below rather than their unmodified production bodies; therefore its proven behavior depends on those helper models.
- **Verified models:** `U256` and `U512` limb-loop methods (`from_be_bytes`, `to_be_bytes`, `widen`, `narrow`, `mul_u32`, `shl`, `shr`, `gt`, `is_zero`) are modeled with explicit Verus loop invariants and checked against production via enforced file SHA-256 pin and `formal/verus/diff_tests/tests/diff_all.rs::diff_08_difficulty_asert`.
- **Caller / enforcement scope:** `prover/validity/src/difficulty.rs` is the Rust reference implementation cross-checked against the C++ node's `CalculateASERT` via `conformance/difficulty_kats.json`.
- **Explicit preconditions (not enforced inside `difficulty.rs::asert_target`):**
  - `!u256_is_zero(max_target)` (network `MAX_TARGET` is non-zero),
  - `anchor_height <= 1_000_000_000`, `height <= 1_000_000_000`, and `|parent_time - anchor_time| <= 1_000_000_000_000` (over 31,000 years; prevents `dt * 65536` from overflowing `i64`).
  - Note: `U256::{shl, shr}` do not clamp `shift` (unlike `U512::{shl, shr}` which clamp `.min(512)`), and are not called by `asert_target`.

## Proved Properties

1. **`cubic_factor` (byte-exact):** zero `u64` overflow across `0 <= frac < 65536`, exact Q16 polynomial value in `[65536, 131072]` (discharging `debug_assert!(factor <= u32::MAX as u64)`), and monotonicity.
2. **Signed exponent split:** for every `exponent: i64`, `0 <= (exponent & 0xffff) < 65536` (discharging `debug_assert!(frac < 65536)`) and exact floor decomposition `(exponent >> 16) * 65536 + (exponent & 0xffff) == exponent`.
3. **`asert_target` (verbatim body over modeled `U256`/`U512` helpers):** panic-free under the height/time bounds above, overflow-saturating on positive shifts, and always clamped strictly to `[1, max_target]`.

## Running

```bash
VERUS=/path/to/verus bash formal/verus/difficulty_asert/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_08_difficulty_asert
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pin: `difficulty.rs`: `a8490974b867810b5c6bc453ecb66d605677585f2e538f4deb5c395b3aabe1bf`
- Result: `66 verified, 0 errors` (`~0.97 s`), `6/6` mutants killed (`1` on byte-exact `cubic_factor`, `2` on bound `asert_target` over model helpers, `3` on verified `U256`/`U512` models), `0` trusted directives.
