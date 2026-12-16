# Verus Verified Model: `history_w24.rs` 24-Peak MMR Frontier

Isolated, zero-trust (`verus --no-cheating`) **verified model** of `prover/validity/src/history_w24.rs::Frontier` (`from_authenticated`, `append`, `covering_peak`, `verify_leaf_at`).

## Assurance Tier & Binding Scope

- **Tier: Verified model (NOT byte-exact bound).** Production `history_w24.rs` uses Poseidon2 (`Consts24`, `Word12`) and `for` loops without Verus invariants. `history_mmr_verus.rs` models the 24-peak MMR frontier over `[u32; 12]` with an abstract non-commutative `node` hash combiner.
- **Link to production:**
  - Enforced file SHA-256 pin + frontier-logic anchors in `verify.sh`.
  - Automated differential test `formal/verus/diff_tests/tests/diff_all.rs::diff_05_history_mmr` exercising real `Frontier::append`, occupancy invariant, `covering_peak` aligned partition, and `OutOfRange` rejects with real Poseidon2 `Consts24` across 128 sequential appends.
- **Caller / enforcement scope:** `history_w24.rs` is the normative Rust MMR reference cross-checked against the fold's in-circuit history gadget and KATs.
- **Mutant scope:** The 6 negative mutation controls mutate the Verus model and verify specification strength; agreement with production is checked by `diff_05_history_mmr`.

## Proved Properties (of the Verified Model)

1. **Exhaustive `2^24`-state `debug_assert!(!carry)` discharge:** for every `count <= HIST_MAX_HEIGHT = 2^24 - 2`, `append` terminates with `carry == false`.
2. **Occupancy invariant:** slot `i` is `ZERO12` whenever bit `i` of `count` is `0`.
3. **`covering_peak` totality & aligned partition:** every `h < count` maps to a unique occupied peak `k` covering `[start, start + 2^k)` with `start % 2^k == 0`.
4. **`verify_leaf_at` panic-freedom & direction-bit equivalence** with `prove`.

## Running

```bash
VERUS=/path/to/verus bash formal/verus/history_mmr/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_05_history_mmr
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pin: `history_w24.rs`: `f55ca3a6224cc8fe89353e2d31ec13ef857b3526e68e5f57995d028553628143`
- Result: `35 verified, 0 errors` (`~0.8 s`), `6/6` model mutants killed, `0` trusted directives.
