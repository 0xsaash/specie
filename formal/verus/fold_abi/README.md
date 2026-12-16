# Verus Verified Model: `specie-fold` C-ABI Envelope, Release Buffer & PI Layout

Isolated, zero-trust (`verus --no-cheating`) **verified model** of the C-ABI framing and public-input offset layout in `prover/fold/specie-fold/src/{encoding.rs, canonicity.rs, abi.rs}` and `prover/validity/src/history_w24.rs`.

## Assurance Tier & Binding Scope

- **Tier: Verified model (NOT byte-exact bound).** Production code uses `plonky2::ProofWithPublicInputs`, `std::panic::catch_unwind`, `KoalaBear`, and raw FFI pointers (`*const u8`). `fold_abi_verus.rs` models the envelope header precedence, 5-word parameter canonicality, release-buffer record stride, and public-input offset disjointness over safe slices.
- **Link to production:**
  - Enforced file SHA-256 pins + layout/guard anchors in `verify.sh` across all 4 production files.
  - Automated differential test `formal/verus/diff_tests/tests/diff_all.rs::diff_02_fold_abi` verifying exact production constants (`AGG_MAGIC`, `AGG_VERSION`, `MAX_AGG_SIZE`, `NET_OFF_CLASSED`, `HIST_OFF_CLASSED`, `HIST_PEAKS`) and C-ABI fail-closed null-input rejection (`specie_verify_aggregate`).
- **Caller / enforcement scope:** `specie-fold/src/{encoding, canonicity, abi}.rs` is live production code linked by the C++ node.
- **Noted static boundaries:**
  - `verify_aggregate_impl` in `abi.rs` checks `vk.common.num_public_inputs` (which `vk.verify()` binds to `proof.public_inputs.len()`) before indexing `pis`.
  - `verify_history_receipt_against_pis` in `abi.rs` computes `hist_off + 12 + 12 * HIST_PEAKS` without `checked_add` on the `pub fn` argument `hist_off` (callers pass `HIST_OFF_CLASSED = 151`).
- **Mutant scope:** The 5 negative mutation controls mutate the Verus model and verify specification strength; production constants and C-ABI fail-closed behavior are checked by `diff_02_fold_abi`.

## Proved Properties (of the Verified Model)

1. **`SAGG` envelope precedence:** `TooLarge (> 524_288)` -> `BadMagic` -> `BadVersion (!= 1)` -> body decode.
2. **5-word param canonicality & release-buffer stride:** `REC_LEN = 156`, `1 <= n_rel <= 32`, exact buffer length `4 + n_rel * REC_LEN`.
3. **Disjoint 8-field aggregate PI layout & history-receipt bounds:** no overlapping PI windows, `HIST_OFF_CLASSED + 12 + 12 * 24 = 451`.

## Running

```bash
VERUS=/path/to/verus bash formal/verus/fold_abi/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_02_fold_abi
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pins:
  - `encoding.rs`: `62ce393b1ad7d81fae9a1aef8fb10b53bdc3d31329d1ed10e12ce778bd8488a5`
  - `canonicity.rs`: `29368fe71bbb6906f370ee5a7ef186d9f9c1f5cca65d852491044faf6c6873e5`
  - `history_w24.rs`: `f55ca3a6224cc8fe89353e2d31ec13ef857b3526e68e5f57995d028553628143`
  - `abi.rs`: `aad5de6119b6f49e843dd8f8051689c06da86266204f79a20f8ab7e309235ba9`
- Result: `35 verified, 0 errors` (`~0.63 s`), `5/5` model mutants killed, `0` trusted directives.
