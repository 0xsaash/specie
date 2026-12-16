# Verus Verified Model: `tx_wire.rs` Transaction & Block-Tail Wire Codecs

Isolated, zero-trust (`verus --no-cheating`) **verified model** of `prover/validity/src/tx_wire.rs` (`Cur`, `parse_matured`, `parse_releases`, `parse_release_witnesses`, and `parse_tx` / `deserialize` for v1/v2/v3).

## Assurance Tier & Binding Scope

- **Tier: Verified model (NOT byte-exact bound).** Production `tx_wire.rs` uses `Word12` (`[KoalaBear; 12]`), `Vec::extend_from_slice`, `try_into().unwrap()`, and loops without Verus invariants. `tx_wire_verus.rs` models the cursor and all four parsers over `[u32; 12]` and `Vec<u8>`.
- **Link to production:**
  - Enforced file SHA-256 pins + parser-guard anchors in `verify.sh` across all 5 referenced production files.
  - Automated differential test `formal/verus/diff_tests/tests/diff_all.rs::diff_03_tx_wire` cross-checking v1/v2/v3 `try_serialize`/`deserialize`, trailing bytes, truncation, bad versions, non-canonical limbs, and out-of-range indices directly against `specie_prover::tx_wire`.
- **Caller / enforcement scope:** `tx_wire.rs` is the Rust transaction wire codec used by the prover, conformance KATs, and tests (consensus wire parsing also runs in the C++ node).
- **Noted static boundaries:**
  - `Cur::take` in `tx_wire.rs` computes `self.i + n > self.b.len()` without `checked_add` (safe on 64-bit for `u32` lengths; would wrap on 32-bit `usize` for `sig_len = u32::MAX`). The Verus model uses `n > self.b.len() - self.i`.
  - `WireTx::try_serialize` in `tx_wire.rs` omits checking `outputs.len() == 1` for v3 (`BRIDGE_REGISTER`), whereas `parse_tx` in `tx_wire.rs` enforces `n_out == 1`.
- **Mutant scope:** The 7 negative mutation controls mutate the Verus model and verify specification strength; agreement with production is checked by `diff_03_tx_wire`.

## Proved Properties (of the Verified Model)

1. **Panic-freedom & canonical bounds** for `Cur`, `parse_matured`, `parse_releases`, `parse_release_witnesses`, and `parse_tx` (v1/v2/v3).
2. **Strict rejection:** invalid versions, over-cap counts, non-canonical field limbs (`>= P`), out-of-range slot indices (`>= 2^30`), `net > A_MAX - F_FEE`, over-cap proof/VK lengths, truncation, and trailing bytes.
3. **Decode-reencode identity & wire injectivity** across canonical v1/v2/v3 transactions.

## Running

```bash
VERUS=/path/to/verus bash formal/verus/tx_wire/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_03_tx_wire
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pins:
  - `tx_wire.rs`: `9bf3a072b5fc1ab62abb1b8893419e09040e639c83730219307f50ed9261069d`
  - `state_machine.rs`: `afa64d4ca290792152ec904073d3b1eecf464177540116a127d2278b7786faea`
  - `hash.rs`: `e2bb1b786857147c990d1032553baf8fb15061e7171b32a01dfc4b6be988c871`
  - `indexed_tree_w24.rs`: `312d009d980a0d6fb739921e95a5fb812ba93f25cdb3aeb5e6d73f691043d26c`
  - `registry_w24.rs`: `4aa08d1637eaf5366b0aba3ef1f133a219de3470e592eabf8a1de43f980ca41d`
- Result: `114 verified, 0 errors` (`~6.4 s`), `7/7` model mutants killed, `0` trusted directives.
