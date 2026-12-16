# Verus Verification: `state_machine.rs` Economic, Fee & Capacity Rules

Isolated, zero-trust (`verus --no-cheating`) verification of `prover/validity/src/state_machine.rs` and `prover/validity/src/hash.rs::A_MAX`.

## Assurance Tier & Binding Scope

- **Byte-exact whole-body bound (12 functions):** `verify.sh` mechanically extracts the full executable bodies of `emission`, `block_segment_count`, `block_capacity_segs`, `block_capacity_load`, `sec_fee_bps`, `sec_fee`, `release_fee_bps`, `release_fee`, `check_release_amount`, `v2_lock_change_floor_ok`, `vsize`, and `realized_fee` from `prover/validity/src/state_machine.rs` and requires verbatim equality.
- **Verified models (2 iterator-based functions):** `coinbase_outputs_valid` and `block_capacity_class` use Rust iterator closures (`.iter().any(...)`, `.iter().find(...)`) and are modeled with loops/branches, checked against production by enforced file SHA-256 pins and `formal/verus/diff_tests/tests/diff_all.rs::diff_06_state_machine_econ`.
- **Caller / enforcement scope:** `prover/validity/src/state_machine.rs` is the Rust differential reference and test oracle; consensus enforcement in the deployed system lives in the C++ node and Plonky3/Plonky2 AIR circuits.
- **Explicit preconditions:**
  - `sec_fee_bps`, `sec_fee`, `release_fee_bps`, `release_fee`, `check_release_amount`: `height / HALVING_INTERVAL <= usize::MAX as u64` (vacuous for all `u64` on 64-bit targets; required under `--no-cheating` because Verus checks target-width portability for `as usize`).
  - `vsize`: `n_in <= 32, n_out <= 32`; `realized_fee`: `b <= A_MAX, vsize <= 1_000_000`; `block_segment_count` / `block_capacity_segs` / `block_capacity_load`: sum of counts fits in `u64` (callers enforce consensus caps).

## Proved Properties

1. **Emission & 21M supply cap:** `emission(height) <= EMISSION_INITIAL`, monotone non-increasing, zero iff `era >= 26`, exact 26-era cumulative sum `20_999_997_480_000 <= 21_000_000_000_000`.
2. **Security & release fees:** `sec_fee_bps` in `4..=20` bps, `release_fee_bps = 2 * sec_fee_bps`, dual monotonicity in `(height, sum_in)`, `release_fee >= F_FEE`.
3. **Tight `MIN_LOCK_AMOUNT` threshold:** `check_release_amount` succeeds for every `height` on `MIN_LOCK_AMOUNT (21_084) ..= MAX_RELEASE_AMOUNT (1_000_000_000)` and fails with `BelowFloor` at `21_083` at terminal rate (`era >= 11`).
4. **Coinbase validation, `vsize`, `realized_fee`, and capacity classes:** `vsize(1, 1, 2) == VSIZE_REF (7527)`, `realized_fee(b, VSIZE_REF) == b`, overflow-free `coinbase_outputs_valid`, exact smallest-class selection in `{128, 256, 512}`.

## Running

```bash
VERUS=/path/to/verus bash formal/verus/state_machine_econ/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_06_state_machine_econ
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pins:
  - `state_machine.rs`: `afa64d4ca290792152ec904073d3b1eecf464177540116a127d2278b7786faea`
  - `hash.rs`: `e2bb1b786857147c990d1032553baf8fb15061e7171b32a01dfc4b6be988c871`
- Result: `48 verified, 0 errors` (`~1.34 s`), `6/6` mutants killed (`4` on byte-exact bound bodies/constants, `2` on verified model functions), `0` trusted directives.
