# CBMC Bounded Model Checking for C++ Pure Consensus Math

Isolated, on-demand **CBMC** bounded model-checking proofs over unmodified C++ consensus code.
These proofs check the C++ side only (UB/overflow freedom and conformance to stated protocol
rules). Cross-language C++ <-> Rust equivalence is verified directly against unmodified C++ and
Rust binaries by `node/test/equivalence/diff_consensus/` (including `--exhaustive-nbits` across
all 2^32 `nBits` values, and sampled/fuzzed runs for 64-bit+ functions). Zero changes to
production C++ or Rust.

## Binding & Scope

`verify.sh` enforces SHA-256 digests on all four production C++ source files, `#include`s
`node/consensus/signing_domain.hpp` directly unmodified, and mechanically extracts verbatim
production C++ bodies at runtime from `node/consensus/ledger.hpp`, `node/src/chainstate/pow.cpp`,
and `node/src/bitcoin_shell/arith_uint256.cpp`:

| Harness | Production C++ Source(s) | Entry Points & Proven C++ Properties |
|---|---|---|
| `cbmc_ledger_econ.cpp` | `node/consensus/ledger.hpp` (15 verbatim fns) | 5 proofs (`proof_base_fee_next`, `proof_emission`, `proof_fees_and_release_net`, `proof_vsize_load_capacity`, `proof_realized_fee`): zero UB/overflow/div-by-zero/undefined-shift across full `uint64_t` inputs (and consensus tx/block bounds for `vsize`, `block_load`, `payload_vbytes`, `realized_fee`); target/step/clamp theorems for `base_fee_next`, halving & monotonicity for `emission`, bps/floor/conservation & tight `MIN_LOCK_AMOUNT` threshold for `sec_fee`/`release_fee`/`release_net`, and exact algebraic formulas for `vsize`/`block_load`/`block_capacity_class`/`payload_vbytes` |
| `cbmc_signing_domain.cpp` | `node/consensus/signing_domain.hpp` (direct `#include`) | `proof_signing_domain`: zero UB/OOB/pointer errors, 16-bit lossless `domain_limbs` anti-replay injectivity over all networks & heights, and `fork_id_at_in` activation boundary determinism |
| `cbmc_asert_nbits.cpp` | `node/src/chainstate/pow.cpp`, `node/src/bitcoin_shell/arith_uint256.cpp` | 3 proofs (`proof_asert_exponent_split`, `proof_asert_cubic_factor`, `proof_setcompact_nbits_rule`): zero UB/overflow, exact signed exponent split (`shifts * 65536 + frac == exponent`) over `[-2^60, 2^60]`, overflow-free `cubic_factor` in `[65536, 131072]` with exact endpoints over all `uint16_t`, and C++ `SetCompact`/`GetTargetFromBits` conformance to the stated `nBits` decoding rule over all `uint32_t` (with any accepted `exp > 32` target `>= 2^240 > powLimit`) |

All proofs enable `--bounds-check --pointer-check --signed-overflow-check --unsigned-overflow-check
--div-by-zero-check --undefined-shift-check`, followed by 6 negative mutation controls directly
against the extracted C++ bodies:

1. `base_fee_drop_min_step` (drops `delta = 1` floor on excess step)
2. `base_fee_drop_floor_clamp` (lowers `F_FEE` floor clamp to `1`)
3. `emission_drop_shift_guard` (removes `era >= 64` guard before right-shift)
4. `release_fee_off_by_one_bps` (`2 * sec_fee_bps(height) + 1`)
5. `asert_cubic_drop_rounding_bias` (drops `+ (1ull << 47)` rounding bias)
6. `setcompact_drop_negative_check` (forces `*pfNegative = false`)

Note: CBMC verifies C++ properties against stated rules only; for C++ <-> Rust equivalence see
`node/test/equivalence/diff_consensus/` (`--exhaustive-nbits` for all 2^32 `nBits` values, plus
sampled/fuzzed runs for `base_fee_next`, `sec_fee`, `release_fee`, `realized_fee`, and ASERT;
Rust-side proofs live in `formal/verus/`).

## Measured Verification Run

- **Toolchain:** `cbmc-6.11.0` (x86_64 Linux) with external SAT solver `kissat`
- **Result:** 9/9 proofs verified (`0` failed across 448 distinct instrumented properties: 103 in
  `cbmc_ledger_econ.cpp`, 73 in `cbmc_signing_domain.cpp`, 272 in `cbmc_asert_nbits.cpp`), 6/6
  negative mutation controls killed, total wall time `~47 s`.

## Running (Linux with CBMC)

```bash
CBMC=/path/to/cbmc bash formal/cbmc/verify.sh
```
