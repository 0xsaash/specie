# Evidence: the width-16 Poseidon2 matrix and degree-8 extension constants are correct today

Static only; plain Python, no target code executed. These scripts check the values first-principles,
which no in-tree test does.

- `w16_internal_diagonal.py`: the 16 `INTERNAL_DIAG` entries copied from
  `prover/validity/tests/poseidon2_dep_independent.rs` (same values as
  `prover/validity/src/poseidon2.rs` and `plonky2/src/hash/poseidon2_koalabear.rs`). It checks that they
  equal the documented list `[-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/2^8, 1/8, 1/2^24, -1/2^8, -1/8, -1/16,
  -1/2^24]`, that the entries are distinct and nonzero, that `M_I = J + Diag(V)` is invertible, and that a
  Krylov sequence has rank 16 (minimal polynomial of degree 16).
- `ext8_constants.py`: checks that `W = 3` is a non-residue (so `x^8 - 3` is irreducible), that
  `DTH_ROOT = 3^((p-1)/8)`, and that the three `TWO_ADIC_EXTENSION_GENERATORS` have orders 2^25, 2^26, 2^27.

Run: `python3 -I w16_internal_diagonal.py; python3 -I ext8_constants.py`. Output is in `output.txt`;
every check passes.

The issue is that no gate would catch a shared error in these tables. The fault-injection test that
would confirm this: change one `INT` round constant (or one `INTERNAL_DIAG` entry) identically in
`prover/validity/src/poseidon2.rs` and `plonky2/src/hash/poseidon2_koalabear.rs`, then regenerate the
truth JSON with `dump_constants` and the C++ header with `gen_constants.py`. Every w16 test should
still pass: `check-hash`, `check-constants-fresh`, `perm_diff`, `consensus_gate`,
`poseidon2_dep_independent`. Contrast the width-24 hash, where `w24_reproduces_upstream_plonky3_kat`
and `check_poseidon2_w24_profile.py` would fail.
