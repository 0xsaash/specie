# Vendored: plonky2_goldibear (the GoldiBear recursion substrate)

**Provenance:** `telosnetwork/plonky2_goldibear` at the commit recorded in `prover/fold/vendor/FORK_COMMIT`,
with the KoalaBear port already applied: `RichField` for KoalaBear, `Poseidon2KoalaBearHash` and its gates,
`standard_recursion_config_kb` (its current parameters are the `SPECIE_*` profile constants in
`plonky2/src/plonk/circuit_data.rs`), the NHO=8 cyclic-recursion fixes in `recursion/`, and the gate
serializer. The tree was also imported with an injected consensus-gate test suite (the generic in-circuit
uni-stark verifier with forged-proof negatives, the cyclic canonicity folds, the in-step header-PoW gadgets and
the 1000-tx production lanes). The fold uses the shared `prover/validity/vendor/p3-uni-stark` crate. Local delta against the upstream clone: `plonky2/Cargo.toml`'s `specie-prover` path
made relative.

The sources are committed in-tree because the aggregate proof is a consensus artifact; this tree is the single
source of truth for the plonky2 fork.

**Gate:** the consensus-gate test suite has moved out of this tree into the `specie-fold` crate
(`prover/fold/specie-fold`, `prover/fold/specie-fold/tests/consensus_gate.rs`); run it with
`cd prover/fold && cargo test --release -p specie-fold --test consensus_gate -- --test-threads=2`.
This vendored tree carries the plonky2 fork itself, consumed by `specie-fold` as a path dependency.

Every subsequent local edit is recorded in [`PLONKY2-MODIFICATIONS.md`](./PLONKY2-MODIFICATIONS.md); the
divergence from upstream as a whole is summarized in [`PATCHES.md`](./PATCHES.md).
