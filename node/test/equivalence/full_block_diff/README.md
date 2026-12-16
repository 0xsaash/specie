# Full-Block C++ <-> Rust/AIR Consensus Differential Harness

Test-only full-block differential harness and libFuzzer target linking unmodified C++ node block
validation and transition code (`node/consensus/{ledger,indexed_ledger,exec_root}.hpp`,
`node/src/tx/transaction.cpp`, `node/src/chainstate/block_transition.cpp`) directly against
unmodified Rust `specie-prover`. Zero edits to `prover/` or `ci/prover_pin.manifest`.

## Covered Full-Block Seams

1. **Placed-block lifecycle & rollback (`indexed_ledger.hpp` <-> `indexed_tree_w24`):**
   `ledger_assign_placement`, `ledger_apply_block_placed`, and `ledger_revert_placed` vs Rust
   `assign_placement`, `apply_block_placed`, and `revert_block_placed` — checking exact slot
   assignments, exact reject codes (`CommitmentIsEmpty`, `InputNotInState`, `IndexOutOfRange`,
   `InputSlotMismatch`, `InputSlotConsumed`, `OutputSlotOccupied`), post-apply root & allocator
   state, atomic rollback on reject, and exact post-revert state.
2. **Full `BlockBody` / bridge-in wire + `executionRoot` & `bridgeOpDigest` (`block_transition.cpp`
   <-> `tx_wire`, `exec_root_w24`, `air::block_tx24::bridge_op_digest_of_slots`):**
   Round-trips full blocks carrying coinbases, matured slots, mixed v1/v2/v3 transactions, and
   gross releases + batch witnesses across both ramp (`height <= AGG_LAG`) and post-ramp heights,
   plus bit-flipped/truncated/trailing-byte bridge-in suffix fuzzing, verifying bit-for-bit
   equality on `executionRoot`, `bridgeOpDigest`, canonical bridge-in re-encoding, and
   `payload_vbytes`.
3. **Full `validate_block` rule matrix (`ledger.hpp` <-> `state_machine`):**
   Cross-checks valid blocks (including same-block v3 register + v2 lock) and targeted fault cases
   (`CoinbaseWrongEmission`, `CoinbaseBadSalt`, `BridgeTxNotLast`, `ExpiredTx`, `BelowFloor` on v2
   change, `BridgeLockUnregisteredChain`) against Rust `state_machine`.
4. **In-circuit AIR base-fee model (`ledger.hpp::base_fee_next` <-> `air::base_fee_next_model`):**
   Runs the STARK prover's `base_fee_next_model::{witness, check}` constraint model against C++
   `base_fee_next` across boundary and randomized/fuzzed `(b, payload_len, load)` tuples.

## Running

```bash
# Deterministic + randomized battery (tune with SPECIE_DIFF_SCALE / SPECIE_DIFF_SEED)
bash node/test/equivalence/full_block_diff/run.sh

# Coverage-guided libFuzzer + ASan mode
bash node/test/equivalence/full_block_diff/run.sh --fuzz --runs 50000
```

## Lockfile

`rust_shim/Cargo.lock` copies the dependency versions of `prover/validity/Cargo.lock`, and `run.sh`
builds with `--locked`. After a dependency change there, copy that file over
`rust_shim/Cargo.lock`, run
`cargo build --release --manifest-path node/test/equivalence/full_block_diff/rust_shim/Cargo.toml`
once without `--locked` so Cargo adds the shim's own entry, and commit the result.
