# In-Process C++ <-> Rust Consensus Differential Harness

Test-only differential harness and optional libFuzzer target linking unmodified C++ consensus and
node wire implementations (`node/consensus/`, `node/src/{chainstate,tx}/`) against unmodified Rust
`specie-prover` and `specie-relayer` in one process. Zero edits under `prover/` or `relayer/`, so
`ci/prover_pin.manifest` and `docs/spec/verifier-profile.json` stay untouched.

## Covered Surfaces

1. **Pure consensus math:** `emission`, `base_fee_next`, `sec_fee_bps`, `sec_fee`,
   `release_fee_bps`, `release_fee`, `release_net` / `check_release_amount`, `vsize`, `block_load`,
   `block_capacity_class`, `signing_domain::domain_limbs`, `CoinbaseRing::slot_of`,
   `target_from_nbits` / `GetTargetFromBits` (for `exp <= 32`; Rust rejects all `exp > 32`),
   `nbits_from_target` / `GetCompact`, and `CalculateASERT` / `asert_target`.
2. **Wire codecs & digests:** 292-byte `CBlockHeader` / `Header` round-trip, canonicality gate,
   `PowWords`, `PowHash`, v1/v2/v3 transaction `Deserialize` + canonical re-encode + `Txid` / `dig`
   (normalizing the known `n_out == 0` parse-vs-ledger reject point on v2/v3), and `RELBATCH`
   `encode_unplaced` / `SerializeUnplaced` / `DeserializeUnplaced` / `ComputeBatchId`.
3. **Stateful transitions & multi-block chain replay:** `HistFrontier` / `Frontier` 24-peak MMR,
   `NullifierTree` / `Nullifier`, `RegistryTree` + `apply_releases` / `apply_releases_12`
   (including atomic rollback and ramp-height no-op), `LedgerState` / `BlockStateTree` deterministic
   slot allocator, and chained multi-block sequences (coinbase ring maturity → state spends/creates
   → bridge register/lock/release → history MMR → `base_fee_next`), checking all 5 consensus roots
   bit-for-bit at every block.

## Running

```bash
# Deterministic boundary + PRNG sweep (run on Linux; tune with SPECIE_DIFF_SCALE / SPECIE_DIFF_SEED)
bash node/test/equivalence/diff_consensus/run.sh

# Exhaustive 2^32 nBits check (all 4,294,967,296 values; tune threads with SPECIE_DIFF_THREADS)
bash node/test/equivalence/diff_consensus/run.sh --exhaustive-nbits

# Coverage-guided libFuzzer mode (requires Clang with libFuzzer)
bash node/test/equivalence/diff_consensus/run.sh --fuzz --runs 500000
```

## Lockfile

`rust_shim/Cargo.lock` copies the dependency versions of `relayer/Cargo.lock`, the lockfile of a
production binary that links `specie-prover`, and `run.sh` builds with `--locked`. After a
dependency change in `relayer/Cargo.lock`, copy that file over `rust_shim/Cargo.lock`, run
`cargo build --release --manifest-path node/test/equivalence/diff_consensus/rust_shim/Cargo.toml`
once without `--locked` so Cargo adds the shim's own entry, and commit the result.
