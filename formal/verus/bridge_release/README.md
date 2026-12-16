# Verus Verified Model: `bridge_release.rs::apply_releases_12`

Isolated, zero-trust (`verus --no-cheating`) **verified model** of `prover/validity/src/bridge_release.rs::apply_releases_12` (`rule:bridgein`, `rule:releaseheight`, `rule:transition`).

## Assurance Tier & Binding Scope

- **Tier: Verified model (NOT byte-exact bound).** Production `apply_releases_12` in `bridge_release.rs` operates on Merkle-backed `Registry` and `Nullifier` trees, `BTreeMap`, `canon_12`, and an inline closure. `bridge_release_verus.rs` models the state transition over unique-key `Vec<RegEntry>` and `Vec<NfKey>` collections.
- **Link to production:**
  - Enforced file SHA-256 pins + source line anchors in `verify.sh` (fails on any drift in `bridge_release.rs` or `state_machine.rs`).
  - Automated differential test `formal/verus/diff_tests/tests/diff_all.rs::diff_12_bridge_release`, which runs the real `apply_releases_12` on real `Consts24`, `Registry`, and `Nullifier` trees against the Verus specification oracle and verifies exact Merkle root rollback on every error.
- **Explicit model preconditions NOT enforced inside production `apply_releases_12`:**
  - The Verus model requires `releases.len() <= MAX_BRIDGE_PROOFS (32)` and `forall|k| releases[k].amount <= MAX_RELEASE_AMOUNT (1_000_000_000)`.
  - Production `apply_releases_12` in `bridge_release.rs` instead calls `slot.1.checked_add(r.amount).expect("per-chain release sum overflows u64")`, which would panic if an unvalidated caller passed huge sums. Panic-freedom of production `apply_releases_12` therefore depends on callers (`tx_wire`, `screen`) enforcing those bounds first.
- **Mutant scope:** The 6 negative mutation controls mutate the Verus model and verify specification strength; agreement with production is checked by `diff_12_bridge_release`.

## Proved Properties (of the Verified Model)

1. **Ramp-height no-op (`height <= AGG_LAG = 6`):** returns `Ok(())` leaving both registry and nullifier set unchanged.
2. **Exact acceptance iff (`height > AGG_LAG`):** succeeds iff every chain is registered, every per-chain sum is covered by pre-state balance, all nullifiers are fresh, and intra-block `(chain_id, nf)` pairs are pairwise distinct.
3. **Full atomic rollback on any error:** including intra-block duplicate nullifier occurring after earlier debits/inserts in the same block.
4. **Per-chain and global reserve conservation (`lemma_global_reserve_conservation`):** aggregate reserve drop equals exact sum of released amounts.
5. **Exact nullifier set union & `InactivePool` non-emission.**

## Running

```bash
VERUS=/path/to/verus bash formal/verus/bridge_release/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_12_bridge_release
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pins:
  - `bridge_release.rs`: `3b4905b889d374f25c5059c88ede58b99b29641434436d6d34bd6de450a91824`
  - `state_machine.rs`: `afa64d4ca290792152ec904073d3b1eecf464177540116a127d2278b7786faea`
- Result: `40 verified, 0 errors` (`~1.27 s`), `6/6` model mutants killed, `0` trusted directives.
