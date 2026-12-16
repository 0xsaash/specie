# Verus Verified Model: State-Tree Slot Allocator & Relayer Journal

Isolated, zero-trust (`verus --no-cheating`) **verified model** of:
- `prover/validity/src/indexed_tree_w24.rs::Allocator` (`next_free`, `allocate`, `defer_free`, `commit_frees`)
- `relayer/src/journal.rs::RelayerJournal::ingest_burn`

## Assurance Tier & Binding Scope

- **Tier: Verified model (NOT byte-exact bound).** Production `Allocator` uses `BTreeSet<u64>` / `BTreeMap<u64, u64>` and production `RelayerJournal` uses `BTreeMap<(String, String), JournalBurn>` with disk JSON serialization. `state_allocator_journal_verus.rs` models both over sorted `Vec` collections with explicit Verus invariants.
- **Link to production:**
  - Enforced file SHA-256 pins + logic anchors in `verify.sh` across `indexed_tree_w24.rs` and `journal.rs`.
  - Automated differential test `formal/verus/diff_tests/tests/diff_all.rs::diff_11_state_allocator_journal` running 1,000 randomized `allocate`/`defer_free`/`commit_frees` steps on the real `Allocator` vs a `BTreeSet<u64>` reference oracle, and testing real `RelayerJournal::ingest_burn` across fresh, idempotent, updated, cached-batch, and spent states.
- **Caller / enforcement scope:** `relayer/src/journal.rs` is live production code for the relayer daemon; `indexed_tree_w24.rs::Allocator` is the Rust prover/reference slot allocator.
- **Mutant scope:** The 6 negative mutation controls mutate the Verus model and verify specification strength; agreement with production is checked by `diff_11_state_allocator_journal`.

## Proved Properties (of the Verified Model)

1. **State-tree slot allocator:** `valid_allocator` invariant preservation, smallest-free-slot optimality (`allocate` always returns the minimum non-pending free slot in `[0, 2^30)` or `CapacityExhausted`), intra-block quarantine via `defer_free` (`rule:indep`), and atomic release via `commit_frees`.
2. **Relayer journal ingestion:** unique `(chain_id, nf)` keys, monotonic-age preservation (`ingested_unix` never resets), strict immutability of spent burns (`first_seen_spent_unix.is_some()`) and cached-batch members (`cached_batch.member_nfs`), and in-place payload update iff unspent, uncached, and changed.

## Running

```bash
VERUS=/path/to/verus bash formal/verus/state_allocator_journal/verify.sh
cargo test --manifest-path formal/verus/diff_tests/Cargo.toml diff_11_state_allocator_journal
```

## Recorded Run

- Verus `0.2026.12.13.c2ee748` (Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`)
- Enforced SHA-256 pins:
  - `indexed_tree_w24.rs`: `580b7cabf93b42eeeb695fdec578d2d45b22954ae68e0387338f86e63ac021c7`
  - `journal.rs`: `31e0a48352cb36f384a276a8f4da6dfe33c183d9e2c24f5f92f9c995b9ddf5b3`
- Result: `29 verified, 0 errors` (`~1.73 s`), `6/6` model mutants killed, `0` trusted directives.
