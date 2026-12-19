# Verus Formal Verification Suites

Isolated, zero-trust (`verus --no-cheating`) formal verification suites under `formal/verus/`. **Zero files are modified under `prover/` or `relayer/`**, keeping `ci/prover_pin.manifest`, `docs/spec/verifier-profile.json`, and the production Rust build untouched.

## Important Distinction: Byte-Exact Bound Functions vs. Bound-Body-Over-Model vs. Verified Models

These suites fall into **three distinct assurance tiers**, labeled explicitly in every suite README:

1. **Byte-exact bound functions (22 distinct self-contained production Rust functions across 6 suites; 26 body checks including 4 shared `state_machine.rs` fee helpers):**
   `verify.sh` mechanically extracts the full function body from the unmodified production Rust source and requires it to match the Verus body **verbatim** (modulo common module-level indentation), plus enforces stored SHA-256 digests on every referenced source file. Killing a mutation on one of these functions directly tests the proof of the production Rust body.
2. **Bound body over model helpers (1 function: `difficulty.rs::asert_target`):**
   `asert_target`'s own body is matched verbatim against `difficulty.rs`, and its `cubic_factor` callee is byte-exact, but it calls rewritten Verus models for the loop-bearing `U256`/`U512` helpers (`from_be_bytes`, `to_be_bytes`, `widen`, `narrow`, `mul_u32`, `shl`, `shr`, `gt`, `is_zero`). Its proven behavior therefore depends on those helper models, which are checked against production by enforced SHA-256 pins and `formal/verus/diff_tests/`.
3. **Verified models (loop-bearing or external-crate-coupled logic across 13 suites):**
   Functions that rely on `BTreeMap`/`BTreeSet`, `p3_koala_bear::KoalaBear`, `plonky2`, `Registry`/`Nullifier`, raw FFI pointers, or loops requiring in-body Verus `invariant` annotations cannot be ingested verbatim without restructuring production code. These suites prove properties of **verified models** checked against production by:
   - **Enforced file SHA-256 pins** in `verify.sh` (fails immediately on any edit to a pinned production source file),
   - **Source line anchors** in `verify.sh`, and
   - **Automated differential tests** in `formal/verus/diff_tests/` linking directly against the unmodified production crates (`specie-prover`, `specie-fold`, `specie-relayer`).

   Mutation controls on model-only functions test the strength of the model's specifications; they do **not** by themselves prove the production implementation matches the model (that link is tested differentially by `formal/verus/diff_tests/`).

## Caller & Enforcement Scope (Honest Boundary)

- **Live Rust production paths:** `prover/fold/specie-fold/src/{encoding, canonicity, abi, screen, network_pins}.rs` and `relayer/src/{wire, journal}.rs`.
- **Shared validity-prover & reference modules:** `prover/validity/src/{state_machine, header, difficulty, history_w24, nullifier_w24, ring_w24, bridge_release, indexed_tree_w24, signing_domain, tx_wire, digest_w24, wots_w24, xmss_w24, sig, xmss_sig}.rs` — used by the Rust validity prover and fold crates (and as differential references); consensus enforcement in the deployed node lives in the C++ node and the Plonky3/Plonky2 circuits (proved in Lean where applicable).
- **Model preconditions not enforced inside production callees:** Several verified models assume caller-enforced bounds (for example, `bridge_release::apply_releases_12` assumes `releases.len() <= 32` and `amount <= MAX_RELEASE_AMOUNT`, whereas production `apply_releases_12` in `bridge_release.rs` uses `checked_add(...).expect(...)`; `difficulty::asert_target` assumes bounded height/time deltas so `dt * 65536` fits in `i64`; `state_machine::realized_fee` and `vsize` assume bounded inputs). Each suite's README documents its exact preconditions.

## Suites

| Suite | Production Source(s) | Binding Tier | Proofs (`--no-cheating`) | Mutants Killed |
|---|---|---|---:|---:|
| `base_fee/` *(from `verus-base-fee`)* | `prover/validity/src/state_machine.rs::base_fee_next` | **Byte-exact (1 fn)** | 17 | 6 / 6 |
| `state_machine_econ/` | `prover/validity/src/{state_machine, hash}.rs` | **Byte-exact (12 fns)** + verified model (2 fns) | 48 | 6 / 6 |
| `fold_screen/` | `prover/fold/specie-fold/src/screen.rs`, `state_machine.rs` | **Byte-exact (6 fns)** + verified model (batch gate) | 35 | 6 / 6 |
| `header_pow/` | `prover/validity/src/header.rs` | **Byte-exact (1 fn: `target_from_nbits`)** + verified model (292B codec, `pow_words`, `nbits_from_target`, `meets_target`) | 86 | 6 / 6 |
| `difficulty_asert/` | `prover/validity/src/difficulty.rs` | **Byte-exact (1 fn: `cubic_factor`)** + **bound body over model helpers (1 fn: `asert_target`)** + verified model (`U256`/`U512` loops) | 66 | 6 / 6 |
| `domain_and_order/` | `signing_domain.rs`, `network_pins.rs`, `nullifier_w24.rs`, `ring_w24.rs` | **Byte-exact (5 fns)** + verified model (tables, `word_lt_12`, `fork_id_at_in`) | 47 | 6 / 6 |
| `relayer_wire/` | `relayer/src/wire.rs` (`RELBATCH`) | **Verified model** (pinned SHA-256 + diff test) | 50 | 6 / 6 |
| `fold_abi/` | `specie-fold/src/{encoding, canonicity, abi}.rs`, `history_w24.rs` | **Verified model** (pinned SHA-256 + diff test) | 35 | 5 / 5 |
| `tx_wire/` | `prover/validity/src/tx_wire.rs` (`Cur` + 4 tail parsers) | **Verified model** (pinned SHA-256 + diff test) | 115 | 7 / 7 |
| `history_mmr/` | `prover/validity/src/history_w24.rs` (24-peak MMR) | **Verified model** (pinned SHA-256 + diff test) | 35 | 6 / 6 |
| `xmss_wots/` | `digest_w24.rs`, `wots_w24.rs`, `xmss_w24.rs`, `sig.rs`, `xmss_sig.rs` | **Verified model** (pinned SHA-256 + diff test) | 60 | 6 / 6 |
| `state_allocator_journal/` | `indexed_tree_w24.rs::Allocator`, `relayer/src/journal.rs::ingest_burn` | **Verified model** (pinned SHA-256 + diff test) | 29 | 6 / 6 |
| `bridge_release/` | `prover/validity/src/bridge_release.rs::apply_releases_12` | **Verified model** (pinned SHA-256 + diff test) | 40 | 6 / 6 |
| `wallet_kdf/` | `prover/validity/src/wallet_kdf.rs` (non-consensus Bech32m & HD path) | **Verified model** (pinned SHA-256 + diff test) | 92 | 6 / 6 |
| **Total** | **14 suites (22 distinct byte-exact fns + 1 bound body over model helpers + verified models)** | **0 trusted directives (`assume`/`admit`/`external`/`axiom`)** | **755 verified, 0 errors** | **84 / 84 killed** |

## Running

### 1. Differential tests against production crates (no Verus required)

Runs on the repository's pinned Rust toolchain (`nightly-2026-10-08`) against unmodified `specie-prover`, `specie-fold`, and `specie-relayer`:

```bash
cargo test --locked --manifest-path formal/verus/diff_tests/Cargo.toml
```

`diff_tests/Cargo.lock` copies the dependency versions of `relayer/Cargo.lock`, the lockfile of a production binary that links `specie-prover`. It does not match `prover/validity/Cargo.lock` or `prover/fold/Cargo.lock` exactly.

### 2. All Verus suites + differential tests (requires Verus)

```bash
VERUS=/path/to/verus bash formal/verus/verify_all.sh
```

Pass `--with-diff-tests` to run `formal/verus/diff_tests/` immediately after the 13 Verus suites.
Pass `--evidence-dir <dir>` on a clean git checkout to also write `verus.log` and
`verus-evidence.json` bound to `HEAD` for attachment to a release record with
`python3 ci/release_record.py attach-verus` (see [RELEASING.md](../../RELEASING.md)).

## Environment, Policy, and CI Status

- **Tested Verus environment:** Verus `0.2026.12.13.c2ee748` (bundled Z3 `4.16.0`, Rust `1.100.1-aarch64-apple-darwin`), run locally on macOS (SMT verification takes ~1–3 s/suite and is distinct from Plonky2/Plonky3 STARK proving).
- **Execution policy:** Intentionally run on demand (e.g., at release cuts or after modifying pinned Rust modules) rather than as a per-PR CI gate, keeping PR CI fast while enforced source SHA-256 pins detect any drift whenever `verify_all.sh` is run.
- **Trusted dependencies:** Verus + Z3 `4.16.0` + `vstd` integer/slice specs + each `verify.sh`'s SHA-256 and function-body checks. Zero `assume`, `admit`, `external_body`, `assume_specification`, or `axiom` directives anywhere under `formal/verus/`.
