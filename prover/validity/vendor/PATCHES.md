# `prover/validity/vendor/plonky3` — local divergence from upstream

**Purpose.** `prover/validity/vendor/plonky3` is a vendored, version-pinned, locally patched copy of Telos
Network's Plonky3 fork. It is committed in-tree so the patches are captured and the build is reproducible
without a network fetch. This file enumerates what was changed on top of the import, so "vendored Plonky3" is
never mistaken for pristine upstream.

## Baseline

- Upstream: Telos Plonky3 @ `cf7bd91` (itself a fork of Polygon Zero's Plonky3 adding KoalaBear and NEON;
  that fork's own divergence from Polygon is not documented here).
- Every `p3-*` dependency in the validity prover, the fold workspace, the vendored plonky2 workspace and
  `cuda-dft` is a `path` dependency on this directory, so the whole prover builds against this one copy. Both
  production provers use `prover/validity/vendor/p3-uni-stark`. The examples in the Plonky3 workspace
  use its upstream `uni-stark/` member and its distinct proof encoding.

## How to reproduce this list

Fetch `telosnetwork/plonky3` at `cf7bd91` and diff it against this directory (excluding `target/` and
`Cargo.lock`):

```
diff -r <upstream-plonky3@cf7bd91> prover/validity/vendor/plonky3
```

## Patch inventory (relative to the import of Telos Plonky3 @ `cf7bd91`)

Paths are relative to `prover/validity/vendor/plonky3/`.

| file | category | soundness |
| ------ | ---------- | ----------- |
| `blake3-air/` (7 files) | new crate: the Blake3 PoW AIR, backported to the cf7bd91 API over KoalaBear | additive; our own AIR, not a change to any p3 proving primitive |
| `Cargo.toml` | workspace: add `blake3-air` member | build-only |
| `fri/Cargo.toml` | `[features] test-forge = []` (PLONKY3-MODIFICATIONS.md #5) and the `rand` test features for `thread_rng` | test-only |
| `fri/src/prover.rs` | the `test-forge` final-polynomial seam: a thread-local delta added before `observe_ext_element` (PLONKY3-MODIFICATIONS.md #5) | soundness-neutral in production: compiled only under `test-forge`; a test forgery seam, not a change to FRI proving |
| `fri/src/two_adic_pcs.rs` | add a read-only `fri_params() -> (log_blowup, num_queries, pow_bits)` accessor, used to reconcile a caller's FRI config against a chain-committed FRI descriptor | getter only; the transcript change in this file is listed separately |
| `fri/src/verifier.rs` | check query and commit-opening counts before pairing with `zip_eq`. Check descending reduced-opening order, single-height reduced openings (`reduced_openings.len() == 1 && reduced_openings[0].0 == log_max_height`, GHSA-f69f-5fx9-w9r9, PLONKY3-MODIFICATIONS.md #11), consumption of all reduced openings, and the final query index in release builds | malformed or multi-height shapes return `InvalidProofShape` |
| `fri/src/two_adic_pcs.rs` | derive the fold count from the largest committed domain, check the input batch and matrix counts and every claimed point width against the opened row before reduction, and propagate `verifier::verify` errors with `?` instead of panicking | binds the whole opening to the expected PCS shape and returns typed `FriError` |
| `koala-bear/Cargo.toml` | `nightly-features` also enables `p3-monty-31/nightly-features`, as `baby-bear/Cargo.toml` already does; without it the crate's AVX-512 packing fails to compile | build-only: selects the 16-lane packing that `specie-prover`'s `simd-avx512` feature asks for; `poseidon2_packed` checks it equals the scalar permutation |
| `koala-bear/src/poseidon2.rs` | add an `#[ignore]`d `dump_width24_constants` test (freezes the width-24 round constants into our consensus module) | soundness-neutral: test-only, gated `#[ignore]`, no production code |
| `maybe-rayon/Cargo.toml` | `default = ["parallel"]` (upstream ships serial-by-default, which single-threaded the prover) | perf-only: parallelism does not change constraint or commitment results, so proofs are identical |
| `poseidon2-air/Cargo.toml` | exclude the unused `tikv-jemallocator` bench dependency on `wasm32` (its C `build.rs` panics there; the crate's `src/` has no `#[global_allocator]`) | build-only (native unchanged) |
| `fri/src/two_adic_pcs.rs`, `merkle-tree/src/mmcs.rs` | absorb claimed values before alpha and check the width of authenticated rows | production transcript and verification (modification #7) |
| `koala-bear/src/koala_bear.rs` | degree-eight extension parameters | production challenge field (#8) |
| `merkle-tree/src/merkle_tree.rs` | construct a tree from precomputed digest layers | GPU commitment backend (#9) |
| `bn254-fr/Cargo.toml` | omit the upstream zkhash development dependency | build only |

## Advisory dispositions

| Advisory | Disposition in Specie | Basis |
| --- | --- | --- |
| [GHSA-m23j-cj9m-ppg9](https://github.com/Plonky3/Plonky3/security/advisories/GHSA-m23j-cj9m-ppg9) | Patched in the native FRI verifier | Every query supplies one opening per commitment. Verification also requires the reduced openings to be ordered and exhausted and the terminal index to be inside the blowup domain. |
| [GHSA-3g92-f9ch-qjcm](https://github.com/Plonky3/Plonky3/security/advisories/GHSA-3g92-f9ch-qjcm) | Variable-length sponge input is not reachable through production STARK row verification | The production uni-STARK verifier checks trace, preprocessed and quotient widths against AIR parameters. The two-adic PCS checks every opening against those widths. The Merkle MMCS checks batch size and row widths before hashing. The padding-free sponge itself still requires fixed input length. |
| [GHSA-hj49-h7fq-px5h](https://github.com/0xPolygonZero/plonky2/security/advisories/GHSA-hj49-h7fq-px5h) | Not reachable in Specie's baked circuits | The fold circuit builders do not register Plonky2 lookup tables. The gate serializer recognizes `LookupTableGate` for decoding. The vendored lookup-table implementation still uses zero padding. |
| [GHSA-vrmm-4mm5-38vm](https://github.com/Plonky3/Plonky3/security/advisories/GHSA-vrmm-4mm5-38vm) | Patched | Modification 7 in `fri/src/two_adic_pcs.rs` absorbs claimed evaluations before sampling the batching challenge on both sides. The recursive verifier replays this order in `specie-fold/src/wrap.rs`. |
| [GHSA-f69f-5fx9-w9r9](https://github.com/Plonky3/Plonky3/security/advisories/GHSA-f69f-5fx9-w9r9) | Patched in native FRI and fold verifiers | Production uni-STARK commits the main and preprocessed matrices on the trace domain and splits the quotient into trace-height chunks, and encodes the final polynomial as one field element (degree 0). Modification #11 additionally enforces single-height reduced openings in `fri/src/verifier.rs` (`verify_query` returns `InvalidProofShape`) and `specie-fold/src/native.rs` (`native_fri_query`). |
| [GHSA-vj64-rjf3-w3v7](https://github.com/Plonky3/Plonky3/security/advisories/GHSA-vj64-rjf3-w3v7) | Not applicable | The validity and fold STARK configurations use `DuplexChallenger` over the base field. They do not instantiate the affected `MultiField32Challenger`. |

## Summary

The production FRI prover and verifier bind opened values before sampling the batching coefficient.
The verifier checks authenticated Merkle row widths. The KoalaBear extension constants and the GPU
Merkle construction also differ from the upstream tree. The prover and fold use a shared uni-stark
implementation with preprocessed commitments and openings (PLONKY3-MODIFICATIONS.md #10).
The upstream Rust toolchain file is omitted from the vendored workspace.

Compare fresh exports of the upstream commits with `git diff --no-index`. For uni-stark use upstream
`uni-stark/` as the base for the production crate. The GoldiBear changes are documented separately
in `prover/fold/vendor/PLONKY2-MODIFICATIONS.md`.
