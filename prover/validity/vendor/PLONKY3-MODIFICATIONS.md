# Plonky3 (p3-uni-stark) — Specie local modifications

This file lists every local change to the validity prover's vendored `p3-uni-stark` crate
(`prover/validity/vendor/p3-uni-stark/`) and Plonky3 tree (`prover/validity/vendor/plonky3/`), so an
upstream update knows which patches to re-apply. Paths written as `src/…` are relative to
`prover/validity/vendor/p3-uni-stark/`.

Patches #1–#3 change how the verifier checks proofs, #4 makes the prover refuse a height-1 trace, and #5 exists
only in test builds. None changes an AIR, a circuit or a baked verifying key.

Every change to these two directories gets an entry here in the same commit, and a
`// SPECIE LOCAL MODIFICATION (see PLONKY3-MODIFICATIONS.md #N)` comment where the code changed.

The fold prover's GoldiBear tree has its own log,
[`prover/fold/vendor/PLONKY2-MODIFICATIONS.md`](../../fold/vendor/PLONKY2-MODIFICATIONS.md).

---

## #1 — Pin the preprocessed commitment (native verify) — security

- **File:** `src/verifier.rs` (the `{ let canonical_preprocessed = … PreprocessedMismatch }` block).
- **Change:** automatic preprocessing dropped the preprocessed-VK commitment, so a rogue prover could ship an
  arbitrary preprocessed table (the op-structure selectors: sc0/sc1, SCB coinbase, SREL bridge-release,
  STX2/slock/sreg, the coinbase-salt column, expiry-lane selectors) with a matching commitment and openings,
  and this verifier, which checked only the width, would accept it (e.g. mark an ordinary output `SREL=1`,
  minting coins). The fix re-derives the canonical preprocessed commitment from the AIR and requires the proof's
  to equal it, else `VerificationError::PreprocessedMismatch`.
- **VK impact:** none (native verify only). In-circuit, the recursion pins the preprocessed commitment
  separately.

## #2 — Widen `catch_unwind` to the whole verify body — robustness

- **File:** `src/verifier.rs` (`verify_with_challenger`).
- **Change:** a panic anywhere in verify (pre-PCS domain setup on an adversarial `degree_bits`, or the post-PCS
  constraint fold) becomes a clean `VerifierPanicked` rejection instead of unwinding through the caller. The
  inner FRI `catch_unwind` still distinguishes `FriPanicked`.
- **VK impact:** none.
- **Known limit (see #3):** `catch_unwind` catches panics, not allocator aborts. An untrusted length that drives
  a huge allocation aborts the process and escapes this wrap; #3 closes that.

## #3 — Bound the untrusted `degree_bits` before any `1 << degree_bits` — abort-safety

- **File:** `src/verifier.rs` (`const MAX_DEGREE_BITS: usize = 28; if *degree_bits > MAX_DEGREE_BITS { … }`).
- **Change:** `degree_bits` is untrusted (it comes straight from the proof) and drives `1 << degree_bits`
  allocations, most sharply the `vec![Val::zero(); 1 << degree_bits]` canonical-preprocessed table (#1) for an
  AIR with no preprocessed trace (e.g. `BurnAttestAir`), and the PCS domain sizing. A crafted `degree_bits`
  (33+) makes those allocate tens of GB and abort the process, which #2's `catch_unwind` cannot intercept.
  `degree_bits` is bounded to a plausibility ceiling (28), far above any real consensus trace (2^15..2^20),
  before the first shift.
- **Reachability:** conformance tooling and native verifier tests use this implementation. The node uses the fold verifier for release acceptance.
- **Class:** the same "untrusted length drives allocation" class as the durable-cache stream and the vendored
  plonky2 `from_bytes` path (PLONKY2-MODIFICATIONS.md #3). The allocation was introduced by #1's preprocessed
  table.
- **VK impact:** none (a shape reject on the input proof).

## #4 — Refuse a height-1 trace at the prove choke point — soundness hardening

- **File:** `prover/validity/vendor/p3-uni-stark/src/prover.rs` (`assert!(trace.height() >= 2, …)`).
- **Change:** a height-1 trace collapses FRI to zero commit phases, so its low-degree test is vacuous and the
  proof carries far less than its claimed soundness, silently in release builds. Proving such a trace is refused
  at the single point every STARK proof passes through. Both production callers use this guard.
- **VK impact:** none (a prover-side refusal; honest traces have at least two rows).

## #5 — Test-only final-polynomial forgery seam in the FRI prover (`test-forge`)

- **Files:** `prover/validity/vendor/plonky3/fri/Cargo.toml` (`[features] test-forge = []`, +5) and
  `prover/validity/vendor/plonky3/fri/src/prover.rs` (+17: a `std::thread_local!` `FORGE_FINAL_POLY_DELTA`, and
  in `commit_phase` `final_poly + Challenge::from_canonical_u32(delta)` before `observe_ext_element`).
- **Change:** with the feature on and the thread-local nonzero, the proof commits a final polynomial its own
  folds do not reach, while the grinding witness, the query indices and every opening stay consistent with its
  transcript. It exists so
  `prover/fold/specie-fold/tests/wrap_verifier_negatives.rs::forged_final_polynomial_is_rejected` can show that
  the wrap circuit's fold-to-final-polynomial connection rejects such a proof on its own.
- **Gating:** `test-forge` is enabled only by `specie-fold`'s `test-seams` feature, which only its self
  dev-dependency turns on, so only `cargo test` builds the seam; without it `commit_phase` is the upstream code.
  The validity prover workspace never enables it.
  `prover/fold/specie-fold/tests/wrap_r8_binding_gate.rs::the_final_polynomial_forge_seams_are_feature_gated`
  checks that the gate lines stay in place (it fails when one is removed).
- **VK impact:** none (prover-only, off in every production build).

---

## Shared production proof format

Both production provers use this crate. The fold reads the commitments, opened values, opening
proof and degree through public fields to build its recursive verifier. Both entry points use the
same proof encoding, preprocessing check and transcript order. The fold supplies its challenger
to `prove_with_challenger` and `verify_for_fold` and propagates panics from its own prover
pipeline. The validity entry points translate native verifier panics into errors as described in #2.

The examples under `plonky3/` depend on the upstream uni-stark crate in that workspace and use its
proof format without preprocessing commitments and openings.

## #6 — Read-only FRI parameter accessor

`fri/src/two_adic_pcs.rs` exposes the configured blowup, query count and proof-of-work bits to callers.

## #7 — Bind the opened values and validate opening widths

In `fri/src/two_adic_pcs.rs`, the prover and verifier absorb every claimed evaluation before sampling
alpha, in round, matrix, point and column order. This changes the FRI transcript. The verifier derives
each matrix width from its claimed evaluations. In `merkle-tree/src/mmcs.rs`, the MMCS checks that
the authenticated row has that width and returns `WrongWidth` on a mismatch.

## #8 — Degree-eight KoalaBear extension

`koala-bear/src/koala_bear.rs` implements `BinomialExtensionData<8>` for the production fold
challenge field. It supplies the constants for the binomial x^8 - 3 and the extension's two-adic generators.

## #9 — Construct a Merkle tree from computed layers

`merkle-tree/src/merkle_tree.rs` exposes `from_digest_layers`. The GPU backend supplies leaves
and precomputed digest layers in the order used by the CPU tree.

## #10 — Preprocessed columns in the univariate STARK

The shared prover commits the AIR's preprocessing, opens it at the local and next points,
and includes the commitment and both openings in the serialized proof. Constraint folders expose
both rows through `PairBuilder`. The verifier checks the designated commitment as described in #1.
The fold reads public proof fields and supplies its challenger. The validity prover clones
the configured challenger and contains verifier panics. The shared debug checker supplies
both rows to AIRs that use preprocessing.

## #11 — Enforce single-height reduced openings in FRI verify (GHSA-f69f-5fx9-w9r9) — security

- **Files:** `prover/validity/vendor/plonky3/fri/src/verifier.rs` (`verify_query`),
  `prover/validity/vendor/plonky3/fri/src/two_adic_pcs.rs` (`TwoAdicFriPcs::verify` propagates `FriError` via `?` instead of panicking on `.expect("fri err")`), and
  `prover/fold/specie-fold/src/native.rs` (`native_fri_query`).
- **Change:** `verify_query` now requires `reduced_openings.len() == 1 && reduced_openings[0].0 == log_max_height`
  and returns `FriError::InvalidProofShape` otherwise; `native_fri_query` asserts the same invariant.
  Because every Specie STARK proof is a single-AIR proof whose preprocessed, main trace and quotient-chunk
  matrices all share `1 << (degree_bits + log_blowup)` rows, `folded_eval += ro` only initializes the fold
  at the top layer (from zero) and can never roll lower-degree polynomials in without fresh randomness.
- **Advisory table:** see `prover/validity/vendor/PATCHES.md` ("Advisory dispositions").
- **VK impact:** none (verifier-side shape check; all honest proofs already have a single height).
