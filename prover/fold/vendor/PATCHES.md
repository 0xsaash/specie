# `prover/fold/vendor/plonky2_goldibear` — local divergence from upstream

**Purpose.** `prover/fold/vendor/plonky2_goldibear` is a vendored, committed copy of Telos Network's GoldiBear
fork of Polygon Zero's plonky2, the recursion/IVC substrate the fold builds against
(`prover/fold/specie-fold/Cargo.toml` → `plonky2 = { path = "../vendor/plonky2_goldibear/plonky2" }`). This is
the soundness-critical stack: `FoldProver`, `prove_step` and the wrap verifier
(`verify_membership_block_proof_with_pi`) all run on it. This file records how it diverges from pristine
upstream, so it is never mistaken for unmodified GoldiBear.

Companion docs: [`PLONKY2-MODIFICATIONS.md`](./PLONKY2-MODIFICATIONS.md) (this tree's per-edit log: every
post-import change, numbered, with its VK impact) and `prover/validity/vendor/PATCHES.md` (Telos Plonky3, used
by the block AIR).

## Baseline

- Upstream: Telos `plonky2_goldibear`, a fork of `0xPolygonZero/plonky2` that adds Goldilocks and BabyBear
  field support ("GoldiBear"). It does not natively support KoalaBear. The upstream base commit is recorded in
  `prover/fold/vendor/FORK_COMMIT` (`3244adf73897aad38a038531fe2d00168ded50d8`).
- The tree was imported with the KoalaBear patches (category A below) already applied, so they cannot be
  separated from the import by version history; they are characterized structurally here instead.
- p3 dependencies are pinned at Telos Plonky3 @ `cf7bd91`, the same revision as
  `prover/validity/vendor/plonky3`. Every p3-\* dependency is a `path` dependency on
  `prover/validity/vendor/plonky3/*` (the validity prover's build), except for the shared
  `prover/validity/vendor/p3-uni-stark` crate used for proofs with preprocessing.

## Divergence from upstream

### A0. Subextension arithmetic

The fork adds `SubextAlgebra` / `SubextTarget` and the `ArithmeticSubextGate` / `MulSubextGate` pair,
which perform degree-`DS` arithmetic inside a degree-`D` circuit so the outer recursion's extension degree can
rise without inflating the wrap. The full entry, including the VK impact and why `DefaultGateSerializer`
cannot carry the gates, is [`PLONKY2-MODIFICATIONS.md`](./PLONKY2-MODIFICATIONS.md) #10.

### A. KoalaBear support (included in the import)

The block AIR proves over KoalaBear, so the fold must recurse over and verify KoalaBear proofs, but GoldiBear
supported only Goldilocks and BabyBear. A KoalaBear field/config path was added alongside the existing ones.
This is additive (new instantiations of the generic `GenericConfig`/hash/gate traits, following the
Goldilocks/BabyBear pattern); it does not alter the existing recursion logic.

Paths below are relative to `prover/fold/vendor/plonky2_goldibear/`.

**New files:**
- `plonky2/src/gates/poseidon2_koalabear.rs` — the in-circuit KoalaBear Poseidon2 gate
- `plonky2/src/gates/poseidon2_internal_permutation_koalabear.rs` — its internal-round permutation gate
- `plonky2/src/hash/poseidon2_koalabear.rs` — the `Poseidon2KoalaBearHash`

**Modified core files (additive KoalaBear wiring, a new case beside the existing fields):**
- `plonky2/src/plonk/config.rs` — new `Poseidon2KoalaBearConfig: GenericConfig<…>` impl
- `plonky2/src/hash/hash_types.rs` — KoalaBear hash-out type wiring
- `plonky2/src/gates/mod.rs`, `plonky2/src/hash/mod.rs` — module registration of the new files
- `plonky2/src/recursion/cyclic_recursion.rs`, `plonky2/src/recursion/dummy_circuit.rs` — KoalaBear
  type-parameter instances in the recursion (using the new config), not changes to the recursion algorithm
- `plonky2/src/util/serialization/gate_serialization.rs` — registration of the new gates for (de)serialization
- `field/src/types.rs`, `field/src/lib.rs` — KoalaBear field-type wiring
- `plonky2/Cargo.toml`, `field/Cargo.toml`, `Cargo.toml` — the `p3-koala-bear` dependency

**Soundness note.** The generic recursion core (the `cyclic_recursion`/`dummy_circuit` algorithm) is upstream
Telos; the import's edits there are KoalaBear type instances, not logic changes. One post-import change is a
logic change in a gadget the wrap verifier depends on: the canonical-bit check in `gadgets/range_check.rs`
(category B, `PLONKY2-MODIFICATIONS.md` #7). The new soundness-relevant code is the three KoalaBear Poseidon2
files (the in-circuit hash the recursion uses over KoalaBear), which are the highest-value review target. They
are pinned by known-answer tests: the KoalaBear Poseidon2 permutation is validated bit-for-bit against
`prover/validity/vendor/koalabear_poseidon2_v3_truth.json` (the C++, native Rust and in-circuit implementations
must all reproduce it), and the width-24 constants are frozen via the `dump_width24` test, so the gates are
cross-checked against an independent reference rather than trusted.

### B. Post-import changes

Each is described with its rationale and VK impact in [`PLONKY2-MODIFICATIONS.md`](./PLONKY2-MODIFICATIONS.md).
Paths are relative to `prover/fold/vendor/plonky2_goldibear/`.

| File | Change | Entry | VK |
|---|---|---|---|
| `plonky2/src/gadgets/range_check.rs` | `assert_canonical_bits` factored out of `low_bits`; the canonical-band check subtracts `EXP0-EXP1` (the fork added it, which made the check vacuous) | #7 | changed (re-baked) |
| `plonky2/src/plonk/prover.rs` | `MAX_PERM_ARG_RETRIES 3 → 10` | #1 | neutral |
| `plonky2/src/gadgets/arithmetic.rs` | `QuotientOrZeroGenerator::id()` collision fix | #2 | neutral |
| `plonky2/src/util/serialization/mod.rs` | no reserve from an untrusted length on the cache stream | #3 | neutral |
| `plonky2/src/plonk/circuit_builder.rs` | read-only `public_input_targets` / `num_copy_constraints` / `copy_constraint_pairs` | #6 | neutral |
| `plonky2/src/plonk/circuit_builder.rs` | `SPECIE_FOLD_DEBUG_ROWS` occupied-row print in `build`, `std`-gated | #8 | neutral |
| `prover/validity/vendor/p3-uni-stark/src/verifier.rs` | bound the untrusted `degree_bits` | #4 | neutral |
| `prover/validity/vendor/p3-uni-stark/src/verifier.rs` | preprocessed-commitment pin ported | #5 | neutral |
| `prover/validity/vendor/p3-uni-stark/src/prover.rs` | refuse a height-1 trace (degenerate FRI) | #9 | neutral |
| the injected consensus-gate test file under `plonky2/tests/` | deleted; its suite now lives in the `specie-fold` crate (`prover/fold/specie-fold/tests/consensus_gate.rs`) | — | — |
| `.cargo/katex-header.html` | docs header | — | — |
| `plonky2/Cargo.toml` | dependency and path adjustments, including the `specie-prover` path dependency | — | — |

## Caveats

- Because the KoalaBear patches were already applied in the imported tree, a byte-precise line diff against
  upstream cannot be obtained from this repository alone. An auditor should fetch pristine
  `telosnetwork/plonky2_goldibear` at the base commit in `prover/fold/vendor/FORK_COMMIT` and `diff -r` it
  against `prover/fold/vendor/plonky2_goldibear`; the divergence should be exactly the KoalaBear additions above
  plus the category-A0 and category-B changes.
- The Goldilocks/BabyBear recursion paths are unmodified upstream logic; only the KoalaBear path is ours.

The upstream comparison also identifies the optional GPU Merkle hook in `hash/merkle_tree.rs`
and the shipped KoalaBear recursion profile in `plonk/circuit_data.rs` (entries #12 and #11).
Of the six added Rust files outside the vendored p3 crate, three implement KoalaBear Poseidon2 and
three implement subextension arithmetic. The latter are `gadgets/subext_quotient.rs`,
`gates/arithmetic_subext.rs` and `gates/multiplication_subext.rs`.
