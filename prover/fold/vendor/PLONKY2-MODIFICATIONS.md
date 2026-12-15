# Plonky2 (GoldiBear fork) — Specie local modifications

This file records every Specie-local edit to the vendored plonky2 fork under
`prover/fold/vendor/plonky2_goldibear/`, so a re-vendor or upstream sync knows which patches to re-apply and
why. It does not cover the KoalaBear field port or the injected consensus gate that were part of the original
vendoring; those are described in [`VENDOR-README.md`](./VENDOR-README.md) and [`PATCHES.md`](./PATCHES.md).
Only deltas made after the initial vendored state are listed. Every entry below is applied in this tree.

**Rule:** any change to a file under `prover/fold/vendor/plonky2_goldibear/` gets an entry here in the same
commit, and a `// SPECIE LOCAL MODIFICATION (see PLONKY2-MODIFICATIONS.md #N)` comment at the edit site
pointing back to its entry number.

Before landing a plonky2 change, confirm it is VK-neutral, unless a VK change is intended and the consumers'
pinned verification keys (the conformance fold-VK pins and the node's baked VK) are re-pinned in lockstep.
Prover-only changes (retry counts, timing, logging) do not alter the circuit, the proof or verification, and
are VK-neutral.

---

## #1 — Raise `MAX_PERM_ARG_RETRIES` 3 → 10 (permutation-argument div-by-zero resilience)

- **File:** `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/prover.rs`
- **Change:** `const MAX_PERM_ARG_RETRIES: usize = 3;` → `= 10;`
- **VK impact:** none. The constant only bounds how many times the prover re-randomizes a wire (`F::rand()`)
  to dodge a PLONK permutation-argument division by zero before giving up. It does not touch the circuit, the
  produced proof or verification.
- **Why:** upstream plonky2 [issue #456]: the permutation (copy-constraint) argument has a small chance of a
  division by zero for a given witness; the prover retries with fresh randomness, each attempt with an
  approximately independent chance of success. At the default of 3, a rare witness can exhaust all attempts
  and the prover panics (`"Couldn't find random values avoiding permutation argument division by zero"`). In
  Specie the prover is a consensus aggregate producer, so that panic (via `catch_unwind` → poisoned handle →
  `specie_fold_prove` rc 4/7) halted a test-network node at the block whose prove failed, observed at
  `data.prove(bpw).expect("class wots block wrap must prove")` in `prover/fold/specie-fold/src/pipeline.rs`.
  Raising the bound to 10 turns a ~p³ event into ~p¹⁰.
- **Defense in depth:** node-side recovery from a failed prove is outside this log; this change reduces how
  often it is needed.
- **Verification performed:**
  1. VK byte-identity: regenerating the full production fold VK (`SPECIE_FOLD_PROD=1 gen_fold_vk --full`,
     classes [128,256,512,1024], FRI 2^2/108q/pow16, ring_depth 7) with the change gave a `fold_vk_sha256`
     identical to the pinned one, and the conformance `fold_vk.{json,bin}` files were unchanged. VK-neutrality
     is empirical, not only argued.
  2. `prove_roundtrip` still proves and verifies.
  3. The `consensus_gate` suite produced byte-identical pass/fail sets with the change and with the original
     value of 3, so the change introduces no regression there.

[issue #456]: https://github.com/0xPolygonZero/plonky2/issues/456

---

## #2 — `QuotientOrZeroGenerator::id()` collision fix (durable-cache disambiguation)

- **File:** `prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/arithmetic.rs` (`impl SimpleGenerator for
  QuotientOrZeroGenerator`, `fn id`).
- **Change:** `id()` returned a copy-pasted `"QuotientGeneratorExtension"`, colliding with the real
  `QuotientGeneratorExtension`'s id and making id-based generator serialization ambiguous (the durable fold-VK
  cache could not distinguish the two types on load). Fixed to return `"QuotientOrZeroGenerator"`.
- **VK impact:** none. `id()` names the generator for serialization only; it does not enter the circuit or the
  proof. This type is absent from `DefaultGeneratorSerializer`, so nothing depended on the wrong id; the fix
  hardens the cache path rather than fixing a live bug.

## #3 — No unbounded reserve on the untrusted cache stream (abort-safety)

- **File:** `prover/fold/vendor/plonky2_goldibear/plonky2/src/util/serialization/mod.rs` (16
  `Vec::with_capacity(read_usize() | config.num_query_rounds)` sites in the `CircuitData::from_bytes` path).
  The non-vendor half, the `MAX_CLASS_BLOCKS` bound in `read_targets` in
  `prover/fold/specie-fold/src/fold_cache.rs`, is outside this log.
- **Change:** a corrupt or hostile durable-cache file could trigger `with_capacity(attacker_len)` during load,
  causing an allocator abort at startup before any validation runs. The abort is uncatchable (it escapes
  `catch_unwind`), so the daemon would crash on every startup until the file was deleted by hand, defeating the
  "load, or cleanly fall back to bake" contract. The 16 sites now use `Vec::new()`, so each vector grows only as
  bytes are actually read and a corrupt length can no longer pre-reserve. The same read-before-validate class
  was fixed in `deserialize_aux`, `Bds::load` and the bundle codec.
- **VK impact:** none (deserialization capacity only; identical bytes decode to identical `CircuitData`).

## #4 — Bound the proof degree before computing domain sizes

The fold and validity verifiers share the degree bound in `p3-uni-stark/src/verifier.rs`.
See PLONKY3-MODIFICATIONS.md #3 for the bound and its rationale.

## #5 — Check the designated preprocessing commitment

Both verifiers derive the expected commitment from the AIR and compare it with the proof.
The recursive verifier also pins it in-circuit. See PLONKY3-MODIFICATIONS.md #1.

## #6 — Read-only builder inspection for the generic public-input weld check

- **File:** `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/circuit_builder.rs`: three accessors on
  `CircuitBuilder`: `public_input_targets()`, `num_copy_constraints()`, `copy_constraint_pairs()`.
- **Change:** expose, read-only, the registered public-input targets and the recorded copy constraints. The
  fold's compositions (`finish_composition` in `prover/fold/specie-fold/src/testkit.rs`) use them to assert that
  every public input of every verified component is welded (a copy constraint outside the verifier gadget's own
  span), exposed (registered as a public input) or explicitly waived. This is the structural fix for the class
  of defect where a component's selector public input is welded to nothing.
- **VK impact:** none (accessors only; no gate, wire or constraint changes).

## #7 — `assert_canonical_bits`: the canonical-band check subtracts `EXP0-EXP1` (soundness)

- **File:** `prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/range_check.rs`.
- **Change:** the canonical-bit check inside `low_bits(.., are_noncanonical_indices_ok = false, ..)` is factored
  into a new public `assert_canonical_bits(bits)`, and its sign is corrected:
  `add_const(hi_bits_sum, F::from_canonical_usize(EXP0 - EXP1))` → `add_const(hi_bits_sum, -F::from_canonical_usize(EXP0 - EXP1))`.
  With `ORDER = 2^EXP0 - 2^EXP1 + 1`, a decomposition is non-canonical iff all `EXP0-EXP1` high bits are set and
  the low `EXP1` bits are not all zero. The check makes `hi_bits_sum - (EXP0-EXP1)` zero exactly in that case.
  The fork as vendored added the term (`hi_bits_sum + 7` for KoalaBear), which is never zero for a popcount in
  `[0, 7]`, so the assertion was vacuous and the alias `x + ORDER` was accepted for every alias-band `x`.
- **Where it is live:** the wrap verifier's two `low_bits(.., false, KoalaBear::EXP0)` calls in
  `prover/fold/specie-fold/src/wrap.rs`: the grinding sample and every FRI query index. A non-canonical
  decomposition there would let a prover present low bits other than the challenge's.
- **VK impact:** changes the wrap circuit, and so the fold VK. Every pinned fold VK was baked with the corrected
  check.
- **Evidence:** `prover/fold/specie-fold/tests/canonical_bits_check.rs` drives the check on free boolean targets
  (the honest `split_le` generator cannot emit the alias): alias patterns for `x ∈ {0, 1, 5, 0xABCDE, 2^24-2}`
  are unprovable; canonical controls including the `ORDER-1` boundary prove; the honest `low_bits` path proves.
  Mutation-tested: against the old sign the alias `0x7f000001` (`0 + ORDER`) proved.

## #8 — Occupied-row instrumentation in `CircuitBuilder::build` (diagnostics)

- **File:** `prover/fold/vendor/plonky2_goldibear/plonky2/src/plonk/circuit_builder.rs` (`build`, before
  power-of-two padding).
- **Change:** with `SPECIE_FOLD_DEBUG_ROWS` set, print the occupied row count, the padded size and the headroom
  to stderr. Compiled only under plonky2's `std` feature (the crate is `no_std` by default; `specie-fold`
  enables it).
- **VK impact:** none (a read and a print; no gate, wire or constraint).

## #9 — Require at least two trace rows

The shared prover checks the trace height before committing. See PLONKY3-MODIFICATIONS.md #4.

## #10 — Subextension arithmetic: `DS`-degree operations inside a degree-`D` circuit (capacity)

- **Files (new):** `prover/fold/vendor/plonky2_goldibear/field/src/extension_algebra.rs`
  (`SubextAlgebra<F, D, DS>`), `prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/arithmetic_subext.rs`,
  `prover/fold/vendor/plonky2_goldibear/plonky2/src/gates/multiplication_subext.rs`,
  `prover/fold/vendor/plonky2_goldibear/plonky2/src/gadgets/subext_quotient.rs`.
- **Files (extended),** all under `prover/fold/vendor/plonky2_goldibear/`: `plonky2/src/iop/ext_target.rs`
  (`SubextTarget<DS>`, `SubextAlgebraTarget<D, DS>`, `convert_to_subext<DS>`),
  `plonky2/src/gadgets/arithmetic_extension.rs` (the `*_subext` gadget family),
  `plonky2/src/gates/gate_testing.rs` (a KoalaBear arm, so the generic gate harnesses run on this field),
  `plonky2/src/plonk/config.rs` (`GenericConfig<8>` for KoalaBear, behind `koalabear-ext8`).
- **Change:** the extension gates' per-row capacity is `num_routed_wires / (k * D)`, so raising the circuit's
  `D` to lift recursive soundness shrinks capacity and inflates every circuit that does extension arithmetic,
  measured at 1.69x (420,225 → 708,776 gates), enough to push the block wrap from 2^19 to 2^20 and against the
  field's two-adicity. But the wrap's arithmetic is the inner proof's, which does not need the outer degree.
  These gates hold it at `DS` while the circuit runs at `D`, so the outer degree can rise at no capacity cost:
  the real `block_tx24` wrap measures 141,140 gates at both `D = 4` and `D = 8` with `D_INNER = 4`.
  This is valid because `beta^(D/DS)` is a root of `X^DS - W` whenever `DS` divides `D` and the two degrees
  share `W`, both true for KoalaBear at 4 and 8 (`W = 3`). `DS | D` is a const assertion in `SubextAlgebra`,
  referenced from every constructor, rather than a stated precondition.
- **VK impact:** moves the fold VK. The gate set gains `ArithmeticSubextGate<DS>` and `MulSubextGate<DS>`, so
  verifier keys change and need a re-bake. `DefaultGateSerializer` cannot carry them (it is generic over any
  `HasExtension<D>`, and these additionally need `BinomiallyExtendable<DS>`, which Goldilocks lacks), so
  `specie-fold` ships its own `SpecieGateSerializer` with the two gates appended; existing tags are unchanged.
- **Soundness surface:** a gate whose `eval_unfiltered` and `eval_unfiltered_circuit` disagree compiles, proves
  and verifies. `test_eval_fns` on both gates is what establishes their agreement;
  `prover/fold/specie-fold/tests/arithmetic_subext_gate.rs` and `prover/fold/specie-fold/tests/subext_algebra.rs`
  carry those tests, plus end-to-end prove coverage at `DS = 4` and `DS = 8` inside `D = 8`.

## #11 — KoalaBear recursion profile

`plonk/circuit_data.rs` defines the production wire, challenge and FRI parameters.
The test `specie_profile_pin::profile_differs_from_reference_in_exactly_four_fri_fields`
compares the two configurations, and `shipped_profile_values_are_pinned` checks the production values.

## #12 — GPU Merkle construction

`hash/merkle_tree.rs` exposes `GPU_MERKLE_CB`. The GPU-enabled caller installs a callback
and enables `SPECIE_GPU_MERKLE` to build eligible digest layers. The CPU path remains available.

## #13 — KoalaBear recursion

The port supplies the KoalaBear Poseidon2 hash, full gate and internal-permutation gate. It registers
the field and gates in the recursion configuration, serializer and field traits. See the file inventory
in PATCHES.md. Three other source files added to the upstream tree implement the subextension
gadgets in #10. Their wiring includes `gadgets/mod.rs`, `gadgets/select.rs` and `plonk/vars.rs`.
