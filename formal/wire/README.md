# Rust decoder correspondence

This track proves that the Rust block-body decoder,
`tx_wire::deserialize_producer_body_with_releases_and_witnesses_v2` in
`prover/validity/src/tx_wire.rs`, agrees with the Lean model's decoder `decodeBody`
(`Specie.Block.BodyWireDecode`). The statement is the model's `DecodeCorrespondsToRust`: whenever the
Rust decoder accepts a body, the model accepts the same bytes and returns the same six components.

## How the result is built

1. **Translatable twins.** Aeneas does not accept an early return inside a loop, and both loops of
   the v2 decoder have several. `wire_rec_patch.py` appends recursive versions of the two loops to a
   copy of `tx_wire.rs` (`parse_coinbase_items_rec`, `producer_body_v2_rec`, …). Production code is
   not changed.
2. **Twin equals production.** The patch also adds Kani harnesses that compare each twin with the
   production loop it replaces, over the real `Word12` field type.
3. **Translation.** Charon and Aeneas translate the patched decoder to Lean (`integration/Funs.lean`,
   `Types_Template.lean`). The four tail parsers (`parse_matured`, `parse_tx`, `parse_releases`,
   `parse_release_witnesses`) and the checked word reader `word_from_bytes_checked_12` are left
   opaque, which Aeneas represents as axioms.
4. **Proof.** The `integration/` modules prove specifications for the cursor reads, the coinbase
   loop, the canonicity check and the decoder, then compose them with an adapter from Rust types to
   model types.

`integration/Verify.lean` states the result:

- `attestation` proves `WireCorrespondence`, which is `DecodeCorrespondsToRust` with `rustDecode`
  set to the translated decoder;
- `attestation_not_vacuous` shows the tail assumption below can be satisfied.

## What is assumed

- **The word reader.** `word_from_bytes_checked_12` returns a result for every 48-byte input
  (possibly a rejection), and when it accepts, the word is the model's word for those bytes.
- **The tail.** `TailAgrees`: on an accepted body, the opaque tail parsers return what the model's
  `tail` returns for the bytes after the coinbase section. It is satisfiable given `TailLocal`, that
  the tail's result depends only on those bytes.
- **Field elements** are interpreted through an abstract `fieldToInt`, so the result holds for any
  interpretation of the field.

The proved content is therefore the prefix of the body: the emission and its `MAXCB * A_MAX` bound, the
coinbase count and entries, and the check that emission equals the coinbase total. The transaction,
release and witness grammar is identified with the model's by assumption, not verified. Each coinbase
amount is still bounded by `A_MAX`.

`integration/expected_theorems.txt` lists the 58 theorems the track claims, and
`integration/expected_axioms.txt` records the exact axioms each one depends on;
`ci/check_wire_attestation.sh` fails if any theorem is missing or its axiom set differs. `ci/lean/external_axioms.pin` lists every axiom
declared under `formal/wire/`.

## Layout

| Path | Contents |
|---|---|
| `integration/` | the proof: generated translation, the external models and the hand-written modules |
| `full/`, `real/` | the translation of the full decoder and of its prefix, with templates for the external items |
| `probe/`, `lean/` | a small standalone crate transcribing the coinbase prefix, its Kani harnesses, its translation and five theorems about it |
| `wire_rec_patch.py` | appends the recursive twins and Kani harnesses to a copy of `tx_wire.rs` |
| `Coexist.lean`, `coexist.sh` | checks that one Lean file can import both the Aeneas library and the Specie library |

`integration/FunsExternal.lean` and `lean/FunsExternal.lean` are hand-written models of the `core`
items Aeneas leaves external (`Result::ok`, `Option`'s `Try::branch` and `from_residual`). They are
trusted: if one is wrong, the theorems describe code that production does not run.

## Pinned tools

| Tool | Version |
|---|---|
| Aeneas and its bundled Charon | `nightly-2026.10.31-ab34bd2` (`ci/wire_deps.pin`); Charon needs `--preset=aeneas` |
| Rust | `nightly-2026-09-17` with `miri` |
| Kani | 0.68.0 |
| Lean | `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, the same as the Specie library |

`wire_rec_patch.py` refuses to patch a `tx_wire.rs` whose SHA-256 differs from the one it records, so a
change to the decoder requires re-deriving the twins and re-running Kani before the hash is updated.
Re-pinning the hash without re-deriving is how a stale emission bound (`A_MAX` in the ADD, while
production used `MAXCB * A_MAX`) slipped through: the guard hashed production, the proof was about the ADD.

## Building and checking

Everything runs locally by default under `$WIRE_HOME` (default `$HOME/.cache/specie-wire`).

    ci/provision_wire_deps.sh              # fetch and verify the pinned Aeneas release ($WIRE_HOME/aeneas)
    ci/provision_wire_deps.sh --packages   # fetch its Lean dependencies (Mathlib)
    ci/assemble_wire_coexist.sh --build    # assemble the build tree ($WIRE_HOME/coexist)
    ci/check_wire_attestation.sh           # build the proof modules, check the theorems and their axioms

`ci/check_wire_attestation.sh` runs its selftest first, then the real build. To run on another
machine over ssh, set `WIRE_REMOTE` to its host name, and set `WIRE_HOME` and `WIRE_GD` (a checkout
of this repository there) explicitly. `ci/lean/check_axiom_boundary.py` checks that the axioms
declared under `formal/wire/` match `ci/lean/external_axioms.pin`.

To re-derive the translation after a change to `tx_wire.rs`: apply `wire_rec_patch.py` to a copy
of the crate, run `cargo kani` on it, translate with
`charon cargo --preset=aeneas` and `aeneas -backend lean -split-files`
(`integration/charon_opaque_word.sh` shows the flags that keep the word reader opaque), and rebuild.

## Proof notes

- Recursive `.eq_1` equations loop in a simp set. Give each recursive function a non-recursive
  base-case lemma and rewrite with that once.
- Putting `UScalar.cast` in a simp set turns the guard into `BitVec.setWidth`, after which
  `U64.cast_U128_val_eq` no longer matches. Leave it folded and `split` on the guard.
- `UScalar.val` loops against `UScalar.bv_toNat`.
- Notation Lean prints may not parse back (`e.bv#uscalar`); `split` is more reliable than naming the
  condition.
- Defining `core.result.Result.ok` shadows the generated files' bare `Result.ok`; write
  `Aeneas.Std.Result.ok`.
- A Kani harness whose `unwind` bound is below what its assertion needs reports a failed
  "unwinding assertion", which reads like a refutation. A 48-byte array comparison inside
  `assert_eq!` needs 48. A killed Kani run also prints `FAILED`; only a real failure has a
  `Failed Checks:` line.
