# Circuit-change runbook

After a change to the circuit or the Lean model, the formal layer has to be checked again, and the
order matters: each step reads what an earlier step wrote. Run them out of order and a pass can mean
nothing, or a failure can point at the wrong cause. This page lists the existing commands in order
and says which output is the evidence. `ci/rebake.sh` runs the full release path and
`ci/check_lean_proofs.sh` runs the proof stages; nothing here adds a new layer on top.

## 0. Classify the change

| The change touches | Run |
|---|---|
| AIR constraints (`prover/validity/src/air/**`) | every step, from 1 |
| only the Lean model (`formal/Specie/**`) | from 3; extraction cannot have changed |
| a published artifact (VK, KAT, `EXPORT_VERSION`) | `ci/rebake.sh` in full; this page is its proof subset |

`ci/formal_audit.sh` is not part of the release path. A bake's artifacts do not depend on Lean, so
when the proof stages are skipped `rebake.sh` records them as `not_run`, not as passed.

## 1. Extraction

```sh
cd prover/validity
EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract extract_grouping_constraints
EXTRACT_WRITE=1 cargo test --release --test component_field_census
```

Writes `formal/extracted/block_tx24_full_fingerprint.txt`,
`formal/extracted/block_tx24_conservation_constraints.txt`,
`formal/Specie/Gen/ExtractedConservation.lean` and
`formal/extracted/component_field_coverage.txt`.

This runs the real `BlockAir::eval` with the vendored `SymbolicAirBuilder` and records every
`assert_zero` as an expression tree. It captures what the constraints evaluate to, not their source
text, so a change in meaning is caught even when the text looks the same.

If the extractor cannot resolve an obligation it fails and names every such obligation in one run.
The files it wrote are then incomplete. Fix what it named and run it again; do not go on to step 2
with a partial write.

## 2. Read back what was written

```sh
cd prover/validity && cargo test --release --test pq_w24_constraint_extract --test component_field_census
```

Without `EXTRACT_WRITE`, these compare the extracted constraints with the committed files and fail on
any difference. Every later step assumes they pass.

## 3. Identity pins

```sh
python3 ci/lean/gen_gate_identities.py
python3 ci/lean/check_identity_defs.py
python3 ci/lean/check_no_positional_refs.py
```

Gates are pinned by identity, not position. `check_no_positional_refs.py` matters most after adding
or moving a definition: a golden identity line binds by position, so a new `def` inserted above a
pinned one would take over its identity line.

## 4. Constants

```sh
python3 ci/lean/check_lean_consts.py     # named constants, compared element by element with production
python3 ci/lean/check_inline_consts.py   # every literal >= 100000 in handwritten Lean
```

A constant typed out by hand is invisible to a comparison by name, so `check_inline_consts.py`
requires each large literal to be pinned by name or recorded as a coincidence with a reason.

## 5. Column builders and symbols

```sh
python3 ci/lean/gen_bool_cols.py
python3 ci/lean/gen_column_symbols.py
python3 ci/lean/gen_symbol_tables.py
python3 ci/lean/gen_work_column_symbols.py
python3 ci/check_column_table.py         # every chain column is in block_tx24::COLUMNS and the table
python3 ci/lean/check_dead_columns.py
python3 ci/lean/check_hcanon_space.py
```

`gen_bool_cols.py` produces `LiftBoolCols`, which most of the library depends on; regenerating it
means a full rebuild downstream.

## 6. Obligation ledgers

```sh
python3 ci/lean/check_gate_lists.py
python3 ci/lean/check_derived_gates.py
python3 ci/lean/check_premise_obligations.py
python3 ci/lean/check_terminal_carried.py
python3 ci/lean/check_generator_enumeration.py
```

`check_generator_enumeration.py` catches a gate that no generator covers. Such a gate is neither
proved nor recorded as an obligation, and nothing else would notice it.

## 7. Differentials

```sh
bash ci/lean/builder_gate_check.sh          # outstanding gates evaluated on a real trace
bash ci/lean/builder_gate_check_all.sh
python3 ci/lean/builder_model_diff.py       # every pinned gate, model against Rust
python3 ci/lean/builder_eval.py             # evaluate the construction before trusting a count
```

Use a real trace: a random witness with no output segments makes some gates hold trivially. Compare
every pinned gate, not a sample; a count of outstanding gates can read zero while gates in a carried
bundle fail.

## 8. Generated files

```sh
bash ci/check_refchain_export_fresh.sh
python3 ci/lean/check_lifts_fresh.py
python3 ci/lean/check_lift_subjects.py
python3 ci/lean/check_golden_readers.py
python3 ci/lean/leanfiles.py                # which sources are generated
```

Change the generator, not its output: the next regeneration silently reverts a hand edit.
`leanfiles.py` pins the number of files of each generated form. When a generator adds a file, check
why the count moved before updating the pin.

If a regeneration produces a diff you did not expect, run `ci/check_generators_runnable.sh` first.
It reruns every generator and compares the output with the committed files, so a diff from a tree it
passes on comes from your change.

## 9. Module closure

```sh
python3 ci/lean/check_module_closure.py     # every Specie/*.lean is imported from Specie.lean
```

Run this before building. `lake` and the axiom audit see only the import closure, so a module that
nothing imports is never type-checked, even though it sits in the library folder.

## 10. The full gate

```sh
SPECIE_NO_STAMPS=1 SPECIE_SKIP_AUDIT_CONTROLS=0 ./ci/check_lean_proofs.sh --require-lean
```

Set `SPECIE_NO_STAMPS=1` after a circuit change. Without it, stages whose inputs are unchanged reuse
their previous result instead of running. `ci/formal_audit.sh` sets it.

| Verdict | rc | Meaning |
|---|---|---|
| `PASS` | 0 | every stage ran and passed |
| `CONDITIONAL` | 3 | proofs type-check and the axiom audit is clean, but a declared obligation remains (`modpremises_supplied_by_production`) |
| `FAILED` | 1 | a proof is broken, uses `sorry` or a custom axiom, or the build did not run |

`CONDITIONAL` is not a failure; `FAILED` is.

## 11. The host

```sh
ci/provision_lean_host.sh --check
```

Any host with the Lean dependencies installed will do. `ci/lean_deps_preflight.sh` defines what that
requires.

## Pitfalls

- RefChain modules do not compile one at a time. The validation script joins its sources into one
  file with the imports removed, which is why they use namespaces they never import. Compiling one
  alone gives `unknown identifier` and says nothing about the proof.
- After a regeneration, `unknown identifier` is usually a stale build file or compile order, not a
  broken generator.
- An empty log contains no errors. Look for the explicit result line; a missing `test result` line
  means a crash.
- Renaming a test means updating everything that calls it by name. Otherwise a check silently stops
  running.
- Give any new check a negative control, as the existing stages have: show it fails on a deliberately
  broken input.
