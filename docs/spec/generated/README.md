# Generated spec constants

The files in this directory are generated; do not edit them by hand.

| File | Generator | Contents |
|---|---|---|
| `consts.tex` | `docs/spec/tools/gen_spec_consts.py` | `\val*` macros for the consensus constants in `conformance/consensus_constants.json` |
| `profile-consts.tex` | `docs/spec/tools/gen_spec_artifacts.py` | source-derived limits and envelope pins |

The specification includes these files and uses the macros instead of typing values. `ci/spec_lint.sh` regenerates `consts.tex` and fails if the committed copy differs.

## Changing a value

Change it in the reference implementation, regenerate the conformance JSON with `cargo run --bin gen_conformance`, regenerate `consts.tex` with `python3 docs/spec/tools/gen_spec_consts.py`, and commit all three.

## Adding a constant

1. Make sure the constant is exported to `conformance/consensus_constants.json`.
2. Add a `(macro_name, expansion)` entry to `docs/spec/tools/gen_spec_consts.py`.
3. Regenerate, then replace the literal values in the specification with the macro.

## Values checked by lint

- Header offsets are macros (`\valOff*`), and `ci/spec_lint.sh` also fails on any literal `offset N` in the text.
- Domain tags (`DOM_*`) are written as literals in the registry table (`\S domainsep`). `docs/spec/tools/check_domain_tags.py` fails if a tag written anywhere else disagrees with that table.

`RELEASE_EPOCH_CAP`, `MAX_BRIDGE_IN_PER_BLOCK` (both `UNLIMITED`) and `ADVANCE_FEE` (unpriced) are written by hand because they have no numeric value.
