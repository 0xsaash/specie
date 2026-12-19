# Making a change

Run these on Linux, from a clean tree, with the change committed. Each writes its logs and a
`summary.txt` under `release-evidence/` and stops at the first failure, except `circuit.sh finish`:
once its snapshot is built, it runs every check and lists all the failures together. A change is
done when its command passes.

| Change | Command | Time |
| --- | --- | --- |
| Anything that leaves the circuits alone | `bash ci/change.sh [base]` | minutes to an hour |
| A circuit (`prover/fold`, or AIR in `prover/validity`) | `bash ci/circuit.sh bake --test '<cmd>'`, then `bash ci/circuit.sh finish` | about 4 h, then 1 to 2 h |
| A release, once | `bash ci/prelaunch.sh <tag> <checkout>...` | about a day |

## `ci/change.sh`

Against a base (default `main`), it always checks commit message width (72), whitespace,
formatting of changed C/C++ files, `ci/spec_lint.sh` and the test map. Then it runs the tests that
`ci/test_map.txt` lists for the changed paths. `bash ci/change.sh main --plan` prints those tests
and the map line that chose each one.

If you add code the map does not cover, add a line for it in the same change.
`python3 ci/change_plan.py --check` fails when code has no line, or when a line selects no tests.

`ci/change.sh` refuses changes to `prover/fold` outside its tests. Whether an AIR edit in
`prover/validity` changes a circuit is the author's call; if it does, use `ci/circuit.sh`.

If `spec_lint` says the acceptance source differs from the pinned tree, prover source in the
published verifier snapshot changed: run `bash ci/circuit.sh finish` to re-export it.

## `ci/circuit.sh`

A circuit change rotates the fold keys, so it needs a production bake of both networks. Several
circuit changes can share one bake.

1. Commit the change with its own negative test.
2. `bash ci/circuit.sh bake --test '<cmd>'` runs that test, then bakes and regenerates the
   conformance files.
3. Add the `EXPORT_VERSION` changelog entry in `prover/validity/src/bin/gen_conformance.rs`
   (the bake's `land.log` says whether the block AIR moved) and commit the bake.
4. `bash ci/circuit.sh finish` exports the verifier snapshot and pins, then runs the fast gates
   and `spec_lint`. Commit what it wrote.

## `ci/prelaunch.sh`

Runs `ci/check_vk_fresh.sh`, `ci/formal_audit.sh` and `ci/release.sh` once, at the release commit.
These do not belong in an ordinary or circuit change. The Lean side is in
`formal/docs/circuit-change-runbook.md`.
