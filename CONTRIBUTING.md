# Contributing

## Before you start

For anything beyond a small fix, open an issue first to discuss the change. Security problems go
through the private process in [SECURITY.md](SECURITY.md), not an issue.

## Building and testing

See the [README](README.md) for requirements and build commands. Before opening a pull request:

```sh
cmake --build build --target check-fast --parallel
python3 node/test/functional/test_runner.py
```

The checks and how to run them locally are described in [ci/README.md](ci/README.md). Put new
tests where [node/test/README.md](node/test/README.md) says they belong.

## Consensus changes

A change to what makes a block or transaction valid has to stay consistent across several places,
and CI checks most of them:

- the [consensus specification](docs/spec/specie-data-structures-spec.tex), checked by
  `ci/spec_lint.sh`;
- the conformance vectors in [conformance/](conformance/README.md), regenerated with
  `gen_conformance`;
- the C++ node and the Rust prover, which must agree on every vector;
- the Lean model in [formal/](formal/ARCHITECTURE.md), where the change touches a modelled rule.

Changes to the proof circuits also change the verifier keys and the reference verifier profile; see
[formal/docs/circuit-change-runbook.md](formal/docs/circuit-change-runbook.md).

## Formatting

C and C++ code follows [.clang-format](.clang-format): LLVM style with 2-space indents, attached
braces and 120 columns. Code adapted from Bitcoin Core keeps its upstream style, and third-party and
generated files are left alone; [.clang-format-ignore](.clang-format-ignore) lists them. Use the
pinned clang-format version, since other versions format differently:

```sh
pip install clang-format==21.1.8
bash ci/check_format.sh           # check
bash ci/check_format.sh --fix     # format in place
```

Pull requests that are not formatted fail this check.

## Code comments

Comments explain what the code cannot say for itself. Write for a careful first-time reader.

- **File header**: every source file starts with a short header saying what the file is, what it
  does and why it exists. For a test, what it checks and why that matters; for a proof module, what
  it proves, in words.
- **Public items**: a one-sentence summary of the contract (what it does or means, not how) for
  public functions, types and theorems whose name and signature do not already say it.
- **Inline comments**: only where a reader would otherwise get something wrong, such as a safety or
  soundness invariant, a consensus subtlety, or why an apparently simpler approach is wrong. Never
  restate the code.
- Plain, precise English in the present tense. Describe what the code is, not its history: no
  "used to", "now", "no longer", "fixed", dates or version stories. History belongs in commit
  messages.
- No review or tracking labels, issue numbers, commit hashes, personal names, host names or local
  paths.
- State only what is true and checked. If you are unsure whether a statement is accurate, leave it
  out.
- Cite the specification as `rule:x`, `def:x` or `sec:x`, exactly as its labels are written.
  `python3 ci/check_spec_citations.py` checks that each citation names a real label and that every
  consensus rule stays cited from both the source and a test, so do not drop a citation.
- Keep tool directives (`NOLINT`, `noqa`, `SAFETY:`, `-- GOLDEN:` and the like) with the line they
  annotate. Some checks search for exact comment text in other files; if a check fails after a
  comment edit, that is why.
- Lines are at most 100 characters.

## Commits and pull requests

Make one logical change per commit, with a short imperative subject line and a body that explains
what changed and why. Keep each pull request to one change, explain what it does and why, and
include tests. Never commit secrets, credentials, machine-specific paths or local configuration.

Code derived from Bitcoin Core keeps its original copyright notice. By contributing you agree that
your contribution is released under the [MIT license](COPYING).
