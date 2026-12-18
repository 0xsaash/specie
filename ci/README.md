# Checks

For making a change, start with [`docs/changes.md`](../docs/changes.md): `ci/change.sh` for code,
`ci/circuit.sh` for a circuit change and `ci/prelaunch.sh` once before a release.

Every check is a script in this folder and runs from the repository root. The public GitHub-hosted
workflow (`.github/workflows/public-checks.yml`) runs workflow linting (`actionlint`), C/C++
formatting (`ci/check_format.sh`), and source, provenance and specification checks. Anything that
compiles Rust runs separately, outside the public workflow: the node build with `check-fast` (the
node links the fold verifier), prover tests, sanitizers, fuzzing, extended functional tests and the
formal audit.

| Area | Command |
| --- | --- |
| Source and specs | `bash ci/check_format.sh`, `bash ci/check_gate_parses.sh`, `bash ci/check_spec_refs.sh`, `bash ci/spec_lint.sh`, `bash ci/wallet_spec_lint.sh` |
| Prover | `GATE_TIER=fast bash ci/prover-gate.sh` |
| Node | `NODE_CTEST_TIER=standard bash ci/node-gate.sh` |
| Extended node | `RUSTUP_TOOLCHAIN=nightly SPECIE_EXTENDED=1 NODE_CTEST_TIER=full bash ci/node-gate.sh` (includes the block-composition mutation check) and `bash ci/lockorder.sh` |
| Sanitizers | `SPECIE_SANITIZE=1 SPECIE_BUILD_DIR=build-san bash ci/node-gate.sh` |
| Fuzzing | `bash ci/chainindex_fuzz.sh`, `bash ci/tx_body_fuzz.sh`, `bash ci/anchor_codec_fuzz.sh`, `bash ci/release_batch_fuzz.sh`, `bash ci/derust_fuzz.sh` |
| Mutation | `bash ci/block_shape_mutation.sh [build-dir]` removes each block-composition rule in turn and requires `block_shape_matrix` to fail; it rebuilds the unit tests once per rule |
| Wallet UI and Tauri | `npm ci`, `npm run test:unit`, `npm run build` in `wallet/ui`; `cargo test` in `wallet/ui/src-tauri` |
| Formal proofs | `bash ci/formal_audit.sh` |
| Release gate self-tests | `bash ci/gate_selftests.sh` (Linux build host), or `bash ci/gate_selftests.sh --python-only` for the portable checks |
| Verus suites | `VERUS=/path/to/verus bash formal/verus/verify_all.sh --with-diff-tests` |

`ci/release.sh` runs the gate self-tests before starting the mutation matrices. During release,
`ci/release_record.py` runs binding coverage once and records its verdict and log.

For the full release procedure, release records, and verification steps, see
[RELEASING.md](../RELEASING.md).

To run the prover and node gates together:

```sh
GATE_TIER=fast bash ci/gate.sh
bash ci/gate.sh --plan        # print the component commands without running them
```

`bash ci/formal_audit.sh` has no workflow and is run by hand. Run it once before launch on the
committed candidate. Every audit lane runs from source. Set `FORMAL_AUDIT_OUT_DIR` to retain
`formal-audit-evidence.json` and its log archive together. Exit 0 means GREEN, 3 means
CONDITIONAL (declared obligations), 1 means FAILED, and 2 means the audit could not run.

`GATE_TIER=full GATE_HEAVY=1 bash ci/gate.sh` adds the heavy proof tests and production-key checks.
It needs a large machine and several hours. Setting the `GATE_SHARD_*` variables splits it across
Linux machines through `ci/full_gate_shards.py`.

Test output and build diagnostics are written under `release-evidence/prover-gate.*/`, or
`GATE_LOG_DIR` if set.

In test builds, `SPECIE_FOLD_SAMPLE_CACHE=1` with `SPECIE_FOLD_CACHE_DIR` set reuses circuit samples
between runs. Each sample is keyed by a digest of the compiled source, dependencies, compiler and
build settings, and is verified before use. Production builds do not include the sample cache.

## Optional product checks

Run `bash ci/formal_audit_per_kind.sh` after changing a reference-chain variant or its generator.
It runs six fixture lanes covering register, lock, release, three-output spend, two coinbase outputs,
and two matured coins. Each lane checks the fixture prefix and executes its Lean driver. The public
generator check verifies the generated files on each change. Executing the fixture proofs requires
the separate per-kind command and a built Lean checkout.

To reproduce the op-stream corpus, set `OP_STREAM_FRESH=1` when running the prover gate.
The wrap-verifier matrix has a different trigger. The prover gate checks its profile pin on each
change. When the deployed profile changes, run `SPECIE_FOLD_PROD=1 python3 ci/mutants_fold_wrap.py`
and refresh `ci/wrap_matrix_evidence.pin`.

## Tools

| Checks | Need |
| --- | --- |
| Prover and node | Python 3, CMake, GCC 13, stable and nightly Rust, Node and npm |
| Source and specs | `pdflatex`; clang-format 21.1.8 (`pip install clang-format==21.1.8`) |
| Wallet Tauri | WebKit and GTK development libraries |
| Fuzzing | Clang 18 with libFuzzer |
| Formal proofs | Lean and Lake |

Each check looks for its tools before running.
