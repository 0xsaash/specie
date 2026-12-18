# Releasing

A Specie release binds one clean source commit to a machine-checked release record
(`release-evidence/<tag>/RELEASE-RECORD.json` and `RELEASE-RECORD.md`) and the committed
verifier keys.

## Running a release

`ci/release.sh` runs the release checks and assembles the verdict for `HEAD`:

```sh
bash ci/release.sh <tag> <checkout-1> <checkout-2> [...] [--node-evidence <file>]
```

Requirements:

- a clean tracked working tree at the release commit;
- a new tag matching `[A-Za-z0-9][A-Za-z0-9._-]*` (`ci/release.sh` refuses to overwrite an
  existing `release-evidence/<tag>/` directory);
- at least two clean shard checkouts for the mutation matrices;
- the prover, node, and source-check tools listed in [ci/README.md](ci/README.md).

`ci/release.sh` runs in three stages:

1. **Mutation matrices (`ci/mutants_shards.sh`).** Runs the six mutation matrices
   (`requirements`, `block_tx24`, `fold_bridge`, `fold_release`, `fold_step`, `registry_index`)
   sharded across the provided checkouts for `HEAD`.
2. **Release record assembly (`ci/release_record.py assemble`).** Runs the required release
   lanes, verifies the mainnet and regtest fold verifier keys, inspects the mutation-matrix runs
   for `HEAD`, and writes `release-evidence/<tag>/RELEASE-RECORD.json` and `RELEASE-RECORD.md`.
3. **Node evidence and validation.** When `--node-evidence` is omitted and `node_evidence` is
   the sole remaining obligation (no step or matrix failed), `ci/release.sh` collects
   `node-evidence.json` via `ci/node_evidence.py` reusing the receipt-after-reorg capture from
   `gate_full` (or the sharded gate output when `GATE_SHARD_BASE` is set), attaches it with
   `ci/release_record.py attach`, and runs `ci/release_record.py validate`.

## What the release record contains

`RELEASE-RECORD.json` (machine-readable) and `RELEASE-RECORD.md` (human-readable summary) record:

- **Source binding:** the full commit SHA (`source.head`), branch, `git describe`, and
  `release_trees_hash`, a SHA-256 digest over the committed git object IDs of `RELEASE_TREES`
  (`CMakeLists.txt`, `ci`, `cmake`, `conformance`, `node`, `provenance`, `prover`, `wallet` —
  defined in `ci/release_scope.py`).
- **Verifier keys and build configuration:** `fold_vk_sha256` and `bytes_match_digest` for both
  `conformance/mainnet/fold_vk.{json,bin}` and `conformance/regtest/fold_vk.{json,bin}`, `rustc`
  version, `export_version` and `spec_version`, FRI parameters, spend classes, and fold crate
  default features.
- **Executed lanes, mutation matrices, and evidence attachments:** log paths, SHA-256 digests,
  durations, verdicts, and any failure or missing-item reasons.

The overall `verdict` is `COMPLETE` only when every required lane and mutation matrix passes at
the release commit, both fold VK binaries match their pinned digests, and validated node evidence
is attached. Any skipped or failed required item yields `INCOMPLETE`.

### Required lanes vs. optional evidence

| Lane / attachment | Required | Command | What it covers |
| --- | --- | --- | --- |
| `surface_closure` | yes | `bash ci/surface_closure.sh` | Source, `#[ignore]`, verification-lane, and KAT harness closure |
| `binding_coverage` | yes | `python3 ci/check_binding_coverage.py` | Specification, code, and test binding coverage |
| `gate_full` | yes | `GATE_TIER=full GATE_HEAVY=1 CI=1 bash ci/gate.sh` | Full prover and node gates, production VK pin checks, heavy proof tests, and receipt-after-reorg capture |
| `prover_suite` | yes | `cargo test --release` (in `prover/validity`) | Validity prover test suite |
| `release_acceptance` | yes | `bash ci/release_acceptance.sh --daemon-only` | Production-FRI `specie-proverd` round-trip acceptance test |
| Mutation matrices (6) | yes | `bash ci/mutants_shards.sh <head> <checkouts...>` | Every expected row covered cleanly at `<head>` (or matching `evidence_hash`) with expected verdicts |
| `node_evidence` | yes | `ci/node_evidence.py` + `ci/release_record.py attach` | Executed conformance KATs, capacity-class and adoption runs, storage fault/recovery checks, and regtest receipt-after-reorg proof bound to `<head>` and both VKs |
| `formal_audit` | no | `bash ci/formal_audit.sh` + `attach-formal` | Lean 4 proof and differential audit bound to `formal/` and `release_trees_hash` |
| `verus` | no | `bash formal/verus/verify_all.sh --with-diff-tests --evidence-dir <dir>` + `attach-verus` | Isolated Verus suites (`--no-cheating`, SHA-256 source pins, verbatim body checks, mutation controls) and `formal/verus/diff_tests/` bound to `formal/verus/`, `relayer/`, and `release_trees_hash` |

Optional attachments (`formal_audit` and `verus`) are recorded with `"required": false` and
default to `NOT_RUN` when omitted. Attaching them never changes a release's `COMPLETE` /
`INCOMPLETE` verdict, while `ci/release_record.py validate` verifies their commit, tree, and log
bindings whenever present.

## Attaching optional evidence

Run either or both checks on a clean checkout at the release commit, then attach the resulting
evidence JSON to the release record and re-validate:

```sh
# Lean 4 formal audit
FORMAL_AUDIT_OUT_DIR=/tmp/formal-out bash ci/formal_audit.sh
python3 ci/release_record.py attach-formal --tag <tag> \
  --formal-evidence /tmp/formal-out/formal-audit-evidence.json

# Verus formal suites + Rust differential tests
VERUS=/path/to/verus bash formal/verus/verify_all.sh --with-diff-tests \
  --evidence-dir /tmp/verus-out
python3 ci/release_record.py attach-verus --tag <tag> \
  --verus-evidence /tmp/verus-out/verus-evidence.json

# Re-check all record bindings
python3 ci/release_record.py validate --record release-evidence/<tag>/RELEASE-RECORD.json
```

`attach-formal` and `attach-verus` copy the evidence JSON and log archive/file into
`release-evidence/<tag>/`, record their SHA-256 digests, and regenerate `RELEASE-RECORD.json`
and `RELEASE-RECORD.md`.

## Verifying a release

Anyone can verify a tagged release independently:

1. **Check the tag and release record.** Check out the release tag (`git checkout <tag>`), confirm
   `source.head` in `RELEASE-RECORD.json` matches `git rev-parse HEAD`, and verify `verdict` is
   `COMPLETE`.
2. **Validate the record bindings.** With the release evidence directory alongside the checked-out
   tag, run:

   ```sh
   python3 ci/release_record.py validate --record release-evidence/<tag>/RELEASE-RECORD.json
   ```

   This checks the commit SHA, `release_trees_hash`, both fold VK pins, every recorded step log's
   SHA-256 digest and required output markers, the attached `node_evidence`, and any attached
   `formal_audit` or `verus` evidence and log digests.
3. **Check the verifier-key pins.** Confirm the committed verifier-key bytes match the JSON pins
   and the digests printed in `RELEASE-RECORD.md`:

   ```sh
   sha256sum conformance/mainnet/fold_vk.bin conformance/regtest/fold_vk.bin
   ```

   Compare against `fold_vk_sha256` in `conformance/mainnet/fold_vk.json`,
   `conformance/regtest/fold_vk.json`, and `RELEASE-RECORD.md`.
4. **Run the validator self-tests (optional).** To verify the release-record validator and
   `ci/release.sh` orchestration controls locally without running a full release:

   ```sh
   python3 ci/release_record.py selftest
   python3 ci/release_flow_selftest.py
   ```
