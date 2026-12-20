# The release-record verdict counts an absent required lane as passed, and `validate` never re-derives the verdict or checks that the required lane set is present

**Severity**: Info
**Impact**: A `RELEASE-RECORD.json` that omits required soundness lanes (any of the five `STEPS` or any of the seven mutation `RUNNERS`) can carry `"verdict": "COMPLETE"`, and `release_record.py validate` reports "bindings hold" for it. A consumer following RELEASING.md's verification steps cannot tell that the shipped verifier's soundness lanes never ran. No peer-triggered acceptance follows. The gap is in release evidence for the verifier.
**Validation Status**: Plausible
**Location**: `ci/release_record.py:539-552` (`finish_record`), `:598-683` (`validate`), `:316-340` (`attach`), `:805-824` and `:877-889` (selftests that build records with empty `steps` and `mutation_matrices`); `RELEASING.md:104-114`
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-designation-and-build-integrity/verifier-reproducibility-and-designation-consistency/release-record-binding
**Violates security property:** `security-properties.md#verifier-designation-and-build-integrity/verifier-reproducibility-and-designation-consistency/release-record-binding`
**In scope of audit?** Yes. The sub-property requires that the release record "reports a complete verdict only when every required soundness lane ran and passed". Here the verdict is computed only over the lanes the record happens to list, and the consumer-side validator does not check the verdict at all.

## Description

The required lanes are defined in code: `STEPS` (`surface_closure`, `binding_coverage`, `gate_full`, `prover_suite`, `release_acceptance`; `release_record.py:57-63`) and `RUNNERS` (`requirements`, `block_tx24`, `fold_bridge`, `fold_release`, `fold_step`, `fold_wrap`, `registry_index`; `:53`). `gate_full` carries the production fold-VK pin check (`fold_vk_pin: PASS 2/2 production circuits and metadata`) and the heavy acceptance runs. The mutation matrices are the project's evidence that each soundness constraint is load-bearing.

The verdict does not test "every required lane ran and passed". It tests "no lane listed in this JSON is FAIL or MISSING":

```python
# ci/release_record.py:539-552 (finish_record)
failed = [n for n, s in rec["steps"].items() if s["status"] == "FAIL" and s["required"]]
missing = [n for n, s in rec["steps"].items() if s["status"] == "MISSING" and s["required"]]
for r, m in rec["mutation_matrices"].items():
    if m["status"] == "FAIL": failed.append(...)
    elif m["status"] == "INCOMPLETE": missing.append(...)
    elif m["status"] in ("MISSING", "STALE"): missing.append(...)
if rec["node_evidence"]["status"] == "FAIL": failed.append("node_evidence")
elif rec["node_evidence"]["status"] == "MISSING": missing.append("node_evidence")
for net in ("mainnet", "regtest"):
    if not rec["vk"][net]["bytes_match_digest"]: failed.append(...)
rec["failed"], rec["missing"] = failed, missing
rec["verdict"] = "COMPLETE" if not failed and not missing else "INCOMPLETE"
```

Nothing compares `rec["steps"].keys()` with `STEPS` or `rec["mutation_matrices"].keys()` with `RUNNERS`. A step whose entry is absent, or whose `required` flag is `false`, contributes nothing. The repository's own selftest shows this. It builds a record with `"steps": {}, "mutation_matrices": {}` and asserts that `finish_record` returns 0, i.e. `COMPLETE` (`:877-885`: `assert finish_record(release_rec, td) == 0`). It then asserts that `validate` returns 0 on it (`:889`, and likewise `:824` for the formal-attachment variant).

`finish_record` is not only called from `assemble`. `attach`, `attach-formal` and `attach-verus` reload `RELEASE-RECORD.json` from disk and call `finish_record` on whatever it contains (`:316-340`, `:386ff`, `:470ff`). So the verdict is recomputed from the stored JSON, not from what `assemble` ran.

On the consumer side, `validate()` (`:598-683`):
- checks `source.head == HEAD`, `release_trees_hash`, and the VK digests against the tree;
- for each step whose status is `PASS`, checks that the log exists, that its SHA-256 equals the recorded one, and that the required markers are present;
- re-validates node evidence when its status is `PASS`, plus formal and Verus attachments.

It does not:
- recompute the verdict, or compare `rec["verdict"]` with `rec["failed"]`/`rec["missing"]`;
- check that every name in `STEPS` and `RUNNERS` is present with status `PASS`;
- re-check any mutation-matrix entry. The matrix files live under the releaser's `ci/mutants_out/` and are not copied into `release-evidence/<tag>/`, so a consumer cannot check them.

It ends by printing `rec['verdict']` together with "bindings hold".

RELEASING.md's verification procedure is: confirm `source.head`, "verify `verdict` is `COMPLETE`" (read from the JSON field), then run `validate`. Both steps pass for a record that lists none of the required lanes.

This is distinct from the filed `release-record-allow-dirty-yields-complete-verdict`, which is about `--allow-dirty` runs on uncommitted sources. It is also distinct from `linked-fold-verifier-not-bound-to-designated-profile`, which is about the artifact identity fields (`fold_lib_sha256`, features, toolchain) never being compared.

## Attack Scenario and Steps

Not peer-triggered. Release-process scenario:
1. A release run fails or skips `gate_full` (for example, the 470 s production VK-pin bake fails after a circuit change without a rebake) or a mutation matrix comes back `FAIL`/`STALE`.
2. Whoever holds the record removes those entries from `RELEASE-RECORD.json`, or sets their `required` field to `false`, and runs `release_record.py attach --tag T --node-evidence F`. `finish_record` recomputes `COMPLETE` and regenerates `RELEASE-RECORD.md` with a `COMPLETE` headline. Editing `"verdict"` directly also works for the JSON.
3. A consumer checks out the tag, sees `verdict: COMPLETE`, runs `validate`, and gets exit 0, "bindings hold".
4. The same applies, without malice, to a record produced by an older or modified `release_record.py` whose `STEPS`/`RUNNERS` set was smaller. The validator never checks that the record covers today's required set.

**Attack Requirements and Assumptions:**
- Needs whoever writes or publishes the record: an insider or a compromised release machine. No network adversary is involved.
- Realistic because the validator is the only consumer-side check RELEASING.md offers, and it is documented as checking the record's bindings. A reader would reasonably take "bindings hold" plus `COMPLETE` as evidence that the lanes ran.

## Impact on Users

No direct acceptance impact. The release record is the project's stated evidence that the shipped verifier passed its soundness lanes: the production VK-pin freshness check in `gate_full`, the heavy acceptance runs, and the mutation matrices. A `COMPLETE` record that validates can be missing exactly the lanes that would have caught a weakened verifier or a stale pin. Users relying on it get false assurance.

## Technical Details / Code Analysis

Lane definitions (`ci/release_record.py:53-69`):
```python
RUNNERS = ["requirements", "block_tx24", "fold_bridge", "fold_release", "fold_step", "fold_wrap", "registry_index"]
STEPS = {
    "surface_closure":   (["bash", "ci/surface_closure.sh"], ROOT, True),
    "binding_coverage":  (["python3", "ci/check_binding_coverage.py"], ROOT, True),
    "gate_full":         (["bash", "ci/gate.sh"], ROOT, True),
    "prover_suite":      (["cargo", "test", "--release"], os.path.join(ROOT, "prover", "validity"), True),
    "release_acceptance": (["bash", "ci/release_acceptance.sh", "--daemon-only"], ROOT, True),
}
REQUIRED_OUTPUT = {
    "gate_full": ("fold_vk_pin: PASS 2/2 production circuits and metadata",
                  "fold_heavy: PASS 2/2 serial acceptance binaries"),
    ...
}
```

`validate` step loop (`:614-626`). Non-PASS steps are skipped, and absent steps are never looked for:
```python
for n, s in rec["steps"].items():
    if s.get("status") != "PASS":
        continue
    ... log existence / sha256 / REQUIRED_OUTPUT markers ...
```
`validate` contains no reference to `rec["mutation_matrices"]`, `rec["failed"]`, `rec["missing"]`, `STEPS` or `RUNNERS`.

Selftest evidence (`:877-889`):
```python
release_rec = {
    "tag": "verus-selftest", ..., "steps": {}, "mutation_matrices": {},
    "node_evidence": {"status": "PASS", ...}, ...
}
assert finish_record(release_rec, td) == 0          # COMPLETE with no lanes at all
...
assert validate(argparse.Namespace(record=rec_path)) == 0
```

## Reproduction

None executed (no Python run against a git checkout of the target in this container). The repository's own selftest (`python3 ci/release_record.py selftest`) already exercises the behaviour: its Verus-attachment control asserts `finish_record(...) == 0` and `validate(...) == 0` for a record with empty `steps` and `mutation_matrices`. To confirm directly: take any assembled record, delete `steps.gate_full` and one `mutation_matrices` entry, run `attach` with its node evidence, and observe `COMPLETE` and `validate` exit 0.

## Recommendations

- In `finish_record`, derive `missing` from the required sets: every name in `STEPS` with `required=True` and every name in `RUNNERS` must be present with status `PASS`. Otherwise add it to `missing`. Ignore a stored `required` flag in favour of the code's definition.
- In `validate`, recompute the verdict with the same function and report a problem if it differs from `rec["verdict"]`. Also report a problem if any required step or runner is absent or not `PASS`.
- Copy each mutation run's `matrix.json` (and its logs, or their digests) into `release-evidence/<tag>/`, and have `validate` re-check `matrix_sha256` and row verdicts, so the mutation lanes are verifiable by a consumer.
- Change the selftest controls that assert `COMPLETE` on empty `steps`/`mutation_matrices` into negative controls.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
