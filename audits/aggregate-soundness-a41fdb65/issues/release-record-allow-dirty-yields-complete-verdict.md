# A release record assembled with `--allow-dirty` gets a `COMPLETE` verdict and later validates, although its lanes ran on sources that differ from the commit it names

**Severity**: Info
**Impact**: A `COMPLETE`, validating release record can describe gate, prover-suite, mutation-matrix and acceptance runs that executed against uncommitted changes. The record binds the verdict to a commit whose sources were not the ones tested. A consumer following RELEASING.md's verification procedure cannot tell.
**Validation Status**: Plausible
**Location**: `ci/release_record.py:109-112, 501-536, 539-565, 598-640, 1036`; `RELEASING.md:3-4, 52-54, 104-114`; `ci/release.sh:22`
**Found by agent:** sub-property-auditor, batch = security-properties.md#verifier-designation-and-build-integrity/verifier-reproducibility-and-designation-consistency
**Violates security property:** `security-properties.md#verifier-designation-and-build-integrity/verifier-reproducibility-and-designation-consistency/release-record-binding`
**In scope of audit?** Yes, as release-evidence integrity for the shipped verifier: the child requires the record to report "a complete verdict only when every required soundness lane ran and passed" on the source it binds.

## Description

RELEASING.md opens: "A Specie release binds one clean source commit to a machine-checked release record". `ci/release.sh:22` refuses a dirty tree. But the record tool that actually computes and validates the verdict does not enforce cleanliness:

- `assemble()` (`release_record.py:501-505`) refuses a dirty tree only when `--allow-dirty` is absent. With the flag (`:1036`), it runs every required step on the working tree and records `source.dirty_files`.
- `finish_record()` (`:539-565`) computes `verdict = "COMPLETE"` from step, mutation-matrix, node-evidence and VK-digest status only. `dirty_files` is not consulted.
- `validate()` (`:598-640`) checks that the record's head equals `HEAD`, that `release_trees_hash` is unchanged, the VK pins and the step logs. It never looks at `source.dirty_files`.
- `render_md()` does not print `dirty_files`, so the human-readable `RELEASE-RECORD.md` shows `COMPLETE` with no hint that the runs were on a dirty tree. `describe` ends in `-dirty`, which is the only trace.

The documented consumer procedure (RELEASING.md:104-114) is: check out the tag, confirm `source.head` equals `git rev-parse HEAD`, confirm `verdict` is `COMPLETE`, and run `release_record.py validate`. It accepts such a record.

## Attack Scenario and Steps

1. A release operator (or a CI job that passes `--allow-dirty` to get past a stray generated file) runs `python3 ci/release_record.py assemble --tag vX --allow-dirty` with local edits. The edits might be a weakened check in `prover/fold/specie-fold/src/abi.rs`, a changed vendored plonky2 file, or a regenerated pin.
2. All lanes run on the edited tree and pass. The record names commit `C` (HEAD) and says `COMPLETE`.
3. The operator discards or commits the edits differently. A consumer checks out `C`, runs `validate`, gets no problems, and trusts that the lanes passed on `C`. They did not.

**Attack Requirements and Assumptions:**
- Requires an insider or a misconfigured CI using `--allow-dirty`. No network adversary is involved.
- The flag exists precisely so a dirty run can produce a record, and the verdict logic does not penalise it.

## Impact on Users

No direct acceptance impact. The release record is the project's stated evidence that the shipped verifier passed its soundness lanes. A `COMPLETE` record that does not correspond to the named commit undermines that evidence silently.

## Technical Details / Code Analysis

`ci/release_record.py:501-505`:
```python
def assemble(args):
    src = source_info()
    if src["dirty_files"] and not args.allow_dirty:
        print("!! working tree has uncommitted tracked changes — a release record binds a COMMIT:\n   " + ...)
        return 2
```
`ci/release_record.py:539-552` (verdict; no reference to `dirty_files`):
```python
failed = [n for n, s in rec["steps"].items() if s["status"] == "FAIL" and s["required"]]
missing = [n for n, s in rec["steps"].items() if s["status"] == "MISSING" and s["required"]]
...
rec["verdict"] = "COMPLETE" if not failed and not missing else "INCOMPLETE"
```
`validate()` (`:598-640`) contains no check of `rec["source"]["dirty_files"]`.

## Reproduction

None executed (no toolchain). To confirm cheaply: in a git checkout, modify a tracked file. Run `assemble --quick --allow-dirty --tag t` (the quick mode marks the other steps MISSING; to isolate the dirty-tree logic, use the selftest harness pattern at `release_record.py:692ff`, which builds records directly). Then check that `finish_record` yields `COMPLETE` for a record with non-empty `dirty_files` and all steps PASS, and that `validate` reports no problem.

## Recommendations

- In `finish_record`, add `dirty_files` to `failed` (or force `INCOMPLETE`) whenever it is non-empty. Have `validate` report a problem for any record with non-empty `dirty_files`.
- Print `dirty_files` in `RELEASE-RECORD.md`. Keep `--allow-dirty` for diagnostic records only, labelled as such in the verdict.

## Validation Information
[This section is to be filled in only by the issue-validator agent]

DO NOT DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
LEAVE THIS MESSAGE IN PLACE SO THAT ALL AGENTS KNOW NOT TO DEVIATE FROM THIS TEMPLATE (`docs/SECURITY-ISSUE-TEMPLATE.md`).
