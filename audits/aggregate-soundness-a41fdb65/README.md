# Security audit evidence: Aggregate proof soundness

This folder is the complete record of one AI security audit of Specie. The auditor was an AI model,
Claude Opus 5.5 (claude-opus-5-5), run without a human in the loop. It is a
snapshot: the code audited is the commit below, on the dates below. The code has changed since, and findings
fixed later are not marked here.

## What was audited

- **Question:** a verified aggregate proof implies the chain it covers is valid, and the node only counts verified aggregates as coverage.
- **Code:** Specie integration commit `a41fdb6588fdaf2d6e2d88df4d5364a981a7dae5` (git tree `b2acc58fd395b48dee1ae77ff21b3c1a2844000e`). The audited source was a `git archive`
  of that commit, SHA-256 `c4081d4cb3e7774d53cc84cd62a4352d092e6b6ff6c5946ef5d4b124747ba88b`. This commit was not published; the tree ID identifies its exact content.
- **Dates (UTC):** 2026-12-20 01:44 to 2026-12-20 10:24.
- **Scope, adversary and out-of-scope areas:** `method/scope-and-threat-model.txt` (the instructions given to the
  auditor when the audit was set up) and `method/TARGET.md` (the auditor's description of the code).

## How it was audited

1. **Set-up:** the auditor read the code and documents and wrote the scope.
2. **Property tree:** it wrote the security properties the code must satisfy (4 top-level, 144 in total), the
   ways each could fail (466 failure modes), the specification statements they rest on and the code that
   implements them (`method/`).
3. **Audit:** it argued every property in batches of four, top-level properties first, then each child on its own
   terms. 44 runs in total; each run's report is in `method/run-reports/`, and each run's full output
   is in `logs/`.
4. **Findings:** each finding was written as a separate file in `issues/`, with severity, impact, code locations,
   the property it breaks, and a scenario or test that would confirm it. Test sketches are in `poc/`.

All 144 properties were audited. The auditor read the code only: it had no compiler, no network access and
no way to run tests, so no finding was confirmed by running it.

## Results

36 findings: 3 Low, 33 Info. The full list is in `FINDINGS.md`.

## Limits

- Static reading only; every finding is plausible, not confirmed.
- One auditor model, one pass. Earlier passes of this audit on older commits are not included.
- Severity is the auditor's own rating.
- The scope file names areas covered by other audits; issues there are out of scope here.

## Contents

- `FINDINGS.md`: index of findings.
- `issues/`: one file per finding, as the auditor wrote it.
- `poc/`: test sketches and scripts the auditor wrote; none were run.
- `method/`: scope, target description, property tree, failure modes, specification statements, code
  locations, dropped and missing items, blind spots, and per-run reports.
- `logs/`: the auditor's output for every run.
- `MANIFEST.sha256`: SHA-256 of every file in this folder.
