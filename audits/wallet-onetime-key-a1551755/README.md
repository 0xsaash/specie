# Security audit evidence: Wallet one-time-key safety

This folder is the complete record of one AI security audit of Specie. The auditor was an AI model,
Claude Opus 5.5 (claude-opus-5-5), run without a human in the loop by the fourfold audit framework (commit `d8753c7`). It is a
snapshot: the code audited is the commit below, on the dates below. The code has changed since, and findings
fixed later are not marked here.

## What was audited

- **Question:** no WOTS+/XMSS one-time key ever signs two different messages under any sequence of user actions, crashes, restores, rollbacks, multi-device use or a lying node; secret keys stay protected at rest and in transit; and recovery never strands funds the user controls.
- **Code:** Specie commit `a1551755c9646d865f86a794feab7ff2803daa9a` on the public `main` branch (git tree `9da8aecbb07394ffee0dbbeb3224543d2d4c3b22`). The audited source was a
  `git archive` of that commit, SHA-256 `1f7dcd52337b146ca81556a46d827b2f11a0d6c783e82dcf052824761025517e`.
- **Dates (UTC):** 2026-12-20 11:51 to 2026-12-20 21:57.
- **Scope, adversary and out-of-scope areas:** `method/scope-and-threat-model.txt` (the instructions given to the
  auditor when the audit was set up) and `method/TARGET.md` (the auditor's description of the code).

## How it was audited

1. **Set-up:** the auditor read the code and documents and wrote the scope.
2. **Property tree:** it wrote the security properties the code must satisfy (21 top-level, 213 in total), the
   ways each could fail (452 failure modes), the specification statements they rest on and the code that
   implements them (`method/`).
3. **Audit:** it argued every property in batches of four, top-level properties first, then each child on its own
   terms. 55 runs in total; each run's report is in `method/run-reports/`, and each run's full output
   is in `logs/`.
4. **Findings:** each finding was written as a separate file in `issues/`, with severity, impact, code locations,
   the property it breaks, and a scenario or test that would confirm it. Test sketches are in `poc/`.

All 213 properties were audited. The auditor had no compiler and no network access, so it could not build
or run the wallet or its tests, and no finding was confirmed against running wallet code. It could run
Python: two test sketches in `poc/` ran against the wallet's Python state model and the published test
vectors, and their output is included.

## Results

86 findings: 3 Medium, 30 Low, 53 Info. The full list is in `FINDINGS.md`.

## Limits

- Static reading of the wallet code; every finding is plausible, not confirmed against running code.
- One auditor model, one pass. Earlier passes of this audit on older commits are not included.
- Severity is the auditor's own rating.
- The scope file names areas covered by other audits; issues there are out of scope here.

## Contents

- `FINDINGS.md`: index of findings.
- `issues/`: one file per finding, as the auditor wrote it.
- `poc/`: test sketches and scripts the auditor wrote. Two Python scripts were run (output included); the
  others were not.
- `method/`: scope, operator notes on the environment, target description, property tree, failure modes, specification statements, code
  locations, dropped and missing items, blind spots, and per-run reports.
- `logs/`: the auditor's output for every run.
- `MANIFEST.sha256`: SHA-256 of every file in this folder.
