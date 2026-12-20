# Security audit evidence

AI security audits of Specie. Each folder holds one audit: what was audited, how, every finding as the auditor
wrote it, and the auditor's full output. The auditor was an AI model, Claude Opus 5.5 (claude-opus-5-5), run without a human in the loop.

All audits below examined Specie integration commit `a41fdb65` (git tree `b2acc58fd395b48dee1ae77ff21b3c1a2844000e`). That commit predates the
public history, so it is not in this repository. The audits are a snapshot of that commit; the code has
changed since. Only the latest pass of each audit is included.

| Audit | Dates (UTC) | Properties | Runs | Findings |
|---|---|---|---|---|
| [State consistency](state-consistency-a41fdb65/README.md) | 2026-12-19 to 2026-12-19 | 176 | 41 | 62: 1 Medium, 16 Low, 45 Info |
| [Native and circuit agreement](native-circuit-a41fdb65/README.md) | 2026-12-19 to 2026-12-20 | 176 | 46 | 40: 3 Low, 37 Info |
| [Aggregate proof soundness](aggregate-soundness-a41fdb65/README.md) | 2026-12-20 to 2026-12-20 | 144 | 44 | 36: 3 Low, 33 Info |

`method/` holds the instructions given to the auditor for every run, and the operator's notes about the
environment (static reading only: no compiler, no network).
