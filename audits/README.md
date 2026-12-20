# Security audit evidence

AI security audits of Specie. Each folder holds one audit: what was audited, how, every finding as the auditor
wrote it, and the auditor's full output. The auditor was an AI model, Claude Opus 5.5 (claude-opus-5-5), run without a human in the loop.

Each audit examined the commit named in its row. `a41fdb65` (git tree `b2acc58fd395b48dee1ae77ff21b3c1a2844000e`)
predates the public history, so it is not in this repository; `a1551755` is on `main`. The audits are snapshots
of those commits; the code has changed since. Only the latest pass of each audit is included.

| Audit | Commit | Dates (UTC) | Properties | Runs | Findings |
|---|---|---|---|---|---|
| [State consistency](state-consistency-a41fdb65/README.md) | `a41fdb65` | 2026-12-19 | 176 | 41 | 62: 1 Medium, 16 Low, 45 Info |
| [Native and circuit agreement](native-circuit-a41fdb65/README.md) | `a41fdb65` | 2026-12-19 to 2026-12-20 | 176 | 46 | 40: 3 Low, 37 Info |
| [Aggregate proof soundness](aggregate-soundness-a41fdb65/README.md) | `a41fdb65` | 2026-12-20 | 144 | 44 | 36: 3 Low, 33 Info |
| [Wallet one-time-key safety](wallet-onetime-key-a1551755/README.md) | `a1551755` | 2026-12-20 | 213 | 55 | 86: 3 Medium, 30 Low, 53 Info |

`method/` holds the instructions given to the auditor for every run, and the operator's notes about the
environment for the `a41fdb65` audits (static reading only: no compiler, no network). The wallet audit's notes are in
its own `method/` folder.
