# Banded XMSS TLA+ Model

Finite-state TLA+ specification of the Banded XMSS signer and
retire-before-export handoff protocol described in
`docs/papers/specie-banded-xmss.tex` (§§2–5).

## Files

- `BandedXMSS.tla` — state machine covering three-band leaf partitioning
  ($N = 6$: $\mathcal{B}_{\mathrm{norm}} = \{0,1\}$,
  $\mathcal{B}_{\mathrm{eol}} = \{2\}$,
  $\mathcal{B}_{\mathrm{rec}} = \{3,4,5\}$), three installations
  $\{A, B, C\}$, two digests $\{d_1, d_2\}$, split commit-before-emit
  monotonic signing with pre-broadcast crash and exact replay, unordered
  Band-3 evacuation across restarts, passive backup export/import,
  retire-before-export handoffs (with drop, redelivery, and mid-handoff
  destination loss), and offline resurrection of $A$ after $B$ enters
  recovery.
- `BandedXMSS.cfg` — exhaustive safety check (`TypeOK`, `NoLeafReuse`,
  `SingleActiveNormalWriter`, `BandDisjointness`, `WriteAheadBarrier`,
  `MonotoneEpochNoRollback`, `PassiveBackupNeverPromotes`, and the
  write-once property `BindingPersistent`), bounded by
  $|\mathit{emitted}| \le 4$ and $|\mathit{channel}| \le 2$.
- `mutant-emit-before-retire.cfg`, `mutant-passive-promotes.cfg`,
  `mutant-no-first-loss-guard.cfg`, `mutant-store-rollback.cfg` —
  negative controls confirming that TLC catches missing retirement
  before transfer emission (depth 4), illegal promotion from passive
  backups (depth 3), omitting the human-attestation first-loss guard
  (violating `NoLeafReuse` at depth 5), and local store rollback of an
  active signer (violating `NoLeafReuse` at depth 6).
- `witness-handoff.cfg`, `witness-desc.cfg`, `witness-replay.cfg`,
  `witness-resurface.cfg` — negated-invariant reachability witnesses
  confirming non-vacuity of chained $A \to B \to C$ handoffs (depth 7),
  descending Band-3 allocation ($5 \to \text{restart} \to 3$ with
  $c = 0$ preserved, depth 5), pre-broadcast crash + replay (depth 4),
  and offline resurrection of $A$ (depth 3).
- `run_tlc.sh` — runner script executing the intact check, all four
  mutants, and all four witnesses.

## Reproducing

Requires Java 21+ and `tla2tools.jar` (TLA+ Tools):

```bash
TLA2TOOLS_JAR=/path/to/tla2tools.jar \
  TLC_WORKERS=auto \
  TLC_JAVA_OPTS="-Xmx64G -XX:+UseParallelGC" \
  bash formal/banded-xmss/run_tlc.sh
```

Logs are written to `${TLC_OUT_DIR:-/tmp/banded-xmss-tlc}`. On a
2.20 GHz Intel Xeon E5-2630 v4 host (24 TLC workers, 58 GB heap), the
intact run explores 465,654,076 generated states (48,178,142 distinct,
diameter 22) in 9 min 18 s with 0 errors, catches all four mutants, and
reaches all four witnesses.
