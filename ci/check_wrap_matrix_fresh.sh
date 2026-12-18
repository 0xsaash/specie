#!/usr/bin/env bash
# Checks that the wrap-verifier mutation matrix was audited at the deployed FRI profile.
# Compares the profile recorded in ci/wrap_matrix_evidence.pin (blowup, queries, pow) with the PROD
# triple in prover/fold/specie-fold/src/config.rs. If they differ, the recorded matrix result
# does not describe the deployed verifier; re-run
# `SPECIE_FOLD_PROD=1 python3 ci/mutants_fold_wrap.py` on the Linux canonical runner,
# then refresh the pin.
# Cheap (grep + git hash only, does not run the matrix). Exit 0: fresh. 1: stale. 2: unreadable.
# Pass --strict to also fail when the pin's evidence_hash differs from HEAD's fold_wrap inputs.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
STRICT=0
case "${1:-}" in
  "") ;;
  --strict) STRICT=1 ;;
  *) echo "usage: $0 [--strict]" >&2; exit 2 ;;
esac
PIN=ci/wrap_matrix_evidence.pin
CFG=prover/fold/specie-fold/src/config.rs

[ -r "$PIN" ] || { echo "check_wrap_matrix_fresh: missing $PIN"; exit 2; }
[ -r "$CFG" ] || { echo "check_wrap_matrix_fresh: missing $CFG"; exit 2; }

pin_field() { grep -oE "^$1=[0-9]+" "$PIN" | head -1 | cut -d= -f2; }
cfg_const() { grep -oE "PROD_$1: usize = [0-9]+" "$CFG" | grep -oE "[0-9]+" | tail -1; }

pb=$(pin_field blowup);  pq=$(pin_field queries);  pp=$(pin_field pow)
cb=$(cfg_const LOG_BLOWUP); cq=$(cfg_const NUM_QUERIES); cp=$(cfg_const POW_BITS)

for pair in "pin.blowup=$pb" "pin.queries=$pq" "pin.pow=$pp" \
            "config.LOG_BLOWUP=$cb" "config.NUM_QUERIES=$cq" "config.POW_BITS=$cp"; do
  case "$pair" in *=) echo "check_wrap_matrix_fresh: could not parse ${pair%=} (pin or config.rs format changed)"; exit 2;; esac
done

if [ "$pb" = "$cb" ] && [ "$pq" = "$cq" ] && [ "$pp" = "$cp" ]; then
  pin_eh="$(grep -oE '^evidence_hash=[0-9a-f]+' "$PIN" | head -1 | cut -d= -f2 || true)"
  cur_eh="$(python3 -c 'import subprocess, sys; sys.path.insert(0, "ci"); import mutants_lib; h = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(); print(mutants_lib.evidence_hash("fold_wrap", h))' 2>/dev/null || true)"
  if [ -n "$pin_eh" ] && [ -n "$cur_eh" ] && [ "$pin_eh" != "$cur_eh" ]; then
    echo "  NOTE: wrap-verifier evidence_hash drifted (pin ${pin_eh:0:12} != HEAD ${cur_eh:0:12}); release record requires a fresh fold_wrap run."
    if [ "$STRICT" -eq 1 ]; then
      echo "==== STALE wrap-verifier matrix evidence (--strict: evidence_hash mismatch) ===="
      exit 1
    fi
  fi
  echo "==== wrap-verifier matrix evidence is FRESH — audited profile (blowup $pb / $pq queries / pow $pp) == config.rs PROD triple ===="
  exit 0
fi

echo "==== STALE wrap-verifier matrix evidence — the deployed FRI profile changed since the audit ===="
echo "  audited (ci/wrap_matrix_evidence.pin):   blowup=$pb queries=$pq pow=$pp"
echo "  deployed (config.rs PROD triple):        blowup=$cb queries=$cq pow=$cp"
echo "  Re-run: SPECIE_FOLD_PROD=1 python3 ci/mutants_fold_wrap.py, then refresh the pin + the archived tracker."
exit 1
