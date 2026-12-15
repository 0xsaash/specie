#!/usr/bin/env bash
# Run progressively broader checks for one area, cheapest first.
#
#   rung 0   static gates
#   rung 1   cargo check
#   rung 2   circuit build checks
#   rung 3   the area's witness lane
#   rung 4   the full fold lane
#
# Usage:  ci/probe.sh <area>            area = welds | cabi | fold | block | net | all
#         ci/probe.sh welds --rung 0    stop after the static gates
# This script runs rungs 0-2 (default stop is rung 2); a red rung stops the run.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
for crate in validity fold; do
  [ -f "$ROOT/prover/$crate/Cargo.toml" ] || {
    echo "probe: missing prover/$crate/Cargo.toml" >&2
    exit 2
  }
done
AREA="${1:-all}"; shift || true
MAXRUNG=2
while [ $# -gt 0 ]; do case "$1" in --rung) MAXRUNG="$2"; shift 2;; *) echo "unknown arg $1"; exit 2;; esac; done

case "$AREA" in
  welds)  SUITES="bridge_aggregate_identity_vk bridge_pi_weld_gate bridge_opfold_slot_pins" ;;
  cabi)   SUITES="cabi_network_and_atomicity" ;;
  fold)   SUITES="fold_step_pi_weld_gate consensus_composition network_binding_negatives" ;;
  block)  SUITES="balance_direction_obligations preprocessed_pin_negative" ;;
  net)    SUITES="bridge_regtest_maturation_fold consensus_gate" ;;
  all)    SUITES="bridge_aggregate_identity_vk bridge_pi_weld_gate fold_step_pi_weld_gate consensus_composition" ;;
  *) echo "unknown area '$AREA' (welds | cabi | fold | block | net | all)"; exit 2 ;;
esac

fail=0
LOGD="${PROBE_LOGDIR:-/tmp/specie_probe.$$}"
mkdir -p "$LOGD"

echo "==== rung 0: cheap guards and release-flow selftest ===="
{
  python3 -m unittest discover -s "$ROOT/ci/prover_checks" -p 'test_*.py' -v &&
  python3 "$ROOT/ci/release_flow_selftest.py" -v
} > "$LOGD/cheap_checks.log" 2>&1
rc=$?
if [ "$rc" -eq 0 ]; then
  echo "  cheap checks: passed"
else
  echo "  FAILED cheap checks (exit $rc)"
  sed -n '1,20p' "$LOGD/cheap_checks.log" | sed 's/^/           /'
  fail=$((fail+1))
fi
if [ "$fail" -gt 0 ]; then
  echo ""; echo "rung 0 RED ($fail gate(s)) — every rung above it would only re-find this more slowly."
  echo "logs: $LOGD"
  exit 1
fi
if [ "$MAXRUNG" -lt 1 ]; then
  echo ""; echo "stopped at rung 0. rung 1 is \`cargo check\`, ~1 min."
  exit 0
fi

echo ""
echo "==== rung 1: cargo check, all targets (~1 min) ===="
for crate in validity fold; do
  ( cd "$ROOT/prover/$crate" && cargo check --release --all-targets ) > "$LOGD/check-$crate.log" 2>&1
  rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "  ok     $crate"
  else
    echo "  FAILED $crate (cargo exit $rc, $(grep -cE '^error' "$LOGD/check-$crate.log") error line(s))"
    grep -E "^error" -A 6 "$LOGD/check-$crate.log" | head -20 | sed 's/^/           /'
    fail=$((fail+1))
  fi
done
if [ "$fail" -gt 0 ]; then
  echo ""; echo "rung 1 RED — rung 2 would only re-find this more slowly. Fix and re-run."
  echo "logs: $LOGD"
  exit 1
fi
if [ "$MAXRUNG" -lt 2 ]; then
  echo ""; echo "stopped at rung 1. rung 2 is the build-time gates, ~20 min for area '$AREA'."
  exit 0
fi

echo ""
echo "==== rung 2: build-time gates for '$AREA' (~20 min on an idle box) ===="
echo "     suites: $SUITES"
for s in $SUITES; do
  ( cd "$ROOT/prover/fold/specie-fold" && cargo test --release --test "$s" -- --nocapture ) > "$LOGD/$s.log" 2>&1
  rc=$?
  res=$(grep -aE "^test result" "$LOGD/$s.log" | tail -1)
  if [ $rc -eq 0 ]; then
    echo "  ok     $s — ${res:-no result line}"
  else
    echo "  FAILED $s — ${res:-NO RESULT LINE (a crash, not a failure)}"
    grep -aE "PI-WELD GATE|was set twice|panicked at|assertion .* failed" "$LOGD/$s.log" | head -4 | sed 's/^/           /'
    fail=$((fail+1))
  fi
done
echo ""
echo "logs: $LOGD"
if [ "$fail" -gt 0 ]; then
  echo "rung 2 RED — rung 3 (the ~4 h area lane) would re-find this. Fix first."
  exit 1
fi
echo "rungs 0-2 GREEN for '$AREA'. rung 3 is the area lane (~4 h); it tests witness-level behaviour that"
echo "nothing above can reach — proofs, negatives, fixtures — so it is the next real signal, not a formality."
