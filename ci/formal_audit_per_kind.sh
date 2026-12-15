#!/usr/bin/env bash
# Opt-in tier of per-fixture non-vacuity lanes. Not part of ci/formal_audit.sh.
#
# Each lane is a tip-sized Lean run (about 85 min) over one variant chain fixture, for example
# one with two coinbase outputs. It is evidence that the general theorem's premises are jointly
# satisfiable for that kind of block, so it changes only when a fixture or its generator does.
# Run it after such a change or on a schedule; the release audit does not wait for it.
# ci/check_audit_roster.sh pins that every lane script is declared here and never run by the audit.
#
# Lanes run one at a time by default (a tip-sized run is memory-heavy); J2_JOBS=n runs n at once.
# Exit 0 only if every lane printed `VERDICT: GREEN`.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

J2_SCRIPTS=(ci/lean/validate_refchain_tip_two_coinbase_outputs.sh ci/lean/validate_refchain_tip_three_output_spend.sh ci/lean/validate_refchain_tip_register.sh ci/lean/validate_refchain_tip_lock.sh ci/lean/validate_refchain_tip_two_matured_coins.sh ci/lean/validate_refchain_tip_release.sh)
JOBS="${J2_JOBS:-1}"
LOGDIR="$(mktemp -d "${TMPDIR:-/tmp}/specie_formal_audit_per_kind.XXXXXX")"
echo "J2 tier: ${#J2_SCRIPTS[@]} lane(s), $JOBS at a time; logs $LOGDIR"

run_one() {
  local lane; lane="$(basename "$1" .sh)"
  bash "$1" > "$LOGDIR/$lane.log" 2>&1
  echo $? > "$LOGDIR/$lane.rc"
}
running=0
for script in "${J2_SCRIPTS[@]}"; do
  run_one "$script" &
  running=$((running + 1))
  if [ "$running" -ge "$JOBS" ]; then wait -n; running=$((running - 1)); fi
done
wait

fail=0
for script in "${J2_SCRIPTS[@]}"; do
  lane="$(basename "$script" .sh)"
  rc=$(cat "$LOGDIR/$lane.rc" 2>/dev/null || echo missing)
  if [ "$rc" = 0 ] && grep -q '^VERDICT: GREEN' "$LOGDIR/$lane.log"; then
    echo "  ok    $lane"
  else
    echo "  FAIL  $lane (rc $rc): $(grep -E '^VERDICT|LANE RED|FAIL' "$LOGDIR/$lane.log" | head -3 | tr '\n' ' ' | cut -c1-200)"
    fail=$((fail + 1))
  fi
done
if [ "$fail" = 0 ]; then echo "==== J2 tier: GREEN (${#J2_SCRIPTS[@]} lane(s)) ===="; exit 0; fi
echo "==== J2 tier: RED ($fail of ${#J2_SCRIPTS[@]}) ===="
exit 1
