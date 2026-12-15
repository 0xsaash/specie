#!/usr/bin/env bash
# Production-depth formal audit tier: evidence lanes that do not gate merges.
# It is not part of ci/formal_audit.sh and is not counted in that script's roster.
# It runs the twelve lanes that check production-depth fixtures (ring depth 7, 131 headers).
# Lanes run one at a time by default; PROD_JOBS=n runs n at once.
# Exit 0 only if every lane exits 0 and prints `VERDICT: GREEN`; otherwise exit 1.
# A lane that exits 2 failed a precondition and proved nothing; it is reported as NEVER RAN.
# If FORMAL_AUDIT_OUT_DIR is set, the lane logs and exit codes are copied there.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

PROD_SCRIPTS=(ci/lean/validate_work24_trace.sh ci/lean/validate_refchain_chain.sh ci/lean/validate_refchain_native.sh ci/lean/validate_refchain_pow.sh ci/lean/validate_refchain_prim.sh ci/lean/validate_refchain_ring.sh ci/lean/validate_refchain_parent.sh ci/lean/validate_refchain_block.sh ci/lean/validate_refchain_complete.sh ci/lean/validate_refchain_tx.sh ci/lean/validate_refchain_sig.sh ci/lean/validate_refchain_tip.sh)
JOBS="${PROD_JOBS:-1}"
LOGDIR="$(mktemp -d "${TMPDIR:-/tmp}/specie_formal_audit_production.XXXXXX")"
echo "production tier: ${#PROD_SCRIPTS[@]} lane(s), $JOBS at a time; logs $LOGDIR"

run_one() {
  local lane; lane="$(basename "$1" .sh)"
  bash "$1" > "$LOGDIR/$lane.log" 2>&1
  echo $? > "$LOGDIR/$lane.rc"
}
running=0
for script in "${PROD_SCRIPTS[@]}"; do
  run_one "$script" &
  running=$((running + 1))
  if [ "$running" -ge "$JOBS" ]; then wait -n; running=$((running - 1)); fi
done
wait

lane_reason() {
  local log="$1" r
  [ -f "$log" ] || { printf '(no lane log at all -- the lane never started)'; return; }
  if [ -z "$(grep -vE '^[[:space:]]*$' "$log" 2>/dev/null | head -1)" ]; then
    printf '(the lane log is EMPTY -- a hang, an OOM kill, or a lane killed before it wrote anything)'
    return
  fi
  r=$(grep -E '^VERDICT|LANE RED|FAIL' "$log" 2>/dev/null | head -3 | tr '\n' ' ' | cut -c1-200)
  if [ -n "${r// }" ]; then printf '%s' "$r"; return; fi
  printf '(no verdict line; log tail) %s' \
    "$(grep -vE '^[[:space:]]*$' "$log" | tail -3 | tr '\n' ' ' | cut -c1-200)"
}

lane_kind() { case "$1" in 2) printf 'NEVER RAN';; *) printf 'FAIL';; esac; }

fail=0
never=0
for script in "${PROD_SCRIPTS[@]}"; do
  lane="$(basename "$script" .sh)"
  rc=$(cat "$LOGDIR/$lane.rc" 2>/dev/null || echo missing)
  if [ "$rc" = 0 ] && grep -q '^VERDICT: GREEN' "$LOGDIR/$lane.log"; then
    echo "  ok    $lane"
  else
    printf '  %-9s %s (rc %s): %s\n' "$(lane_kind "$rc")" "$lane" "$rc" "$(lane_reason "$LOGDIR/$lane.log")"
    fail=$((fail + 1))
    [ "$rc" = 2 ] && never=$((never + 1))
  fi
done
if [ -n "${FORMAL_AUDIT_OUT_DIR:-}" ]; then
  mkdir -p "$FORMAL_AUDIT_OUT_DIR"
  cp "$LOGDIR"/*.log "$LOGDIR"/*.rc "$FORMAL_AUDIT_OUT_DIR/" 2>/dev/null || true
  echo "  ..    lane logs preserved in $FORMAL_AUDIT_OUT_DIR ($(ls -1 "$FORMAL_AUDIT_OUT_DIR" | wc -l | tr -d ' ') file(s))"
fi
if [ "$fail" = 0 ]; then echo "==== production tier: GREEN (${#PROD_SCRIPTS[@]} lane(s)) ===="; exit 0; fi
if [ "$never" -gt 0 ]; then
  echo "==== production tier: $never of $fail failing lane(s) exited 2 = NEVER RAN (a precondition, not a"
  echo "     proof). A tier that finishes far faster than its lanes' budget has not proved anything."
fi
echo "==== production tier: RED ($fail of ${#PROD_SCRIPTS[@]}) — NON-GATING: evidence to investigate, merges are not blocked ===="
exit 1
