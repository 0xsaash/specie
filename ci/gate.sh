#!/usr/bin/env bash
# Combined local and release gate for the monorepo.
# The prover and node keep their own build systems and component gates; this driver runs both
# and reports both verdicts.
# Usage: GATE_TIER=fast|full ci/gate.sh [--plan|--selftest]
# NODE_GATE_TIER overrides the node tier. With GATE_SHARD_BASE set, the full gate is run as
# remote shards through ci/full_gate_shards.py (output directory in GATE_SHARD_OUT).
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TIER="${GATE_TIER:-fast}"
case "$TIER" in
  fast|full) ;;
  *) echo "GATE_TIER must be fast|full (got '$TIER')" >&2; exit 2 ;;
esac
NODE_TIER="${NODE_GATE_TIER:-$TIER}"
case "$NODE_TIER" in
  fast|full) ;;
  *) echo "NODE_GATE_TIER must be fast|full (got '$NODE_TIER')" >&2; exit 2 ;;
esac

if [ "${1:-}" = --plan ]; then
  printf 'tier=%s\n' "$TIER"
  printf 'node_ctest_tier=%s\n' "${NODE_CTEST_TIER:-full}"
  printf 'preflight: python3 ci/check_genesis_network_pins.py\n'
  if [ -n "${GATE_SHARD_BASE:-}" ]; then
    printf 'full gate: python3 ci/full_gate_shards.py --out %s\n' "${GATE_SHARD_OUT:-<required>}"
  else
    printf 'prover: GATE_TIER=%s bash ci/prover-gate.sh\n' "$TIER"
    printf 'node:   NODE_GATE_TIER=%s bash ci/node-gate.sh\n' "$NODE_TIER"
  fi
  exit 0
fi

failures=()
run_component() {
  local name="$1" started rc shown_tier="$TIER"
  shift
  started=$(date +%s)
  [ "$name" = node ] && shown_tier="$NODE_TIER"
  echo "== monorepo component: $name (tier=$shown_tier) =="
  "$@"
  rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "  [PASS] $name ($(( $(date +%s) - started ))s)"
  else
    echo "  [FAIL] $name (exit $rc, $(( $(date +%s) - started ))s)"
    failures+=("$name:$rc")
  fi
}

if [ "${1:-}" = --selftest ]; then
  run_component control-pass true
  run_component control-fail false
  if [ "${#failures[@]}" -eq 1 ] && [ "${failures[0]}" = control-fail:1 ]; then
    echo "gate aggregation selftest: GREEN (a failed component was counted after the passing one)"
    exit 0
  fi
  echo "gate aggregation selftest: FAILED (${failures[*]})" >&2
  exit 1
fi
if [ $# -ne 0 ]; then
  echo "usage: GATE_TIER=fast|full ci/gate.sh [--plan|--selftest]" >&2
  exit 2
fi

cd "$ROOT" || exit 1
python3 "$ROOT/ci/check_genesis_network_pins.py" || exit 1
if [ -n "${GATE_SHARD_BASE:-}" ]; then
  [ "$TIER" = full ] && [ "$NODE_TIER" = full ] || {
    echo "sharded gate requires full prover and node tiers" >&2; exit 2;
  }
  [ -n "${GATE_SHARD_OUT:-}" ] || { echo "set GATE_SHARD_OUT" >&2; exit 2; }
  exec python3 "$ROOT/ci/full_gate_shards.py" --out "$GATE_SHARD_OUT"
fi
run_component prover env GATE_TIER="$TIER" bash "$ROOT/ci/prover-gate.sh"
run_component node env NODE_GATE_TIER="$NODE_TIER" bash "$ROOT/ci/node-gate.sh"

if [ "${#failures[@]}" -ne 0 ]; then
  echo "monorepo gate: FAILED — ${#failures[@]} component(s): ${failures[*]}"
  exit 1
fi
echo "monorepo gate: GREEN (prover tier=$TIER and node tier=$NODE_TIER both passed)"
