#!/usr/bin/env bash
# Check the pinned owed gates for each fixture. With --with-message-lane, also check every
# message-lane gate on that same trace. FIXTURES defaults to spend, lock and register.
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 9
work=${TMPDIR:-/tmp}
with_lane=0
case "${1:-}" in
  "") ;;
  --with-message-lane) with_lane=1 ;;
  *) echo "usage: $0 [--with-message-lane]" >&2; exit 2 ;;
esac
python3 ci/lean/gen_builder_gate_check.py || exit 1
if (( with_lane )); then python3 ci/lean/gen_builder_gate_check.py lane || exit 1; fi

check_fixture() {
  local fx=$1 trace=${BUILDER_TRACE_OUT:-$work/builder_trace_$1.txt}
  BUILDER_TRACE_OUT="$trace" SKIP_GEN=1 BUILDER_FIXTURE="$fx" bash ci/lean/builder_gate_check.sh || return 1
  if (( with_lane )); then
    (cd formal && lake env lean --run drivers/BuilderLaneCheck.lean "$trace") > "$work/builder_lane.$fx.log" || return 1
    tail -1 "$work/builder_lane.$fx.log"
    grep -Eq '^gates violated: 0 of [1-9][0-9]*$' "$work/builder_lane.$fx.log" || return 1
  fi
}

rc=0
fixtures=${FIXTURES:-spend lock register}
: > "$work/builder_gate_check_all.rc"
pids=()
for fx in $fixtures; do
  (
    check_fixture "$fx"
    status=$?
    echo "$fx rc=$status" >> "$work/builder_gate_check_all.rc"
    exit "$status"
  ) > "$work/builder_gate_check_all.$fx.log" 2>&1 &
  # An explicit output path is shared by the fixtures.
  if [[ -n ${BUILDER_TRACE_OUT:-} ]]; then
    wait "$!" || rc=1
  else
    pids+=("$!")
  fi
done
for pid in "${pids[@]}"; do wait "$pid" || rc=1; done
for fx in $fixtures; do
  echo "== $fx"
  tail -3 "$work/builder_gate_check_all.$fx.log"
done
if [[ -z ${SKIP_LIVE_RECONCILE:-} ]]; then
  echo "== live reconcile (parent/child + expansion fixtures)"
  TRACE_DIR=${TRACE_DIR:-$work} bash ci/lean/reconcile_live.sh || rc=1
fi
exit "$rc"
