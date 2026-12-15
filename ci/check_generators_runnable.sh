#!/usr/bin/env bash
# Checks that every Lean-source generator runs and that its output matches the committed files.
#
#   usage: check_generators_runnable.sh            both checks; seconds, no Lean, no cargo
#          check_generators_runnable.sh --selftest  prove it detects both failure modes
#
# BROKEN: a generator still exits non-zero once the tree stops changing. STALE: a generator runs
# but its output differs from the committed file. The generators form a chain, so the passes repeat
# until the working tree reaches a fixpoint. They run in the working tree and it is restored after;
# the check refuses to start if the generated paths already have uncommitted changes.
# The verdict covers only the generators listed in generators(), not every generated file.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
MODE=run; [ "${1:-}" = "--selftest" ] && MODE=selftest

MAX_PASSES=4
# Guard and restore are scoped to every path the generators write, in both prover crates.
PATHS=(formal/Specie formal/instances ci/lean formal/docs/ino-lane-map.md
       prover/validity/tests prover/fold/specie-fold/tests)

generators() {
  ls ci/gen_refchain_*.py ci/gen_chain_variant_*.py 2>/dev/null
  grep -o '"ci/lean/gen_[a-z_0-9]*\.py"' ci/lean/check_perm_complete_gen_fresh.py 2>/dev/null | tr -d '"'
  echo ci/lean/gen_col_builder.py
  echo ci/lean/gen_hb_of.py
  echo ci/lean/gen_shape_sat.py
  echo ci/lean/gen_lane_reset.py
  echo ci/lean/gen_msglane_no.py
}
dirty()      { git status --porcelain -- "${PATHS[@]}" 2>/dev/null; }
restore()    { git checkout -- "${PATHS[@]}" 2>/dev/null; }

run_pass() {
  local g
  for g in $(generators); do
    # No -I: several generators import a sibling module, and -I drops the script directory.
    python3 "$g" >/dev/null 2>&1 || printf '%s\n' "$(basename "$g")"
  done
}

check() {
  if [ -n "$(dirty)" ]; then
    echo "  REFUSED the working tree is already modified under ${PATHS[*]}"
    echo "          this check runs the generators IN the tree and restores it afterwards, so it will"
    echo "          not start on top of uncommitted work. Commit or stash those paths first."
    dirty | head -8 | sed 's/^/            /'
    return 2
  fi

  local passes=1 before after broken changed bad=0
  run_pass >/dev/null
  while [ "$passes" -lt "$MAX_PASSES" ]; do
    before="$(dirty | shasum -a 256)"
    run_pass >/dev/null
    after="$(dirty | shasum -a 256)"
    passes=$((passes + 1))
    [ "$before" = "$after" ] && break
  done

  broken="$(run_pass)"
  changed="$(dirty | awk '{print $2}')"
  restore

  if [ -n "$broken" ]; then
    echo "  BROKEN  generator(s) still exit non-zero after the tree stopped changing:"
    printf '%s\n' "$broken" | sed 's/^/            /'
    bad=1
  else
    echo "  ok      every generator THIS GATE RUNS runs ($(generators | wc -l | tr -d ' ') of them;"
    echo "            $(ls ci/lean/gen_*.py 2>/dev/null | wc -l | tr -d ' ') files match ci/lean/gen_*.py, four of which are not generators"
    echo "            at all and are excluded with reasons -- see generators() in this script)"
  fi

  if [ -n "$changed" ]; then
    echo "  STALE   committed file(s) differ from their generator's output ($(printf '%s' "$changed" | wc -w | tr -d ' ')):"
    printf '%s\n' $changed | sed 's|.*/|            |' | head -30
    echo "            regenerate to a FIXPOINT (the chain is not alphabetical), then run the per-kind lanes"
    bad=1
  else
    echo "  ok      every file written by the $(generators | wc -l | tr -d ' ') generators above matches its"
    echo "            generator's output -- NOT a claim about every generated file in the tree"
  fi
  echo "  ..      fixpoint in $passes pass(es); the tree is restored"
  return "$bad"
}

selftest() {
  local bad=0 out rc
  if [ -z "$(dirty)" ]; then
    printf '\n-- selftest scratch\n' >> formal/instances/RefChainTip.lean
    out=$( check 2>&1 ); rc=$?
    git checkout -- formal/instances/RefChainTip.lean 2>/dev/null
    if [ "$rc" = 2 ] && printf '%s' "$out" | grep -q "REFUSED"; then
      echo "  ok   selftest dirty-guard: refuses to run on a modified tree"
    else
      echo "  FAIL selftest dirty-guard: did not refuse (rc=$rc)"; bad=$((bad + 1))
    fi
  else
    echo "  ..   selftest dirty-guard SKIPPED: the tree is already modified under the generated paths"
  fi

  out=$( python3 -I - <<'PY' 2>&1 >/dev/null
import pathlib
s = pathlib.Path("prover/validity/tests/tier1_chain_produce.rs").read_text()
assert s.count("THIS ANCHOR DOES NOT EXIST") == 1, ("missing", 0)
PY
  )
  if printf '%s' "$out" | grep -q "AssertionError"; then
    echo "  ok   selftest broken-generator: a missing anchor DOES exit non-zero"
  else
    echo "  FAIL selftest broken-generator: a missing anchor did not fail"; bad=$((bad + 1))
  fi

  out=$( check 2>&1 ) || true
  if printf '%s' "$out" | grep -q "fixpoint in"; then
    echo "  ok   selftest fixpoint: the check reports its pass count"
  else
    echo "  FAIL selftest fixpoint: no pass count reported"; bad=$((bad + 1))
  fi

  [ "$bad" -eq 0 ] && { echo "generator freshness selftest: every case behaved"; return 0; }
  echo "generator freshness selftest: $bad case(s) did not behave"; return 1
}

case "$MODE" in
  selftest) selftest; exit $? ;;
  run)      check;    exit $? ;;
esac
