#!/usr/bin/env bash
# AIR constraint mutation sweep. Instruments one AIR, builds once, then for each constraint K runs
# the named soundness test(s) with MUT_SKIP=K.
# KILLED: a test failed, so the constraint is load-bearing and covered.
# SURVIVED: all tests passed (a coverage gap or a redundant constraint).
#
# Usage: mutation_run.sh <air_file_rel_to_prover> <test1> [test2 ...]
#   e.g. mutation_run.sh src/air/registry_transition24.rs pq_w24_registry
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
AIR="$1"; shift
TESTS=("$@")
TOOL=tools/mutate_air.py

N=$(python3 "$TOOL" instrument "$AIR") || { echo "instrument failed"; exit 1; }
echo "instrumented $AIR: $N constraints"
trap 'python3 "$TOOL" restore "$AIR" >/dev/null 2>&1' EXIT

if ! cargo test --release --no-run "${TESTS[@]/#/--test }" >/tmp/mut_build.log 2>&1; then
  cargo test --release --no-run >/tmp/mut_build.log 2>&1 || { echo "build failed (see /tmp/mut_build.log)"; exit 1; }
fi
echo "built instrumented crate"

runtests() {
  local ok=1
  for t in "${TESTS[@]}"; do
    if [ "$1" = "none" ]; then
      if ! cargo test --release --test "$t" >/tmp/mut_t.log 2>&1; then ok=0; fi
    else
      if ! MUT_SKIP="$1" cargo test --release --test "$t" >/tmp/mut_t.log 2>&1; then ok=0; fi
    fi
  done
  echo $ok
}

base=$(runtests none)
if [ "$base" != "1" ]; then echo "BASELINE RED (instrumented) — aborting"; exit 1; fi
echo "baseline (no skip): all tests GREEN"
echo

killed=0; survived=();
for ((k=0; k<N; k++)); do
  r=$(runtests "$k")
  if [ "$r" = "1" ]; then
    echo "  K=$k  SURVIVED  (no test distinguishes this constraint)"
    survived+=("$k")
  else
    echo "  K=$k  killed"
    killed=$((killed+1))
  fi
done

echo
echo "==== MUTATION REPORT: $AIR ===="
echo "constraints: $N | killed: $killed | survived: ${#survived[@]}"
if [ "${#survived[@]}" -gt 0 ]; then
  echo "SURVIVORS (coverage gaps or redundant constraints): ${survived[*]}"
fi
