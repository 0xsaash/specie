#!/usr/bin/env bash
# Checks the Lean wiring model against the Rust trace builder, fixture by fixture.
# Regenerates the Lean check file, then for each of the spend, lock and register fixtures dumps
# the Rust trace and runs formal/drivers/BuilderWiredCheck.lean on it. Fails unless every fixture reports
# 0 blocks differing. Needs `lake build Specie` first. BUILDER_TRACE_OUT overrides the trace path.
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 9
python3 ci/lean/gen_builder_wired_check.py || exit 1
rc=0
for fx in spend lock register; do
  TR=${BUILDER_TRACE_OUT:-${TMPDIR:-/tmp}/builder_trace_$fx.txt}
  dump=$( cd prover/validity && BUILDER_FIXTURE=$fx BUILDER_TRACE_OUT="$TR" cargo test --release --test builder_trace_dump -- --ignored --nocapture 2>&1 ) || { printf '%s\n' "$dump" >&2; exit 1; }
  if ! grep -F "wrote $TR: $fx," <<< "$dump"; then
    printf 'Missing %s trace confirmation in cargo output:\n%s\n' "$fx" "$dump" >&2
    exit 1
  fi
  out=$( cd formal && lake env lean --run drivers/BuilderWiredCheck.lean "$TR" | tail -1 ) || exit 1
  echo "$fx: $out"
  grep -Eq '^perm wiring check: [1-9][0-9]* block-rows, 0 blocks differ$' <<< "$out" || rc=1
done
exit $rc
