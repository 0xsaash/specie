#!/usr/bin/env bash
# Evaluate every owed gate on the constructed trace of a fixture and compare the violated set
# with the pin.
# BUILDER_FIXTURE=spend|lock|register picks the fixture (default spend); each fixture has its
# own pin ci/lean/builder_gate_check.<fixture>.expected. Set SKIP_GEN to skip regenerating the
# Lean checker; BUILDER_TRACE_OUT overrides the trace path.
# Needs a built Specie (`lake build Specie`) and the Rust toolchain. See gen_builder_gate_check.py.
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 9
work=${TMPDIR:-/tmp}
FX=${BUILDER_FIXTURE:-spend}
TR=${BUILDER_TRACE_OUT:-$work/builder_trace_$FX.txt}
EXP=ci/lean/builder_gate_check.$FX.expected
[ -n "${SKIP_GEN:-}" ] || python3 ci/lean/gen_builder_gate_check.py || exit 1
( cd prover/validity && BUILDER_TRACE_OUT="$TR" BUILDER_FIXTURE="$FX" cargo test --release --test builder_trace_dump -- --ignored --nocapture ) 2>&1 | grep -E "wrote|error" || exit 1
( cd formal && lake env lean --run drivers/BuilderGateCheck.lean "$TR" ) | tee "$work/builder_gate_check.$FX.out" || exit 1
grep -Eq '^gates violated: [0-9]+ of [1-9][0-9]*$' "$work/builder_gate_check.$FX.out" || exit 1
grep '^VIOLATED' "$work/builder_gate_check.$FX.out" | sed 's/^VIOLATED //; s/:.*//' | sort > "$work/builder_gate_check.$FX.now"
if diff -u "$EXP" "$work/builder_gate_check.$FX.now"; then
  echo "builder gate check: the violated set matches the pin"
else
  echo "FAIL  the set of owed gates the construction violates changed (see diff)"; exit 1
fi
