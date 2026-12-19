#!/usr/bin/env bash
# Dump a live parent/child pair and the expansion fixtures, then print the Rust-to-Lean
# reconciliation report: which equations matched, which remain unresolved, and the cell a
# deliberate FEE_LO mismatch is detected at. Invoked from builder_gate_check_all.sh so the
# existing builder_gates audit lane owns the live report (no 29th named lane).
# TRACE_DIR defaults to TMPDIR or /tmp. SKIP_DUMP=1 reuses traces already there.
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 9
TRACE_DIR=${TRACE_DIR:-${TMPDIR:-/tmp}}
mkdir -p "$TRACE_DIR"
export PATH="${HOME}/.cargo/bin:${PATH}"

dump() {
  local fx=$1
  local out=$TRACE_DIR/builder_trace_$fx.txt
  echo "dump $fx -> $out"
  ( cd prover/validity && BUILDER_TRACE_OUT="$out" BUILDER_FIXTURE="$fx" cargo test --release --test builder_trace_dump -- --ignored --nocapture ) 2>&1 | grep -E "wrote|error|parent weld|preimage|FAIL" || return 1
}

rc=0
if [[ -z ${SKIP_DUMP:-} ]]; then
  for fx in pair matured has2mat twocb twoout release; do
    dump "$fx" || rc=1
  done
  for fx in spend lock register; do
    if [[ ! -f $TRACE_DIR/builder_trace_$fx.txt ]]; then
      dump "$fx" || rc=1
    fi
  done
fi

python3 ci/lean/reconcile_block_claims.py --live --trace-dir "$TRACE_DIR" || rc=1
exit "$rc"
