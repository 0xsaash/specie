#!/usr/bin/env bash
# Checks the base-fee region of the builder against the Rust prover, on a block whose parent base
# fee exceeds the field prime (2^32-1 > p). The Rust trace must satisfy every AIR constraint, the
# model's columns must equal the prover's cells, and the model-versus-Rust gate diff must match its
# recorded expectation.
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 9
export PATH="$HOME/.cargo/bin:$PATH"
TR=/tmp/builder_trace_basefee.txt
( cd prover/validity && BUILDER_FIXTURE=basefee BUILDER_BF=${BUILDER_BF:-3000000000} BUILDER_TRACE_OUT="$TR" cargo test --release --test builder_trace_dump -- --ignored --nocapture ) 2>&1 | grep -E "^wrote|^error" || exit 1
python3 ci/lean/builder_col_diff.py basefee || exit 1
python3 ci/lean/builder_model_diff.py basefee
