#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Runs all 14 isolated Verus verification suites under --no-cheating (including enforced
# file SHA-256 pins, 22+1 verbatim whole-body checks, and 84 negative mutation controls).
# Pass --with-diff-tests to also run formal/verus/diff_tests against the production crates.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"
WITH_DIFF=0

for arg in "$@"; do
  case "$arg" in
    --with-diff-tests) WITH_DIFF=1 ;;
    *) echo "usage: $0 [--with-diff-tests]" >&2; exit 2 ;;
  esac
done

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

SUITES=(
  base_fee
  relayer_wire
  fold_abi
  tx_wire
  fold_screen
  history_mmr
  state_machine_econ
  header_pow
  difficulty_asert
  xmss_wots
  domain_and_order
  state_allocator_journal
  bridge_release
  wallet_kdf
)

for suite in "${SUITES[@]}"; do
  echo "============================================================"
  echo "SUITE: formal/verus/$suite"
  echo "============================================================"
  VERUS="$VERUS_BIN" bash "$SCRIPT_DIR/$suite/verify.sh"
done

if [[ "$WITH_DIFF" -eq 1 ]]; then
  echo "============================================================"
  echo "DIFFERENTIAL TESTS: formal/verus/diff_tests"
  echo "============================================================"
  (cd "$SCRIPT_DIR/../.." && cargo test --locked --manifest-path formal/verus/diff_tests/Cargo.toml)
fi

echo "============================================================"
echo "ALL ${#SUITES[@]} VERUS SUITES PASSED"
echo "============================================================"
