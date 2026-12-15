#!/usr/bin/env bash
# Release acceptance: the production proof and VK checks a release may not skip.
#
#   ci/release_acceptance.sh [--daemon-only]
#
# Runs the out-of-process prover daemon proving block 1 at production FRI (the node's prove path),
# and the mainnet and regtest fold VK pin tests. --daemon-only skips the pin tests, for callers
# whose full gate has already run them. Formal proof reconciliation is separate (ci/formal_audit.sh).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
DAEMON_ONLY=0
case "${1:-}" in
  "") ;;
  --daemon-only) DAEMON_ONLY=1 ;;
  *) echo "usage: $0 [--daemon-only]" >&2; exit 2 ;;
esac
[ "$#" -le 1 ] || { echo "usage: $0 [--daemon-only]" >&2; exit 2; }
LOGDIR="$(mktemp -d "${TMPDIR:-/tmp}/specie-release-acceptance.XXXXXX")"
fail=0
run() {
  echo "==== release acceptance: $1::$2 ===="
  local log="$LOGDIR/$2.log"
  if cargo test --release --test "$1" -- --exact --ignored --nocapture "$2" 2>&1 | tee "$log" &&
     grep -Eq "^test $2 \.\.\. " "$log" &&
     grep -Eq '^test result: ok\. 1 passed; 0 failed; 0 ignored;' "$log"; then
    echo "  PASS  $1::$2"
  else
    echo "  FAIL  $1::$2  (log: $log)"; fail=$((fail+1))
  fi
}
cd "$ROOT/prover/fold/specie-fold"
run server_roundtrip server_prove_block1_roundtrip_prod_fri
if [ "$DAEMON_ONLY" -eq 0 ]; then
  run fold_vk_pin mainnet_fold_vk_pin_matches_the_circuit
  run fold_vk_pin regtest_fold_vk_pin_matches_the_circuit
fi
if [ $fail -ne 0 ]; then echo "==== release acceptance: FAILED ($fail) ===="; exit 1; fi
echo "==== release acceptance: GREEN ===="
