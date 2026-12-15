#!/usr/bin/env bash
# Fuzzes DeserializeBlockBody and checks that canonical serialization round-trips.
# Builds a libFuzzer binary from the body codec and signature-verify sources, then runs it with a
# run or time budget. Runs in the nightly lane; skips if no fuzzer-capable clang is found.
#
# Usage:
#   ci/tx_body_fuzz.sh                 # default 2,000,000 runs
#   ci/tx_body_fuzz.sh --runs N        # fixed iteration budget
#   ci/tx_body_fuzz.sh --time SECONDS  # wall-clock budget
set -u
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

source "$REPO_ROOT/ci/fuzz_toolchain.sh"
select_fuzz_toolchain "$REPO_ROOT" || exit 2
[ -n "$FUZZ_CXX" ] || exit 0

LIMIT="-runs=2000000"
case "${1:-}" in
  --runs) LIMIT="-runs=${2:?}";;
  --time) LIMIT="-max_total_time=${2:?}";;
esac

WORK="$(fuzz_workdir tx-body-fuzz)"
trap fuzz_cleanup EXIT
BIN="$WORK/tx_body_fuzz"
echo "== building fuzzer ($FUZZ_CXX) =="
SAN=fuzzer,address,undefined
[ "$(uname -s)" = Darwin ] && SAN=fuzzer
"$FUZZ_CXX" -std=c++20 -O1 -g -fsanitize="$SAN" "${FUZZ_SYSROOT[@]}" "${FUZZ_CXX_ARGS[@]}" \
  -I"$REPO_ROOT" -I"$REPO_ROOT/node" -I"$REPO_ROOT/node/src" -I"$REPO_ROOT/node/src/ledger" \
  "$REPO_ROOT/node/test/fuzz/tx_body_fuzz.cpp" \
  "$REPO_ROOT/node/src/tx/transaction.cpp" \
  "$REPO_ROOT/node/src/ledger/xmss_verify.cpp" \
  "$REPO_ROOT/node/src/ledger/wots_verify.cpp" \
  -o "$BIN" || { echo "FAILED: fuzzer build"; exit 1; }

CORPUS="$WORK/corpus"; mkdir -p "$CORPUS"
source "$REPO_ROOT/ci/fixture_bodies.sh"
fixture_bodies "$REPO_ROOT" "$WORK" "$CORPUS" || { echo "FAILED: fixture bodies"; exit 1; }
head -c 4 /dev/zero > "$CORPUS/seed_empty"
printf 'A%.0s' {1..64} > "$CORPUS/seed_a" 2>/dev/null || head -c 64 /dev/zero | tr '\0' 'A' > "$CORPUS/seed_a"

echo "== fuzzing ($LIMIT) — abort on the first crash / non-canonical round-trip =="
"$BIN" "$CORPUS" $LIMIT -artifact_prefix="$WORK/" -print_final_stats=1
rc=$?
if [ $rc -eq 0 ]; then echo "OK: no crash / round-trip divergence in the body codec"; else echo "FAILED: rc=$rc — minimized artifact above"; fi
exit $rc
