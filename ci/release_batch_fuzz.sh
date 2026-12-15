#!/usr/bin/env bash
# Fuzzes the unplaced ReleaseBatch wire codec, the decoder for bridge-in batches relayed by peers.
# Builds a seed writer and a libFuzzer binary from the same source, seeds batches of 1 to 32 records
# plus the release batches of the bridge-release fixture and its K-scale bodies, then fuzzes with
# inputs up to one byte past the 2,364,412-byte wire ceiling, so the oversize check is reachable.
# Runs in the nightly lane; skips if no fuzzer-capable clang is found.
#
# Usage:
#   ci/release_batch_fuzz.sh                 # default 2,000,000 runs
#   ci/release_batch_fuzz.sh --runs N        # fixed iteration budget
#   ci/release_batch_fuzz.sh --time SECONDS  # wall-clock budget
set -u
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

source "$REPO_ROOT/ci/fuzz_toolchain.sh"
select_fuzz_toolchain "$REPO_ROOT" || exit 2
[ -n "$FUZZ_CXX" ] || exit 0

LIMIT="-runs=2000000"
case "${1:-}" in
  --runs) LIMIT="-runs=${2:?}";;
  --time) LIMIT="-max_total_time=${2:?}";;
  "")     ;;
  *)      echo "release_batch_fuzz: unknown argument '$1'" >&2; exit 2;;
esac

WORK="$(fuzz_workdir release-batch-fuzz)"
trap fuzz_cleanup EXIT
BIN="$WORK/release_batch_fuzz"
SEEDER="$WORK/release_batch_seeds"
BS="$REPO_ROOT/node/src/bitcoin_shell"
SRCS=(
  "$REPO_ROOT/node/test/fuzz/release_batch_fuzz.cpp"
  "$REPO_ROOT/node/src/tx/release_batch.cpp"
  "$REPO_ROOT/node/src/tx/transaction.cpp"
  "$REPO_ROOT/node/src/ledger/xmss_verify.cpp"
  "$REPO_ROOT/node/src/ledger/wots_verify.cpp"
  "$BS/crypto/sha256.cpp"
)
# -DDISABLE_OPTIMIZED_SHA256 forces the portable SHA-256 transform: the x86 dispatcher references
# sha256_sse4::Transform, which has no implementation file in the slimmed bitcoin_shell.
INCS=(-DDISABLE_OPTIMIZED_SHA256 -I"$REPO_ROOT" -I"$REPO_ROOT/node" -I"$REPO_ROOT/node/src"
      -I"$REPO_ROOT/node/src/ledger" -I"$BS")
SAN=fuzzer,address,undefined
[ "$(uname -s)" = Darwin ] && SAN=fuzzer

echo "== building seed writer ($FUZZ_CXX) =="
"$FUZZ_CXX" -std=c++20 -O1 -g -UNDEBUG -DRELEASE_BATCH_FUZZ_SEEDS "${FUZZ_SYSROOT[@]}" "${FUZZ_CXX_ARGS[@]}" \
  "${INCS[@]}" "${SRCS[@]}" -o "$SEEDER" || { echo "FAILED: seed writer build"; exit 1; }
echo "== building fuzzer ($FUZZ_CXX) =="
"$FUZZ_CXX" -std=c++20 -O1 -g -UNDEBUG -fsanitize="$SAN" "${FUZZ_SYSROOT[@]}" "${FUZZ_CXX_ARGS[@]}" \
  "${INCS[@]}" "${SRCS[@]}" -o "$BIN" || { echo "FAILED: fuzzer build"; exit 1; }

CORPUS="$WORK/corpus"; mkdir -p "$CORPUS"
source "$REPO_ROOT/ci/fixture_bodies.sh"
fixture_bodies "$REPO_ROOT" "$WORK" "$WORK/bodies" || { echo "FAILED: fixture bodies"; exit 1; }
BODIES=()
for b in block_release k32_releases_32 k32_mixed_32; do
  [ -f "$WORK/bodies/$b.bin" ] && BODIES+=("$WORK/bodies/$b.bin")
done
"$SEEDER" "$CORPUS" ${BODIES[@]+"${BODIES[@]}"} || { echo "FAILED: seed writer"; exit 1; }
head -c 4 /dev/zero > "$CORPUS/seed_zero_count"

MAX_LEN=$((2364412 + 1))
echo "== fuzzing ($LIMIT, -max_len=$MAX_LEN) — abort on the first crash or non-canonical round-trip =="
"$BIN" "$CORPUS" $LIMIT -max_len=$MAX_LEN -artifact_prefix="$WORK/" -print_final_stats=1
rc=$?
if [ $rc -eq 0 ]; then echo "OK: no crash / round-trip divergence in the ReleaseBatch codec"; else echo "FAILED: rc=$rc — minimized artifact above"; fi
exit $rc
