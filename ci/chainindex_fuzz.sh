#!/usr/bin/env bash
# Fuzzes block-header deserialization for crashes and canonical round trips. This
# time-bounded check runs in the nightly lane.
#
#   ci/chainindex_fuzz.sh                 # default 2,000,000 runs
#   ci/chainindex_fuzz.sh --runs N        # fixed iteration budget
#   ci/chainindex_fuzz.sh --time SECONDS  # wall-clock budget
#
# Darwin uses libFuzzer without ASan/UBSan; Linux enables both sanitizers.
# A missing fuzzer-capable Clang skips the run explicitly.
set -u
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

SAN="fuzzer,address,undefined"
[ "$(uname)" = "Darwin" ] && SAN="fuzzer"
source "$REPO_ROOT/ci/fuzz_toolchain.sh"
select_fuzz_toolchain "$REPO_ROOT" || exit 2
[ -n "$FUZZ_CXX" ] || exit 0

LIMIT="-runs=2000000"
case "${1:-}" in
  --runs) LIMIT="-runs=${2:?}";;
  --time) LIMIT="-max_total_time=${2:?}";;
esac

WORK="$(fuzz_workdir chainindex-fuzz)"
trap fuzz_cleanup EXIT
BIN="$WORK/chainindex_header_fuzz"
echo "== building fuzzer ($FUZZ_CXX, -fsanitize=$SAN) =="
# The fuzzer is not built by CMake: keep this link list equal to block.cpp's dependency closure,
# or a new transitive dependency shows up as a link error.
FUZZ_CC="${FUZZ_CXX/clang++/clang}"
C_SAN=fuzzer-no-link,address,undefined
[ "$(uname -s)" = Darwin ] && C_SAN=fuzzer-no-link
for src in blake3 blake3_dispatch blake3_portable; do
  "$FUZZ_CC" -std=c11 -O1 -g -fsanitize="$C_SAN" \
    -DBLAKE3_NO_SSE2 -DBLAKE3_NO_SSE41 -DBLAKE3_NO_AVX2 -DBLAKE3_NO_AVX512 -DBLAKE3_USE_NEON=0 \
    -I"$REPO_ROOT/node/third_party/blake3" \
    -c "$REPO_ROOT/node/third_party/blake3/$src.c" -o "$WORK/$src.o" || exit 1
done
"$FUZZ_CXX" -std=c++20 -O1 -g -fsanitize=$SAN "${FUZZ_SYSROOT[@]}" "${FUZZ_CXX_ARGS[@]}" \
  -DDISABLE_OPTIMIZED_SHA256 \
  -DBLAKE3_NO_SSE2 -DBLAKE3_NO_SSE41 -DBLAKE3_NO_AVX2 -DBLAKE3_NO_AVX512 -DBLAKE3_USE_NEON=0 \
  -I"$REPO_ROOT" -I"$REPO_ROOT/node/src" -I"$REPO_ROOT/node/src/bitcoin_shell" \
  -I"$REPO_ROOT/node/consensus" \
  -I"$REPO_ROOT/node/third_party/blake3" \
  "$REPO_ROOT/node/test/fuzz/chainindex_header_fuzz.cpp" \
  "$REPO_ROOT/node/src/chainstate/block.cpp" \
  "$REPO_ROOT/node/src/chainstate/blake3_pow.cpp" \
  "$WORK/blake3.o" "$WORK/blake3_dispatch.o" "$WORK/blake3_portable.o" \
  "$REPO_ROOT/node/src/bitcoin_shell/uint256.cpp" \
  "$REPO_ROOT/node/src/bitcoin_shell/crypto/sha256.cpp" \
  "$REPO_ROOT/node/src/bitcoin_shell/crypto/hex_base.cpp" \
  -o "$BIN" || { echo "FAILED: fuzzer build"; exit 1; }

CORPUS="$WORK/corpus"; mkdir -p "$CORPUS"
HDR=$(grep -oE 'HEADER_SIZE == [0-9]+' "$REPO_ROOT/node/src/chainstate/block.hpp" | grep -oE '[0-9]+' | head -1)
{ [ -n "$HDR" ] && [ "$HDR" -gt 1 ]; } || { echo "FAILED: could not read HEADER_SIZE from node/src/chainstate/block.hpp"; exit 1; }
echo "== seeding corpus for a ${HDR}-byte header (exact + ${HDR}±1 boundary) =="
head -c "$HDR"          /dev/zero > "$CORPUS/seed_exact_$HDR"
head -c "$((HDR - 1))"  /dev/zero > "$CORPUS/seed_under"
head -c "$((HDR + 1))"  /dev/zero > "$CORPUS/seed_over"

echo "== fuzzing ($LIMIT) — abort on the first crash / non-canonical round-trip =="
"$BIN" "$CORPUS" $LIMIT -artifact_prefix="$WORK/" -print_final_stats=1
rc=$?
if [ $rc -eq 0 ]; then echo "OK: no crash / round-trip divergence in the ${HDR}-byte header parser"; else echo "FAILED: rc=$rc — minimized artifact above"; fi
exit $rc
