#!/usr/bin/env bash
# Fuzz the Bitcoin-anchor OP_RETURN codec (DecodeAnchorFromScript / DecodeAnchorPayload).
# Every accepted encoding must be canonical, meaning it round-trips to the input bytes. The codec is
# the anchoring subsystem's only untrusted-input parser (an OP_RETURN from a peer-relayed Bitcoin tx),
# so it must never fault on arbitrary bytes and must accept only the one normative encoding.
#
# Usage: ci/anchor_codec_fuzz.sh                 default 2,000,000 runs
#        ci/anchor_codec_fuzz.sh --runs N        fixed iteration budget
#        ci/anchor_codec_fuzz.sh --time SECONDS  wall-clock budget
#
# Needs a clang with the libFuzzer runtime (Apple clang lacks it; a brew llvm is auto-detected) and
# skips with a message if none is found. Self-contained: no build tree is needed.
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

WORK="$(fuzz_workdir anchor-codec-fuzz)"
trap fuzz_cleanup EXIT
BIN="$WORK/anchor_codec_fuzz"
BS="$REPO_ROOT/node/src/bitcoin_shell"
echo "== building fuzzer ($FUZZ_CXX) =="
SAN=fuzzer,address,undefined
[ "$(uname -s)" = Darwin ] && SAN=fuzzer
# Forces the portable SHA-256 transform: the x86 dispatcher references sha256_sse4::Transform,
# which has no implementation file in the slimmed bitcoin_shell.
"$FUZZ_CXX" -std=c++20 -O1 -g -UNDEBUG -fsanitize="$SAN" "${FUZZ_SYSROOT[@]}" "${FUZZ_CXX_ARGS[@]}" \
  -DDISABLE_OPTIMIZED_SHA256 \
  -I"$REPO_ROOT" -I"$REPO_ROOT/node" -I"$REPO_ROOT/node/src" -I"$BS" -I"$BS/univalue/include" \
  "$REPO_ROOT/node/test/fuzz/anchor_codec_fuzz.cpp" \
  "$REPO_ROOT/node/src/anchor/anchor.cpp" \
  "$BS/script/script.cpp" \
  "$BS/crypto/hex_base.cpp" \
  "$BS/crypto/ripemd160.cpp" \
  "$BS/crypto/sha256.cpp" \
  -o "$BIN" || { echo "FAILED: fuzzer build"; exit 1; }

# Seeds are parseable anchors so the fuzzer starts on the accept path and the canonicality check.
CORPUS="$WORK/corpus"; mkdir -p "$CORPUS"
printf '6a2d5350434101efcdab8967452301404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f' \
  | xxd -r -p > "$CORPUS/seed_golden_script" 2>/dev/null || true
printf '5350434101efcdab8967452301404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f' \
  | xxd -r -p > "$CORPUS/seed_golden_payload" 2>/dev/null || true
head -c 2 /dev/zero > "$CORPUS/seed_empty"

echo "== fuzzing ($LIMIT) — abort on the first crash / non-canonical acceptance =="
"$BIN" "$CORPUS" $LIMIT -artifact_prefix="$WORK/" -print_final_stats=1
rc=$?
if [ $rc -eq 0 ]; then echo "OK: no crash / non-canonical acceptance in the anchor codec"; else echo "FAILED: rc=$rc — minimized artifact above"; fi
exit $rc
