#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Builds and runs the in-process C++ <-> Rust consensus differential harness
# (or libFuzzer target with --fuzz). Zero edits to prover/validity or ci/prover_pin.manifest.
#
# Usage:
#   bash node/test/equivalence/diff_consensus/run.sh                    # deterministic battery
#   SPECIE_DIFF_SCALE=5 bash node/test/equivalence/diff_consensus/run.sh
#   bash node/test/equivalence/diff_consensus/run.sh --exhaustive-nbits # all 2^32 nBits values
#   bash node/test/equivalence/diff_consensus/run.sh --fuzz --runs 100000

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd -P)"
SHIM_DIR="$SCRIPT_DIR/rust_shim"
SHIM_TARGET="${CARGO_TARGET_DIR:-$SHIM_DIR/target}"
SHIM_LIB="$SHIM_TARGET/release/libspecie_diff_rust_shim.a"

FUZZ_MODE=0
EXHAUSTIVE_NBITS=0
FUZZ_LIMIT="-runs=100000"
while [ $# -gt 0 ]; do
  case "$1" in
    --fuzz) FUZZ_MODE=1; shift ;;
    --exhaustive-nbits) EXHAUSTIVE_NBITS=1; shift ;;
    --runs) FUZZ_LIMIT="-runs=${2:?}"; shift 2 ;;
    --time) FUZZ_LIMIT="-max_total_time=${2:?}"; shift 2 ;;
    *) echo "usage: $0 [--exhaustive-nbits | --fuzz [--runs N | --time SECONDS]]" >&2; exit 2 ;;
  esac
done

echo "== 1. Building Rust differential shim (--release --locked) =="
(cd "$REPO_ROOT" && cargo build --release --locked --manifest-path "$SHIM_DIR/Cargo.toml")

WORK="$(mktemp -d "${TMPDIR:-/tmp}/specie-diff-consensus.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

CC_BIN="${CC:-}"
if [ -z "$CC_BIN" ]; then
  for c in gcc-13 clang cc gcc; do
    if command -v "$c" >/dev/null 2>&1; then CC_BIN="$c"; break; fi
  done
fi

BLAKE3_OBJS=()
for src in blake3.c blake3_dispatch.c blake3_portable.c; do
  obj="$WORK/${src%.c}.o"
  "$CC_BIN" -O2 -DBLAKE3_NO_SSE2 -DBLAKE3_NO_SSE41 -DBLAKE3_NO_AVX2 -DBLAKE3_NO_AVX512 \
    -DBLAKE3_USE_NEON=0 -I"$REPO_ROOT/node/third_party/blake3" \
    -c "$REPO_ROOT/node/third_party/blake3/$src" -o "$obj"
  BLAKE3_OBJS+=("$obj")
done

CPP_SRCS=(
  "$SCRIPT_DIR/diff_consensus_test.cpp"
  "$REPO_ROOT/node/src/bitcoin_shell/arith_uint256.cpp"
  "$REPO_ROOT/node/src/bitcoin_shell/uint256.cpp"
  "$REPO_ROOT/node/src/bitcoin_shell/util/strencodings.cpp"
  "$REPO_ROOT/node/src/bitcoin_shell/crypto/hex_base.cpp"
  "$REPO_ROOT/node/src/bitcoin_shell/crypto/sha256.cpp"
  "$REPO_ROOT/node/src/chainstate/block.cpp"
  "$REPO_ROOT/node/src/chainstate/blake3_pow.cpp"
  "$REPO_ROOT/node/src/chainstate/pow.cpp"
  "$REPO_ROOT/node/src/ledger/xmss_verify.cpp"
  "$REPO_ROOT/node/src/tx/transaction.cpp"
  "$REPO_ROOT/node/src/tx/release_batch.cpp"
)

INCLUDES=(
  -I"$REPO_ROOT"
  -I"$REPO_ROOT/node"
  -I"$REPO_ROOT/node/consensus"
  -I"$REPO_ROOT/node/src"
  -I"$REPO_ROOT/node/src/bitcoin_shell"
  -I"$REPO_ROOT/node/third_party/blake3"
)

case "$(uname -s)" in
  Darwin) PLATFORM_LIBS=(-framework CoreFoundation -framework Security) ;;
  *)      PLATFORM_LIBS=(-lpthread -ldl -lm) ;;
esac

if [ "$FUZZ_MODE" -eq 1 ]; then
  # shellcheck source=../../../../ci/fuzz_toolchain.sh
  source "$REPO_ROOT/ci/fuzz_toolchain.sh"
  select_fuzz_toolchain "$REPO_ROOT" || exit 2
  [ -n "$FUZZ_CXX" ] || exit 0
  SAN="fuzzer,address"
  [ "$(uname -s)" = Darwin ] && SAN="fuzzer"
  BIN="$WORK/diff_consensus_fuzz"
  echo "== 2. Building libFuzzer differential binary ($FUZZ_CXX) =="
  "$FUZZ_CXX" -std=c++20 -O1 -g -DSPECIE_LIBFUZZER -DDISABLE_OPTIMIZED_SHA256 -fsanitize="$SAN" \
    "${FUZZ_SYSROOT[@]}" "${FUZZ_CXX_ARGS[@]}" "${INCLUDES[@]}" \
    "${CPP_SRCS[@]}" "${BLAKE3_OBJS[@]}" "$SHIM_LIB" "${PLATFORM_LIBS[@]}" -o "$BIN"
  CORPUS="$WORK/corpus"
  mkdir -p "$CORPUS"
  echo "== 3. Fuzzing ($FUZZ_LIMIT) =="
  "$BIN" "$CORPUS" "$FUZZ_LIMIT" -artifact_prefix="$WORK/" -print_final_stats=1
else
  CXX_BIN="${CXX:-}"
  if [ -z "$CXX_BIN" ]; then
    for c in g++-13 clang++ g++; do
      if command -v "$c" >/dev/null 2>&1; then CXX_BIN="$c"; break; fi
    done
  fi
  BIN="$WORK/diff_consensus_test"
  echo "== 2. Building standalone C++ <-> Rust differential binary ($CXX_BIN) =="
  "$CXX_BIN" -std=c++20 -O2 -UNDEBUG -DDISABLE_OPTIMIZED_SHA256 "${INCLUDES[@]}" \
    "${CPP_SRCS[@]}" "${BLAKE3_OBJS[@]}" "$SHIM_LIB" "${PLATFORM_LIBS[@]}" -o "$BIN"
  if [ "$EXHAUSTIVE_NBITS" -eq 1 ]; then
    echo "== 3. Running exhaustive 2^32 nBits C++ <-> Rust equivalence check =="
    "$BIN" --exhaustive-nbits
  else
    echo "== 3. Running differential battery =="
    "$BIN"
  fi
fi
