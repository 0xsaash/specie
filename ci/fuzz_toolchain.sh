#!/usr/bin/env bash
# Shell library that selects a Clang toolchain able to build the node fuzzers.
# Source it and call select_fuzz_toolchain <repo-root>; it sets FUZZ_CXX and FUZZ_CXX_ARGS.
# The probe compiles the node header used by the fuzzer with libFuzzer, not just libFuzzer alone.
# SPECIE_FUZZ_CXX overrides the compiler; SPECIE_FUZZ_REQUIRED=1 makes a missing toolchain an error.
# fuzz_workdir and fuzz_cleanup manage a scratch directory kept only when a run fails.
select_fuzz_toolchain() {
  local root="$1" probe candidate mode llvmroot
  probe="$(mktemp -d "${TMPDIR:-/tmp}/specie-fuzz-toolchain.XXXXXX")" || return 1
  cat > "$probe/probe.cpp" <<'CPP'
#include <source_location>
#include "node/src/chainstate/block.hpp"
extern "C" int LLVMFuzzerTestOneInput(const unsigned char*, unsigned long) { return 0; }
CPP
  FUZZ_CXX=""
  FUZZ_CXX_ARGS=()
  FUZZ_SYSROOT=()
  if [ "$(uname -s)" = Darwin ]; then
    FUZZ_SYSROOT=(-isysroot "$(xcrun --show-sdk-path)")
  fi
  for candidate in "${SPECIE_FUZZ_CXX:-}" clang++-18 clang++-17 \
                   /opt/homebrew/opt/llvm/bin/clang++ /usr/local/opt/llvm/bin/clang++ clang++; do
    [ -n "$candidate" ] || continue
    command -v "$candidate" >/dev/null 2>&1 || continue
    llvmroot="$(dirname "$(dirname "$(command -v "$candidate")")")"
    for mode in libc++ default brew; do
      local args=()
      case "$mode" in
        libc++) args=(-stdlib=libc++) ;;
        brew) args=(-nostdlib++ "-L$llvmroot/lib/c++" "-Wl,-rpath,$llvmroot/lib/c++" -lc++) ;;
      esac
      if "$candidate" -std=c++20 -fsanitize=fuzzer "${FUZZ_SYSROOT[@]}" "${args[@]}" \
          -I"$root" -I"$root/node/src" -I"$root/node/src/bitcoin_shell" \
          "$probe/probe.cpp" -o "$probe/probe" >/dev/null 2>&1; then
        FUZZ_CXX="$candidate"
        FUZZ_CXX_ARGS=("${args[@]}")
        break 2
      fi
    done
  done
  rm -rf "$probe"
  if [ -z "$FUZZ_CXX" ]; then
    echo 'No Clang with libFuzzer and a C++20 library can compile the node header' >&2
    [ "${SPECIE_FUZZ_REQUIRED:-0}" != 1 ]
    return
  fi
  echo "fuzz toolchain: $FUZZ_CXX ${FUZZ_CXX_ARGS[*]}"
}

fuzz_workdir() {
  local base="${SPECIE_FUZZ_ARTIFACT_DIR:-${TMPDIR:-/tmp}}"
  mkdir -p "$base" || return 1
  mktemp -d "$base/specie-$1.XXXXXX"
}

fuzz_cleanup() {
  local rc=$?
  if [ "$rc" -eq 0 ]; then
    rm -rf "$WORK"
  else
    echo "Fuzzer build, corpus and crash artifacts: $WORK" >&2
  fi
}
