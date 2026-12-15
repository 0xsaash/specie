#!/usr/bin/env bash
# Differentially fuzz the C++ and Rust hashing implementations; any mismatch aborts the run.
# Runs time-bounded in the nightly lane. Needs a clang with the libFuzzer runtime and the
# Rust prover static library; skips (exit 0) if either is missing unless SPECIE_FUZZ_REQUIRED=1.
#
#   ci/derust_fuzz.sh                 # default 2,000,000 runs
#   ci/derust_fuzz.sh --runs N        # fixed iteration budget (deterministic duration)
#   ci/derust_fuzz.sh --time SECONDS  # wall-clock budget
#
# Apple clang lacks the libFuzzer runtime, so a fuzzer-capable clang (such as brew llvm) is
# auto-detected and the run is skipped with a message if none is present.
set -u
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
PROVER_DIR="$REPO_ROOT/prover/validity"
if [ -n "${SPECIE_PROVER_DIR:-}" ]; then
  supplied="$(cd "$SPECIE_PROVER_DIR" 2>/dev/null && pwd -P)" || {
    echo "derust_fuzz: SPECIE_PROVER_DIR does not exist: $SPECIE_PROVER_DIR"; exit 1;
  }
  [ "$supplied" = "$PROVER_DIR" ] || {
    echo "derust_fuzz: external prover source refused ($supplied); expected $PROVER_DIR"; exit 1;
  }
fi
LIB="$PROVER_DIR/target/release/libspecie_prover.a"

source "$REPO_ROOT/ci/fuzz_toolchain.sh"
select_fuzz_toolchain "$REPO_ROOT" || exit 2
[ -n "$FUZZ_CXX" ] || exit 0
if [ ! -f "$LIB" ]; then
  echo "derust_fuzz: prover static library absent at $LIB" >&2
  [ "${SPECIE_FUZZ_REQUIRED:-0}" != 1 ] || exit 2
  exit 0
fi

LIMIT="-runs=2000000"
case "${1:-}" in
  --runs) LIMIT="-runs=${2:?}";;
  --time) LIMIT="-max_total_time=${2:?}";;
esac

WORK="$(fuzz_workdir derust-fuzz)"
trap fuzz_cleanup EXIT
BIN="$WORK/derust_fuzz"
case "$(uname -s)" in
  Darwin) PLATFORM_LIBS="-framework CoreFoundation -framework Security" ;;
  *)      PLATFORM_LIBS="-lpthread -ldl -lm" ;;
esac
echo "== building fuzzer ($FUZZ_CXX) =="
SAN=fuzzer,address
[ "$(uname -s)" = Darwin ] && SAN=fuzzer
"$FUZZ_CXX" -std=c++20 -O1 -g -fsanitize="$SAN" "${FUZZ_SYSROOT[@]}" "${FUZZ_CXX_ARGS[@]}" \
  -I"$REPO_ROOT" -I"$REPO_ROOT/node" -I"$REPO_ROOT/node/src" \
  "$REPO_ROOT/node/test/fuzz/derust_fuzz.cpp" "$LIB" \
  $PLATFORM_LIBS \
  -o "$BIN" || { echo "FAILED: fuzzer build"; exit 1; }

CORPUS="$WORK/corpus"; mkdir -p "$CORPUS"
head -c 104 /dev/zero > "$CORPUS/seed_zero_104"
head -c 104 /dev/zero | tr '\0' 'A' > "$CORPUS/seed_a_104"
head -c 103 /dev/zero > "$CORPUS/seed_under_103"

echo "== fuzzing ($LIMIT) — abort on the first C++/Rust divergence =="
"$BIN" "$CORPUS" $LIMIT -artifact_prefix="$WORK/" -print_final_stats=1
rc=$?
if [ $rc -eq 0 ]; then echo "OK: no C++/Rust hash divergence found"; else echo "FAILED: divergence (rc=$rc) — minimized crash- artifact above"; fi
exit $rc
