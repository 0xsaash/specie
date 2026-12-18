#!/usr/bin/env bash
# A regular (non-circuit) change: check it and run only the tests its files reach.
# What "done" means is in docs/changes.md.
#
# Usage: ci/change.sh [BASE]          (BASE defaults to main; run on Linux from a clean tree)
#        ci/change.sh BASE --plan     print the plan and exit
#
# For BASE..HEAD it lists every commit, then runs:
#   always   commit message width (72), whitespace, C/C++ formatting of changed files, spec_lint,
#            and the test map's own check (ci/change_plan.py --check)
#   mapped   the tests ci/test_map.txt assigns to the changed paths (ci/change_plan.py --explain)
# A path mapped to 'circuit' stops the run: use ci/circuit.sh. Logs and summary.txt go to
# CHANGE_OUT (default release-evidence/change.<commit>/); the first failing step stops the run.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
BASE="${1:-main}"
PLAN_ONLY=0; [ "${2:-}" = "--plan" ] && PLAN_ONLY=1
git rev-parse --verify -q "$BASE^{commit}" >/dev/null || { echo "change.sh: unknown base '$BASE'" >&2; exit 2; }

PLAN=$(python3 ci/change_plan.py "$BASE" --explain) || exit 2
if [ "$PLAN_ONLY" = 1 ]; then echo "$PLAN"; exit 0; fi
if echo "$PLAN" | grep -q '^circuit '; then
  echo "$PLAN" | grep '^circuit ' | sed 's/^circuit /circuit change: /'
  echo "These paths change a circuit; use ci/circuit.sh (docs/changes.md)." >&2
  exit 2
fi
if [ -n "$(git status --porcelain --untracked-files=no)" ]; then
  echo "change.sh: commit your changes first; the checks read BASE..HEAD" >&2; exit 2
fi

HEAD_SHA=$(git rev-parse --short=8 HEAD)
OUT="${CHANGE_OUT:-$ROOT/release-evidence/change.$HEAD_SHA}"
mkdir -p "$OUT"
SUMMARY="$OUT/summary.txt"
{
  echo "change.sh at $HEAD_SHA against $BASE ($(git rev-parse --short=8 "$BASE"))"
  echo "started $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "commits:"; git log --format='  %h %s' "$BASE..HEAD"
  echo "plan:"; echo "$PLAN" | sed 's/^/  /'
  echo "results:"
} > "$SUMMARY"
cat "$SUMMARY"

step() {
  local name=$1; shift
  local t0=$(date +%s)
  echo "==== [$name]"
  "$@" > "$OUT/$name.log" 2>&1
  local rc=$?
  local secs=$(( $(date +%s) - t0 ))
  if [ $rc -eq 0 ]; then
    printf '  PASS  %-20s %6ss\n' "$name" "$secs" | tee -a "$SUMMARY"
  else
    printf '  FAIL  %-20s %6ss  rc=%s  log: %s\n' "$name" "$secs" "$rc" "$OUT/$name.log" | tee -a "$SUMMARY"
    tail -25 "$OUT/$name.log" | sed 's/^/    /'
    if grep -q "acceptance source differs from the pinned tree" "$OUT/$name.log"; then
      echo "  hint: prover source in the verifier snapshot changed; re-export it with" \
           "'bash ci/circuit.sh finish' (no bake needed unless a circuit changed)" | tee -a "$SUMMARY"
    fi
    echo "stopped at $name" >> "$SUMMARY"
    exit 1
  fi
}

message_width() {
  local bad
  bad=$(git log --no-merges --format='%h%n%B' "$BASE..HEAD" | awk 'length > 72')
  [ -z "$bad" ] || { echo "commit message lines over 72 columns:"; echo "$bad"; return 1; }
}
whitespace() { git diff --check "$BASE...HEAD"; }
formatting() {
  # No clang-format on the host (farm hosts have neither pip nor venv): fetch the pinned
  # 21.1.8 wheel, check its sha256, and use the binary inside it. Cached after the first run.
  if [ -z "${CLANG_FORMAT:-}" ] && ! command -v clang-format >/dev/null; then
    local dir="${XDG_CACHE_HOME:-$HOME/.cache}/specie-clang-format-21.1.8"
    local cf="$dir/clang_format/data/bin/clang-format"
    if [ ! -x "$cf" ]; then
      python3 -I - "$dir" <<'PY' || return 2
import hashlib, io, sys, urllib.request, zipfile
URL = ("https://files.pythonhosted.org/packages/a8/c2/403e7371b1ab0f6175d708ecc93cf18085ea9f903e8fe7d17c43df698f06/"
       "clang_format-21.1.8-py2.py3-none-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl")
SHA256 = "d12b864b596b80810cdd7f97556c485dc09cfe2952503958535f01359e025fbb"
data = urllib.request.urlopen(URL, timeout=120).read()
if hashlib.sha256(data).hexdigest() != SHA256:
    sys.exit("clang-format wheel: sha256 mismatch")
zipfile.ZipFile(io.BytesIO(data)).extractall(sys.argv[1])
PY
      chmod +x "$cf" || return 2
    fi
    export CLANG_FORMAT="$cf"
  fi
  FORMAT_BASE="$BASE" bash ci/check_format.sh --changed
}

step message-width message_width
step whitespace whitespace
step format formatting
step spec-lint bash ci/spec_lint.sh
step test-map python3 ci/change_plan.py --check

# Mapped tests. Node targets share one Release build with the node gate's options.
BUILD_DIR="${SPECIE_BUILD_DIR:-build}"
needs_node_build() { echo "$PLAN" | grep -qE '^(unit|ctest|ctestdir|functional) '; }
node_build() {
  cmake -S . -B "$BUILD_DIR" -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON -DSPECIE_BUILD_WALLET=ON \
    -DSPECIE_BUILD_TOOLS=ON -DSPECIE_PROVER_DIR="$ROOT/prover/validity" -DSPECIE_FOLD_DIR="$ROOT/prover/fold" \
    -DSPECIE_PROVER_TARGET_DIR="$ROOT/prover/validity/target" -DSPECIE_FOLD_TARGET_DIR="$ROOT/prover/fold/target" \
    -DSPECIE_FOLD_CPU_PROFILE=baseline -DSPECIE_PROVER_PREBUILT= -DSPECIE_FOLD_PREBUILT= &&
  cmake --build "$BUILD_DIR" --parallel "${SPECIE_BUILD_JOBS:-$(nproc 2>/dev/null || echo 4)}"
}
if needs_node_build; then step node-build node_build; fi

# Unit suites run one process per suite, in parallel, with TMPDIR on a ramdisk: on disk the tests'
# fsync calls stall a run for tens of minutes. Test cases labelled "slow" are left out, as in the
# standard CTest entry (`--run_test=!@slow`); a suite with only slow cases is skipped. A suite that
# fails is rerun once on its own (suites can collide on shared temp paths when run in parallel);
# the summary says when that happened.
unit_suites() {
  local dir="$OUT/unit" failed=() rerun_ok=()
  mkdir -p "$dir"
  tr ':' '\n' <<< "$1" | xargs -P "${UNIT_JOBS:-16}" -I{} sh -c '
    "$1" --run_test="$2:!@slow" > "$3/$2.log" 2>&1 && exit 0
    if grep -q "no test cases matching filter" "$3/$2.log"; then echo "$2" >> "$3/only_slow"
    else echo "$2" >> "$3/failed"; fi' _ "$ROOT/$BUILD_DIR/specie_unit_tests" {} "$dir"
  [ ! -f "$dir/only_slow" ] || echo "skipped (only slow cases): $(tr '\n' ' ' < "$dir/only_slow")"
  [ -f "$dir/failed" ] || { echo "$(tr ':' '\n' <<< "$1" | wc -l | tr -d ' ') suites run, none failed"; return 0; }
  while read -r suite; do
    if "$ROOT/$BUILD_DIR/specie_unit_tests" --run_test="$suite:!@slow" > "$dir/$suite.rerun.log" 2>&1; then
      rerun_ok+=("$suite")
    else
      failed+=("$suite")
    fi
  done < "$dir/failed"
  [ ${#rerun_ok[@]} -eq 0 ] || echo "passed only when rerun alone: ${rerun_ok[*]}" | tee -a "$SUMMARY"
  [ ${#failed[@]} -eq 0 ] || { echo "failed: ${failed[*]} (logs in $dir)"; return 1; }
}
export -f unit_suites; export ROOT BUILD_DIR OUT SUMMARY
ramdisk() { bash ci/run-tests-ramdisk.sh "$@"; }

while IFS= read -r line; do
  kind=${line%% *}; arg=${line#* }
  case "$kind" in
    unit) step unit-suites ramdisk bash -c 'unit_suites "$1"' _ "$arg" ;;
    # Tests labelled "release" run the real prover for hours; the release lane runs them.
    ctest)
      if ctest --test-dir "$BUILD_DIR" -N -R "$arg" -L release | grep -qE '^ +Test +#'; then
        echo "skipped (release lane): $arg" | tee -a "$SUMMARY"
      else
        step "ctest-${arg//[^A-Za-z0-9_]/}" ramdisk ctest --test-dir "$BUILD_DIR" -R "$arg" --no-tests=error --output-on-failure
      fi ;;
    ctestdir) step "ctestdir-${arg//\//-}" ramdisk ctest --test-dir "$BUILD_DIR/$arg" -LE release --no-tests=error --output-on-failure ;;
    functional)
      # feature_bridge_in_relayer.py needs the relayer built from this checkout (as in node-gate.sh).
      if [[ " $arg " == *" feature_bridge_in_relayer.py "* ]]; then
        step relayer-build env CARGO_TARGET_DIR="$ROOT/relayer/target" \
          cargo build --release --locked --manifest-path "$ROOT/relayer/Cargo.toml"
      fi
      step functional ramdisk env -u SPECIE_RELAYER_BIN SPECIED="$ROOT/$BUILD_DIR/specied" \
        SPECIE_CLI="$ROOT/$BUILD_DIR/specie-cli" SPECIE_BUILD_DIR="$BUILD_DIR" \
        python3 node/test/functional/test_runner.py $arg ;;
    cmd) name=${arg%% *}; command=${arg#* }; step "cmd-$name" bash -c "$command" ;;
  esac
done < <(echo "$PLAN" | grep -v '^#')

echo "DONE: all checks passed. Evidence: $OUT" | tee -a "$SUMMARY"
