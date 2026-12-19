#!/usr/bin/env bash
# A circuit change, end to end, in two unattended runs on a Linux proving host.
# The steps, timings and what "done" means are in docs/changes.md.
#
# Usage: ci/circuit.sh bake --test '<command>'   the change's own test, the production bake and
#                                                landing (about 4 h)
#        ci/circuit.sh finish                    verifier snapshot, prover pin and gates (about 1-2 h)
#
# bake   starts from a clean tree with the circuit change committed. It runs the change's own test
#        first, so a broken change fails in minutes, then ci/rebake.sh (no Lean, no --full) and
#        ci/rebake_land.sh. Afterwards: write the EXPORT_VERSION changelog entry it prints and
#        commit the bake as one commit.
# finish starts from a clean tree with that commit. It builds and exports the verifier snapshot,
#        replays the C-ABI acceptance cases, refreshes the snapshot files, regenerates the prover
#        pin, then runs GATE_TIER=fast ci/gate.sh, ci/spec_lint.sh, ci/check_generators_runnable.sh
#        and ci/rebake_land.sh --check. These four checks all run even if one fails, and the
#        prover gate runs with GATE_KEEP_GOING=1, so one run lists every failing check.
#        Afterwards: commit the snapshot it wrote.
#
# Each run writes its logs and summary.txt to CIRCUIT_OUT (default release-evidence/circuit.<commit>-<phase>/)
# and stops at the first failing build step. Pre-launch checks are not run here: see ci/prelaunch.sh.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"

PHASE="${1:-}"; shift || true
TEST_CMD=""
while [ $# -gt 0 ]; do
  case "$1" in
    --test) TEST_CMD="${2:-}"; shift 2 ;;
    *) echo "unknown argument '$1' (see the header of $0)" >&2; exit 2 ;;
  esac
done
case "$PHASE" in
  bake) [ -n "$TEST_CMD" ] || { echo "bake needs --test '<command>': the change's own negative test" >&2; exit 2; } ;;
  finish) ;;
  *) sed -n '2,19p' "$0"; exit 2 ;;
esac

if [ -n "$(git status --porcelain --untracked-files=no)" ]; then
  echo "circuit.sh: the tree has uncommitted changes; commit the circuit change (bake) or the bake (finish) first" >&2
  exit 2
fi

HEAD_SHA=$(git rev-parse --short=8 HEAD)
OUT="${CIRCUIT_OUT:-$ROOT/release-evidence/circuit.$HEAD_SHA-$PHASE}"
mkdir -p "$OUT"
SUMMARY="$OUT/summary.txt"
{
  echo "circuit.sh $PHASE at $HEAD_SHA ($(git log -1 --format=%s))"
  echo "started $(date -u +%Y-%m-%dT%H:%M:%SZ)"
} > "$SUMMARY"

# step NAME COMMAND...: run, log to $OUT/NAME.log, record the result, stop on failure.
# check NAME COMMAND...: the same, but a failure is recorded and the run goes on; the run then
# fails at the end, after every check has reported.
CHECKS_FAILED=()
check() { STEP_KEEP_GOING=1 step "$@"; }
step() {
  local name=$1; shift
  local t0=$(date +%s)
  echo "==== [$name] $*"
  "$@" > "$OUT/$name.log" 2>&1
  local rc=$?
  local secs=$(( $(date +%s) - t0 ))
  if [ $rc -eq 0 ]; then
    printf 'PASS  %-16s %6ss\n' "$name" "$secs" | tee -a "$SUMMARY"
  else
    printf 'FAIL  %-16s %6ss  rc=%s  log: %s\n' "$name" "$secs" "$rc" "$OUT/$name.log" | tee -a "$SUMMARY"
    tail -25 "$OUT/$name.log" | sed 's/^/    /'
    if [ "${STEP_KEEP_GOING:-0}" = 1 ]; then CHECKS_FAILED+=("$name"); return 0; fi
    echo "stopped at $name" >> "$SUMMARY"
    exit 1
  fi
}

if [ "$PHASE" = bake ]; then
  step change-test bash -c "$TEST_CMD"
  step rebake bash ci/rebake.sh
  step land bash ci/rebake_land.sh
  {
    echo ""
    echo "NEXT: write the EXPORT_VERSION changelog entry in prover/validity/src/bin/gen_conformance.rs"
    echo "      (land.log names the new keys and whether the block AIR moved), commit everything as one"
    echo "      commit, then run: bash ci/circuit.sh finish"
  } | tee -a "$SUMMARY"
  exit 0
fi

# finish: verifier snapshot, as docs/spec/verifier-profile/README.md describes.
EXPORT="$OUT/export"; mkdir -p "$EXPORT"
SNAP_FLAGS=$(python3 -c "import json;print(json.load(open('docs/spec/verifier-profile.json'))['build']['environment']['RUSTFLAGS'])")
build_snapshot() {
  ( cd prover/fold && RUSTFLAGS="$SNAP_FLAGS" cargo +nightly build --locked --release -p specie-fold --lib --bin export_verifier_profile )
}
export_snapshot() {
  local target; target=$(cd prover/fold && cargo metadata --format-version 1 --no-deps | python3 -c "import json,sys;print(json.load(sys.stdin)['target_directory'])")
  cp "$target/release/libspecie_fold.so" "$EXPORT/libspecie_fold.so" &&
  SPECIE_FOLD_PROD=1 "$target/release/export_verifier_profile" "$ROOT" "$EXPORT" > "$EXPORT/export-metadata.stdout.json" &&
  rustup run nightly rustc -vV > "$EXPORT/compiler.txt" &&
  printf 'RUSTFLAGS=%s\nCARGO_TARGET_DIR=%s\nSPECIE_FOLD_PROD=1\n' "$SNAP_FLAGS" "${CARGO_TARGET_DIR:-}" > "$EXPORT/env.txt"
}
replay_acceptance() {
  python3 docs/spec/tools/check_verifier_binary.py --library "$EXPORT/libspecie_fold.so" \
    --report "$EXPORT/acceptance.json" | tee "$EXPORT/acceptance.log"
}
step snapshot-build build_snapshot
step snapshot-export export_snapshot
step cabi-replay replay_acceptance
step snapshot-refresh python3 docs/spec/tools/refresh_verifier_profile.py "$EXPORT"
step prover-pin bash ci/prover_pin.sh --regen
check fast-gate env GATE_TIER=fast GATE_KEEP_GOING=1 bash ci/gate.sh
check spec-lint bash ci/spec_lint.sh
check generators bash ci/check_generators_runnable.sh
check land-check bash ci/rebake_land.sh --check
if [ "${#CHECKS_FAILED[@]}" -gt 0 ]; then
  echo "failed checks: ${CHECKS_FAILED[*]}" | tee -a "$SUMMARY"
  exit 1
fi
{
  echo ""
  echo "DONE. Commit the snapshot and pin it wrote:"
  echo "  git add docs/spec ci/prover_pin.manifest && git commit -m 'Export the verifier snapshot for <change>'"
  echo "Then run ci/spec_lint.sh once more on the commit (it reads history)."
} | tee -a "$SUMMARY"
