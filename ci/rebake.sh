#!/usr/bin/env bash
# One-shot production fold-VK re-bake.
#
# Guards against a half-committed re-bake, where the fold-VK pin changed but the export version,
# aggregate KATs and changelog did not. Both networks' fold VK and aggregate KATs are produced in
# one run (each gen_aggregate_kats checks the VK against the freshly baked pin), together with the
# block_tx24 constraint cascade: extracted fingerprint, extracted Lean model, constraint dumps and
# the field-census golden.
#
# Usage: rebake.sh [--full] [--lean] [--require-lean]
#   (default)       artifacts plus the cheap cascade; the Lean proof lane is recorded as not_run
#   --lean          also run the proof lane; record green/red, never block
#   --require-lean  also run it and fail on red
#   --full          also run production release acceptance (about 1h20); does not run Lean
#
# A circuit update needs only the default run, normally through ci/circuit.sh. --full, the Lean
# lane and the rest of ci/prelaunch.sh run once before a release, not on every circuit change.
set -euo pipefail
unset SPECIE_FOLD_SAMPLE_CACHE
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
FOLD="prover/fold/specie-fold/Cargo.toml"
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }
echo "==== [preflight] node genesis IDs match the fold base-step source pins ===="
python3 ci/check_genesis_network_pins.py --source-only
MODE=fast; LEAN=no
for a in "$@"; do case "$a" in
  --full)         MODE=full ;;
  --lean)         LEAN=record ;;
  --require-lean) LEAN=require ;;
  -h|--help)      sed -n '2,17p' "$0"; exit 0 ;;
  *) echo "unknown argument '$a' (see --help)"; exit 2 ;;
esac; done
T0=$(date +%s); since() { echo "    ($(( $(date +%s) - T0 ))s elapsed)"; }
report_rc() {
  local label=$1 net=$2 rc=$3 log=$4
  [ "$rc" -eq 0 ] && return 0
  if [ "$rc" -eq 137 ]; then
    echo "  !! $label ($net) was KILLED (signal 9 — almost certainly the OOM killer; its own log"
    echo "     will show no error). Check 'dmesg -T | grep -i oom'. Peak measured at degree 8:"
    echo "     ~161 GB per prover on the largest (since retired) class. See $log"
  else
    echo "  !! $label ($net) FAILED (rc=$rc) — see $log"; tail -20 "$log" | sed 's/^/     /'
  fi
  return 1
}
# Sequential by default: an OOM kill leaves no error in the victim's log, so overlapping
# the two networks (REBAKE_PARALLEL=1) risks a silent failure and needs about 2x peak memory.
par2() {
  local label=$1 loga=$2; shift 2; local a=(); while [ "$1" != "--" ]; do a+=("$1"); shift; done; shift
  local logb=$1; shift; local b=("$@")
  local rc=0
  if [ "${REBAKE_PARALLEL:-0}" = 1 ]; then
    echo "    ($label: both networks in PARALLEL — REBAKE_PARALLEL=1; needs ~2x peak prover RSS)"
    "${a[@]}" > "$loga" 2>&1 & local pa=$!
    "${b[@]}" > "$logb" 2>&1 & local pb=$!
    wait $pa; report_rc "$label" mainnet $? "$loga" || rc=1
    wait $pb; report_rc "$label" regtest $? "$logb" || rc=1
  else
    echo "    ($label: networks run SEQUENTIALLY — one peak prover at a time)"
    "${a[@]}" > "$loga" 2>&1; report_rc "$label" mainnet $? "$loga" || rc=1
    "${b[@]}" > "$logb" 2>&1; report_rc "$label" regtest $? "$logb" || rc=1
  fi
  [ $rc -eq 0 ] || exit 1
  grep -hE "fold VK|digest|MATCH|wrote|written" "$loga" "$logb" | head -12 | sed 's/^/    /'
}

echo "==== [0] build the bake binaries once (the two networks then run as plain processes, no cargo lock) ===="
BUILD_LOG="$(mktemp "${TMPDIR:-/tmp}/specie-rebake-build.XXXXXX")"
if ! cargo build --release --manifest-path "$FOLD" --bin gen_fold_vk --bin gen_aggregate_kats --bin gen_release_accept_kats > "$BUILD_LOG" 2>&1; then
  echo "  !! bake binary build failed (log: $BUILD_LOG)" >&2
  tail -40 "$BUILD_LOG" >&2
  exit 1
fi
tail -1 "$BUILD_LOG"
BIN="$ROOT/prover/fold/target/release"

if [ "$LEAN" != no ]; then
  echo "==== [0b] preflight: the requested Lean dependency set is present OFFLINE ===="
  ./ci/lean_deps_preflight.sh || exit 1
fi

PROD_TRIPLE=$(sed -nE 's/^pub const PROD_LOG_BLOWUP: usize = ([0-9]+).*/rate \1/p;s/^pub const PROD_NUM_QUERIES: usize = ([0-9]+).*/\1q/p;s/^pub const PROD_POW_BITS: usize = ([0-9]+).*/pow \1/p' prover/fold/specie-fold/src/config.rs | paste -sd/ -)
[ -n "$PROD_TRIPLE" ] || { echo "cannot read the production FRI triple from config.rs"; exit 2; }
echo "==== [1+2] fold VKs, BOTH networks in parallel (mainnet RING_DEPTH=7 · regtest RING_DEPTH=3; PROD FRI $PROD_TRIPLE; ~1 h each, sequential) ===="
par2 "gen_fold_vk" /tmp/rebake_vk_mainnet.log env -u SPECIE_FOLD_SAMPLE_CACHE SPECIE_FOLD_PROD=1 "$BIN/gen_fold_vk" --full \
  -- /tmp/rebake_vk_regtest.log env -u SPECIE_FOLD_SAMPLE_CACHE SPECIE_FOLD_PROD=1 RING_DEPTH=3 "$BIN/gen_fold_vk" --full
since

echo "==== [3+4] aggregate KATs + LIVE-genesis fixtures, BOTH networks in parallel (each self-checks VK MATCH against the pin just written; ~2 h) ===="
par2 "gen_aggregate_kats" /tmp/rebake_kats_mainnet.log env -u SPECIE_FOLD_SAMPLE_CACHE SPECIE_FOLD_PROD=1 "$BIN/gen_aggregate_kats" \
  -- /tmp/rebake_kats_regtest.log env -u SPECIE_FOLD_SAMPLE_CACHE SPECIE_FOLD_PROD=1 RING_DEPTH=3 "$BIN/gen_aggregate_kats"
python3 ci/check_genesis_network_pins.py
since

echo "==== [4b] release-ACCEPT KATs (ALWAYS run; prod FRI; the node gate for specie_accept_batch_release_stateless) ===="
env -u SPECIE_FOLD_SAMPLE_CACHE SPECIE_FOLD_PROD=1 "$BIN/gen_release_accept_kats" > /tmp/rebake_release_kats.log 2>&1 \
  || { echo "  !! gen_release_accept_kats FAILED (log: /tmp/rebake_release_kats.log)"; tail -20 /tmp/rebake_release_kats.log; exit 1; }
tail -1 /tmp/rebake_release_kats.log

echo "==== [4c] native aggregate/history fixture pins (both networks) ===="
env -u SPECIE_FOLD_SAMPLE_CACHE cargo test --release --manifest-path "$FOLD" --test aggregate_fixture_pins \
  || { echo "  !! native aggregate/history fixture pins RED"; exit 1; }

echo "==== [5] re-extract the fingerprint + Lean model + census goldens (EXTRACT_WRITE=1) ===="
EXTRACT_W=green
# Every golden in the extract suite (step [6] reads them all), not only the grouping one.
( cd prover/validity && EXTRACT_WRITE=1 cargo test --release --test pq_w24_constraint_extract > /tmp/rebake_extract_write.log 2>&1 ) || EXTRACT_W=red
( cd prover/validity && EXTRACT_WRITE=1 cargo test --release --test component_field_census > /tmp/rebake_census_write.log 2>&1 ) || EXTRACT_W=red
# The compact retained AIR read by the Lean compact proofs.
( cd prover/validity && SPECIE_EXPORT_COMPACT_RETAINED="$ROOT/formal/extracted/compact_k32_retained.dag" \
    cargo test --release --test pq_w24_perm_sites compact_transports_retained_assertions -- --exact \
    > /tmp/rebake_retained_write.log 2>&1 ) || EXTRACT_W=red
if ! git diff --quiet -- formal/extracted/compact_k32_retained.dag; then
  echo "  !! formal/extracted/compact_k32_retained.dag CHANGED: the Lean compact proofs"
  echo "     (formal/Specie/Block/Compact*.lean, ci/lean/replay_compact_retained.lean) cite assertion"
  echo "     indices and counts in it. Update them before ci/circuit.sh finish."
fi
if [ "$EXTRACT_W" = red ]; then
  echo "  !! THE RE-EXTRACTION ITSELF FAILED — the goldens below are PARTIALLY written, not current."
  echo "     The extractor fails closed on an obligation it cannot resolve, and names every one in a"
  echo "     single run. Reconcile those, then re-run step [5]; the bake artifacts already written stand."
  grep -aE "stable gate|IDENTITY \`|NAMED ALIAS|current bodies of" /tmp/rebake_extract_write.log | head -20 | sed 's/^/       /'
fi
echo "  regenerated: every pq_w24_constraint_extract golden (fingerprints, constraint dumps, Extracted*.lean),"
echo "               formal/extracted/component_field_coverage.txt, formal/extracted/compact_k32_retained.dag"

echo "==== [6] verify the CHEAP cascade — seconds to minutes, so it blocks ===="
EXTRACT_G=green
( cd prover/validity && cargo test --release --test pq_w24_constraint_extract --test component_field_census \
    > /tmp/rebake_extract_read.log 2>&1 ) || EXTRACT_G=red
( cd prover/validity && cargo test --release --test pq_w24_perm_sites compact_transports_retained_assertions -- --exact \
    >> /tmp/rebake_extract_read.log 2>&1 ) || EXTRACT_G=red
grep -aE "^test result|^    [a-z_0-9]+$|^failures:" /tmp/rebake_extract_read.log | sed 's/^/  /' || true
[ "$EXTRACT_G" = green ] || echo "  !! the cheap cascade is RED — the names are above, the log is /tmp/rebake_extract_read.log"
RELEASE_KATS_G=green
( cd prover/fold/specie-fold && SPECIE_FOLD_PROD=1 cargo test --release --test release_accept_kats \
    > /tmp/rebake_release_kats_verify.log 2>&1 ) || RELEASE_KATS_G=red
grep -aE "^test result|row [0-9]" /tmp/rebake_release_kats_verify.log | sed "s/^/  /" | tail -8 || true
[ "$RELEASE_KATS_G" = green ] || echo "  !! release-ACCEPT KAT verify RED (log: /tmp/rebake_release_kats_verify.log)"
if [ "$EXTRACT_W" != green ] || [ "$EXTRACT_G" != green ] || [ "$RELEASE_KATS_G" != green ]; then
  bash ci/rebake_stamp.sh conformance/rebake_provenance.json \
    artifacts=red extract=red census=red release_kats=red || true
  echo "  !! re-extraction or its read gate failed; refusing to finish the bake"
  exit 1
fi
SPAN_G=not_run
echo "  Lean transcription pins are checked by ci/formal_audit.sh, outside the release path."

echo "==== [6b] the proof lane (lean=$LEAN) ===="
LEAN_G=not_run
if [ "$LEAN" = no ]; then
  echo "  SKIPPED and RECORDED AS not_run — not as green. Run ci/formal_audit.sh separately."
  echo "  The bake artifacts do not depend on Lean; the release record must not claim formal coverage."
else
  if SPECIE_NO_STAMPS=1 SPECIE_SKIP_AUDIT_CONTROLS=0 ./ci/check_lean_proofs.sh --require-lean >/tmp/rebake_lean.log 2>&1; then
    LEAN_G=green; echo "  Lean proofs type-check against the regenerated model."
  elif _lean_rc=$?; [ "$_lean_rc" -eq 3 ] && grep -qE '^==== Lean proofs: (CONDITIONAL|INCOMPLETE)' /tmp/rebake_lean.log; then
    LEAN_G=conditional
    echo "  Lean proofs type-check and the axiom audit is clean, but a DECLARED OBLIGATION stands, so this"
    echo "  is recorded as CONDITIONAL and NOT as green:"
    grep -a 'OWED ' /tmp/rebake_lean.log | head -2 | sed 's/^/    /'
    echo "  The bake artifacts do not depend on it; the release record must not claim unconditional"
    echo "  formal coverage while it stands. Discharge it or accept a conditional verdict, explicitly."
  else
    LEAN_G=red
    case "$(./ci/lean_fail_cause.sh /tmp/rebake_lean.log)" in
      NOT_RUN)
        echo "  !! LEAN LANE DID NOT RUN — the dependency/toolchain step failed, so the proofs were NEVER"
        echo "     CHECKED. That is NOT evidence about the regenerated model, in either direction." ;;
      MODEL_CHANGED)
        echo "  !! LEAN RED and the re-extraction DID change the model — reconcile the matching"
        echo "     formal/Specie/Extracted*Proof.lean and the generated lifts:"
        echo "       - extracted gates renumber when a constraint is added; the identity pins absorb that,"
        echo "         so a FAILURE here means an obligation genuinely changed, not that it moved;"
        echo "       - a gate that stops lifting usually wants a RANGE fact, not a new proof: check"
        echo "         Specie.Machines.LiftCore.gatedRangeTable / lift_gen.grange before touching a tactic."
        echo "     Changed: $(git status --porcelain formal/extracted formal/Specie | tr '\n' ' ')" ;;
      *)
        echo "  !! LEAN RED, but the re-extracted model is BYTE-IDENTICAL to the committed one, so this is"
        echo "     NOT a model/proof mismatch from this bake. Read the log for the real cause." ;;
    esac
    tail -12 /tmp/rebake_lean.log | sed 's/^/       /'
    [ "$LEAN" != require ] || { echo "  --require-lean: FAILING the bake."; exit 1; }
    echo "  RECORDED as red; the bake artifacts stand and the stamp will say so."
  fi
fi

if [ "$MODE" = full ]; then
echo "==== [7] RELEASE ACCEPTANCE (--full) — the prod-FRI daemon roundtrip + both fold_vk_pin checks (~1 h 20) ===="
# in its full gate and invokes this script with --daemon-only, so each distinct claim runs once there.
./ci/release_acceptance.sh || { echo "  !! release acceptance RED — the production daemon path or a VK pin does not accept the bake"; exit 1; }
echo "==== [7b] C-ABI acceptance replay (22 aggregate+release cases vs the reference .so) ===="
RUSTFLAGS="-C target-cpu=x86-64" cargo build --locked --release --manifest-path "$FOLD" --lib > /tmp/rebake_lib.log 2>&1 \
  || { echo "  !! reference .so build FAILED (log: /tmp/rebake_lib.log)"; tail -20 /tmp/rebake_lib.log; exit 1; }
python3 docs/spec/tools/check_verifier_binary.py --library prover/fold/target/release/libspecie_fold.so --report /tmp/rebake_cabi_acceptance.json \
  || { echo "  !! C-ABI acceptance replay RED -- the reference library rejects a case it must accept"; exit 1; }
since
else
echo "==== [7] release acceptance SKIPPED (fast path; run with --full, or let ci/release.sh <tag> bind it) ===="
fi

echo ""
ACC_G=not_run; [ "$MODE" = full ] && ACC_G=green
echo "==== [8] PROVENANCE STAMP — what this bake produced and what was actually checked ===="
./ci/rebake_stamp.sh conformance/rebake_provenance.json \
  artifacts=green extract="$EXTRACT_G" census="$EXTRACT_G" release_kats="$RELEASE_KATS_G" \
  span_pin="$SPAN_G" lean_proofs="$LEAN_G" acceptance="$ACC_G"

echo ""
echo "  mainnet fold VK: $(sha conformance/mainnet/fold_vk.bin)"
echo "  regtest fold VK: $(sha conformance/regtest/fold_vk.bin)"
echo "  RE-BAKE ($MODE) finished in $(( ($(date +%s) - T0) / 60 )) min"
echo ""
echo "  NEXT:  ./ci/rebake_land.sh"
echo ""
echo "  This updates EXPORT_VERSION, conformance fixtures, consts.tex, the spec artifact"
echo "  bundle, and the vendored-source manifest. Review the printed changelog and spec"
echo "  digest. The --check mode verifies the generated artifacts."
echo ""
echo "  THEN:  commit, and run GATE_TIER=fast ci/gate.sh       that is all a circuit update needs"
echo ""
echo "  PRE-LAUNCH ONLY (once before a release, not per circuit change): ci/prelaunch.sh"
echo "  ci/circuit.sh runs this script, rebake_land.sh and the rest of a circuit change for you."
echo ""
