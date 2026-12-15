#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
# Build the Specie node and run its full gate: CTest, live integration, functional tests, and the
# generator, provenance and tripwire checks.
# The combined monorepo gate calls this component; CI also runs it directly for the sanitizer
# and extended lanes.
# Static checks and the build are fatal. Test tiers all run to completion and are reported
# together at the end, so a green result means every tier ran and passed.
# Environment: NODE_GATE_TIER (fast|full), NODE_CTEST_TIER (standard|full), NODE_GATE_PHASE
# (all|ctest|followup), NODE_CTEST_SHARD (k/N), SPECIE_SANITIZE, SPECIE_BUILD_DIR, SPECIE_EXTENDED
# (adds the soak runners and the block-composition mutation check).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
NODE_PHASE="${NODE_GATE_PHASE:-all}"
unset NODE_GATE_PHASE
case "$NODE_PHASE" in
  all|ctest|followup) ;;
  *) echo 'NODE_GATE_PHASE must be all|ctest|followup' >&2; exit 2 ;;
esac
if [ "$NODE_PHASE" != all ]; then
  if [ "${NODE_GATE_TIER:-full}" != full ] || [ "${SPECIE_SANITIZE:-0}" != 0 ] ||
     [ "${SPECIE_BUILD_DIR:-build}" != build ] || [ -n "${NODE_RECEIPT_EVIDENCE_DIR:-}" ] ||
     [ "${NODE_CTEST_FOLLOWUP:-0}" != 0 ]; then
    echo 'Node phases require the full unsanitized tier, build directory, and no receipt capture or CTest follow-up' >&2
    exit 2
  fi
  if { [ "$NODE_PHASE" = ctest ] && [ -z "${NODE_CTEST_SHARD:-}" ]; } ||
     { [ "$NODE_PHASE" = followup ] && [ -n "${NODE_CTEST_SHARD:-}" ]; }; then
    echo 'The ctest phase requires NODE_CTEST_SHARD; the followup phase forbids it' >&2
    exit 2
  fi
  [ -n "${GATE_EXPECT_SHA:-}" ] && [ "$(git -C "$ROOT" rev-parse HEAD)" = "$GATE_EXPECT_SHA" ] || {
    echo 'Node phase HEAD does not match GATE_EXPECT_SHA' >&2; exit 2;
  }
  NODE_STATUS="$(git -C "$ROOT" status --porcelain --untracked-files=no)" || {
    echo 'Could not verify the node phase checkout' >&2; exit 2;
  }
  [ -z "$NODE_STATUS" ] || {
    echo 'Node phase tracked checkout is dirty' >&2; exit 2;
  }
fi
for component in PROVER FOLD; do
  case "$component" in
    PROVER) var=SPECIE_PROVER_DIR; expected="$ROOT/prover/validity" ;;
    FOLD) var=SPECIE_FOLD_DIR; expected="$ROOT/prover/fold" ;;
  esac
  if [ -n "${!var:-}" ]; then
    selected="$(cd "${!var}" 2>/dev/null && pwd -P)" || {
      echo "$var does not exist: ${!var}" >&2; exit 1;
    }
    [ "$selected" = "$expected" ] || {
      echo "$var must name this checkout's $expected" >&2; exit 1;
    }
  fi
done
cd "$ROOT"
echo "== node/fold genesis-network boundary (before build and live proofs) =="
python3 ci/check_genesis_network_pins.py
SCRATCH="$(mktemp -d "${TMPDIR:-/tmp}/specie-node-gate.XXXXXX")"
NODE_TEST_TMPDIR=""
trap 'rm -rf "$SCRATCH"; if [ -n "$NODE_TEST_TMPDIR" ]; then rm -rf "$NODE_TEST_TMPDIR"; fi' EXIT
NODE_GATE_TIER="${NODE_GATE_TIER:-full}"
case "$NODE_GATE_TIER" in
  fast|full) ;;
  *) echo "NODE_GATE_TIER must be fast|full (got '$NODE_GATE_TIER')" >&2; exit 2 ;;
esac
NODE_CTEST_TIER="${NODE_CTEST_TIER:-full}"
case "$NODE_CTEST_TIER" in
  standard|full) ;;
  *) echo "NODE_CTEST_TIER must be standard|full (got '$NODE_CTEST_TIER')" >&2; exit 2 ;;
esac
NODE_CTEST_FOLLOWUP="${NODE_CTEST_FOLLOWUP:-0}"
case "$NODE_CTEST_FOLLOWUP" in
  0) ;;
  1) [ -n "${NODE_CTEST_SHARD:-}" ] || { echo 'NODE_CTEST_FOLLOWUP requires NODE_CTEST_SHARD' >&2; exit 2; } ;;
  *) echo 'NODE_CTEST_FOLLOWUP must be 0|1' >&2; exit 2 ;;
esac

BUILD_DIR="${SPECIE_BUILD_DIR:-build}"
if [ "${SPECIE_SANITIZE:-0}" = "1" ]; then
  echo "== sanitizer lane: ASan + UBSan (fatal) =="
  CXX_BIN="${CXX:-c++}"
  if "$CXX_BIN" --version 2>/dev/null | grep -qi clang; then
    SAN_NO="vptr,function,nonnull-attribute,returns-nonnull-attribute,pointer-overflow,alignment"
  else
    SAN_NO="vptr,nonnull-attribute,returns-nonnull-attribute,pointer-overflow,alignment"
  fi
  SAN_FLAGS="-fsanitize=address,undefined -fno-sanitize=$SAN_NO -fno-omit-frame-pointer -fno-sanitize-recover=address,undefined"
  CMAKE_BUILD_ARGS=(-DCMAKE_BUILD_TYPE=RelWithDebInfo
                    -DCMAKE_C_FLAGS="$SAN_FLAGS" -DCMAKE_CXX_FLAGS="$SAN_FLAGS"
                    -DCMAKE_EXE_LINKER_FLAGS="-fsanitize=address,undefined")
  export ASAN_OPTIONS="detect_leaks=0:abort_on_error=1:print_stacktrace=1"
  export UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1:suppressions=$ROOT/ci/ubsan.supp"
else
  CMAKE_BUILD_ARGS=(-DCMAKE_BUILD_TYPE=Release)
fi

# Pins the prover and fold paths to this checkout and clears prebuilt-library overrides, so a
# cached path from another checkout cannot be linked into the gate.
CMAKE_BUILD_ARGS+=(-DBUILD_TESTING=ON -DSPECIE_BUILD_WALLET=ON -DSPECIE_BUILD_TOOLS=ON
                   -DSPECIE_PROVER_DIR="$ROOT/prover/validity" -DSPECIE_FOLD_DIR="$ROOT/prover/fold"
                   -DSPECIE_PROVER_TARGET_DIR="$ROOT/prover/validity/target"
                   -DSPECIE_FOLD_TARGET_DIR="$ROOT/prover/fold/target" -DSPECIE_FOLD_CPU_PROFILE=baseline
                   -DSPECIE_PROVER_PREBUILT= -DSPECIE_FOLD_PREBUILT=)

echo "== width-24 Word truncation tripwire (no hand-rolled limb conversions outside word_codec.h) =="
bash ci/word_width_tripwire.sh

echo "== thread-safety-live tripwire (the cs_main compile-time proof isn't silently disabled by -w) =="
bash ci/thread_safety_live.sh

echo "== exhaustive-switch tripwire (EXHAUSTIVE AcceptResult/CommitResult switches really are -Wswitch-guarded) =="
bash ci/switch_tripwire.sh

echo "== durable-write-ordering scan (matched source functions registered and documented) =="
bash ci/durable_write_ordering.sh

echo "== crash-seam label lint (every literal MaybeKill/CrashArmedFor label is referenced by test code; NOT an arming proof — see script) =="
bash ci/crash_seam_lint.sh

echo "== reorg-effect-reversal tripwire (every node-side reorg cell is registered WITH a living reversal test) =="
bash ci/reorg_effect_matrix.sh

echo "== verify vendored provenance manifest =="
python3 provenance/tools/verify_provenance.py check provenance/PROVENANCE-bitcoin-shell.tsv node/src/bitcoin_shell
python3 provenance/tools/verify_provenance.py check provenance/PROVENANCE-rpc-net.tsv . --subset
python3 provenance/tools/verify_provenance.py check provenance/PROVENANCE-third-party.tsv . --subset

echo "== consensus_constants.h drift check (generated from conformance pin) =="
python3 cmake/gen_consensus_constants.py conformance/consensus_constants.json "$SCRATCH/consensus_constants.h"
diff -q node/src/consensus/consensus_constants.h "$SCRATCH/consensus_constants.h" \
  && echo "  consensus_constants.h matches the conformance pin" \
  || { echo "FATAL: consensus_constants.h drifted from conformance/consensus_constants.json"; exit 1; }

# spec: rule:aggproof
echo "== fold_vk.gen.h drift check (embedded from the fold VK pin) =="
python3 cmake/gen_fold_vk.py conformance/mainnet/fold_vk.bin conformance/mainnet/fold_vk.json "$SCRATCH/fold_vk.gen.h" \
  conformance/regtest/fold_vk.bin conformance/regtest/fold_vk.json
diff -q node/src/consensus/fold/fold_vk.gen.h "$SCRATCH/fold_vk.gen.h" \
  && echo "  fold_vk.gen.h matches the fold VK pin" \
  || { echo "FATAL: fold_vk.gen.h drifted from conformance/mainnet/fold_vk.bin — regen: cmake/gen_fold_vk.py"; exit 1; }

echo "== vendored surface closure (the registry must account for every file on disk) =="
bash ci/surface_closure.sh

echo "== negative controls (every gate above must be provably able to FAIL) =="
bash ci/negative_controls.sh

echo "== configure (${BUILD_DIR}) =="
cmake -S . -B "$BUILD_DIR" "${CMAKE_BUILD_ARGS[@]}"

echo "== build (libbitcoin_shell, leveldb, specie_* libs, specied, tests) =="
cmake --build "$BUILD_DIR" --parallel "${SPECIE_BUILD_JOBS:-2}"

echo "== libevent no-OpenSSL invariant (nm symbols) =="
TLS_SYMS=$(nm -A "$BUILD_DIR"/node/third_party/libevent/lib/libevent_core.a \
                 "$BUILD_DIR"/node/third_party/libevent/lib/libevent_extra.a 2>/dev/null \
           | grep -iE 'bufferevent_openssl|SSL_new|SSL_CTX_new|EVP_' || true)
if [ -n "$TLS_SYMS" ]; then
  echo "FATAL: OpenSSL/TLS symbol in vendored libevent (EVENT__DISABLE_OPENSSL should be ON):"; echo "$TLS_SYMS"; exit 1
fi
echo "  OK: no OpenSSL/TLS symbol in vendored libevent"

echo "== specied --version (must run and exit 0) =="
"./$BUILD_DIR/specied" --version

GATE_FAILS=()
run_tier() {
  local name="$1"; shift
  echo "== tier: $name =="
  local rc=0
  "$@" || rc=$?
  LAST_TIER_RC="$rc"
  if [ "$rc" -eq 0 ]; then echo "  [tier PASS] $name"; else echo "  [tier FAIL] $name (exit $rc)"; GATE_FAILS+=("$name"); fi
}

if [ -d /dev/shm ] && [ "$(stat -f -c %T /dev/shm 2>/dev/null)" = tmpfs ]; then
  NODE_TEST_TMPDIR="$(mktemp -d /dev/shm/specie-node-gate.XXXXXX)"
  export TMPDIR="$NODE_TEST_TMPDIR" TMP="$NODE_TEST_TMPDIR" TEMP="$NODE_TEST_TMPDIR"
  echo "  TMPDIR=$NODE_TEST_TMPDIR (tmpfs) for node tests"
fi
if [ "$NODE_PHASE" != followup ]; then
echo "== ctest =="
if [ -n "${NODE_RECEIPT_EVIDENCE_DIR:-}" ] && [ "$NODE_GATE_TIER" != full ]; then
  echo "NODE_RECEIPT_EVIDENCE_DIR requires NODE_GATE_TIER=full" >&2; exit 2
fi
if [ -n "${NODE_RECEIPT_EVIDENCE_DIR:-}" ] && [ "$NODE_CTEST_TIER" != full ]; then
  echo "NODE_RECEIPT_EVIDENCE_DIR requires NODE_CTEST_TIER=full" >&2; exit 2
fi
case "$BUILD_DIR" in
  /*) CTEST_JUNIT="$BUILD_DIR/ctest-results.xml" ;;
  *) CTEST_JUNIT="$ROOT/$BUILD_DIR/ctest-results.xml" ;;
esac
require_ctest_count() {
  local minimum="$1" count
  shift
  count="$(ctest --test-dir "$BUILD_DIR" --show-only=json-v1 "$@" |
    python3 -c 'import json,sys; print(len(json.load(sys.stdin)["tests"]))')" || return 1
  if [ "$count" -lt "$minimum" ]; then
    echo "CTest selected only $count tests (required at least $minimum)" >&2
    return 1
  fi
  echo "  CTest selected $count tests"
  CTEST_SELECTED_COUNT="$count"
}
CTEST_SHARD_ARGS=()
if [ -n "${NODE_CTEST_SHARD:-}" ]; then
  _ck="${NODE_CTEST_SHARD%%/*}"; _cn="${NODE_CTEST_SHARD##*/}"
  case "$_ck" in ''|*[!0-9]*) echo "NODE_CTEST_SHARD must be k/N (got '$NODE_CTEST_SHARD')" >&2; exit 2 ;; esac
  case "$_cn" in ''|*[!0-9]*) echo "NODE_CTEST_SHARD must be k/N (got '$NODE_CTEST_SHARD')" >&2; exit 2 ;; esac
  { [ "$_cn" -ge 1 ] && [ "$_ck" -lt "$_cn" ]; } || { echo "NODE_CTEST_SHARD needs 0<=k<N (got '$NODE_CTEST_SHARD')" >&2; exit 2; }
  if [ -n "${NODE_RECEIPT_EVIDENCE_DIR:-}" ]; then
    echo "NODE_CTEST_SHARD is incompatible with NODE_RECEIPT_EVIDENCE_DIR (receipt capture assumes the full run)" >&2; exit 2
  fi
  CTEST_SHARD_ARGS=(-I "$(( _ck + 1 )),,$_cn")
  echo "  CTest PARTITION $_ck of $_cn -> ctest ${CTEST_SHARD_ARGS[*]}"
  python3 ci/merge_ctest_shards.py --record --build "$BUILD_DIR" \
    --shard "$NODE_CTEST_SHARD" --tier "$NODE_CTEST_TIER" --gate-tier "$NODE_GATE_TIER" \
    --out "$(dirname "$CTEST_JUNIT")/ctest-shard.json"
fi
if [ "$NODE_GATE_TIER" = fast ]; then
  require_ctest_count 60 --label-exclude 'slow|acceptance'
  run_tier "ctest non-slow" ctest --test-dir "$BUILD_DIR" --output-on-failure \
    --parallel "${SPECIE_CTEST_JOBS:-4}" --label-exclude 'slow|acceptance' --output-junit "$CTEST_JUNIT" \
    "${CTEST_SHARD_ARGS[@]}"
elif [ -n "${NODE_RECEIPT_EVIDENCE_DIR:-}" ]; then
  mkdir -p "$(dirname "$NODE_RECEIPT_EVIDENCE_DIR")"
  mkdir "$NODE_RECEIPT_EVIDENCE_DIR" || { echo "receipt evidence directory already exists; choose a fresh path" >&2; exit 2; }
  CTEST_JUNIT="$NODE_RECEIPT_EVIDENCE_DIR/ctest.xml"
  require_ctest_count 90
  run_tier "ctest" env -u SPECIE_PROVERD -u SPECIE_PROVERD_SOCKET \
    RECEIPT_REORG_OUTDIR="$NODE_RECEIPT_EVIDENCE_DIR" \
    ctest --test-dir "$BUILD_DIR" --output-on-failure --parallel "${SPECIE_CTEST_JOBS:-4}" \
      --output-junit "$CTEST_JUNIT"
  CTEST_RC="$LAST_TIER_RC"
  run_tier "receipt evidence capture" python3 ci/receipt_capture.py capture \
    --build "$BUILD_DIR" --out "$NODE_RECEIPT_EVIDENCE_DIR" --ctest-exit "$CTEST_RC"
else
  if [ "$NODE_CTEST_TIER" = standard ]; then
    require_ctest_count 90 --label-exclude 'nightly|release'
    run_tier "ctest (nightly and release tests excluded)" ctest --test-dir "$BUILD_DIR" --output-on-failure \
      --parallel "${SPECIE_CTEST_JOBS:-4}" --label-exclude 'nightly|release' --output-junit "$CTEST_JUNIT" \
      "${CTEST_SHARD_ARGS[@]}"
  else
    require_ctest_count 90 --label-exclude release
    run_tier "ctest (release test excluded)" ctest --test-dir "$BUILD_DIR" --output-on-failure \
      --parallel "${SPECIE_CTEST_JOBS:-4}" --label-exclude release --output-junit "$CTEST_JUNIT" \
      "${CTEST_SHARD_ARGS[@]}"
  fi
fi
if [ -n "${NODE_CTEST_SHARD:-}" ]; then
  if [ "$NODE_CTEST_FOLLOWUP" = 0 ]; then
    if [ "${#GATE_FAILS[@]}" -eq 0 ]; then
      echo "== ctest partition $NODE_CTEST_SHARD PASS (JUnit: $CTEST_JUNIT) =="
      exit 0
    fi
    echo "== ctest partition $NODE_CTEST_SHARD FAIL: ${GATE_FAILS[*]} ==" >&2
    exit 1
  fi
else
  run_tier "ctest result policy" python3 - "$CTEST_JUNIT" "$CTEST_SELECTED_COUNT" "${NODE_RECEIPT_EVIDENCE_DIR:+release}" <<'PY_CTEST'
import sys
import xml.etree.ElementTree as ET

path, selected, mode = sys.argv[1], int(sys.argv[2]), sys.argv[3]
root = ET.parse(path).getroot()
cases = root.findall("testcase")
if len(cases) != selected:
    raise SystemExit(f"CTest selected {selected} tests but JUnit recorded {len(cases)}")
allowed = set()
skipped = {case.attrib["name"] for case in cases if case.find("skipped") is not None}
unexpected = skipped - allowed
if unexpected:
    raise SystemExit(f"Unexpected skipped CTests: {sorted(unexpected)}")
print(f"CTest JUnit: {len(cases)} results, {len(skipped)} classified skips")
PY_CTEST
fi
fi

if [ "$NODE_GATE_TIER" = fast ]; then
  echo "== live integration: full tier only =="
elif [ "${SPECIE_SANITIZE:-0}" != "1" ] && [ "$BUILD_DIR" = "build" ]; then
  echo "== live integration: walletd <-> specied (mine_verify + recover_verify) =="
  run_tier "live-integration: mine_verify" bash "$ROOT/wallet/scripts/mine_verify.sh"
  run_tier "live-integration: recover_verify" bash "$ROOT/wallet/scripts/recover_verify.sh"
else
  echo "== live integration: SKIPPED (sanitizer lane or non-default build dir) =="
fi

if [ "$NODE_GATE_TIER" = fast ]; then
  echo "== functional suite: full tier only =="
elif [ "${SPECIE_SANITIZE:-0}" != "1" ] && [ "$BUILD_DIR" = "build" ]; then
  # feature_bridge_in_relayer.py needs the relayer built from this checkout.
  run_tier "build specie-relayer" env CARGO_TARGET_DIR="$ROOT/relayer/target" \
    cargo build --release --locked --manifest-path "$ROOT/relayer/Cargo.toml"
  if [ "${SPECIE_EXTENDED:-0}" = "1" ]; then
    echo "== functional suite (EXTENDED: standard set + *_soak.py long runners) =="
    run_tier "functional suite (extended)" env -u SPECIE_RELAYER_BIN python3 node/test/functional/test_runner.py --extended
  else
    echo "== functional suite (standard set; soaks are extended-only) =="
    run_tier "functional suite" env -u SPECIE_RELAYER_BIN python3 node/test/functional/test_runner.py
  fi
elif [ "${SPECIE_SANITIZE:-0}" = "1" ]; then
  echo "== functional subset UNDER SANITIZERS (daemon + RPC + wire; the rest of the tier is unsanitized) =="
  run_tier "functional subset (sanitizer)" \
    env SPECIED="$ROOT/$BUILD_DIR/specied" SPECIE_CLI="$ROOT/$BUILD_DIR/specie-cli" SPECIE_BUILD_DIR="$BUILD_DIR" \
    python3 node/test/functional/test_runner.py \
      p2p_handshake.py p2p_tx_relay.py p2p_peer_discovery.py feature_bitcoin_anchor.py
else
  echo "== functional suite: SKIPPED (non-default build dir) =="
fi

# Mutates node sources and rebuilds, so it runs once (never in a CTest shard) after the suites above.
if [ "${SPECIE_EXTENDED:-0}" = "1" ] && [ "$NODE_GATE_TIER" = full ] && [ "${SPECIE_SANITIZE:-0}" != "1" ] &&
   [ "$BUILD_DIR" = "build" ] && [ "$NODE_PHASE" != ctest ]; then
  echo "== block-composition mutation check (EXTENDED: each rule removed in turn must turn the matrix red) =="
  run_tier "block shape mutation" bash "$(dirname "$0")/block_shape_mutation.sh" "$BUILD_DIR"
fi

echo "== production assert policy (our code + leveldb must build asserts-ON) =="
run_tier "assert policy" bash "$(dirname "$0")/assert_policy.sh" "$BUILD_DIR"

echo "== include-namespace collision (no native file may shadow a vendored Bitcoin header) =="
run_tier "namespace collision" bash "$(dirname "$0")/namespace_collision.sh"

echo "== conformance-vector consumer closure (every KAT vector must have a reader) =="
run_tier "kat consumers" python3 "$(dirname "$0")/kat_consumers.py" --node

echo "== node/consensus/export artifact pin (every recorded hash must match) =="
run_tier "vendor integrity" bash "$(dirname "$0")/vendor_integrity.sh"

if [ "${#GATE_FAILS[@]}" -ne 0 ]; then
  echo "node-gate: FAILED — ${#GATE_FAILS[@]} tier(s) did not pass: ${GATE_FAILS[*]}"
  exit 1
fi
if [ "$NODE_PHASE" = followup ]; then
  echo "node_phase: PASS followup $GATE_EXPECT_SHA"
  echo "node-gate: OK (follow-up checks passed)"
elif [ -n "${NODE_CTEST_SHARD:-}" ]; then
  echo "node-gate: OK (CTest partition $NODE_CTEST_SHARD and follow-up checks passed)"
else
  echo "node-gate: OK (all tiers ran + passed)"
fi
