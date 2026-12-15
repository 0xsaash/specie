#!/usr/bin/env bash
# Runs lock-discipline tests on a daemon and chainindex build instrumented with DEBUG_LOCKORDER.
# DEBUG_LOCKORDER enables AssertLockHeld on the shim paths the tests below exercise.
# Builds specied and the tests in build-lockorder with assertions on (-UNDEBUG), runs the
# in-process integration and unit tests, then a functional suite against the instrumented daemon.
# This full rebuild is scheduled nightly and before release.
# Environment: SPECIE_BUILD_JOBS sets build parallelism (positive integer).
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
BD="$ROOT/build-lockorder"
JOBS="${SPECIE_BUILD_JOBS:-$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 8)}"
[[ "$JOBS" =~ ^[1-9][0-9]*$ ]] || { echo "SPECIE_BUILD_JOBS must be a positive integer" >&2; exit 2; }
if [ -d /dev/shm ] && [ "$(stat -f -c %T /dev/shm 2>/dev/null)" = tmpfs ]; then
  export TMPDIR=/dev/shm
fi

echo "== configure ($BD, -DDEBUG_LOCKORDER -UNDEBUG) =="
cmake -S "$ROOT" -B "$BD" -G "Unix Makefiles" \
  ${CXX:+-DCMAKE_CXX_COMPILER="$CXX"} \
  -DCMAKE_BUILD_TYPE=Release \
  -DBUILD_TESTING=ON -DSPECIE_BUILD_WALLET=ON \
  -DSPECIE_PROVER_DIR="$ROOT/prover/validity" \
  -DSPECIE_FOLD_DIR="$ROOT/prover/fold" \
  -DSPECIE_PROVER_TARGET_DIR="$ROOT/prover/validity/target" \
  -DSPECIE_FOLD_TARGET_DIR="$ROOT/prover/fold/target" \
  -DSPECIE_PROVER_PREBUILT= \
  -DSPECIE_FOLD_PREBUILT= \
  -DCMAKE_C_FLAGS="-DDEBUG_LOCKORDER -UNDEBUG -g" \
  -DCMAKE_CXX_FLAGS="-DDEBUG_LOCKORDER -UNDEBUG -g" >/dev/null

INT_TESTS="peer_reorg_test blockchecked_peer_penalty_test crash_matrix_test"
UNIT_SUITES="commit_path"
echo "== build specied + integration tests =="
cmake --build "$BD" --target specied $INT_TESTS specie_unit_tests specie_pow_shared specie_signer_shared -j"$JOBS"

echo "== in-process integration tests (exercise the shim connect/relay/recovery paths) =="
for t in $INT_TESTS; do
  echo "-- $t --"; "$BD/$t" || { echo "FAIL ($t) — lock-discipline / invariant abort under DEBUG_LOCKORDER"; exit 1; }
done
for s in $UNIT_SUITES; do
  echo "-- specie_unit_tests --run_test=$s --"
  "$BD/specie_unit_tests" --run_test="$s" || { echo "FAIL (unit:$s) — lock-discipline / invariant abort under DEBUG_LOCKORDER"; exit 1; }
done

echo "== functional suite against the DEBUG_LOCKORDER daemon (net / RPC / restart / reorg paths) =="
export SPECIED="$BD/specied"
export SPECIE_BUILD_DIR=build-lockorder
for t in feature_concurrent_soak rpc_chain_info feature_mining feature_persistence \
         feature_invalidate_persists_restart feature_mempool_reorg_multiblock p2p_unrequested_blocks; do
  echo "-- $t --"; python3 "$ROOT/node/test/functional/$t.py" || { echo "FAIL ($t) — abort under DEBUG_LOCKORDER"; exit 1; }
done

echo "OK: DEBUG_LOCKORDER lane green — no missing-cs_main / lock-order / index-invariant violation on any exercised path"
