#!/usr/bin/env bash
# Runs the whole digest known-answer-test (KAT) harness with one command.
# Exports production transaction fields, generates DigKat.lean, builds the Lean corpus remotely,
# hashes it, runs the Lean harness, and compares decoded fields with production.
# Exits non-zero unless every step succeeds and its success marker is present.
# usage: formal/kat/run.sh [remote-checkout-dir]   (default: SPECIE_REMOTE_CHECKOUT)
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
. "$HERE/export_step.sh"
LOG="$HERE/final.log"

echo "== 1/5  production decode + export (cargo)"
run_export "$ROOT/prover/validity" 1 "$HERE/tx_fields.json" -- test --release --test lean_dig_export || exit 1

echo "== 2/5  generate DigKat.lean"
rm -f "$HERE/DigKat.lean"
( cd "$HERE" && python3 gen_digkat.py )
test -s "$HERE/DigKat.lean" || { echo "FAIL: DigKat.lean was not generated"; exit 1; }

echo "== 3/5  sync, then BUILD the imported modules (provenance for the compiled corpus)"
ssh "$REMOTE_HOST" "test -d $CLONE/formal/Specie" || { echo "FAIL: $CLONE/formal/Specie does not exist"; exit 1; }
ssh "$REMOTE_HOST" "mkdir -p $CLONE/formal/kat"
rsync -a "$HERE/DigKat.lean" "$HERE/PermEval.lean" "$HERE/DigEval.lean" "$HERE/corpus_hash.sh" "${REMOTE_HOST}:$CLONE/formal/kat/"
BUILD_OUT=""
if ! BUILD_OUT="$(ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && lake build 2>&1")"; then
  echo "FAIL: lake build did not succeed — the compiled corpus cannot be attributed to these sources"
  echo "$BUILD_OUT" | tail -15
  exit 1
fi
echo "$BUILD_OUT" | grep -q "Build completed successfully" || {
  echo "FAIL: lake build did not report completion — refusing to attribute the compiled corpus"
  echo "$BUILD_OUT" | tail -15
  exit 1; }
echo "$BUILD_OUT" | tail -3 | sed 's/^/   /'

CORPUS_HASH=""
if ! CORPUS_HASH="$(ssh "$REMOTE_HOST" "bash $CLONE/formal/kat/corpus_hash.sh $CLONE/formal/Specie")"; then
  echo "FAIL: could not hash the corpus under test"; exit 1
fi
test -n "$CORPUS_HASH" || { echo "FAIL: empty corpus hash"; exit 1; }
echo "   corpus under test (built, THEN hashed): $CORPUS_HASH"

echo "== 4/5  run the harness on the remote runner ($CLONE)"
ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && timeout 3600 lake env lean --run kat/DigKat.lean" > "$LOG" 2>&1 || {
  echo "FAIL: the Lean run exited non-zero"; tail -20 "$LOG"; exit 1; }
grep -q "AGREEMENT ON 9 CASES" "$LOG" || {
  echo "FAIL: the digest agreement marker is absent — the run did not complete or a vector mismatched"
  grep -vE "^FIELD " "$LOG" | tail -20; exit 1; }
grep -vE "^FIELD " "$LOG" | tail -12

echo "== 5/5  compare decoded fields against production"
python3 "$HERE/check_fields.py" "$LOG"

echo
echo "==== dig KAT: ALL STEPS PASSED ===="
echo "     agreement on 9 cases (7 conformance vectors + 2 independent bridge inputs); NOT production refinement"
echo "     compiled corpus built from sources hashing $CORPUS_HASH"
