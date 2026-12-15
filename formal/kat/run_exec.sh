#!/usr/bin/env bash
# Runs the execution-root harness with one command.
# Checks the Lean op-table and execution-root model against production, including the consensus
# path through block-body parsing, after building and hashing the Lean corpus remotely.
# usage: formal/kat/run_exec.sh [remote-checkout-dir]   (default: SPECIE_REMOTE_CHECKOUT)
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
. "$HERE/export_step.sh"
LOG="$HERE/exec.log"

echo "== 1/6  production vectors the conformance file cannot discriminate (cargo, prover)"
run_export "$ROOT/prover/validity" 2 "$HERE/exec_extra.json" "$HERE/exec_bodies.json" -- test --release --test lean_exec_export || exit 1

echo "== 2/6  the CONSENSUS PATH export: body -> segments -> executionRoot PI (cargo, fold)"
run_export "$ROOT/prover/fold/specie-fold" 1 "$HERE/exec_prodpath.json" -- test --release --lib cv6_exec_prodpath || exit 1

echo "== 3/6  generate ExecKat.lean"
rm -f "$HERE/ExecKat.lean"
( cd "$HERE" && python3 gen_execkat.py )
test -s "$HERE/ExecKat.lean" || { echo "FAIL: ExecKat.lean was not generated"; exit 1; }

echo "== 4/6  sync, then BUILD the imported modules (provenance for the compiled corpus)"
ssh "$REMOTE_HOST" "test -d $CLONE/formal/Specie" || { echo "FAIL: $CLONE/formal/Specie does not exist"; exit 1; }
rsync -a "$HERE/ExecKat.lean" "$HERE/corpus_hash.sh" "${REMOTE_HOST}:$CLONE/formal/kat/"
BUILD_OUT=""
if ! BUILD_OUT="$(ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && lake build 2>&1")"; then
  echo "FAIL: lake build did not succeed — the compiled corpus cannot be attributed to these sources"
  echo "$BUILD_OUT" | tail -15; exit 1
fi
echo "$BUILD_OUT" | grep -q "Build completed successfully" || {
  echo "FAIL: lake build did not report completion"; echo "$BUILD_OUT" | tail -15; exit 1; }

CORPUS_HASH=""
if ! CORPUS_HASH="$(ssh "$REMOTE_HOST" "bash $CLONE/formal/kat/corpus_hash.sh $CLONE/formal/Specie")"; then
  echo "FAIL: could not hash the corpus under test"; exit 1
fi
test -n "$CORPUS_HASH" || { echo "FAIL: empty corpus hash"; exit 1; }
echo "   corpus under test (built, THEN hashed): $CORPUS_HASH"

echo "== 5/6  run the harness on the remote runner ($CLONE)"
ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && timeout 2400 lake env lean --run kat/ExecKat.lean" > "$LOG" 2>&1 || {
  echo "FAIL: the Lean run exited non-zero"; tail -20 "$LOG"; exit 1; }
grep -q "42/42 VALUES AGREE, 5/5 DISCRIMINATE" "$LOG" || {
  echo "FAIL: the agreement marker is absent — the run did not complete or a check mismatched"
  tail -25 "$LOG"; exit 1; }
sed 's/^/   /' "$LOG"

echo "== 6/6  the check counts match the generator's"
V="$(grep -c '^  ok    ' "$LOG")"
test "$V" = "47" || { echo "FAIL: $V checks reported, expected 47 (42 value + 5 discrimination)"; exit 1; }
grep -q "executionRoot PUBLIC INPUT of the production body->segments path" "$LOG" || {
  echo "FAIL: the consensus-path digest check is absent from the run"; exit 1; }

echo
echo "==== exec root: ALL STEPS PASSED ===="
echo "     PROVED for all inputs: EVALUATOR <-> LEAN-MODEL equivalence (ExecEval's *_holds theorems, and"
echo "       opTableA_meta for the per-position metadata). hP and hsalt remain hypotheses, supplied here."
echo "       This does NOT establish production <-> model equivalence for all inputs."
echo "     TESTED at these inputs: production agreement — the A-word encoding, the compression, two"
echo "       structured Bodies, and THE CONSENSUS PATH (parse_block_body -> the executionRoot public input)"
echo "       on a multi-tx body with both bridge branches, a matured insert and an excluded own coinbase."
echo "     STILL OPEN on the production side: all-inputs equivalence, and the NODE's own op builder, whose"
echo "       checkout predates recorded placement."
echo "     discrimination is established separately by formal/kat/mutate_exec.sh"
echo "     compiled corpus built from sources hashing $CORPUS_HASH"
