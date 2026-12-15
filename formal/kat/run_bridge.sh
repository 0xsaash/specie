#!/usr/bin/env bash
# Runs the bridge-state harness with one command.
# Checks the Lean bridge model against production registrations, locks, releases and rejections
# on a scripted scenario, after building and hashing the Lean corpus remotely.
# usage: formal/kat/run_bridge.sh [remote-checkout-dir]   (default: SPECIE_REMOTE_CHECKOUT)
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
. "$HERE/export_step.sh"
LOG="$HERE/bridge.log"

echo "== 1/5  the production export (cargo, prover)"
run_export "$ROOT/prover/validity" 1 "$HERE/bridge_vectors.json" -- test --release --test lean_bridge_export || exit 1

echo "== 2/5  generate BridgeKat.lean"
rm -f "$HERE/BridgeKat.lean" || { echo "FAIL: could not remove the previous BridgeKat.lean"; exit 1; }
( cd "$HERE" && python3 gen_bridgekat.py )
test -s "$HERE/BridgeKat.lean" || { echo "FAIL: BridgeKat.lean was not generated"; exit 1; }

echo "== 3/5  sync, then BUILD the imported modules (provenance for the compiled corpus)"
ssh "$REMOTE_HOST" "test -d $CLONE/formal/Specie" || { echo "FAIL: $CLONE/formal/Specie does not exist"; exit 1; }
rsync -a "$HERE/BridgeKat.lean" "$HERE/corpus_hash.sh" "${REMOTE_HOST}:$CLONE/formal/kat/"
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

echo "== 4/5  run the harness on the remote runner ($CLONE)"
ssh -o ConnectTimeout=30 -o ServerAliveInterval=30 -o ServerAliveCountMax=6 \
    "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && timeout 3600 lake env lean --tstack=1048576 --run kat/BridgeKat.lean" > "$LOG" 2>&1 || {
  echo "FAIL: the Lean run exited non-zero"; tail -25 "$LOG"; exit 1; }
grep -qE "^[0-9]+/[0-9]+ VALUES AGREE, [0-9]+/[0-9]+ DISCRIMINATE, [0-9]+/[0-9]+ RELATIONS KERNEL-CHECKED" "$LOG" || {
  echo "FAIL: the agreement marker is absent — the run did not complete or a check mismatched"
  tail -30 "$LOG"; exit 1; }
sed 's/^/   /' "$LOG"

echo "== 5/5  the check counts match the generator's"
WANT="$(cd "$HERE" && python3 - <<'PY'
import pathlib
k = pathlib.Path('BridgeKat.lean').read_text()
print(k.count('\u2190 expect "'), k.count('\u2190 differ "'))
PY
)"
GOT_V="$(grep -c '^  ok    \[EXPORT\]' "$LOG" || true)"
GOT_D="$(grep -c '^  ok    \[DISCRIMINATION\]' "$LOG" || true)"
test "$GOT_V $GOT_D" = "$WANT" || {
  echo "FAIL: the run reported '$GOT_V $GOT_D' checks, the generated file contains '$WANT'"; exit 1; }
WANT_R="$(grep -c '\[RELATION, kernel-checked\]' "$HERE/BridgeKat.lean" || true)"
GOT_R="$(grep -c '^  ok    \[RELATION, kernel-checked\]' "$LOG" || true)"
test "$GOT_R" = "$WANT_R" || {
  echo "FAIL: the run reported $GOT_R relation theorems, the generated file carries $WANT_R"; exit 1; }
test "$GOT_R" -ge 9 || { echo "FAIL: only $GOT_R relation theorems — the five relations are not all covered"; exit 1; }
grep -q "registryRoot (release after)" "$LOG" || { echo "FAIL: no post-release registryRoot check in the run"; exit 1; }
grep -q "bridgeRoot at this block's bridge-op digest" "$LOG" || { echo "FAIL: no bridgeRoot check in the run"; exit 1; }

echo
echo "==== bridge derivations: ALL STEPS PASSED ===="
echo "     PROVED for all inputs: EVALUATOR <-> MODEL (BridgeEval's *_holds; the depth-30 root's pruning is"
echo "       justified by sub_zero, not assumed). hP and hsalt remain hypotheses, supplied here."
echo "     TESTED at these inputs: agreement with the production entry points over a scripted scenario"
echo "       (two registrations, a lock, two releases) and four targeted rejections."
echo "     KERNEL-CHECKED on the exported before/after states: RegisterStepP, LockStep, NullInsert, the"
echo "       reserve debit and ReleaseCover — each through a *B_sound lemma that is universal, with the"
echo "       Bool premise evaluated at these states."
echo "     NOT established: all-inputs equivalence; the release ACCEPT decision (run_accept.sh); the"
echo "       node-side ApplyBlock (deferred to re-vendor); RegisterStepP's params conjunct (supplied)."
echo "     compiled corpus built from sources hashing $CORPUS_HASH"
