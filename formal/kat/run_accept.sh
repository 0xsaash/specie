#!/usr/bin/env bash
# Runs the bridge release-accept harness with one command.
# Exports production accept/reject verdicts, generates AcceptKat.lean, builds and hashes the
# Lean corpus, then checks the kernel-checked, general and tested legs are all present.
# usage: formal/kat/run_accept.sh [remote-checkout-dir]   (default: SPECIE_REMOTE_CHECKOUT)
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
. "$HERE/export_step.sh"
LOG="$HERE/accept.log"

echo "== 1/5  the production export (cargo, fold). Builds + proves ONE burn wrap, not a fold bake."
run_export "$ROOT/prover/fold/specie-fold" 1 "$HERE/accept_vectors.json" -- test --release --test lean_accept_export || exit 1

echo "== 2/5  generate AcceptKat.lean"
rm -f "$HERE/AcceptKat.lean" || { echo "FAIL: could not remove the previous AcceptKat.lean"; exit 1; }
( cd "$HERE" && python3 gen_acceptkat.py )
test -s "$HERE/AcceptKat.lean" || { echo "FAIL: AcceptKat.lean was not generated"; exit 1; }

echo "== 3/5  sync, then BUILD the imported modules (provenance for the compiled corpus)"
ssh "$REMOTE_HOST" "test -d $CLONE/formal/Specie" || { echo "FAIL: $CLONE/formal/Specie does not exist"; exit 1; }
rsync -a "$HERE/AcceptKat.lean" "$HERE/corpus_hash.sh" "${REMOTE_HOST}:$CLONE/formal/kat/"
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
    "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && timeout 2400 lake env lean --tstack=1048576 --run kat/AcceptKat.lean" > "$LOG" 2>&1 || {
  echo "FAIL: the Lean run exited non-zero"; tail -25 "$LOG"; exit 1; }
grep -qE "^[0-9]+/[0-9]+ VALUES AGREE, [0-9]+/[0-9]+ VERDICTS RECORDED" "$LOG" || {
  echo "FAIL: the agreement marker is absent — the run did not complete or a check mismatched"
  tail -30 "$LOG"; exit 1; }
sed 's/^/   /' "$LOG"

echo "== 5/5  the legs that must be present, not silently absent"
for want in "accepted (verdict 0)" "the floor boundary" "accept_pi_bound" "accept_release_composed" \
            "DISCRIMINATION"; do
  grep -q "$want" "$LOG" || { echo "FAIL: '$want' is absent from the run"; exit 1; }
done
if grep -q "production ACCEPTED a case built to be refused" "$LOG"; then
  echo "FAIL: a targeted rejection was accepted"; exit 1
fi

echo
echo "==== release accept: ALL STEPS PASSED ===="
echo "     KERNEL-CHECKED at these values: the six ReleaseAcceptedM π conjuncts, and that the trust root is"
echo "       param5/param2/param3."
echo "     PROVED, general over Q H p rl pi: accept_release_composed — ReleaseAcceptedM from the six PI"
echo "       bindings plus the SUPPLIED conjuncts, each named: BurnVerified, the chain-id"
echo "       identification, and the tip state the accept gate deliberately does not read."
echo "     PROVED, at the fixture: accept_release_at_fixture — the same with the bindings discharged by"
echo "       accept_pi_bound. The two are different statements; an earlier version fixed the fixture values"
echo "       INSIDE the general theorem, which made it a theorem about one release."
echo "     TESTED at these inputs: production's verdicts — accept, six refusals over five distinct reasons,"
echo "       and the dust floor on both sides of its boundary."
echo "     compiled corpus built from sources hashing $CORPUS_HASH"
