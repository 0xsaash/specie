#!/usr/bin/env bash
# Runs the bridge-registration verifier-key envelope harness with one command.
# Confronts the Lean envelope-eligibility rule (rule:bridgeregister.2) with the decision
# production makes on six exported registration cases.
# usage: formal/kat/run_env.sh [remote-checkout-dir]   (default: SPECIE_REMOTE_CHECKOUT)
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
. "$HERE/export_step.sh"
LOG="$HERE/env.log"

echo "== 1/5  the production export (cargo, fold). Builds + proves ONE burn wrap, not a fold bake."
run_export "$ROOT/prover/validity" 1 "$HERE/envelope_vectors.json" -- test --release --test lean_envelope_export || exit 1

echo "== 2/5  generate EnvKat.lean"
rm -f "$HERE/EnvKat.lean" || { echo "FAIL: could not remove the previous EnvKat.lean"; exit 1; }
( cd "$HERE" && python3 gen_envkat.py )
test -s "$HERE/EnvKat.lean" || { echo "FAIL: EnvKat.lean was not generated"; exit 1; }

echo "== 3/5  sync, then BUILD the imported modules (provenance for the compiled corpus)"
ssh "$REMOTE_HOST" "test -d $CLONE/formal/Specie" || { echo "FAIL: $CLONE/formal/Specie does not exist"; exit 1; }
rsync -a "$HERE/EnvKat.lean" "$HERE/corpus_hash.sh" "${REMOTE_HOST}:$CLONE/formal/kat/"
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
    "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && timeout 2400 lake env lean --tstack=1048576 --run kat/EnvKat.lean" > "$LOG" 2>&1 || {
  echo "FAIL: the Lean run exited non-zero"; tail -25 "$LOG"; exit 1; }
grep -qE "^[0-9]+/[0-9]+ CASES AGREE WITH PRODUCTION" "$LOG" || {
  echo "FAIL: the agreement marker is absent — the run did not complete or a check mismatched"
  tail -30 "$LOG"; exit 1; }
sed 's/^/   /' "$LOG"

echo "== 5/5  the legs that must be present, not silently absent"
for want in "envelopeOkB_iff" "fee one below REGISTRATION_FEE" "duplicate within one block" \
            "aliasing the admitted one mod p"; do
  grep -q "$want" "$LOG" || { echo "FAIL: '$want' is absent from the run"; exit 1; }
done
for d in "fee one below REGISTRATION_FEE" "duplicate within one block"; do
  grep -q "$d ⇒ EnvelopeOk holds" "$LOG" || {
    echo "FAIL: '$d' did not report EnvelopeOk holding — the rule is tracking acceptance, not the envelope"
    exit 1; }
done
V="$(grep -c "EnvelopeOk FAILS" "$LOG" || true)"
test "$V" -ge 3 || { echo "FAIL: only $V violation cases; the version needs probing on both sides and at its alias"; exit 1; }

echo
echo "==== the VK-envelope rule: ALL STEPS PASSED ===="
echo "     PROVED for all inputs: envelopeOkB_iff (both directions)."
echo "     TESTED at these inputs: 6 cases agree with apply_registrations_12, including the fee and"
echo "       duplicate cases, whose envelopes are conformant and whose refusals have another cause."
echo "     NOT established: the in-circuit register gate, and the node-side apply."
echo "     compiled corpus built from sources hashing $CORPUS_HASH"
