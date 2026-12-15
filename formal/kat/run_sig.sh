#!/usr/bin/env bash
# Runs the wire-signature harness: exports a production signature verification, generates
# SigKat.lean, builds the Lean corpus on the remote runner, and checks the agreement.
#
# usage: formal/kat/run_sig.sh [remote-checkout-dir]     (default: SPECIE_REMOTE_CHECKOUT)
#
# Proved for all inputs: the evaluator equals the Lean model, and the adapter yields NativeVerify
# and NativeVerifyAtMsg from a concrete verification plus decoding, with no new oracle.
# Tested at these inputs: domain tags, expansion words, digits, leaf and root of one signed
# authorization (taken from a decoded wire signature), and six single-field deviations.
# Not established: agreement for all production signatures, AIR trace cells, the node verifier.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
. "$HERE/export_step.sh"
LOG="$HERE/sig.log"

echo "== 1/5  production's own verification, exported (cargo, prover)"
run_export "$ROOT/prover/validity" 1 "$HERE/sig_vectors.json" -- test --release --test lean_sig_export || exit 1

echo "== 2/5  generate SigKat.lean"
rm -f "$HERE/SigKat.lean"
( cd "$HERE" && python3 gen_sigkat.py )
test -s "$HERE/SigKat.lean" || { echo "FAIL: SigKat.lean was not generated"; exit 1; }

echo "== 3/5  sync, then BUILD the imported modules (provenance for the compiled corpus)"
ssh "$REMOTE_HOST" "test -d $CLONE/formal/Specie" || { echo "FAIL: $CLONE/formal/Specie does not exist"; exit 1; }
rsync -a "$HERE/SigKat.lean" "$HERE/corpus_hash.sh" "${REMOTE_HOST}:$CLONE/formal/kat/"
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
ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && timeout 3600 lake env lean --run kat/SigKat.lean" > "$LOG" 2>&1 || {
  echo "FAIL: the Lean run exited non-zero"; tail -20 "$LOG"; exit 1; }
grep -q "11/11 VALUES AGREE, 7/7 DISCRIMINATE" "$LOG" || {
  echo "FAIL: the agreement marker is absent — the run did not complete or a check mismatched"
  tail -25 "$LOG"; exit 1; }
sed 's/^/   /' "$LOG"

echo "== 5/5  the check counts match the generator's, and the substantive legs are present"
V="$(grep -c '^  ok    ' "$LOG")"
test "$V" = "18" || { echo "FAIL: $V checks reported, expected 18 (11 value + 7 discrimination)"; exit 1; }
for want in "the four domain tags" "expand_seed_to_message" "digits_from_message" "compress_pk" \
            "the coin's OWNER" "DECODED wire signature"; do
  grep -q "$want" "$LOG" || { echo "FAIL: the leg '$want' is absent from the run"; exit 1; }
done

echo
echo "==== wire signature: ALL STEPS PASSED ===="
echo "     PROVED for all inputs: the evaluator IS the model (words / digits / endpoints / leaf / tree"
echo "       fold), and the ADAPTER gives NativeVerify + NativeVerifyAtMsg from a concrete verification"
echo "       plus the decoding correspondences — at the concrete PZ and EZ, with NO new oracle."
echo "     TESTED at these inputs: the four domain tags, and the expansion / digits / leaf / root of one"
echo "       really-signed authorization, plus the root production recomputes for six deviations."
echo "     NOT established: production agreement for ALL signatures; that the AIR's cells are this"
echo "       witness (a separate connection); the node's own verifier."
echo "     discrimination is established separately by formal/kat/mutate_sig.sh"
echo "     compiled corpus built from sources hashing $CORPUS_HASH"
