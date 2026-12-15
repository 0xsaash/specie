#!/usr/bin/env bash
# Runs the payload-supplier harness end to end: exports production vectors, generates
# PayloadKat.lean, builds the Lean modules on the remote runner, and runs the check there.
#
# usage: formal/kat/run_payload.sh [remote-checkout-dir]     (default: SPECIE_REMOTE_CHECKOUT)
#
# Every step must succeed and the success markers must be present, or the script exits non-zero.
# The build completes first and only then are the sources hashed, so the compiled corpus is
# attributed to exactly the hashed sources. Build output is captured so completion is checked.
# One clone serves the harnesses and the gate; run formal/kat/verify_clone.sh before trusting a
# clone the mutation suite has touched. Mutation controls are separate (mutate_payload.sh).
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
. "$HERE/export_step.sh"
LOG="$HERE/payload.log"

echo "== 1/5  production payload vectors at the uncovered inputs (cargo)"
run_export "$ROOT/prover/validity" 1 "$HERE/payload_extra.json" -- test --release --test lean_payload_export || exit 1

echo "== 2/5  generate PayloadKat.lean"
rm -f "$HERE/PayloadKat.lean"
( cd "$HERE" && python3 gen_payloadkat.py )
test -s "$HERE/PayloadKat.lean" || { echo "FAIL: PayloadKat.lean was not generated"; exit 1; }

echo "== 3/5  sync, then BUILD the imported modules (provenance for the compiled corpus)"
ssh "$REMOTE_HOST" "test -d $CLONE/formal/Specie" || { echo "FAIL: $CLONE/formal/Specie does not exist"; exit 1; }
ssh "$REMOTE_HOST" "mkdir -p $CLONE/formal/kat"
rsync -a "$ROOT/formal/Specie/Block/CV2Sha256.lean" "$ROOT/formal/Specie/Block/CV2PayloadEnc.lean" \
         "$ROOT/formal/Specie/Block/CV2PayloadInst.lean" "$ROOT/formal/Specie/Block/CV2PayloadSpec.lean" \
         "${REMOTE_HOST}:$CLONE/formal/Specie/"
rsync -a "$HERE/PayloadKat.lean" "$HERE/corpus_hash.sh" "${REMOTE_HOST}:$CLONE/formal/kat/"
BUILD_OUT=""
if ! BUILD_OUT="$(ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && lake build Specie.Block.CV2PayloadInst 2>&1")"; then
  echo "FAIL: lake build did not succeed — the compiled corpus cannot be attributed to these sources"
  echo "$BUILD_OUT" | tail -15
  exit 1
fi
echo "$BUILD_OUT" | grep -q "Build completed successfully" || {
  echo "FAIL: lake build did not report completion — refusing to attribute the compiled corpus"
  echo "$BUILD_OUT" | tail -15
  exit 1; }

CORPUS_HASH=""
if ! CORPUS_HASH="$(ssh "$REMOTE_HOST" "bash $CLONE/formal/kat/corpus_hash.sh $CLONE/formal/Specie")"; then
  echo "FAIL: could not hash the corpus under test"; exit 1
fi
test -n "$CORPUS_HASH" || { echo "FAIL: empty corpus hash"; exit 1; }
echo "   corpus under test (built, THEN hashed): $CORPUS_HASH"

echo "== 4/5  run the harness on the remote runner ($CLONE)"
ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && timeout 1800 lake env lean --run kat/PayloadKat.lean" > "$LOG" 2>&1 || {
  echo "FAIL: the Lean run exited non-zero"; tail -20 "$LOG"; exit 1; }
grep -q "PAYLOAD SUPPLIERS: 30/30 AGREE" "$LOG" || {
  echo "FAIL: the agreement marker is absent — the run did not complete or a check mismatched"
  tail -25 "$LOG"; exit 1; }
sed 's/^/   /' "$LOG"

echo "== 5/5  the check count matches the generator's"
GEN_N="$(grep -c '^    ("' "$HERE/PayloadKat.lean")"
test "$GEN_N" = "30" || { echo "FAIL: PayloadKat.lean carries $GEN_N checks, not 30"; exit 1; }

echo
echo "==== CV-2 payload suppliers: ALL STEPS PASSED ===="
echo "     30/30 agreement — EXECUTION at these inputs, NOT production refinement"
echo "     discrimination is established separately by formal/kat/mutate_payload.sh:"
echo "       8 mutations red on EXACTLY their predicted check sets + 1 rejected by its named proof"
echo "     compiled corpus built from sources hashing $CORPUS_HASH"
