#!/usr/bin/env bash
# Marker-presence check for the bridge fold tests.
#
# Fold connects and split_le calls are outside the AIR extractor, so this gate only confirms that
# the named rejection tests (one per bridge binding, plus the carry-path positive) exist in
# prover/fold/specie-fold/tests, and that formal/docs/bridge-fold-bindings.md exists.
# It does not run the tests or prove a general fold/Lean correspondence.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"

MARKERS=(
  "sub-FLOOR net REJECTED"
  "registered commit != witnessed VK's commit REJECTED"
  "burn.dest != coin.dest REJECTED"
  "burn.nf != release nf REJECTED"
  "burn.amount != gross REJECTED"
  "burn.anchor != registered anchor REJECTED"
  "burn.contract != registered burn contract REJECTED"
  "gross=net+F_FEE crosses the 2^16 limb boundary + proves"
)
TESTDIRS="prover/fold/specie-fold/tests"

missing=0
for m in "${MARKERS[@]}"; do
  if ! grep -rqF "$m" $TESTDIRS 2>/dev/null; then
    echo "  MISSING  fold test marker: \"$m\" not found in $TESTDIRS"
    missing=$((missing+1))
  fi
done

DOC="formal/docs/bridge-fold-bindings.md"
[ -f "$DOC" ] || { echo "  MISSING correspondence doc $DOC"; missing=$((missing+1)); }

echo "  fold-weld markers: ${#MARKERS[@]} marker(s) checked, $missing missing"
[ $missing -eq 0 ] || { echo "==== fold-weld markers: INCOMPLETE ===="; exit 1; }
echo "==== fold-weld markers: PRESENT (selected markers found in test sources) ===="
echo "     Test execution and mutation coverage are separate checks."
