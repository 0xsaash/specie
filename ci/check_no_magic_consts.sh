#!/usr/bin/env bash
# Gate: consensus values must be referenced by named constant, never hand-typed.
#
# Flags the distinctive literals for FLOOR, EMISSION_INITIAL, HALVING_INTERVAL and VSIZE_REF in the
# consensus-logic sources, outside comments and outside lines naming the constant. Values are
# single-sourced through conformance/*.json, but a stray literal would drift silently when the
# constant changes. Tests are out of scope, where such numbers are legitimate amounts.
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"

files=(
  "prover/validity/src/state_machine.rs"
  "prover/validity/src/air/block_tx24.rs"
  "prover/validity/src/hash.rs"
  "prover/validity/src/bin/gen_conformance.rs"
  "node/consensus/ledger.hpp"
)
names=(FLOOR EMISSION_INITIAL HALVING_INTERVAL VSIZE_REF)
regexes=('21_?000' '50_?000_?000' '210_?000' '7_?527')

fail=0
for i in "${!names[@]}"; do
  name="${names[$i]}"; rx="${regexes[$i]}"
  for f in "${files[@]}"; do
    p="$root/$f"; [ -f "$p" ] || continue
    hits=$(sed 's://.*::' "$p" \
      | grep -nE "(^|[^0-9_])${rx}([^0-9_]|\$)" \
      | grep -v "$name" \
      | grep -vE '^[0-9]+:[[:space:]]*\*')
    if [ -n "$hits" ]; then
      echo "MAGIC CONSTANT — $name value ($rx) hand-typed in $f (reference the named constant):"
      echo "$hits"
      fail=1
    fi
  done
done

if [ $fail -eq 0 ]; then
  echo "OK: no hand-typed consensus constants in the consensus logic"
else
  echo "FAIL: hand-typed consensus constant(s) found — single-source them via the named constant"
fi
exit $fail
