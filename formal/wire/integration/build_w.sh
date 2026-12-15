#!/bin/bash
# Compile the full-twin Lean support modules (TypesExternal, Types, FunsExternal, Funs)
# against both the Aeneas library and the Specie corpus. Module prefix FullV2W is the
# directory they occupy under $WIRE_COEXIST. Prints OK or FAILED per module.
# Overridable paths: WIRE_HOME, WIRE_AENEAS, WIRE_COEXIST, WC_CORPUS.
set -uo pipefail
M=FullV2W
WIRE_HOME="${WIRE_HOME:-$HOME/.cache/specie-wire}"
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
A="${WIRE_AENEAS:-$WIRE_HOME/aeneas}/tools/backends/lean"
C="${WC_CORPUS:-$REPO_ROOT/formal}"
W="${WIRE_COEXIST:-$WIRE_HOME/coexist}"
export PATH="$HOME/.elan/bin:$PATH"
P="$A/.lake/build/lib/lean:$C/.lake/build/lib/lean:$W/.lake/build/lib/lean"
for pkg in mathlib batteries aesop Qq proofwidgets importGraph plausible Cli LeanSearchClient; do
  P="$P:$C/.lake/packages/$pkg/.lake/build/lib/lean"
done
export LEAN_PATH="$P"
cd "$W"
mkdir -p ".lake/build/lib/lean/$M"
for m in TypesExternal Types FunsExternal Funs; do
  printf '%-16s ' "$m"
  if nice -n 15 timeout 1800 lean --tstack=262144 -o ".lake/build/lib/lean/$M/$m.olean" "$M/$m.lean" 2>/tmp/lean_$m.err; then
    echo "OK ($(wc -c < ".lake/build/lib/lean/$M/$m.olean" | tr -d ' ') bytes)"
  else
    echo "FAILED"; head -10 /tmp/lean_$m.err
  fi
done
