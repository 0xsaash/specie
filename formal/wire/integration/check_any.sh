#!/bin/bash
# Elaborate one wire proof module in the assembled build tree.
#
# Runs `lean` on FullV2W/<TARGET>.lean (default Adapter) with LEAN_PATH built from the Aeneas
# backend, the formal/ corpus and the assembled coexist tree, and prints the exit code.
# Paths are overridable: WIRE_HOME (default $HOME/.cache/specie-wire), WIRE_AENEAS,
# WIRE_COEXIST (default $WIRE_HOME/coexist) and WC_CORPUS (default this repo's formal/).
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
nice -n 15 timeout 1800 lean --tstack=262144 "$M/${TARGET:-Adapter}.lean"
echo "ADAPTER_RC=$?"
