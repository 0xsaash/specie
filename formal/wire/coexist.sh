#!/bin/bash
# Checks that one Lean file can import both the Aeneas library and the Specie corpus.
# The correspondence lemma must mention the Aeneas-translated decoder and the model's decodeBody
# in a single statement, so this is its prerequisite. Both projects pin the same Mathlib and Lean
# binary; the only open question is whether their compiled olean trees compose.
# Compiles Coexist.lean with both library paths on LEAN_PATH and prints the Lean exit code.
# Paths are overridable: WIRE_AENEAS, WIRE_COEXIST, WC_CORPUS; WIRE_HOME defaults to
# $HOME/.cache/specie-wire. See ci/provision_wire_deps.sh and ci/assemble_wire_coexist.sh.
set -uo pipefail
WIRE_HOME="${WIRE_HOME:-$HOME/.cache/specie-wire}"
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
A="${WIRE_AENEAS:-$WIRE_HOME/aeneas}/tools/backends/lean"
C="${WC_CORPUS:-$REPO_ROOT/formal}"
W="${WIRE_COEXIST:-$WIRE_HOME/coexist}"
export PATH="$HOME/.elan/bin:$PATH"
P="$A/.lake/build/lib/lean:$C/.lake/build/lib/lean"
for pkg in mathlib batteries aesop Qq proofwidgets importGraph plausible Cli LeanSearchClient; do
  P="$P:$C/.lake/packages/$pkg/.lake/build/lib/lean"
done
export LEAN_PATH="$P"
cd "$W"
echo "lean: $(lean --version)"
nice -n 15 timeout 1800 lean --tstack=262144 Coexist.lean
echo "LEAN_RC=$?"
