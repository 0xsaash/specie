#!/usr/bin/env bash
# Checks one Lean module directly with `lean`, bypassing lake.
#
# `lake build Specie.X` rescans thousands of modules before reaching X, which dominates the time when
# X's dependencies are already built. This script runs the single-file check in seconds instead.
# Use it while iterating on one module; use lake for targets whose dependencies changed and for final
# confirmation. It reports a file that uses `sorry` as SORRY, never as success.
#
# Usage: ci/lean/check1.sh Specie/Foo.lean [more/Bar.lean ...]
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
FORMAL="$ROOT/formal"
cd "$FORMAL" || exit 1

export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"

LP="$(ls -d .lake/packages/*/.lake/build/lib/lean 2>/dev/null | tr '\n' ':').lake/build/lib/lean"
if [ ! -d ".lake/build/lib/lean/Specie" ]; then
  echo "FAIL: .lake/build/lib/lean/Specie is missing -- run a lake build once before using this" >&2
  exit 1
fi

rc=0
for f in "$@"; do
  if [ ! -f "$f" ]; then
    echo "FAIL: $f does not exist" >&2
    rc=1
    continue
  fi
  start=$(date +%s)
  olean="${CHECK1_OLEAN_DIR:-.lake/build/lib/lean}/${f%.lean}.olean"
  mkdir -p "$(dirname "$olean")"
  out="$(env LEAN_PATH="$LP" nice -n 15 lean --tstack=262144 "./$f" -R . -o "$olean" 2>&1)"
  st=$?
  el=$(( $(date +%s) - start ))
  errs="$(printf '%s\n' "$out" | grep -c '^.*error:' )"
  sorries="$(printf '%s\n' "$out" | grep -c "declaration uses 'sorry'")"
  if [ "$st" -ne 0 ] || [ "$errs" -gt 0 ]; then
    echo "RED   $f  (${el}s, $errs error(s))"
    printf '%s\n' "$out" | grep -A6 'error:' | head -40
    rc=1
  elif [ "$sorries" -gt 0 ]; then
    echo "SORRY $f  (${el}s, $sorries declaration(s) use sorry -- NOT verified)"
    rc=1
  else
    echo "GREEN $f  (${el}s)"
  fi
done
exit $rc
