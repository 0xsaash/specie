#!/usr/bin/env bash
# Check that the Lean manifest and all packages are available offline before a re-bake.
# Usage: ci/lean_deps_preflight.sh [--quiet]
# Exits 1 if the manifest is missing or unreadable, names no packages, a package is absent, or
# Mathlib has no built oleans; otherwise prints the package list and exits 0.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
QUIET=0; [ "${1:-}" = "--quiet" ] && QUIET=1
say() { [ $QUIET -eq 1 ] || echo "$@"; }

PRIME_HINT="     Prime this clone from one that builds:
       cp <built-clone>/formal/lake-manifest.json formal/
       rsync -a <built-clone>/formal/.lake/packages/ formal/.lake/packages/
     (or, with network, run ./ci/check_lean_proofs.sh --require-lean once to populate it)"

if [ ! -f formal/lake-manifest.json ]; then
  echo "  !! formal/lake-manifest.json ABSENT — the Lean dep graph would be resolved over the network."
  echo "$PRIME_HINT"
  exit 1
fi

pkgs=$(python3 -c 'import json,sys
try: m = json.load(open("formal/lake-manifest.json"))
except Exception as e: print("PARSE_ERROR", e, file=sys.stderr); sys.exit(2)
print(" ".join(p["name"] for p in m.get("packages", [])))') || {
  echo "  !! formal/lake-manifest.json is not readable JSON — treat the dep set as unknown, not as present."
  exit 1
}
if [ -z "$pkgs" ]; then
  echo "  !! formal/lake-manifest.json names ZERO packages — that is a vacuous pass, not an offline-ready clone."
  exit 1
fi
missing=""
for p in $pkgs; do [ -d "formal/.lake/packages/$p" ] || missing="$missing $p"; done
if [ -n "$missing" ]; then
  echo "  !! Lean packages absent from formal/.lake/packages:$missing"
  echo "$PRIME_HINT"
  exit 1
fi

if [ -z "$(find formal/.lake/packages/mathlib/.lake/build -name '*.olean' -print -quit 2>/dev/null)" ]; then
  echo "  !! mathlib is present but has NO built oleans — step [6] would compile Mathlib from source."
  echo "     Run 'lake exe cache get' in formal/, or prime from a built clone."
  exit 1
fi

say "  Lean deps OFFLINE-ready: $(echo $pkgs | tr ' ' '\n' | sort | tr '\n' ' ')"
exit 0
