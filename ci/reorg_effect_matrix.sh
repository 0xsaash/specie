#!/usr/bin/env bash
# Gate that keeps node-side reorg effects registered with a reversal test.
# Source files mark each reorg-affecting state cell with REORG-EFFECT-CELL: <name>; the manifest
# ci/reorg_effect_cells.manifest lists every cell with a test file and a token.
# The gate fails if the marked and registered sets differ, or a test file or token is missing.
# It checks references only: it does not run the tests or detect unmarked node state.
#
# Usage: ci/reorg_effect_matrix.sh [--regen]
#   --regen  print the current source cells so the manifest can be filled in.
set -euo pipefail
cd "$(dirname "$0")/.."
MANIFEST="ci/reorg_effect_cells.manifest"

src_cells() {
  grep -rhoE 'REORG-EFFECT-CELL:[[:space:]]*[a-z0-9-]+' node/src/ 2>/dev/null \
    | sed -E 's/.*REORG-EFFECT-CELL:[[:space:]]*//' | sort -u
}
manifest_cells() { grep -v '^#' "$MANIFEST" | awk -F'\t' 'NF{print $1}' | sort -u; }

if [ "${1:-}" = "--regen" ]; then
  echo "current source cells (fill test columns in $MANIFEST):"; src_cells; exit 0
fi

fail=0
SRC="$(src_cells)"; MAN="$(manifest_cells)"

only_src="$(comm -23 <(echo "$SRC") <(echo "$MAN") || true)"
only_man="$(comm -13 <(echo "$SRC") <(echo "$MAN") || true)"
if [ -n "$only_src" ]; then
  echo "FAIL: node-side reorg cell(s) marked in source but NOT registered in $MANIFEST (add a row WITH a reversal test):"
  echo "$only_src" | sed 's/^/  - /'; fail=1
fi
if [ -n "$only_man" ]; then
  echo "FAIL: manifest cell(s) with no REORG-EFFECT-CELL marker in source (stale entry — remove or re-mark):"
  echo "$only_man" | sed 's/^/  - /'; fail=1
fi

while IFS=$'\t' read -r cell tf token; do
  [ -z "${cell:-}" ] && continue; case "$cell" in \#*) continue;; esac
  if [ ! -f "$tf" ]; then echo "FAIL: [$cell] reversal test file missing: $tf"; fail=1; continue; fi
  if ! grep -qF -- "$token" "$tf"; then
    echo "FAIL: [$cell] reversal test $tf no longer contains its token: \"$token\" (renamed/removed test?)"; fail=1
  fi
done < <(grep -v '^#' "$MANIFEST")

if [ "$fail" -ne 0 ]; then
  echo "reorg-effect-matrix: FAILED — a node-side reorg cell is un-registered or its reversal test rotted."
  exit 1
fi
echo "reorg-effect-matrix: OK ($(echo "$MAN" | grep -c .) cells, each marked + registered + test token present)"
