#!/usr/bin/env bash
# Check that the durable-write scan, its manifest and the documentation table agree.
# Every function found by ci/durable_write_ordering.py must be in the manifest and have exactly
# one row in the ordering document, and every manifest entry must still exist in the source.
#
#   --regen   rewrite the manifest from the current source (after adding/removing an op)
set -euo pipefail
cd "$(dirname "$0")/.."

MANIFEST="ci/durable_write_ops.manifest"
DOC="node/specs/DURABLE-WRITE-ORDERING.md"
CUR="$(python3 ci/durable_write_ordering.py)"

if [ "${1:-check}" = "--regen" ]; then
  {
    echo "# Functions matched by the direct durable-write scan (see $DOC)."
    echo "# Regenerate with: ci/durable_write_ordering.sh --regen; add a document row for each new entry."
    printf '%s\n' "$CUR"
  } > "$MANIFEST"
  echo "wrote $MANIFEST ($(printf '%s\n' "$CUR" | grep -c .) ops)"
  exit 0
fi

[ -f "$MANIFEST" ] || { echo "FAIL: $MANIFEST missing — run ci/durable_write_ordering.sh --regen"; exit 1; }
[ -f "$DOC" ] || { echo "FAIL: $DOC missing"; exit 1; }
REG="$(grep -v '^#' "$MANIFEST" | grep -v '^[[:space:]]*$' || true)"

fail=0
while IFS= read -r op; do
  [ -z "$op" ] && continue
  grep -qxF "$op" <<<"$REG" || { echo "FAIL: source function missing from $MANIFEST: $op"; fail=1; }
done <<<"$CUR"
while IFS= read -r op; do
  [ -z "$op" ] && continue
  grep -qxF "$op" <<<"$CUR" || { echo "FAIL: registry row no longer in source (renamed/removed?): $op"; fail=1; }
  row="| \`$op\` |"
  matches="$(grep -cF "$row" "$DOC" || true)"
  [ "$matches" -eq 1 ] || { echo "FAIL: expected one table row in $DOC for $op (found $matches)"; fail=1; }
done <<<"$REG"

if [ "$fail" -ne 0 ]; then
  echo
  echo "Review the changed source, update $DOC, then regenerate $MANIFEST if the scan changed."
  exit 1
fi
echo "durable_write_ordering: OK ($(printf '%s\n' "$CUR" | grep -c .) source functions registered and documented)"
