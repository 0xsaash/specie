#!/usr/bin/env bash
# Verifies the recorded hashes of consensus headers and conformance vectors.
# Compares the git blob hash of every pinned file against ci/vendor_pin.manifest, and fails on
# drifted, missing, or unpinned files. The pinned set covers the consensus headers, conformance
# vectors, fold verifier keys and aggregate KATs. Edits to them require an explicit pin update.
#
# Usage:
#   ./ci/vendor_integrity.sh           # verify (CI / gate)
#   ./ci/vendor_integrity.sh --regen   # regenerate the manifest after checking source, export and
#                                      # consumers as one artifact set

set -u
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MANIFEST="$REPO_ROOT/ci/vendor_pin.manifest"
SURFACE="$REPO_ROOT/ci/consensus_pin_surface.txt"

vendored_files() {
  grep -vE '^[[:space:]]*(#|$)' "$SURFACE"
  for f in "$REPO_ROOT"/conformance/*.json "$REPO_ROOT"/conformance/VERSION; do
    [ -f "$f" ] && echo "conformance/$(basename "$f")"
  done
  # spec: rule:aggproof
  for net in mainnet regtest; do
    for f in "$REPO_ROOT"/conformance/"$net"/fold_vk.json "$REPO_ROOT"/conformance/"$net"/fold_vk.bin; do
      [ -f "$f" ] && echo "conformance/$net/$(basename "$f")"
    done
    for f in "$REPO_ROOT"/conformance/"$net"/aggregate_kats/*; do
      [ -f "$f" ] && echo "conformance/$net/aggregate_kats/$(basename "$f")"
    done
  done
}

if [ "${1:-}" = "--regen" ]; then
  {
    echo "# node/consensus/export pin manifest — git blob hash of each in-tree consensus artifact."
    echo "# Regenerate only after source, export, and consumer checks: ci/vendor_integrity.sh --regen."
    echo "# The gate verifies git hash-object(<file>) == the recorded hash at this artifact checkpoint."
    for f in $(vendored_files); do printf "%s\t%s\n" "$f" "$(cd "$REPO_ROOT" && git hash-object "$f")"; done
  } > "$MANIFEST"
  echo "regenerated $MANIFEST ($(grep -c $'\t' "$MANIFEST") files)"
  exit 0
fi

if [ ! -f "$MANIFEST" ]; then echo "FAILED: missing $MANIFEST (run: ci/vendor_integrity.sh --regen)"; exit 1; fi

fail=0
checked=0

echo "== vendor_integrity: in-tree consensus surface vs recorded pin (ci/vendor_pin.manifest) =="

while IFS=$'\t' read -r path hash; do
  case "$path" in ''|'#'*) continue;; esac
  f="$REPO_ROOT/$path"
  if [ ! -f "$f" ]; then echo "  MISSING   $path"; fail=1; continue; fi
  got="$(cd "$REPO_ROOT" && git hash-object "$path")"
  if [ "$got" = "$hash" ]; then checked=$((checked+1));
  else echo "  DRIFTED   $path  (got $got, pinned $hash)"; fail=1; fi
done < "$MANIFEST"

# Reverse check: a pinned-surface file missing from the manifest must fail, or new artifacts
# would escape the pin.
for path in $(vendored_files); do
  grep -q "^${path}	" "$MANIFEST" || { echo "  UNPINNED  $path  (present on disk, absent from manifest)"; fail=1; }
done

echo "-- $checked file(s) match the recorded pin --"
if [ "$fail" -ne 0 ]; then
  echo "FAILED: node/consensus/export file(s) drifted from the pin. If this is a deliberate update,"
  echo "        verify the in-tree source, export and consumers, then run: ci/vendor_integrity.sh --regen"
  exit 1
fi
echo "OK: in-tree consensus artifacts match the recorded pin."
exit 0
