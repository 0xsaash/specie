#!/usr/bin/env bash
# Gate that checks the provenance registry against what is on disk.
# Every file in a fully vendored directory must have a provenance row, and every provenance row
# in provenance/PROVENANCE-*.tsv must point at an existing file. Selective vendor directories
# need only file existence, not full coverage. A file without a row is a file nothing can
# detect drift on; the fix is to add the row and re-pin with ci/vendor_integrity.sh --regen.
set -euo pipefail
cd "$(dirname "$0")/.."

fail=0
note() { echo "  $*"; }
bad()  { echo "  FAIL: $*"; fail=1; }

rows_of() {
  awk -F'\t' -v b="$2" '!/^#/ && NF>2 && $1!="local_path" {print b $1}' "$1"
}

echo "== surface closure: FULL surfaces — every file must have a provenance row =="
FULL="provenance/PROVENANCE-bitcoin-shell.tsv|node/src/bitcoin_shell|node/src/bitcoin_shell/|
provenance/PROVENANCE-rpc-net.tsv|node/src/rpc/vendored||"
while IFS='|' read -r tsv dir prefix _; do
  [ -z "${tsv:-}" ] && continue
  [ -f "$tsv" ] || { bad "missing provenance file $tsv"; continue; }
  tmp=$(mktemp); rows_of "$tsv" "$prefix" | sort -u > "$tmp"
  missing=0
  while read -r f; do
    grep -qxF "$f" "$tmp" || { bad "$f has NO provenance row in $(basename "$tsv")"; missing=$((missing+1)); }
  done < <(find "$dir" -type f \( -name '*.h' -o -name '*.hpp' -o -name '*.c' -o -name '*.cpp' \) | sort)
  rm -f "$tmp"
  [ "$missing" -eq 0 ] && note "OK  $dir fully covered by $(basename "$tsv")"
done <<< "$FULL"

echo "== surface closure: ALL surfaces — every provenance row must point at a real file =="
for tsv in provenance/PROVENANCE-*.tsv; do
  prefix=""; case "$tsv" in *bitcoin-shell*) prefix="node/src/bitcoin_shell/";; esac
  orphans=0
  while read -r p; do
    [ -e "$p" ] || { bad "orphan row in $(basename "$tsv"): $p (file does not exist)"; orphans=$((orphans+1)); }
  done < <(rows_of "$tsv" "$prefix")
  [ "$orphans" -eq 0 ] && note "OK  $(basename "$tsv") has no orphan rows"
done

if [ "$fail" -ne 0 ]; then
  echo "FAILED: surface closure — the registry does not account for what is on disk."
  echo "        A file with no row is a file nothing can detect drift on. Add the row (provenance/*.tsv),"
  echo "        then re-pin: ci/vendor_integrity.sh --regen"
  exit 1
fi
echo "OK: every declared boundary surface is accounted for."
