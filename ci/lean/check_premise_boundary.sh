#!/usr/bin/env bash
# Premise boundary gate for the formal corpus.
# Resolve the ModPremises subjects against the Lean corpus and compare untied subjects with the
# declared obligation list. Exit 0 when closed, 3 when the declared obligations remain, or 1 on drift
# or resolution failure. It reads an existing build and does not build the corpus. A missing lake
# or an unbuilt corpus is reported as a failure, never skipped.
set -uo pipefail

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
FORMAL="$ROOT/formal"

LAKE="${LAKE:-}"
if [ -z "$LAKE" ]; then
  for c in lake "$HOME/.elan/bin/lake"; do
    if command -v "$c" >/dev/null 2>&1; then LAKE="$c"; break; fi
  done
fi
if [ -z "$LAKE" ] || ! command -v "$LAKE" >/dev/null 2>&1; then
  echo "==== Premise boundary: FAILED — no lake on PATH; this gate needs the Lean runner" >&2
  echo "  set LAKE=/path/to/lake, or run it where the corpus is built (elan is at ~/.elan/bin)" >&2
  exit 1
fi

if [ ! -d "$FORMAL/.lake/build/lib/lean/Specie" ]; then
  echo "==== Premise boundary: FAILED — $FORMAL/.lake/build/lib/lean/Specie is absent, so the corpus is not built" >&2
  echo "  this gate reads the existing oleans; build the corpus first (it will not build it for you)" >&2
  exit 1
fi

OUT=$(mktemp "${TMPDIR:-/tmp}/premise_stage1.XXXXXX")
trap 'rm -f "$OUT"' EXIT

if ! ( cd "$FORMAL" && "$LAKE" env lean "$ROOT/ci/lean/premise_manifest.lean" ) > "$OUT" 2>&1; then
  echo "==== Premise boundary: FAILED — the first stage did not elaborate" >&2
  sed 's/^/  /' "$OUT" | head -30 >&2
  exit 1
fi
if ! grep -q '^MANIFEST-FIELDS ' "$OUT"; then
  echo "==== Premise boundary: FAILED — the first stage produced no MANIFEST-FIELDS row" >&2
  sed 's/^/  /' "$OUT" | head -20 >&2
  exit 1
fi

python3 "$ROOT/ci/lean/premise_routes.py" --selftest || exit 1

RB=$(mktemp "${TMPDIR:-/tmp}/relsum_boundary.XXXXXX")
trap 'rm -f "$OUT" "$RB"' EXIT
if ! ( cd "$FORMAL" && "$LAKE" env lean --tstack=262144 "$ROOT/ci/lean/relsum_boundary.lean" ) > "$RB" 2>&1; then
  echo "==== Premise boundary: FAILED — the relsum endpoint boundary probe did not elaborate" >&2
  grep -E 'error|^ENDPOINT-|^DERIVED-|^GENERIC-|^CONTROL-FAILED|^RELSUM' "$RB" | sed 's/^/  /' >&2
  exit 1
fi
if ! grep -q '^RELSUM BOUNDARY OK:' "$RB"; then
  echo "==== Premise boundary: FAILED — relsum endpoint boundary" >&2
  grep -E '^ENDPOINT-|^DERIVED-|^GENERIC-|^CONTROL-|^RELSUM' "$RB" | sed 's/^/  /' >&2
  exit 1
fi
grep -E '^RELSUM BOUNDARY OK:' "$RB" | sed 's/^/  /'

python3 "$ROOT/ci/lean/premise_routes.py" "$OUT"
exit $?
