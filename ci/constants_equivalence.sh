#!/usr/bin/env bash
# Gate: consensus constants agree across the Rust source, the conformance export and the C++ header.
#
# Regenerates consensus_constants.json from the in-tree prover source into scratch space and
# compares it to the committed export, then regenerates the C++ header from that export and
# compares it to node/src/consensus/consensus_constants.h. Tracked vectors are never rewritten.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
TMP="$(mktemp -d "${TMPDIR:-/tmp}/specie-constants.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT

echo "== constants_equivalence: in-tree prover source -> conformance export =="
if ! ( cd "$ROOT/prover/validity" && cargo run --quiet --release --bin gen_conformance -- "$TMP/export" --constants-only ) \
    >"$TMP/generator.out" 2>"$TMP/generator.err"; then
  cat "$TMP/generator.err" >&2
  echo "FAILED: in-tree conformance generator" >&2
  exit 1
fi
cmp -s "$TMP/export/consensus_constants.json" "$ROOT/conformance/consensus_constants.json" || {
  echo "FAILED: in-tree prover produces different consensus_constants.json"; exit 1;
}

echo "== constants_equivalence: conformance export -> C++ header =="
python3 "$ROOT/cmake/gen_consensus_constants.py" \
  "$ROOT/conformance/consensus_constants.json" "$TMP/consensus_constants.h"
cmp -s "$TMP/consensus_constants.h" "$ROOT/node/src/consensus/consensus_constants.h" || {
  echo "FAILED: C++ consensus_constants.h differs from the in-tree export"; exit 1;
}

echo "OK: in-tree Rust source, conformance export, and C++ constants header agree."
