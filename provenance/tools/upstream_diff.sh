#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Compare forked files with an upstream checkout.
# Reads a provenance manifest (column 1 = local path, column 2 = upstream path; later columns
# are ignored) and prints a unified diff of each upstream file against its local fork, or with
# --stat a per-file count of changed lines and a total.
# Usage:
#   UPSTREAM=<checkout> UPSTREAM_MANIFEST=<manifest.tsv> provenance/tools/upstream_diff.sh [--stat]
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
UPSTREAM="${UPSTREAM:?set UPSTREAM to the upstream checkout (e.g. the Bitcoin Core tree)}"
MANIFEST="${UPSTREAM_MANIFEST:?set UPSTREAM_MANIFEST to a PROVENANCE-*.tsv (col1=local, col2=upstream path)}"
MODE="${1:-}"

if [ ! -d "$UPSTREAM" ]; then echo "upstream checkout not found at $UPSTREAM" >&2; exit 2; fi

total=0
while IFS=$'\t' read -r local upstream rest; do
  case "$local" in \#*|local_path) continue;; esac
  [ -z "${upstream:-}" ] && continue
  if [ "$MODE" = "--stat" ]; then
    n=$(diff -u "$UPSTREAM/$upstream" "$local" 2>/dev/null | grep -cE '^[+-]' || true)
    [ "$n" -gt 0 ] && printf "%6d  %s\n" "$n" "$local"
    total=$((total + n))
  else
    diff -u "$UPSTREAM/$upstream" "$local" 2>/dev/null && : || true
  fi
done < "$MANIFEST"

[ "$MODE" = "--stat" ] && echo "total changed +/- lines vs upstream: $total" || true
