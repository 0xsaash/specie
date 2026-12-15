#!/usr/bin/env bash
# Hash a directory's *.lean files into one manifest hash, failing loudly if any single hash fails.
# Usage: corpus_hash.sh <dir> [hasher]; the hasher defaults to sha256sum and can be replaced by a
# failing one for the negative control. It is a script rather than an inline command so that
# `pipefail` applies on the machine where the hashing runs.
set -euo pipefail

dir="${1:?usage: corpus_hash.sh <dir> [hasher]}"
HASHER="${2:-sha256sum}"

cd "$dir" || { echo "corpus_hash: no such directory: $dir" >&2; exit 1; }

shopt -s nullglob
files=( *.lean )
if [ "${#files[@]}" -eq 0 ]; then
  echo "corpus_hash: no .lean files in $dir" >&2
  exit 1
fi

manifest=""
for f in "${files[@]}"; do
  if ! line="$("$HASHER" "$f")"; then
    echo "corpus_hash: hashing FAILED for $f" >&2
    exit 1
  fi
  h="${line%% *}"
  if [ -z "$h" ]; then
    echo "corpus_hash: empty hash for $f" >&2
    exit 1
  fi
  manifest+="$h  $f"$'\n'
done

printf '%s' "$manifest" | LC_ALL=C sort | "$HASHER" | cut -d' ' -f1
