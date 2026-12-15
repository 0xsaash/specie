#!/usr/bin/env bash
# Build the corpus in a dedicated remote checkout. Do not share it with a
# harness that requires an unchanged source snapshot.
#
#   usage: formal/kat/build_corpus.sh [target]        (default: the whole library)
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${SPECIE_REMOTE_BUILD_CHECKOUT:?set SPECIE_REMOTE_BUILD_CHECKOUT to an isolated Lean checkout}"
TARGET="${1:-}"
ssh "$REMOTE_HOST" "test -d $CLONE/formal/Specie" || { echo "FAIL: $CLONE/formal/Specie missing"; exit 1; }
rsync -a --delete "$ROOT/formal/Specie/" "${REMOTE_HOST}:$CLONE/formal/Specie/"
rsync -a "$ROOT/formal/Specie.lean" "${REMOTE_HOST}:$CLONE/formal/Specie.lean"
OUT=""
if ! OUT="$(ssh "$REMOTE_HOST" "export PATH=\$HOME/.elan/bin:\$PATH; cd $CLONE/formal && timeout 5400 lake build $TARGET 2>&1")"; then
  echo "FAIL: lake build did not succeed"; echo "$OUT" | grep -E "error|warning: declaration uses" | head -30; exit 1
fi
echo "$OUT" | grep -q "Build completed successfully" || { echo "FAIL: no completion marker"; echo "$OUT" | tail -20; exit 1; }
echo "$OUT" | grep -E "error|sorry" | head -10 || true
echo "==== corpus build: completed successfully on $CLONE ===="
