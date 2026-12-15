#!/usr/bin/env bash
# Checks that a remote clone's Lean corpus is exactly a given revision of this repository.
#
# usage: formal/kat/verify_clone.sh [clone-dir] [git-revision]
# defaults: clone-dir = SPECIE_REMOTE_CHECKOUT, git-revision = HEAD
#
# A single clone serves both harnesses and the gate, and the mutation suite deliberately corrupts
# it, so a killed run can leave it modified. Run this before trusting a build or gate result.
# It compares the full list of formal/Specie/*.lean files and every file's hash, so extra,
# missing and modified modules all fail. Exits non-zero and names what differs.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
REMOTE_HOST="${SPECIE_REMOTE_HOST:?set SPECIE_REMOTE_HOST to the Lean SSH host}"
CLONE="${1:-${SPECIE_REMOTE_CHECKOUT:?set SPECIE_REMOTE_CHECKOUT to the Lean checkout}}"
REV="${2:-HEAD}"

cd "$ROOT"
git rev-parse --verify --quiet "$REV^{commit}" >/dev/null \
  || { echo "verify_clone: '$REV' is not a commit in this repository"; exit 2; }
SHA="$(git rev-parse --short "$REV")"

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
git archive "$REV" formal/Specie | tar -x -C "$TMP" \
  || { echo "verify_clone: could not extract formal/Specie at $REV"; exit 2; }

( cd "$TMP/formal/Specie" && ls *.lean ) | LC_ALL=C sort > "$TMP/want.txt"
ssh "$REMOTE_HOST" "cd $CLONE/formal/Specie && ls *.lean" | LC_ALL=C sort > "$TMP/got.txt" \
  || { echo "verify_clone: could not list $CLONE/formal/Specie"; exit 2; }

if ! diff -q "$TMP/want.txt" "$TMP/got.txt" >/dev/null; then
  echo "FAIL: the clone's file list differs from $SHA"
  diff "$TMP/want.txt" "$TMP/got.txt" | sed 's/^/  /'
  exit 1
fi
N="$(grep -c . "$TMP/want.txt")"

WANT="$( cd "$TMP/formal/Specie" && for f in *.lean; do shasum -a 256 "$f"; done \
         | LC_ALL=C sort | shasum -a 256 | cut -d' ' -f1 )"
GOT=""
if ! GOT="$(ssh "$REMOTE_HOST" "bash $CLONE/formal/kat/corpus_hash.sh $CLONE/formal/Specie")"; then
  echo "verify_clone: could not hash the clone's corpus (is corpus_hash.sh synced?)"; exit 2
fi
test -n "$GOT" || { echo "verify_clone: empty manifest hash from the clone"; exit 2; }

if [ "$WANT" != "$GOT" ]; then
  echo "FAIL: the clone's $N files do not match $SHA"
  echo "  revision $WANT"
  echo "  clone    $GOT"
  echo "  (per-file culprits: rsync formal/Specie/ to the clone, or find what it is carrying)"
  exit 1
fi

echo "VERIFIED: $CLONE/formal/Specie is exactly $SHA — $N files, manifest $GOT"
