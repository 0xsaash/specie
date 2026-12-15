#!/usr/bin/env bash
# Print a stamp (sha256) over the whole Lean corpus under formal/Specie, via source_manifest.sh.
# Lane carry-forward keys include this stamp, so a corpus change invalidates the lane verdict.
#
# usage: corpus_stamp.sh              print the stamp
#        corpus_stamp.sh --selftest   check that adding or editing a corpus file moves the stamp
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

corpus_files() {
  find "$ROOT/formal/Specie" -name '*.lean' -type f | sed "s|^$ROOT/||"
  echo formal/Specie.lean
}

if [ "${1:-}" = "--selftest" ]; then
  T="$ROOT/formal/Specie/.corpus_stamp_selftest.$$.lean"
  trap 'rm -f "$T"' EXIT
  sf=0
  sfbad() { echo "corpus_stamp.sh --selftest: $*" >&2; sf=$((sf + 1)); }

  base=$(bash "$0") || sfbad "the stamp could not be computed"
  case "$base" in
    *[^0-9a-f]* | "") sfbad "the stamp is not a lowercase sha256 digest: '$base'" ;;
  esac
  [ "${#base}" = 64 ] || sfbad "the stamp is ${#base} chars, not 64"

  printf 'theorem corpus_stamp_selftest : True := trivial\n' > "$T"
  added=$(bash "$0")
  [ "$added" != "$base" ] || sfbad "an ADDED corpus file did not move the stamp"

  printf -- '-- edited\n' >> "$T"
  edited=$(bash "$0")
  [ "$edited" != "$added" ] || sfbad "an EDIT to a corpus file did not move the stamp"

  rm -f "$T"
  back=$(bash "$0")
  [ "$back" = "$base" ] || sfbad "removing the added file did not return the stamp to its original value — it is not a function of the tree alone"

  [ "$sf" -eq 0 ] || { echo "corpus_stamp.sh --selftest: $sf case(s) failed" >&2; exit 3; }
  echo "corpus_stamp.sh --selftest: 6 cases as expected"
  exit 0
fi

_n=$(corpus_files | grep -c . )
[ "$_n" -ge 2 ] || { echo "corpus_stamp.sh: found $_n corpus file(s) under formal/Specie — refusing to stamp an empty corpus" >&2; exit 2; }

# shellcheck disable=SC2046
corpus_files | LC_ALL=C sort -u \
  | xargs bash "$(dirname "$0")/source_manifest.sh" --stamp-only \
  || { echo "corpus_stamp.sh: the manifest helper failed over the corpus" >&2; exit 2; }
