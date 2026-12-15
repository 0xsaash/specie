#!/usr/bin/env bash
# Print a stamp for a Lean lane's compiled source files, including its instance theorems.
#
# Usage: source_manifest.sh [--stamp-only] <repo-relative source>...   |   --selftest
# Line 1 is the hash over the sorted paths and file hashes; line 2 lists sources that differ from
# HEAD (untracked ones marked). --stamp-only prints just the stamp. A missing source exits 2.
# With SPECIE_MANIFEST_CORPUS_CLOSURE=1 and --stamp-only, the stamp covers the corpus modules the
# sources can import instead of the sources themselves.
set -uo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)

[ "$#" -gt 0 ] || { echo "source_manifest.sh: no sources given" >&2; exit 2; }
if command -v sha256sum >/dev/null 2>&1; then _H=sha256sum; else _H="shasum -a 256"; fi

if [ "${1:-}" = "--selftest" ]; then
  T=".source_manifest_selftest.$$"
  trap 'rm -rf "$ROOT/$T"' EXIT
  rm -rf "$ROOT/$T"; mkdir -p "$ROOT/$T"
  sf=0
  sfbad() { echo "source_manifest.sh --selftest: $*" >&2; sf=$((sf + 1)); }
  printf 'theorem a : True := trivial\n' > "$ROOT/$T/A.lean"
  printf 'theorem a : True := trivial\n' > "$ROOT/$T/B.lean"
  base=$(bash "$0" "$T/A.lean" | sed -n 1p)
  ren=$(bash "$0" "$T/B.lean" | sed -n 1p)
  [ "$base" != "$ren" ] || sfbad "a RENAME did not move the stamp — the path is not in the hashed text"
  ord1=$(bash "$0" "$T/A.lean" "$T/B.lean" | sed -n 1p)
  ord2=$(bash "$0" "$T/B.lean" "$T/A.lean" | sed -n 1p)
  [ "$ord1" = "$ord2" ] || sfbad "ARGUMENT ORDER moved the stamp — the manifest is not deterministic"
  printf 'theorem a : True := trivial -- edited\n' > "$ROOT/$T/A.lean"
  edt=$(bash "$0" "$T/A.lean" | sed -n 1p)
  [ "$base" != "$edt" ] || sfbad "a CONTENT EDIT did not move the stamp"
  bash "$0" "$T/absent.lean" >/dev/null 2>&1
  [ $? -eq 2 ] || sfbad "a MISSING source did not exit 2"
  slow=$(bash "$0" "$T/A.lean" "$T/B.lean" | sed -n 1p)
  fast=$(bash "$0" --stamp-only "$T/A.lean" "$T/B.lean")
  [ "$slow" = "$fast" ] || sfbad "--stamp-only ($fast) disagrees with line 1 of the full manifest ($slow)"
  [ "$(printf '%s\n' "$fast" | wc -l | tr -d ' ')" = 1 ] \
    || sfbad "--stamp-only printed more than one line"
  bash "$0" --stamp-only "$T/absent.lean" >/dev/null 2>&1
  [ $? -eq 2 ] || sfbad "--stamp-only did not exit 2 on a MISSING source"
  case "$(bash "$0" "$T/A.lean" | sed -n 2p)" in
    *"(untracked)"*) ;;
    *) sfbad "an UNTRACKED source was not labelled as such — the existence test is wrong" ;;
  esac
  probe=""
  while IFS= read -r f; do
    [ -f "$ROOT/$f" ] && { probe="$f"; break; }
  done <<EOT
$(git -C "$ROOT" ls-tree -r --name-only HEAD 2>/dev/null | head -200)
EOT
  if [ -n "$probe" ]; then
    got2="$(bash "$0" "$probe" | sed -n 2p)"
    if git -C "$ROOT" diff --quiet HEAD -- "$probe" 2>/dev/null; then
      [ -z "$got2" ] || sfbad "git calls $probe unmodified, the helper reported it DIRTY ($got2)"
    else
      [ -n "$got2" ] || sfbad "git calls $probe modified, the helper reported it CLEAN"
    fi
  else
    sfbad "the clean/dirty case found no path both in HEAD and on disk — it cannot run"
  fi
  rm -rf "$ROOT/$T"
  [ "$sf" -eq 0 ] || { echo "source_manifest.sh --selftest: $sf case(s) failed" >&2; exit 3; }
  echo "source_manifest.sh --selftest: 9 cases as expected"
  exit 0
fi

STAMP_ONLY=0
if [ "${1:-}" = "--stamp-only" ]; then STAMP_ONLY=1; shift; fi
[ "$#" -gt 0 ] || { echo "source_manifest.sh: no sources given" >&2; exit 2; }

for f in "$@"; do
  [ -f "$ROOT/$f" ] || { echo "source_manifest.sh: no such source: $f" >&2; exit 2; }
done

if [ "${SPECIE_MANIFEST_CORPUS_CLOSURE:-0}" = 1 ]; then
  [ "$STAMP_ONLY" = 1 ] || { echo "source_manifest.sh: SPECIE_MANIFEST_CORPUS_CLOSURE answers --stamp-only only" >&2; exit 2; }
  exec python3 -I "$ROOT/ci/lean/corpus_closure.py" "$@"
fi

printf '%s\n' "$@" | LC_ALL=C sort -u | ( cd "$ROOT" && xargs $_H ) | $_H | cut -d' ' -f1

[ "$STAMP_ONLY" = 1 ] && exit 0

if ! git -C "$ROOT" rev-parse --verify HEAD >/dev/null 2>&1; then
  echo "(no git HEAD to compare against)"
  exit 0
fi
dirty=""
for f in $(printf '%s\n' "$@" | LC_ALL=C sort -u); do
  have=$($_H "$ROOT/$f" | cut -d' ' -f1)
  if ! git -C "$ROOT" cat-file -e "HEAD:$f" 2>/dev/null; then
    dirty="$dirty $f(untracked)"
  else
    want=$(git -C "$ROOT" show "HEAD:$f" | $_H | cut -d' ' -f1)
    [ "$have" = "$want" ] || dirty="$dirty $f"
  fi
done
printf '%s\n' "${dirty# }"
