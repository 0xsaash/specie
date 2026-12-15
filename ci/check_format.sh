#!/usr/bin/env bash
# Checks that the project's own C and C++ sources follow .clang-format.
# Files listed in .clang-format-ignore (third-party code, code adapted from Bitcoin Core, generated
# files) are left alone. clang-format is pinned to one exact version, because different versions
# format the same file differently; install it with:
#
#   pip install clang-format==21.1.8
#
# Usage:
#   ci/check_format.sh            report every file that is not formatted (exit 1 if any)
#   ci/check_format.sh --fix      format the files in place
#   ci/check_format.sh --changed  check only C/C++ files that differ from origin/main
# Exit 0: formatted; 1: unformatted files; 2: clang-format missing or the wrong version.
set -uo pipefail
cd "$(dirname "$0")/.."

VERSION=21.1.8
CF=${CLANG_FORMAT:-clang-format}
if ! command -v "$CF" >/dev/null 2>&1; then
  echo "clang-format not found. Install the pinned version: pip install clang-format==$VERSION"
  exit 2
fi
got=$("$CF" --version | grep -oE '[0-9]+\.[0-9]+\.[0-9]+' | head -1)
if [ "$got" != "$VERSION" ]; then
  echo "clang-format $got found, $VERSION required: pip install clang-format==$VERSION"
  echo "(or point CLANG_FORMAT at a $VERSION binary)"
  exit 2
fi

mode=check
case "${1:-}" in
  --fix) mode=fix ;;
  --changed) mode=changed ;;
  "") ;;
  *) echo "usage: $0 [--fix|--changed]"; exit 2 ;;
esac

PATTERNS=('*.c' '*.cc' '*.cpp' '*.cxx' '*.h' '*.hh' '*.hpp' '*.hxx' '*.inc' '*.ipp' '*.cu' '*.cuh')
if [ "$mode" = changed ]; then
  base=$(git merge-base HEAD "${FORMAT_BASE:-origin/main}" 2>/dev/null) || {
    echo "cannot find the merge base with ${FORMAT_BASE:-origin/main}; set FORMAT_BASE"; exit 2; }
  files=$(git diff --name-only --diff-filter=ACMR "$base" -- "${PATTERNS[@]}")
else
  files=$(git ls-files -- "${PATTERNS[@]}")
fi
[ -z "$files" ] && { echo "format: no C/C++ files to check"; exit 0; }

# clang-format itself skips every file matched by .clang-format-ignore.
if [ "$mode" = fix ]; then
  echo "$files" | xargs "$CF" -i
  echo "format: formatted in place; review with git diff"
  exit 0
fi
out=$(echo "$files" | xargs "$CF" --dry-run 2>&1)
bad=$(echo "$out" | grep -E '^[^ ].*: (warning|error):' | cut -d: -f1 | sort -u)
if [ -n "$bad" ]; then
  echo "format: $(echo "$bad" | wc -l | tr -d ' ') file(s) not formatted with .clang-format:"
  echo "$bad" | sed 's/^/  /'
  echo "Fix with: bash ci/check_format.sh --fix"
  exit 1
fi
echo "format: OK ($(echo "$files" | wc -l | tr -d ' ') C/C++ file(s) checked)"
