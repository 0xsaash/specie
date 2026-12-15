#!/usr/bin/env bash
# Gate: every top-level KAT family must be listed in the KAT consumer map.
#
# Each family under conformance/*.json needs a row in conformance/KAT-CONSUMERS.md. Each C++
# reference checker cited in that document's reference section must exist and be reached by
# `make check` in node/consensus. Exits non-zero on any unlisted family, missing checker or
# checker outside `make check`.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
DOC="conformance/KAT-CONSUMERS.md"
[ -f "$DOC" ] || { echo "  MISSING $DOC"; exit 1; }
fail=0

kats=0; unclassified=0
for f in conformance/*.json; do
  b="$(basename "$f" .json)"
  case "$b" in
    fold_vk|consensus_constants|rebake_provenance) continue ;;
  esac
  kats=$((kats+1))
  if ! grep -qF "| \`$b\` |" "$DOC"; then
    echo "  UNCLASSIFIED  KAT family '$b' (conformance/$b.json) has no row in $DOC"
    unclassified=$((unclassified+1)); fail=$((fail+1))
  fi
done

reference_section="$(awk '/^## Reference consumers/{f=1; next} /^## /{f=0} f' "$DOC")"
[ -n "$reference_section" ] || { echo "  MISSING  reference consumer section in $DOC"; exit 1; }
dry_run="$(cd node/consensus && make -n -s check)" || { echo "  make check dry-run failed"; exit 1; }
absent=0; ungated=0
cpps="$(printf '%s\n' "$reference_section" | grep -oE 'check_[a-z0-9_]+\.cpp' | sort -u)"
[ -n "$cpps" ] || { echo "  MISSING  cited C++ reference checker in $DOC"; exit 1; }
for cpp in $cpps; do
  if [ ! -f "node/test/consensus/reference/$cpp" ]; then
    echo "  PHANTOM       $DOC cites '$cpp', but node/test/consensus/reference/$cpp DOES NOT EXIST"
    absent=$((absent+1)); fail=$((fail+1)); continue
  fi
  if ! grep -qF "/$cpp" <<< "$dry_run"; then
    echo "  UNGATED       node/test/consensus/reference/$cpp exists but make check does not reach it"
    ungated=$((ungated+1)); fail=$((fail+1))
  fi
done

echo "  KAT consumers: $kats families listed ($unclassified missing); cited C++ checkers — $absent absent, $ungated outside make check"
[ $fail -eq 0 ] || { echo "==== KAT CONSUMER MAP FAILED — a missing family or cited C++ checker ===="; exit 1; }
echo "==== KAT consumer map: GREEN (families listed; cited C++ checkers appear in make check) ===="
