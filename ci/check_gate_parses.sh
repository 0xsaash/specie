#!/usr/bin/env bash
# Parses every CI shell and Python script before the gates run.
#
# Shell scripts are checked with bash -n and Python scripts with py_compile. Per-directory count
# floors fail the gate if a scan finds too few scripts, so an empty scan cannot pass. A known-broken
# and a known-good snippet check that bash -n itself is live.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
fail=0; checked=0

sh_other=0; sh_lean=0; py_other=0; py_lean=0
while IFS= read -r f; do
  [ -e "$f" ] || continue
  checked=$((checked+1))
  case "$f" in ci/lean/*) sh_lean=$((sh_lean+1)) ;; *) sh_other=$((sh_other+1)) ;; esac
  if ! bash -n "$f" 2>/dev/null; then
    echo "  SYNTAX   $f does not parse (bash -n) — this gate would abort before running"
    bash -n "$f" 2>&1 | sed 's/^/           /'
    fail=$((fail+1))
  fi
done < <(find ci -name "*.sh" -type f | sort)

while IFS= read -r f; do
  [ -e "$f" ] || continue
  checked=$((checked+1))
  case "$f" in ci/lean/*) py_lean=$((py_lean+1)) ;; *) py_other=$((py_other+1)) ;; esac
  if ! python3 -m py_compile "$f" 2>/dev/null; then
    echo "  SYNTAX   $f does not compile (py_compile)"
    fail=$((fail+1))
  fi
done < <(find ci -name "*.py" -type f | sort)

floor() {
  if [ "$2" -lt "$3" ]; then
    echo "  VACUOUS  only $2 $1 script(s) scanned (floor $3) — the scan went blind, so a parse failure there cannot be seen"
    fail=$((fail+1))
  fi
}
floor "non-formal ci/ shell" "$sh_other" 60
floor "ci/lean shell"        "$sh_lean" 14
floor "non-formal ci/ python" "$py_other" 22
floor "ci/lean python"       "$py_lean" 32

canary="$(mktemp)"; trap 'rm -f "$canary"' EXIT
printf 'if [ 1 = 1 ]\n' > "$canary"
if bash -n "$canary" 2>/dev/null; then
  echo "  VACUOUS  canary: bash -n accepted a deliberately-broken script — this self-check is not protecting anything"
  fail=$((fail+1))
fi
printf 'if [ 1 = 1 ]; then :; fi\n' > "$canary"
if ! bash -n "$canary" 2>/dev/null; then
  echo "  BROKEN   canary: bash -n rejected a well-formed script — environment problem"
  fail=$((fail+1))
fi

echo "  gate self-check: $checked ci script(s) parsed ($sh_other+$sh_lean sh, $py_other+$py_lean py); canary live"
[ $fail -eq 0 ] || { echo "==== GATE SELF-CHECK FAILED — a ci/ gate script does not parse (it would abort silently) ===="; exit 1; }
echo "==== gate self-check: GREEN (every ci/ script parses; canary confirms the check is live) ===="
