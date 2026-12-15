#!/usr/bin/env bash
# Checks that the formal coverage record pastes the evidence ladder exactly as the tool prints it.
#
# Runs the consensus_coverage test in prover/validity, takes its two summary lines, and requires
# each to appear verbatim in formal/docs/reject-coverage.md. A control perturbs each line and
# requires the perturbed text to be absent, so the match is shown to be sensitive to content.
#
# usage: check_coverage_ladder.sh [--selftest]
#   --selftest  also checks that a copy of the record without the pasted lines is rejected.
# Exit codes: 0 pinned, 1 stale, 2 cannot run (missing record, no cargo, or test failure).
# A missing toolchain is never reported as a verdict.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
RECORD="formal/docs/reject-coverage.md"
SELFTEST=0; [ "${1:-}" = "--selftest" ] && SELFTEST=1

[ -f "$RECORD" ] || { echo "coverage ladder: CANNOT RUN — missing $RECORD"; exit 2; }
command -v cargo >/dev/null 2>&1 || { echo "coverage ladder: CANNOT RUN — cargo not on PATH"; exit 2; }

out=$(cd prover/validity && cargo test --release --test consensus_coverage -- --show-output 2>/dev/null) || {
  echo "coverage ladder: CANNOT RUN — consensus_coverage did not complete"; exit 2; }

lines=()
# Portable read loop instead of mapfile, so the gate also runs under bash 3.2.
while IFS= read -r _l; do
  [ -n "$_l" ] && lines+=("$_l")
done <<EOT
$(printf '%s\n' "$out" | grep -E '^(consensus coverage \(per-tx Reject\):|evidence ladder:)')
EOT
if [ "${#lines[@]}" -ne 2 ]; then
  echo "coverage ladder: CANNOT RUN — expected 2 summary lines from print_coverage_summary, got ${#lines[@]}"
  [ "${#lines[@]}" -gt 0 ] && printf '  %s\n' "${lines[@]}"
  exit 2
fi

fail=0
for l in "${lines[@]}"; do
  if grep -qxF -- "$l" "$RECORD"; then
    echo "  PINNED   ${l:0:72}..."
  else
    echo "  STALE    the record does not contain this line VERBATIM:"
    echo "    tool: $l"
    echo "    record has:"; grep -nE '^(consensus coverage|evidence ladder)' "$RECORD" | sed 's/^/      /'
    fail=1
  fi
done

for l in "${lines[@]}"; do
  bogus="${l//=1/=99731}"; bogus="${bogus//=2/=99732}"
  [ "$bogus" = "$l" ] && { echo "  CONTROL FAILED — could not perturb: $l"; fail=1; continue; }
  if grep -qxF -- "$bogus" "$RECORD"; then
    echo "  CONTROL FAILED — the perturbed line is ALSO in the record (the comparison is not discriminating)"
    fail=1
  fi
done

if [ "$SELFTEST" = "1" ]; then
  tmp=$(mktemp); trap 'rm -f "$tmp"' EXIT
  grep -vE '^(consensus coverage \(per-tx Reject\):|evidence ladder:)' "$RECORD" > "$tmp"
  for l in "${lines[@]}"; do
    if grep -qxF -- "$l" "$tmp"; then
      echo "  SELFTEST FAILED — the line survived its own removal, so the check reads the wrong place"; fail=1
    fi
  done
  [ "$fail" = "0" ] && echo "  SELFTEST ok — stripping the pasted block from a copy makes the check RED"
fi

if [ "$fail" != "0" ]; then
  echo "==== coverage ladder: STALE — re-run 'cargo test --release --test consensus_coverage -- --nocapture'"
  echo "     and paste both summary lines into $RECORD verbatim."
  exit 1
fi
echo "==== coverage ladder: GREEN — both summary lines pinned verbatim, controls fired"
