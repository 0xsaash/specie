#!/usr/bin/env bash
# Classifies a failed ci/check_lean_proofs.sh run into one cause token on stdout.
# Usage: ci/lean_fail_cause.sh <log>, where <log> is the output of the failed run.
# Tokens: NOT_RUN (log missing, or a dependency/toolchain failure before any module was elaborated),
# MODEL_CHANGED (re-extraction modified formal/extracted or the generated conservation file),
# RED_MODEL_UNCHANGED (proofs failed while the extracted model is untouched).
# The caller reports a cause it has established instead of asserting one.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
LOG="${1:?usage: lean_fail_cause.sh <log>}"

[ -r "$LOG" ] || { echo NOT_RUN; exit 0; }

# Patterns match strings lake emits on failure; a bare `cloning` also appears on a successful
# first populate, so it is only counted together with a failure marker.
if grep -qE "exited with code 128|no previous manifest|could not resolve|error: no such file or directory .*lake|unknown package" "$LOG"; then
  echo NOT_RUN; exit 0
fi

if [ -n "$(git status --porcelain formal/extracted formal/Specie/Gen/ExtractedConservation.lean 2>/dev/null)" ]; then
  echo MODEL_CHANGED; exit 0
fi
echo RED_MODEL_UNCHANGED
