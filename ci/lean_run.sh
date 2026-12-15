#!/usr/bin/env bash
# Runs one Lean build (`lake build`) for this checkout at a time.
# Concurrent builds share .lake and can race on olean writes, so a non-blocking flock on
# formal/.lake/.build.lock refuses a second run.
# Usage: ci/lean_run.sh <run-id>   (run-id: letters, digits, dot, underscore, dash)
# Output goes to $LEAN_RUN_OUT (default ${TMPDIR:-/tmp}/specie-lean-runs): <run-id>.log holds the
# commit, input hashes and build output; <run-id>.done is written when the run ends.
# Exit status 2 means refused (lock held) or invalid run-id.
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
export PATH="$HOME/.elan/bin:$PATH"
RID="${1:?usage: lean_run.sh <run-id>}"
case "$RID" in *[!A-Za-z0-9._-]*) echo "run-id must use letters, digits, dot, underscore, or dash" >&2; exit 2 ;; esac
RUN_DIR="${LEAN_RUN_OUT:-${TMPDIR:-/tmp}/specie-lean-runs}"
mkdir -p "$RUN_DIR" "$ROOT/formal/.lake"
LOCK="$ROOT/formal/.lake/.build.lock"
cd "$ROOT/formal"

exec 9>"$LOCK"
if ! flock -n 9; then
  echo "REFUSED: another lake build holds $LOCK" > "$RUN_DIR/$RID.log"
  echo refused > "$RUN_DIR/$RID.done"
  exit 2
fi

{
  echo "=== RUN $RID  utc=$(date -u +%FT%TZ)  host=$(hostname -s)  lock=held"
  echo "=== commit=$(git -C "$ROOT" rev-parse --short HEAD 2>/dev/null)"
  echo "=== inputs: LiftCore=$(sha256sum Specie/Machines/LiftCore.lean | cut -c1-12)" \
       "DerivedRanges=$(sha256sum Specie/Machines/DerivedRanges.lean | cut -c1-12)" \
       "HeadFields=$(sha256sum Specie/Machines/HeadFields.lean | cut -c1-12)" \
       "FeeCeilingSumLift=$(sha256sum Specie/Machines/FeeCeilingSumLift.lean | cut -c1-12)"
  lake build
  echo "=== RC=$?  utc=$(date -u +%FT%TZ)"
} > "$RUN_DIR/$RID.log" 2>&1
echo done > "$RUN_DIR/$RID.done"
