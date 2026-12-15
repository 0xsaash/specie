#!/usr/bin/env bash
# Runs formal/wire/twin_differential.rs: the recursive twin against the production producer-body
# decoder, on whole bodies. Production code is never modified. The script exports the committed
# prover/ and conformance/ into a scratch folder with git archive, applies wire_rec_patch.py to that
# copy of tx_wire.rs (which refuses if tx_wire.rs drifted from the source the twin mirrors), appends
# the test, and runs it there.
#
#   usage: formal/wire/twin_differential.sh [REV]   (default HEAD; Linux, needs cargo)
#   env:   TWIN_DIFF_TARGET  cargo target folder to reuse between runs (default: inside the scratch)
#          TWIN_DIFF_KEEP=1  keep the scratch folder
# Exit 0 when every input decodes identically; non-zero otherwise.
set -euo pipefail
REV="${1:-HEAD}"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
HERE="$ROOT/formal/wire"
S="$(mktemp -d "${TMPDIR:-/tmp}/twin-diff.XXXXXX")"
[ "${TWIN_DIFF_KEEP:-0}" = 1 ] || trap 'rm -rf "$S"' EXIT

git -C "$ROOT" archive "$REV" prover/validity prover/cuda-dft conformance formal/wire | tar -x -C "$S"
SRC="$S/prover/validity/src/tx_wire.rs"
python3 "$S/formal/wire/wire_rec_patch.py" "$SRC"
{
  echo
  echo '#[cfg(test)]'
  echo 'mod twin_differential {'
  cat "$S/formal/wire/twin_differential.rs"
  echo '}'
} >> "$SRC"

cd "$S/prover/validity"
export CARGO_TARGET_DIR="${TWIN_DIFF_TARGET:-$S/target}"
export TWIN_DIFF_CONFORMANCE="$S/conformance"
echo "twin differential: $(git -C "$ROOT" rev-parse --short "$REV"), scratch $S"
# A name filter that matches nothing makes cargo report "0 passed" and exit 0, so require one test.
LOG="$S/test.log"
set +e
cargo test --release --lib tx_wire::twin_differential::twin_differential -- --nocapture 2>&1 | tee "$LOG"
rc=${PIPESTATUS[0]}
set -e
[ "$rc" -eq 0 ] || exit "$rc"
grep -q '^test result: ok. 1 passed' "$LOG" || { echo "twin differential: the test did not run (filter matched nothing)"; exit 1; }
