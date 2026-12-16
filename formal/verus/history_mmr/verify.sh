#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verification runner for prover/validity/src/history_w24.rs (24-peak MMR Frontier:
# append carry-out impossibility, occupancy invariant, covering_peak partition, and
# verify_leaf_at panic-freedom + prove/verify direction-bit equivalence).
# Checks mechanical source pins, runs verus --no-cheating, and kills 6 mutants.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
HIST_SRC="$REPO_ROOT/prover/validity/src/history_w24.rs"
VERUS_SRC="$SCRIPT_DIR/history_mmr_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check =="
python3 - "$HIST_SRC" "$VERUS_SRC" <<'PY'
import hashlib, sys, pathlib

hist = pathlib.Path(sys.argv[1]).read_text()
verus = pathlib.Path(sys.argv[2]).read_text()

required = [
    "pub const HIST_PEAKS: usize = 24;",
    "pub const HIST_MAX_COUNT: u64 = (1u64 << HIST_PEAKS) - 1;",
    "pub const HIST_MAX_HEIGHT: u64 = HIST_MAX_COUNT - 1;",
    "if count > HIST_MAX_COUNT { return Err(HistError::OutOfRange); }",
    "if self.count > HIST_MAX_HEIGHT { return Err(HistError::OutOfRange); }",
    "let do_merge = carry && bit;",
    "let do_land = carry && !bit;",
    'debug_assert!(!carry, "carry-out is impossible for count ≤ HIST_MAX_HEIGHT");',
    "if h >= self.count { return Err(HistError::HeightNotInFrontier); }",
    "if path.len() != k { return Err(HistError::PathLength); }",
    "if cur != self.peaks[k] { return Err(HistError::PeakMismatch); }",
]

for line in required:
    if line not in hist:
        raise SystemExit(f"ERROR: history_w24.rs drifted; missing: {line}")

for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[2]}")

expected_sha = "f55ca3a6224cc8fe89353e2d31ec13ef857b3526e68e5f57995d028553628143"
actual_sha = hashlib.sha256(hist.encode()).hexdigest()
if actual_sha != expected_sha:
    raise SystemExit(f"ERROR: history_w24.rs SHA-256 drifted: got {actual_sha}, expected {expected_sha}")
print(f"  source: history_w24.rs sha256={actual_sha} (PINNED OK)")
print("  constants & frontier anchors: all matched (verified model; see README)")
print("  trusted directives: 0 found")
PY

echo "== 2. Verus verification (--no-cheating --time) =="
"$VERUS_BIN" --no-cheating --triggers-mode silent --time "$VERUS_SRC"

echo "== 3. Negative mutation controls (6 mutants, each must fail) =="
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

run_mutant() {
  local label="$1"
  local old="$2"
  local new="$3"
  local mut_file="$TMP_DIR/${label}.rs"
  python3 - "$VERUS_SRC" "$mut_file" "$old" "$new" <<'PY'
import sys, pathlib
src = pathlib.Path(sys.argv[1]).read_text()
old, new = sys.argv[3], sys.argv[4]
if src.count(old) != 1:
    raise SystemExit(f"ERROR: mutant target did not match uniquely ({src.count(old)} hits): {old!r}")
pathlib.Path(sys.argv[2]).write_text(src.replace(old, new, 1))
PY
  if "$VERUS_BIN" --no-cheating --triggers-mode silent "$mut_file" >/dev/null 2>&1; then
    echo "ERROR: mutant '$label' unexpectedly PASSED verification!" >&2
    exit 1
  fi
  echo "  KILLED: $label"
}

run_mutant "allow_append_at_max_count" \
  "if self.count > HIST_MAX_HEIGHT {" \
  "if self.count > HIST_MAX_COUNT {"

run_mutant "skip_clear_merged_peak" \
  "let new_slot = if do_merge { ZERO12 } else if do_land { carry_val } else { self.peaks[i] };" \
  "let new_slot = if do_merge { carry_val } else if do_land { carry_val } else { self.peaks[i] };"

run_mutant "skip_from_auth_range_check" \
  "if count > HIST_MAX_COUNT {" \
  "if count > HIST_MAX_COUNT + 1 {"

run_mutant "off_by_one_covering_peak" \
  "if h < start + size {" \
  "if h <= start + size {"

run_mutant "drop_path_length_check" \
  "if path.len() != k {" \
  "if path.len() > k {"

run_mutant "flip_merkle_direction_bit" \
  "if ((pos >> (l as u64)) & 1u64) == 0u64 {" \
  "if ((pos >> (l as u64)) & 1u64) != 0u64 {"

echo "VERUS HISTORY MMR PASS"
