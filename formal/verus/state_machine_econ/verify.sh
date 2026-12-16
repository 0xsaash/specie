#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verification runner for prover/validity/src/state_machine.rs:
#   - Byte-exact whole-body bound (12 functions): emission, sec_fee_bps, sec_fee,
#     release_fee_bps, release_fee, check_release_amount, v2_lock_change_floor_ok,
#     block_segment_count, block_capacity_segs, block_capacity_load, vsize, realized_fee.
#   - Verified models (2 iterator-based functions): coinbase_outputs_valid, block_capacity_class.
# Checks enforced file SHA-256 pins, exact whole-body equality, zero trusted directives,
# runs verus --no-cheating, and kills 6 mutants.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
SM_SRC="$REPO_ROOT/prover/validity/src/state_machine.rs"
HASH_SRC="$REPO_ROOT/prover/validity/src/hash.rs"
VERUS_SRC="$SCRIPT_DIR/state_machine_econ_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check (SHA-256 + 12 exact function bodies) =="
python3 - "$SM_SRC" "$HASH_SRC" "$VERUS_SRC" <<'PY'
import hashlib, re, sys, textwrap, pathlib

sm = pathlib.Path(sys.argv[1]).read_text()
h = pathlib.Path(sys.argv[2]).read_text()
verus = pathlib.Path(sys.argv[3]).read_text()

EXPECTED_SHAS = [
    ("state_machine.rs", sm, "afa64d4ca290792152ec904073d3b1eecf464177540116a127d2278b7786faea"),
    ("hash.rs",          h,  "e2bb1b786857147c990d1032553baf8fb15061e7171b32a01dfc4b6be988c871"),
]
for name, text, expected in EXPECTED_SHAS:
    actual = hashlib.sha256(text.encode()).hexdigest()
    if actual != expected:
        raise SystemExit(f"ERROR: {name} SHA-256 drifted: got {actual}, expected {expected}")
    print(f"  source: {name:16s} sha256={actual} (PINNED OK)")

def extract_fn_body(text: str, name: str) -> str:
    m = re.search(rf"\b(?:pub\s+)?(?:const\s+)?fn\s+{re.escape(name)}\b", text)
    if not m:
        raise SystemExit(f"ERROR: could not locate fn {name}")
    # Advance past signature/clauses to the body '{' (skipping braces inside
    # requires/ensures/match).
    # For top-level Rust fns, the first '{' after ')' and return type is the body.
    # For Verus fns with ensures/requires, skip indented spec blocks before a '{' at fn-indent.
    fn_line_start = text.rfind("\n", 0, m.start()) + 1
    fn_indent = len(text[fn_line_start:m.start()]) - len(text[fn_line_start:m.start()].lstrip(" "))
    pos = m.end()
    # Find the matching ')' of parameter list
    p0 = text.index("(", pos)
    pdepth = 0
    for k in range(p0, len(text)):
        if text[k] == "(":
            pdepth += 1
        elif text[k] == ")":
            pdepth -= 1
            if pdepth == 0:
                pos = k + 1
                break
    # Find body '{': either on the same line after '-> ...' or at fn_indent on a subsequent line
    i = None
    k = pos
    while k < len(text):
        ch = text[k]
        if ch == "{":
            line_start = text.rfind("\n", 0, k) + 1
            prefix = text[line_start:k]
            if prefix.strip() == "" and len(prefix) == fn_indent:
                i = k
                break
            if "\n" not in text[pos:k]:
                i = k
                break
        k += 1
    if i is None:
        raise SystemExit(f"ERROR: could not locate body '{{' for fn {name}")
    depth = 0
    for j in range(i, len(text)):
        if text[j] == "{":
            depth += 1
        elif text[j] == "}":
            depth -= 1
            if depth == 0:
                return textwrap.dedent(text[i:j + 1])
    raise SystemExit(f"ERROR: unbalanced braces for {name}")

EXACT_FNS = [
    "emission",
    "block_segment_count",
    "block_capacity_segs",
    "block_capacity_load",
    "sec_fee_bps",
    "sec_fee",
    "release_fee_bps",
    "release_fee",
    "check_release_amount",
    "v2_lock_change_floor_ok",
    "vsize",
    "realized_fee",
]
for fn_name in EXACT_FNS:
    pb = extract_fn_body(sm, fn_name)
    vb = extract_fn_body(verus, fn_name)
    if pb != vb:
        raise SystemExit(f"ERROR: {fn_name} body mismatch!\n--- PROD ---\n{pb}\n--- VERUS ---\n{vb}")
print(f"  exact byte-bound bodies ({len(EXACT_FNS)} fns): all matched verbatim")

for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[3]}")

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

run_mutant "zero_rate_genesis_sec_fee" \
  "pub const SEC_FEE_BPS: [u64; 11] = [4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19];" \
  "pub const SEC_FEE_BPS: [u64; 11] = [0, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19];"

run_mutant "lower_min_lock_amount" \
  "pub const MIN_LOCK_AMOUNT: u64 = 21_084;" \
  "pub const MIN_LOCK_AMOUNT: u64 = 21_083;"

run_mutant "drop_release_fee_floor" \
  "    ad_valorem.max(F_FEE)" \
  "    ad_valorem"

run_mutant "drop_coinbase_max_per_output" \
  "if a > A_MAX {" \
  "if false && a > A_MAX {"

run_mutant "break_vsize_ref_calibration" \
  "pub const VSIZE_REF: u64 = 7527;" \
  "pub const VSIZE_REF: u64 = 7528;"

run_mutant "drop_top_capacity_class_cap" \
  "} else if load <= 512 {" \
  "} else if load <= 513 {"

echo "VERUS STATE MACHINE ECON PASS"
