#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verification runner for prover/fold/specie-fold/src/screen.rs:
#   - Byte-exact whole-body bound (6 functions): ReleaseScreenVerdict::{code, from_code}
#     (in screen.rs) and sec_fee_bps, release_fee_bps, release_fee, check_release_amount
#     (in state_machine.rs).
#   - Verified model: accept_batch_release_{inner, self_cert, stateless}
#     (abstracts plonky2/Poseidon2).
# Checks enforced file SHA-256 pins, exact whole-body equality, zero trusted directives,
# runs verus --no-cheating, and kills 6 mutants.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
SCREEN_SRC="$REPO_ROOT/prover/fold/specie-fold/src/screen.rs"
SM_SRC="$REPO_ROOT/prover/validity/src/state_machine.rs"
BV_SRC="$REPO_ROOT/prover/validity/src/bridge_verify.rs"
TX_SRC="$REPO_ROOT/prover/validity/src/tx_wire.rs"
REG_SRC="$REPO_ROOT/prover/validity/src/registry_w24.rs"
VERUS_SRC="$SCRIPT_DIR/fold_screen_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check (SHA-256 + 6 exact function bodies) =="
python3 - "$SCREEN_SRC" "$SM_SRC" "$BV_SRC" "$TX_SRC" "$REG_SRC" "$VERUS_SRC" <<'PY'
import hashlib, re, sys, textwrap, pathlib

screen = pathlib.Path(sys.argv[1]).read_text()
sm = pathlib.Path(sys.argv[2]).read_text()
bv = pathlib.Path(sys.argv[3]).read_text()
tx = pathlib.Path(sys.argv[4]).read_text()
reg = pathlib.Path(sys.argv[5]).read_text()
verus = pathlib.Path(sys.argv[6]).read_text()

EXPECTED_SHAS = [
    ("screen.rs",        screen, "4ab25e9e460c1f7ccc8660e67fd18a6125e27d34cd5e4d38432e132fad091b30"),
    ("state_machine.rs", sm,     "afa64d4ca290792152ec904073d3b1eecf464177540116a127d2278b7786faea"),
    ("bridge_verify.rs", bv,     "574f7f43d96bdf2ad52a4f2c2b37284cb72a1af406f39cfff73f0175f52d2cd7"),
    ("tx_wire.rs",       tx,     "16a887256a736c9e5ef9b50fcef95a248eece262e4a435123cd623c56d8ff651"),
    ("registry_w24.rs",  reg,    "8af676e04448597e21f0bda33832b06d62e0eb34c7cbc0f7927197d8180c9521"),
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
    fn_line_start = text.rfind("\n", 0, m.start()) + 1
    fn_indent = len(text[fn_line_start:m.start()]) - len(text[fn_line_start:m.start()].lstrip(" "))
    p0 = text.index("(", m.end())
    pdepth = 0
    pos = p0
    for k in range(p0, len(text)):
        if text[k] == "(":
            pdepth += 1
        elif text[k] == ")":
            pdepth -= 1
            if pdepth == 0:
                pos = k + 1
                break
    i = None
    k = pos
    while k < len(text):
        if text[k] == "{":
            line_start = text.rfind("\n", 0, k) + 1
            prefix = text[line_start:k]
            if (prefix.strip() == "" and len(prefix) == fn_indent) or ("\n" not in text[pos:k]):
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
                lines = text[i:j + 1].splitlines()
                return "\n".join([lines[0]] + textwrap.dedent("\n".join(lines[1:])).splitlines())
    raise SystemExit(f"ERROR: unbalanced braces for {name}")

EXACT_FNS = [
    (screen, "code"),
    (screen, "from_code"),
    (sm, "sec_fee_bps"),
    (sm, "release_fee_bps"),
    (sm, "release_fee"),
    (sm, "check_release_amount"),
]
for src_text, fn_name in EXACT_FNS:
    pb = extract_fn_body(src_text, fn_name)
    vb = extract_fn_body(verus, fn_name)
    if pb != vb:
        raise SystemExit(f"ERROR: {fn_name} body mismatch!\n--- PROD ---\n{pb}\n--- VERUS ---\n{vb}")
print(f"  exact byte-bound bodies ({len(EXACT_FNS)} fns): all matched verbatim")

for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[6]}")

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

run_mutant "drop_b_cnt_match" \
  "|| (witness.b_cnt as usize) != releases.len()" \
  "|| false"

run_mutant "drop_homogeneous_chain_id_check" \
  "if !word_eq(&r.chain_id, &chain_id) {" \
  "if false && !word_eq(&r.chain_id, &chain_id) {"

run_mutant "drop_reg_burn_contract_pin" \
  "|| !word_eq(&witness.param_words[PW_BURN_CONTRACT], reg_burn_contract)" \
  "|| false"

run_mutant "drop_cfg_zero_padding_check" \
  "    let mut i: usize = 2;
    while i < 12" \
  "    let mut i: usize = 2;
    while i < 11"

run_mutant "drop_pre_crypto_below_floor_gate" \
  "    if below_floor {
        return (ReleaseScreenVerdict::BelowFloor, false);
    }" \
  "    if false && below_floor {
        return (ReleaseScreenVerdict::BelowFloor, false);
    }"

run_mutant "swap_verdict_code_bijection" \
  "9 => AmountLimitExceeded," \
  "9 => StateRejected,"

echo "VERUS FOLD SCREEN PASS"
