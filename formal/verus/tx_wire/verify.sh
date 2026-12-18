#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verification runner for prover/validity/src/tx_wire.rs (Cur and the 4 canonical
# tail parsers: parse_matured, parse_releases, parse_release_witnesses, parse_tx / deserialize).
# Checks mechanical constant/guard pins, runs verus --no-cheating, and kills 7 mutants.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
TX_SRC="$REPO_ROOT/prover/validity/src/tx_wire.rs"
SM_SRC="$REPO_ROOT/prover/validity/src/state_machine.rs"
HASH_SRC="$REPO_ROOT/prover/validity/src/hash.rs"
TREE_SRC="$REPO_ROOT/prover/validity/src/indexed_tree_w24.rs"
REG_SRC="$REPO_ROOT/prover/validity/src/registry_w24.rs"
VERUS_SRC="$SCRIPT_DIR/tx_wire_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check =="
python3 - "$TX_SRC" "$SM_SRC" "$HASH_SRC" "$TREE_SRC" "$REG_SRC" "$VERUS_SRC" <<'PY'
import hashlib, sys, pathlib

tx = pathlib.Path(sys.argv[1]).read_text()
sm = pathlib.Path(sys.argv[2]).read_text()
h = pathlib.Path(sys.argv[3]).read_text()
tree = pathlib.Path(sys.argv[4]).read_text()
reg = pathlib.Path(sys.argv[5]).read_text()
verus = pathlib.Path(sys.argv[6]).read_text()

checks = [
    ("tx_wire.rs", tx, [
        "pub const TX_VERSION: u8 = 1;",
        "pub const TX_VERSION_V2: u8 = 2;",
        "pub const TX_VERSION_V3: u8 = 3;",
        "pub const P: u32 = 0x7F00_0001;",
        "pub const WORD_BYTES: usize = N2 * 4;",
        "pub const MAX_RELEASE_PROOF_BYTES: usize = 1 << 19;",
        "pub const MAX_RELEASE_VK_BYTES: usize = 1 << 18;",
        "if version != TX_VERSION && version != TX_VERSION_V2 && version != TX_VERSION_V3 { return Err(TxError::BadVersion); }",
        "if n_out != 1 { return Err(TxError::BridgeLockInvalidOutputs); }",
        "if n_out != 1 { return Err(TxError::RegisterInvalidOutputs); }",
        "if sig_len > crate::state_machine::WIRE_SIG_LEN as usize { return Err(TxError::TooLong); }",
        "if net > A_MAX - crate::state_machine::F_FEE { return Err(TxError::AmountOverflow); }",
        "if proof_len > MAX_RELEASE_PROOF_BYTES { return Err(TxError::TooLong); }",
        "if vk_len > MAX_RELEASE_VK_BYTES { return Err(TxError::TooLong); }",
        "if c.i != bytes.len() { return Err(TxError::Trailing); }",
    ]),
    ("state_machine.rs", sm, [
        "pub const F_FEE: u64 = 2;",
        "pub const MAX_INPUTS: usize = 32;",
        "pub const MAX_OUTPUTS: usize = 32;",
        "pub const MAXCB: usize = 2;",
        "pub const WIRE_SIG_LEN: u64 = 7192;",
    ]),
    ("hash.rs", h, [
        "pub const A_MAX: u64 = (1u64 << 32) - 1;",
    ]),
    ("indexed_tree_w24.rs", tree, [
        "pub const DEPTH: usize = 30;",
        "pub const CAPACITY: u64 = 1u64 << DEPTH;",
    ]),
    ("registry_w24.rs", reg, [
        "pub const MAX_BRIDGE_PROOFS: u32 = 32;",
    ]),
]

expected_shas = {
    "tx_wire.rs": "16a887256a736c9e5ef9b50fcef95a248eece262e4a435123cd623c56d8ff651",
    "state_machine.rs": "afa64d4ca290792152ec904073d3b1eecf464177540116a127d2278b7786faea",
    "hash.rs": "e2bb1b786857147c990d1032553baf8fb15061e7171b32a01dfc4b6be988c871",
    "indexed_tree_w24.rs": "580b7cabf93b42eeeb695fdec578d2d45b22954ae68e0387338f86e63ac021c7",
    "registry_w24.rs": "8af676e04448597e21f0bda33832b06d62e0eb34c7cbc0f7927197d8180c9521",
}
for name, text, required in checks:
    actual = hashlib.sha256(text.encode()).hexdigest()
    if actual != expected_shas[name]:
        raise SystemExit(f"ERROR: {name} SHA-256 drifted: got {actual}, expected {expected_shas[name]}")
    for line in required:
        if line not in text:
            raise SystemExit(f"ERROR: {name} drifted; missing: {line}")
    print(f"  source: {name:19s} sha256={actual} (PINNED OK)")

for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[6]}")

print("  constants & parser guards: all matched")
print("  trusted directives: 0 found")
PY

echo "== 2. Verus verification (--no-cheating --time) =="
"$VERUS_BIN" --no-cheating --triggers-mode silent --time "$VERUS_SRC"

echo "== 3. Negative mutation controls (7 mutants, each must fail) =="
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

run_mutant "drop_tx_version_check" \
  "if version != TX_VERSION && version != TX_VERSION_V2 && version != TX_VERSION_V3 {" \
  "if version != TX_VERSION && version != TX_VERSION_V2 && version != TX_VERSION_V3 && version != 4 {"

run_mutant "drop_v2_single_output_check" \
  "        if h.n_out != 1 {
            return Err(TxError::BridgeLockInvalidOutputs);
        }" \
  "        if h.n_out == 0 {
            return Err(TxError::BridgeLockInvalidOutputs);
        }"

run_mutant "drop_release_net_fee_cap" \
  "if net > A_MAX - F_FEE {" \
  "if net > A_MAX {"

run_mutant "drop_matured_capacity_check" \
  "        let idx = c.read_u32()?;
        if (idx as u64) >= CAPACITY {
            return Err(TxError::IndexOutOfRange);
        }
        let ghost prev_v = v@;" \
  "        let idx = c.read_u32()?;
        if false && (idx as u64) >= CAPACITY {
            return Err(TxError::IndexOutOfRange);
        }
        let ghost prev_v = v@;"

run_mutant "drop_witness_proof_len_cap" \
  "if proof_len > MAX_RELEASE_PROOF_BYTES {" \
  "if proof_len > MAX_RELEASE_PROOF_BYTES + 1 {"

run_mutant "drop_tx_trailing_byte_check" \
  "    let tx = parse_tx(&mut c)?;
    if c.i != bytes.len() {" \
  "    let tx = parse_tx(&mut c)?;
    if c.i > bytes.len() {"

run_mutant "drop_mint_selector_canonical_check" \
  "if mint_selector >= P {" \
  "if mint_selector > P {"

echo "VERUS TX WIRE PASS"
