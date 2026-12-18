#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verified-model runner for prover/validity/src/wallet_kdf.rs:
# wallet/consensus domain-tag separation, HD path anti-aliasing, BIP-350 Bech32m
# polymod checksum linearity & KATs, 48-byte <-> 77-quintet convertbits bijection,
# and encode_address <-> decode_address round-trip & injectivity.
# Checks enforced file SHA-256 pin, source anchors, zero trusted directives,
# runs verus --no-cheating, and kills 6 model mutants.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
KDF_SRC="$REPO_ROOT/prover/validity/src/wallet_kdf.rs"
VERUS_SRC="$SCRIPT_DIR/wallet_kdf_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check (enforced SHA-256 + anchors) =="
python3 - "$KDF_SRC" "$VERUS_SRC" <<'PY'
import hashlib, sys, pathlib

kdf = pathlib.Path(sys.argv[1]).read_text()
verus = pathlib.Path(sys.argv[2]).read_text()

expected_sha = "60f7dae998ed0df233e3b1d8002fb233a9ae1f962bde89aa21c34417e0d252bb"
actual_sha = hashlib.sha256(kdf.encode()).hexdigest()
if actual_sha != expected_sha:
    raise SystemExit(f"ERROR: wallet_kdf.rs SHA-256 drifted: got {actual_sha}, expected {expected_sha}")
print(f"  source: wallet_kdf.rs sha256={actual_sha} (PINNED OK)")

required = [
    "pub const DOM_WSK: u32 = 0x57_53_4b_30;",
    "pub const DOM_WKP: u32 = 0x57_4b_50_30;",
    "pub const DOM_DRV: u32 = 0x53_44_52_56;",
    "pub const DOM_SALT: u32 = 0x57_53_4c_30;",
    "pub const DOM_BNCE: u32 = 0x42_4e_43_45;",
    "pub const DOM_RSALT: u32 = 0x52_53_4c_30;",
    "pub const DOM_VLT: u32 = 0x56_4c_54_30;",
    "const KB_P: u32 = 0x7f00_0001;",
    'assert!(account < KB_P, "account must be < p (field modulus); [p, 2^31) aliases lower accounts");',
    'assert!(address_index < KB_P, "address_index must be < p; [p, 2^31) aliases lower indices");',
    'assert!(change <= 1, "change must be 0 (receive) or 1 (internal); change=2 names a non-standard branch");',
    'const BECH32M_CHARSET: &[u8; 32] = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";',
    "const BECH32M_CONST: u32 = 0x2bc8_30a3;",
    "const GEN: [u32; 5] = [0x3b6a_57b2, 0x2650_8e6d, 0x1ea1_19fa, 0x3d42_33dd, 0x2a14_62b3];",
    'let data = convertbits(&payload, 8, 5, true).expect("8->5 with pad never fails");',
    "if bech32_polymod(&values) != BECH32M_CONST {",
]
for line in required:
    if line not in kdf:
        raise SystemExit(f"ERROR: wallet_kdf.rs drifted; missing: {line}")

for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[2]}")

print("  domain tags, HD guards & Bech32m anchors: all matched (verified model; see README)")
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

run_mutant "allow_aliasing_hd_account" \
  "if account >= KB_P || address_index >= KB_P || change > 1 {" \
  "if account > KB_P || address_index >= KB_P || change > 1 {"

run_mutant "swap_bech32_charset_entry" \
  "        28 => b'u', 29 => b'a', 30 => b'7', _ => b'l'," \
  "        28 => b'u', 29 => b'a', 30 => b'7', _ => b'7',"

run_mutant "corrupt_bech32m_const" \
  "pub const BECH32M_CONST: u32 = 0x2bc8_30a3;" \
  "pub const BECH32M_CONST: u32 = 0x0000_0001;"

run_mutant "drop_nonzero_pad_bit_reject" \
  "    if (data[76] & 1u8) != 0u8 {
        return None;
    }" \
  "    if false && (data[76] & 1u8) != 0u8 {
        return None;
    }"

run_mutant "drop_canonical_word12_check" \
  "        if v >= KB_P {" \
  "        if v > KB_P {"

run_mutant "corrupt_polymod_gen4" \
  "pub const GEN4: u32 = 0x2a14_62b3;" \
  "pub const GEN4: u32 = 0x2a14_62b2;"

echo "VERUS WALLET KDF PASS"
