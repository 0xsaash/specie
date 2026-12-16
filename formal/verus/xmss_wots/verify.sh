#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verification runner for Specie's post-quantum signature layer:
# WOTS+ checksum anti-forgery theorem (digest_w24.rs) and canonical 7,192-byte XMSS
# signature wire codec (xmss_sig.rs, sig.rs, wots_w24.rs, xmss_w24.rs).
# Checks mechanical source pins, runs verus --no-cheating, and kills 6 mutants.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
DIG_SRC="$REPO_ROOT/prover/validity/src/digest_w24.rs"
WOTS_SRC="$REPO_ROOT/prover/validity/src/wots_w24.rs"
XMSS_SRC="$REPO_ROOT/prover/validity/src/xmss_w24.rs"
SIG_SRC="$REPO_ROOT/prover/validity/src/sig.rs"
XSIG_SRC="$REPO_ROOT/prover/validity/src/xmss_sig.rs"
VERUS_SRC="$SCRIPT_DIR/xmss_wots_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check =="
python3 - "$DIG_SRC" "$WOTS_SRC" "$XMSS_SRC" "$SIG_SRC" "$XSIG_SRC" "$VERUS_SRC" <<'PY'
import hashlib, sys, pathlib

dig = pathlib.Path(sys.argv[1]).read_text()
wots = pathlib.Path(sys.argv[2]).read_text()
xmss = pathlib.Path(sys.argv[3]).read_text()
sig = pathlib.Path(sys.argv[4]).read_text()
xsig = pathlib.Path(sys.argv[5]).read_text()
verus = pathlib.Path(sys.argv[6]).read_text()

checks = [
    ("digest_w24.rs", dig, [
        "const NMSG: usize = 128;",
        "const NCS: usize = 5;",
        "let mut cs = NMSG as u32 * 3 - sum;",
        "for j in 0..NCS { digits[NMSG + j] = cs % 4; cs /= 4; }",
    ]),
    ("wots_w24.rs", wots, [
        "pub const WW: usize = 4;",
        "pub const L: usize = WW - 1;",
        "pub const CHAINS: usize = 133;",
        "pub const KP: usize = 5;",
    ]),
    ("xmss_w24.rs", xmss, [
        "pub const KP: usize = 4;",
        "pub const H: usize = 16;",
    ]),
    ("sig.rs", sig, [
        "if buf.len() != crate::wots_w24::CHAINS * 48 + crate::wots_w24::KP * 4 { return None; }",
        "if v >= crate::tx_wire::P {",
    ]),
    ("xmss_sig.rs", xsig, [
        "pub const WOTS_PREFIX_BYTES: usize = CHAINS * 48 + WKP * 4;",
        "pub const XMSS_SIG_BYTES: usize = WOTS_PREFIX_BYTES + XMSS_SUFFIX_BYTES;",
        "debug_assert_eq!(out.len(), XMSS_SIG_BYTES);",
        "if buf.len() != XMSS_SIG_BYTES {",
        "if (leaf_index as u64) >= (1u64 << H) {",
        "debug_assert_eq!(off, XMSS_SIG_BYTES);",
    ]),
]

expected_shas = {
    "digest_w24.rs": "242c05d378abcd7398f9ff9ffd41388ae9358d551f2e8c5b442c9de1d039cb0d",
    "wots_w24.rs": "e8b9582f5674405f2719b8cff9cf6279a0877cdae064b00396630e5332c391d7",
    "xmss_w24.rs": "77ddfe7854e8beeee4c6e9de9f5bb0cf9f6074c515fd340868cfb95e44b80bc2",
    "sig.rs": "0d84ed228f7de4207eb99ff7cfdfd62c55e1d823273c2830f59fb96114859544",
    "xmss_sig.rs": "e7db2b9507306ea0bb570005dd50236e88bbac4ef07dd33eda84d7f023a1974d",
}
for name, text, required in checks:
    actual = hashlib.sha256(text.encode()).hexdigest()
    if actual != expected_shas[name]:
        raise SystemExit(f"ERROR: {name} SHA-256 drifted: got {actual}, expected {expected_shas[name]}")
    for line in required:
        if line not in text:
            raise SystemExit(f"ERROR: {name} drifted; missing: {line}")
    print(f"  source: {name:14s} sha256={actual} (PINNED OK)")

for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[6]}")

print("  constants, checksum & 7192B codec: all matched")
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

run_mutant "corrupt_wots_checksum_formula" \
  "let cs0: u32 = (NMSG as u32) * 3u32 - sum;" \
  "let cs0: u32 = (NMSG as u32) * 3u32 - sum / 2u32;"

run_mutant "drop_fifth_checksum_digit" \
  "digits[132] = cs % 4u32;" \
  "digits[132] = 0u32;"

run_mutant "drop_leaf_index_range_check" \
  "if (leaf_index as u64) >= MAX_LEAVES {" \
  "if false && (leaf_index as u64) >= MAX_LEAVES {"

run_mutant "drop_xmss_exact_len_check" \
  "if buf.len() != XMSS_SIG_BYTES {" \
  "if buf.len() < XMSS_SIG_BYTES {"

run_mutant "drop_kp_tree_canonical_check" \
  "        let v = read_u32_at(buf, off);
        if v >= P { return None; }
        let ghost prev = kp_tree;" \
  "        let v = read_u32_at(buf, off);
        if v > P { return None; }
        let ghost prev = kp_tree;"

run_mutant "drop_wots_kp_canonical_check" \
  "        let v = read_u32_at(buf, off);
        if v >= P { return None; }
        let ghost prev = wots_kp;" \
  "        let v = read_u32_at(buf, off);
        if v > P { return None; }
        let ghost prev = wots_kp;"

echo "VERUS XMSS WOTS PASS"
