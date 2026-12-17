#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verification runner for the C-ABI verifier boundary in
# prover/fold/specie-fold/src/{encoding.rs, canonicity.rs, abi.rs} and
# prover/validity/src/history_w24.rs.
# Checks mechanical constant/layout pins, runs verus --no-cheating,
# and executes 5 negative mutation controls.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
ENC_SRC="$REPO_ROOT/prover/fold/specie-fold/src/encoding.rs"
CAN_SRC="$REPO_ROOT/prover/fold/specie-fold/src/canonicity.rs"
ABI_SRC="$REPO_ROOT/prover/fold/specie-fold/src/abi.rs"
HIST_SRC="$REPO_ROOT/prover/validity/src/history_w24.rs"
VERUS_SRC="$SCRIPT_DIR/fold_abi_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check =="
python3 - "$ENC_SRC" "$CAN_SRC" "$ABI_SRC" "$HIST_SRC" "$VERUS_SRC" <<'PY'
import hashlib, sys, pathlib

enc = pathlib.Path(sys.argv[1]).read_text()
can = pathlib.Path(sys.argv[2]).read_text()
abi = pathlib.Path(sys.argv[3]).read_text()
hist = pathlib.Path(sys.argv[4]).read_text()
verus = pathlib.Path(sys.argv[5]).read_text()

checks = [
    ("encoding.rs", enc, [
        'pub const AGG_MAGIC: [u8; 4] = *b"SAGG";',
        "pub const AGG_VERSION: u8 = 1;",
        "pub const MAX_AGG_SIZE: usize = 524_288;",
        "pub const AGG_HEADER_LEN: usize = 5;",
        "if bytes.len() > MAX_AGG_SIZE {",
        "if bytes.len() < AGG_HEADER_LEN || bytes[0..4] != AGG_MAGIC {",
        "if bytes[AGG_HEADER_LEN - 1] != AGG_VERSION {",
    ]),
    ("canonicity.rs", can, [
        "pub const NET_OFF_CLASSED: usize = 2 * 12 + 2 * 16 + 16 + 1 + 2 * 12 + 4 * 12 + 4;",
        "pub const NET_LIMBS: usize = 2;",
        "pub const HIST_OFF_CLASSED: usize = NET_OFF_CLASSED + NET_LIMBS;",
    ]),
    ("history_w24.rs", hist, [
        "pub const HIST_PEAKS: usize = 24;",
    ]),
    ("abi.rs", abi, [
        "const _: () = assert!(pw::COUNT == 5);",
        "const REC_LEN: usize = 48 + 8 + 48 + 48 + 4;",
        "if n_rel == 0 || n_rel > specie_prover::registry_w24::MAX_BRIDGE_PROOFS as usize {",
        "if rb.len() != 4 + n_rel * REC_LEN {",
        "if pis.len() < 2 * RW + 3 * GW + 1 {",
        "if vk.common.num_public_inputs < NET_OFF_CLASSED + NET_LIMBS || pis.len() < NET_OFF_CLASSED + NET_LIMBS {",
        "if vk.common.num_public_inputs < HIST_OFF_CLASSED + 12 + 12 * HIST_PEAKS",
        "|| pis.len() < HIST_OFF_CLASSED + 12 + 12 * HIST_PEAKS",
        "if pis.len() < hist_off + 12 + 12 * HIST_PEAKS { return Err(5); }",
    ]),
]

expected_shas = {
    "encoding.rs": "62ce393b1ad7d81fae9a1aef8fb10b53bdc3d31329d1ed10e12ce778bd8488a5",
    "canonicity.rs": "29368fe71bbb6906f370ee5a7ef186d9f9c1f5cca65d852491044faf6c6873e5",
    "history_w24.rs": "9b9cbc367b7ed7c1c620de60465fbf7266566ccc2e05b664e0fb541c91c9e304",
    "abi.rs": "36fad622750a380e033fc1c21287eac44517a56bc75c92b806cd5d7ad01fdea9",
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
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[5]}")

print("  constants & layout pins: all matched")
print("  trusted directives: 0 found")
PY

echo "== 2. Verus verification (--no-cheating --time) =="
"$VERUS_BIN" --no-cheating --triggers-mode silent --time "$VERUS_SRC"

echo "== 3. Negative mutation controls (5 mutants, each must fail) =="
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

run_mutant "skip_max_agg_size_cap" \
  "if bytes.len() > MAX_AGG_SIZE {" \
  "if bytes.len() > MAX_AGG_SIZE + 1 {"

run_mutant "drop_fifth_param_word_check" \
  "while i < PW_COUNT" \
  "while i < 4"

run_mutant "drop_release_exact_len_check" \
  "if rb.len() != 4 + n_rel * REC_LEN {" \
  "if rb.len() < 4 + n_rel * REC_LEN {"

run_mutant "drop_network_id_pi_check" \
  "if pis[NET_OFF_CLASSED] != want_lo || pis[NET_OFF_CLASSED + 1] != want_hi {" \
  "if pis[NET_OFF_CLASSED] != want_lo {"

run_mutant "drop_hist_anchor_pi_check" \
  "if !eq_range_u32(pis, HIST_OFF_CLASSED, hist_anchor) {" \
  "if false && !eq_range_u32(pis, HIST_OFF_CLASSED, hist_anchor) {"

echo "VERUS FOLD ABI PASS"
