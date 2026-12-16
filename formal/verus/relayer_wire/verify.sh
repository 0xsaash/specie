#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verification runner for relayer/src/wire.rs (RELBATCH unplaced codec)
# and Word12 canonicality.
# Checks mechanical constant/formula pins against relayer/src/wire.rs, runs verus --no-cheating,
# and executes 6 negative mutation controls.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
PROD_SRC="$REPO_ROOT/relayer/src/wire.rs"
VERUS_SRC="$SCRIPT_DIR/relayer_wire_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check =="
python3 - "$PROD_SRC" "$VERUS_SRC" <<'PY'
import hashlib, sys, pathlib

prod = pathlib.Path(sys.argv[1]).read_text()
verus = pathlib.Path(sys.argv[2]).read_text()

required_prod = [
    "pub const MAX_BRIDGE_PROOFS: usize = 32;",
    "pub const MAX_RELEASE_PROOF_BYTES: usize = 1 << 21;",
    "pub const MAX_RELEASE_VK_BYTES: usize = 1 << 18;",
    "pub const MAX_RELEASE_BATCH_WIRE_BYTES: usize = 2_364_412;",
    "if items.is_empty() || items.len() > MAX_BRIDGE_PROOFS {",
    "if proof.is_empty() || proof.len() > MAX_RELEASE_PROOF_BYTES {",
    "if vk.is_empty() || vk.len() > MAX_RELEASE_VK_BYTES {",
    "let total = encoded_unplaced_len(items.len(), proof.len(), vk.len())?;",
    ".checked_mul(152)",
    ".and_then(|n| 4usize.checked_add(n))",
    ".and_then(|n| n.checked_add(proof_len))",
    ".and_then(|n| n.checked_add(vk_len))",
    ".and_then(|n| n.checked_add(5 * WORD_BYTES))",
    "if total > MAX_RELEASE_BATCH_WIRE_BYTES {",
    "debug_assert_eq!(out.len(), total);",
]
for line in required_prod:
    if line not in prod:
        raise SystemExit(f"ERROR: relayer/src/wire.rs drifted; missing: {line}")

for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[2]}")

expected_sha = "18ccd8ccee96c251593a0f04fb06bdb01e12925e0ced8669c8147821824a95aa"
actual_sha = hashlib.sha256(prod.encode()).hexdigest()
if actual_sha != expected_sha:
    raise SystemExit(f"ERROR: relayer/src/wire.rs SHA-256 drifted: got {actual_sha}, expected {expected_sha}")
print(f"  source: relayer/src/wire.rs sha256={actual_sha} (PINNED OK)")
print("  constants & total formula: pinned and matched (verified model; see README)")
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

run_mutant "drop_canonical_limb_check" \
  "if v >= P {" \
  "if v > P {"

run_mutant "drop_batch_count_cap" \
  "if items.len() == 0 || items.len() > MAX_BRIDGE_PROOFS {" \
  "if items.len() == 0 {"

run_mutant "drop_proof_len_cap" \
  "if proof_bytes.len() == 0 || proof_bytes.len() > MAX_RELEASE_PROOF_BYTES {" \
  "if proof_bytes.len() == 0 || proof_bytes.len() > MAX_RELEASE_PROOF_BYTES + 1 {"

run_mutant "drop_vk_len_cap" \
  "if vk.len() == 0 || vk.len() > MAX_RELEASE_VK_BYTES {" \
  "if vk.len() == 0 || vk.len() > MAX_RELEASE_VK_BYTES + 1 {"

run_mutant "drop_empty_proof_check" \
  "if proof_bytes.len() == 0 || proof_bytes.len() > MAX_RELEASE_PROOF_BYTES {" \
  "if proof_bytes.len() > MAX_RELEASE_PROOF_BYTES {"

run_mutant "drop_trailing_byte_check" \
  "if off != raw.len() {" \
  "if off > raw.len() {"

echo "VERUS RELAYER WIRE PASS"
