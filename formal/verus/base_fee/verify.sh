#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Isolated Verus pilot runner for prover/validity/src/state_machine.rs::base_fee_next.
# 1. Mechanically verifies that the constants and executable function body in
#    base_fee_next_verus.rs match prover/validity/src/state_machine.rs byte-for-byte.
# 2. Runs Verus with --no-cheating (forbidding assume/admit/external_body/assume_specification).
# 3. Runs five negative mutation controls on temporary copies and requires each to fail.
# 4. Optionally runs the normal production-toolchain unit tests (`--with-prod-build`).
#
# Usage:
#   VERUS=/path/to/verus bash formal/verus/base_fee/verify.sh [--with-prod-build]

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
PROD_SRC="$REPO_ROOT/prover/validity/src/state_machine.rs"
VERUS_SRC="$SCRIPT_DIR/base_fee_next_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"
WITH_PROD_BUILD=0

for arg in "$@"; do
  case "$arg" in
    --with-prod-build) WITH_PROD_BUILD=1 ;;
    *) echo "usage: $0 [--with-prod-build]" >&2; exit 2 ;;
  esac
done

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check =="
python3 - "$PROD_SRC" "$VERUS_SRC" <<'PY'
import hashlib, re, sys, pathlib

prod_path = pathlib.Path(sys.argv[1])
verus_path = pathlib.Path(sys.argv[2])
prod = prod_path.read_text()
verus = verus_path.read_text()

def extract_fn_body(text: str, name: str) -> str:
    m = re.search(rf"pub fn {re.escape(name)}\b", text)
    if not m:
        raise SystemExit(f"ERROR: could not locate pub fn {name}")
    i = text.index("{", m.end())
    depth = 0
    for j in range(i, len(text)):
        if text[j] == "{":
            depth += 1
        elif text[j] == "}":
            depth -= 1
            if depth == 0:
                return text[i:j + 1]
    raise SystemExit(f"ERROR: unbalanced braces for {name}")

prod_body = extract_fn_body(prod, "base_fee_next")
verus_body = extract_fn_body(verus, "base_fee_next")
if prod_body != verus_body:
    raise SystemExit("ERROR: base_fee_next executable body drifted from prover/validity/src/state_machine.rs")

# Check pinned constants in production source against Verus constants.
expected_prod_consts = {
    "F_FEE": "pub const F_FEE: u64 = 2;",
    "SIG_CLASSES": "pub const SIG_CLASSES: [u64; 3] = [128, 256, 512];",
    "TOP_SIG_CLASS": "pub const TOP_SIG_CLASS: u64 = SIG_CLASSES[SIG_CLASSES.len() - 1];",
    "MAX_PAYLOAD": "pub const MAX_PAYLOAD: u64 = 33_488_896;",
    "TARGET_PAYLOAD": "pub const TARGET_PAYLOAD: u64 = MAX_PAYLOAD / 2;",
    "BASE_FEE_MAX_CHANGE_DENOM": "pub const BASE_FEE_MAX_CHANGE_DENOM: u64 = 8;",
    "BASE_FEE_GENESIS": "pub const BASE_FEE_GENESIS: u64 = F_FEE;",
    "BASE_FEE_MAX": "pub const BASE_FEE_MAX: u64 = (1 << 32) - 1;",
    "TARGET_LOAD": "pub const TARGET_LOAD: u64 = TOP_SIG_CLASS / 2;",
}
for k, line in expected_prod_consts.items():
    if line not in prod:
        raise SystemExit(f"ERROR: production constant {k} changed in {prod_path}")

expected_verus_consts = [
    "pub const F_FEE: u64 = 2;",
    "pub const MAX_PAYLOAD: u64 = 33_488_896;",
    "pub const TARGET_PAYLOAD: u64 = MAX_PAYLOAD / 2;",
    "pub const BASE_FEE_MAX_CHANGE_DENOM: u64 = 8;",
    "pub const BASE_FEE_GENESIS: u64 = F_FEE;",
    "pub const BASE_FEE_MAX: u64 = 4_294_967_295;",
    "pub const TOP_SIG_CLASS: u64 = 512;",
    "pub const TARGET_LOAD: u64 = TOP_SIG_CLASS / 2;",
]
for line in expected_verus_consts:
    if line not in verus:
        raise SystemExit(f"ERROR: Verus constant line missing: {line}")

# Audit Verus source for zero trusted escapes.
for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' found in {verus_path}")

prod_sha = hashlib.sha256(prod.encode()).hexdigest()
body_sha = hashlib.sha256(prod_body.encode()).hexdigest()
print(f"  source: {prod_path.name} sha256={prod_sha}")
print(f"  base_fee_next body: exact byte match, sha256={body_sha}")
print("  constants: all 9 production constants bound and verified")
print("  trusted directives: 0 found")
PY

echo "== 2. Verus verification (--no-cheating --time) =="
"$VERUS_BIN" --no-cheating --time "$VERUS_SRC"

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
  if "$VERUS_BIN" --no-cheating "$mut_file" >/dev/null 2>&1; then
    echo "ERROR: mutant '$label' unexpectedly PASSED verification!" >&2
    exit 1
  fi
  echo "  KILLED: $label"
}

run_mutant "drop_min_step_up" \
  "let delta = (bb * (used - tau) / (tau * d)).max(1);" \
  "let delta = bb * (used - tau) / (tau * d);"

run_mutant "drop_min_step_down" \
  "let delta = (bb * (tau - used) / (tau * d)).max(1);" \
  "let delta = bb * (tau - used) / (tau * d);"

run_mutant "ceil_instead_of_floor" \
  "let delta = (bb * (used - tau) / (tau * d)).max(1);" \
  "let delta = ((bb * (used - tau) + tau * d - 1) / (tau * d)).max(1);"

run_mutant "invert_selector" \
  ">= (load as u128) * (TARGET_PAYLOAD as u128)" \
  "<= (load as u128) * (TARGET_PAYLOAD as u128)"

run_mutant "weaken_floor_clamp" \
  "next.clamp(F_FEE, BASE_FEE_MAX)" \
  "next.clamp(1, BASE_FEE_MAX)"

run_mutant "weaken_ceiling_clamp" \
  "next.clamp(F_FEE, BASE_FEE_MAX)" \
  "next.clamp(F_FEE, BASE_FEE_MAX - 1)"

if [[ "$WITH_PROD_BUILD" -eq 1 ]]; then
  echo "== 4. Production-toolchain build and state_machine unit tests =="
  (cd "$REPO_ROOT" && cargo test --manifest-path prover/validity/Cargo.toml --lib state_machine)
fi

echo "VERUS PILOT PASS"
