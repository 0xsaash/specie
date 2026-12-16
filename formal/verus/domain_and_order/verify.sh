#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verification runner for signing_domain.rs, network_pins.rs, nullifier_w24.rs, and
# ring_w24.rs:
#   - Byte-exact whole-body bound (5 functions): Network::{fork_schedule, fork_id_at,
#     domain_limbs} (signing_domain.rs) and CoinbaseRing::{slots, slot_of} (ring_w24.rs).
#   - Verified models: Network::from_id, fork_id_at_in, genesis pin table checks,
#     word_lt_12 / low-leaf non-membership, and full 1..=32 maturity window proof.
# Checks enforced file SHA-256 pins, exact whole-body equality, zero trusted directives,
# runs verus --no-cheating, and kills 6 mutants.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
DOM_SRC="$REPO_ROOT/prover/validity/src/signing_domain.rs"
PIN_SRC="$REPO_ROOT/prover/fold/specie-fold/src/network_pins.rs"
NF_SRC="$REPO_ROOT/prover/validity/src/nullifier_w24.rs"
RING_SRC="$REPO_ROOT/prover/validity/src/ring_w24.rs"
VERUS_SRC="$SCRIPT_DIR/domain_and_order_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check (SHA-256 + 5 exact function bodies) =="
python3 - "$DOM_SRC" "$PIN_SRC" "$NF_SRC" "$RING_SRC" "$VERUS_SRC" <<'PY'
import hashlib, re, sys, textwrap, pathlib

dom = pathlib.Path(sys.argv[1]).read_text()
pin = pathlib.Path(sys.argv[2]).read_text()
nf = pathlib.Path(sys.argv[3]).read_text()
ring = pathlib.Path(sys.argv[4]).read_text()
verus = pathlib.Path(sys.argv[5]).read_text()

EXPECTED_SHAS = [
    ("signing_domain.rs", dom,  "ff2fbef3c93e561e1df1f5fb9716b64e2700c291c6898c64f6cbb79082c27059"),
    ("network_pins.rs",   pin,  "96d3536106b073ac6df1d2a8eccc4179364e9c317afe9ea55a2229c5e219d403"),
    ("nullifier_w24.rs",  nf,   "eb2946e4729eba33af3401020db212bfbba1bc83df26a723662709e085f5e735"),
    ("ring_w24.rs",       ring, "d2bd4eecbde9adc882d6140349f61950e755696e1074ced81d96c1134c26e82a"),
]
for name, text, expected in EXPECTED_SHAS:
    actual = hashlib.sha256(text.encode()).hexdigest()
    if actual != expected:
        raise SystemExit(f"ERROR: {name} SHA-256 drifted: got {actual}, expected {expected}")
    print(f"  source: {name:18s} sha256={actual} (PINNED OK)")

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
    (dom, "fork_schedule"),
    (dom, "fork_id_at"),
    (dom, "domain_limbs"),
    (ring, "slots"),
    (ring, "slot_of"),
]
for src_text, fn_name in EXACT_FNS:
    pb = extract_fn_body(src_text, fn_name)
    vb = extract_fn_body(verus, fn_name)
    if pb != vb:
        raise SystemExit(f"ERROR: {fn_name} body mismatch!\n--- PROD ---\n{pb}\n--- VERUS ---\n{vb}")
print(f"  exact byte-bound bodies ({len(EXACT_FNS)} fns): all matched verbatim")

for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[5]}")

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

run_mutant "break_network_from_id" \
  "3u32 => Some(Network::Regtest)," \
  "3u32 => Some(Network::Testnet),"

run_mutant "off_by_one_fork_activation" \
  "if h <= height {" \
  "if h < height {"

run_mutant "drop_duplicate_genesis_pin_check" \
  "if hash32_eq(h1, h2) {" \
  "if false && hash32_eq(h1, h2) {"

run_mutant "drop_missing_network_check" \
  "seen_main && seen_test && seen_reg" \
  "seen_main && seen_test"

run_mutant "flip_word_lt_12_order" \
  "return a[i] < b[i];" \
  "return a[i] > b[i];"

run_mutant "corrupt_ring_slot_modulo" \
  "{ (height % self.slots() as u64) as usize }" \
  "{ (height % (self.slots() - 1) as u64) as usize }"

echo "VERUS DOMAIN AND ORDER PASS"
