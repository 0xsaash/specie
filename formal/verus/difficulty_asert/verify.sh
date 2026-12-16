#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# Verus verification runner for prover/validity/src/difficulty.rs:
#   - Byte-exact whole-body bound (self-contained): cubic_factor.
#   - Bound body over modeled helpers: asert_target (verbatim body calling modeled U256/U512 loops).
#   - Verified models: U256 / U512 limb-loop primitives.
# Checks enforced file SHA-256 pin, exact whole-body equality, zero trusted directives,
# runs verus --no-cheating, and kills 6 mutants.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
DIFF_SRC="$REPO_ROOT/prover/validity/src/difficulty.rs"
VERUS_SRC="$SCRIPT_DIR/difficulty_asert_verus.rs"
VERUS_BIN="${VERUS:-$(command -v verus || true)}"

if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found. Set VERUS=/path/to/verus." >&2
  exit 2
fi

echo "== 1. Mechanical source binding check (SHA-256 + exact cubic_factor & asert_target bodies) =="
python3 - "$DIFF_SRC" "$VERUS_SRC" <<'PY'
import hashlib, re, sys, textwrap, pathlib

diff = pathlib.Path(sys.argv[1]).read_text()
verus = pathlib.Path(sys.argv[2]).read_text()

expected_sha = "a8490974b867810b5c6bc453ecb66d605677585f2e538f4deb5c395b3aabe1bf"
actual_sha = hashlib.sha256(diff.encode()).hexdigest()
if actual_sha != expected_sha:
    raise SystemExit(f"ERROR: difficulty.rs SHA-256 drifted: got {actual_sha}, expected {expected_sha}")
print(f"  source: difficulty.rs sha256={actual_sha} (PINNED OK)")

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

for fn_name in ("cubic_factor", "asert_target"):
    pb = extract_fn_body(diff, fn_name)
    vb = extract_fn_body(verus, fn_name)
    if pb != vb:
        raise SystemExit(f"ERROR: {fn_name} body mismatch!\n--- PROD ---\n{pb}\n--- VERUS ---\n{vb}")
print("  exact byte-bound bodies (cubic_factor, asert_target): matched verbatim")

for forbidden in ("assume(", "admit(", "external_body", "assume_specification", "external_fn_specification"):
    if forbidden in verus:
        raise SystemExit(f"ERROR: forbidden trusted directive '{forbidden}' in {sys.argv[2]}")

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

run_mutant "drop_zero_target_floor" \
  "            if t.is_zero() {
                t = U256::ONE;" \
  "            if false && t.is_zero() {
                t = U256::ONE;"

run_mutant "drop_u512_max_clamp" \
  "            if t512.gt(&max512) {
                t512 = max512;
            }
            let mut t = t512.narrow();
            if t.is_zero() {
                t = U256::ONE;
            } else if t.gt(&max256) {
                t = max256;
            }" \
  "            if false && t512.gt(&max512) {
                t512 = max512;
            }
            let mut t = t512.narrow();
            if t.is_zero() {
                t = U256::ONE;
            } else if false && t.gt(&max256) {
                t = max256;
            }"

run_mutant "corrupt_cubic_base" \
  "65536 + ((195_766_423_245_049u64 * frac" \
  "65535 + ((195_766_423_245_049u64 * frac"

run_mutant "drop_u512_shift_clamp" \
  "    pub fn shl(&self, shift_in: u32) -> (out: U512) {
        let shift: u32 = if shift_in > 512 { 512 } else { shift_in };" \
  "    pub fn shl(&self, shift_in: u32) -> (out: U512) {
        let shift: u32 = shift_in;"

run_mutant "flip_u256_gt_cmp" \
  "assert(u256_gt_from(*self, *other, rem as int) <==> (self.pn[i as int] > other.pn[i as int]));
                return self.pn[i] > other.pn[i];" \
  "assert(u256_gt_from(*self, *other, rem as int) <==> (self.pn[i as int] > other.pn[i as int]));
                return self.pn[i] < other.pn[i];"

run_mutant "corrupt_be_byte_order" \
  "        while limb < WIDTH
            invariant
                0 <= limb <= WIDTH,
                forall|j: int| 0 <= j < limb ==> pn[j] == #[trigger] be_limb_at(*b, j),
            decreases WIDTH - limb,
        {
            let base = (WIDTH - 1 - limb) * 4;" \
  "        while limb < WIDTH
            invariant
                0 <= limb <= WIDTH,
                forall|j: int| 0 <= j < limb ==> pn[j] == #[trigger] be_limb_at(*b, j),
            decreases WIDTH - limb,
        {
            let base = limb * 4;"

echo "VERUS DIFFICULTY ASERT PASS"
