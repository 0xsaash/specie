#!/usr/bin/env bash
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# CBMC verification runner for Specie's C++ pure consensus math:
#   - node/consensus/ledger.hpp (15 pure-math functions extracted verbatim at runtime)
#   - node/consensus/signing_domain.hpp (included directly unmodified)
#   - node/src/chainstate/pow.cpp (ASERT exponent split + cubic factor extracted verbatim)
#   - node/src/bitcoin_shell/arith_uint256.cpp (SetCompact extracted verbatim)
#
# Enforces stored SHA-256 pins on all 4 production C++ files, runs CBMC with full UB/overflow
# instrumentation, and executes 6 negative mutation controls against the extracted C++ bodies.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd -P)"

CBMC_BIN="${CBMC:-$(command -v cbmc || true)}"
if [ -z "$CBMC_BIN" ] || [ ! -x "$CBMC_BIN" ]; then
  echo "ERROR: cbmc binary not found. Set CBMC=/path/to/cbmc." >&2
  exit 2
fi
SAT_SOLVER="${CBMC_SAT_SOLVER:-$(command -v kissat || true)}"
if [ -z "$SAT_SOLVER" ] && [ -x "$(dirname "$CBMC_BIN")/kissat" ]; then
  SAT_SOLVER="$(dirname "$CBMC_BIN")/kissat"
fi

WORK="$(mktemp -d "${TMPDIR:-/tmp}/specie-cbmc.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

echo "== 1. Mechanical SHA-256 pins & verbatim C++ extraction =="
python3 - "$REPO_ROOT" "$WORK" <<'PY'
import hashlib, pathlib, sys

root = pathlib.Path(sys.argv[1])
work = pathlib.Path(sys.argv[2])

expected_shas = {
    "node/consensus/ledger.hpp":
        "3c170953615adc80f4742370dccb60303815eb9cb084e80b7c14ab5b36de59ba",
    "node/consensus/signing_domain.hpp":
        "7496782a7aa8bb1301c34185d4014e91348b9cf127bbdcb34ade34cb4f8ab635",
    "node/src/chainstate/pow.cpp":
        "a8808446d113c9ac735521183461c9c640ae3184844eec2682d5a417440605ff",
    "node/src/bitcoin_shell/arith_uint256.cpp":
        "ac7801fb4a7f8f8aecd60c4097ecde761bb7a9af694d9581d92ca951fb7cc579",
}

texts = {}
for rel, want in expected_shas.items():
    txt = (root / rel).read_text()
    got = hashlib.sha256(txt.encode()).hexdigest()
    if got != want:
        raise SystemExit(f"ERROR: {rel} SHA-256 drifted: got {got}, expected {want}")
    print(f"  source: {rel:42s} sha256={got} (PINNED OK)")
    texts[rel] = txt

# 1. Extract the contiguous STL-free consensus math block verbatim from ledger.hpp.
ledger = texts["node/consensus/ledger.hpp"]
start_tok = "static const uint64_t F_FEE = 2;"
end_tok = "  return (uint64_t)((unsigned __int128)b * vsz / VSIZE_REF);\n}"
i0 = ledger.index(start_tok)
i1 = ledger.index(end_tok, i0) + len(end_tok)
ledger_slice = ledger[i0:i1]
# CBMC's C++ parser does not support range-based for on C arrays; check the exact production line
# and desugar only that loop header into an identical indexed loop.
range_for_orig = "  for (uint64_t c : SIG_CLASSES)\n    if (c >= load)\n      return c;"
range_for_desug = (
    "  for (size_t _i = 0; _i < 3; ++_i) {\n"
    "    uint64_t c = SIG_CLASSES[_i];\n"
    "    if (c >= load)\n"
    "      return c;\n"
    "  }"
)
if range_for_orig not in ledger_slice:
    raise SystemExit("ERROR: missing range-for anchor in block_capacity_class")
ledger_slice = ledger_slice.replace(range_for_orig, range_for_desug, 1)
# CBMC checks dependent file-scope `static const` initializers in unspecified order inside
# `__CPROVER_initialize()`. Evaluate each scalar constant expression in Python (verifying the
# exact production expression from the pinned file) and emit its exact `uint64_t` literal.
import re
env = {"A_MAX": (1 << 32) - 1}
def eval_const(m):
    name, expr = m.group(1), m.group(2).strip()
    py_expr = expr.replace("ull", "").replace("ULL", "").replace("/", "//")
    val = eval(py_expr, {"__builtins__": {}}, env)
    env[name] = val
    return f"static const uint64_t {name} = {val}ull;"

ledger_slice = re.sub(
    r"^static const uint64_t (\w+) = ([^;]+);",
    eval_const,
    ledger_slice,
    flags=re.M,
)
(work / "extracted_ledger_math.hpp").write_text(
    "#pragma once\n"
    "#include <cstddef>\n"
    "#include <cstdint>\n"
    "namespace specie_core {\n"
    "static const uint64_t A_MAX = 4294967295ull;\n"
    + ledger_slice
    + "\n}\n"
)

# 2. Extract verbatim ASERT exponent split + cubic factor from pow.cpp, and SetCompact from
#    arith_uint256.cpp + GetTargetFromBits check from pow.cpp.
pow_cpp = texts["node/src/chainstate/pow.cpp"]
split_anchor = (
    "  int64_t shifts = exponent >> 16;\n"
    "  const auto frac = uint16_t(exponent);\n"
)
cubic_anchor = (
    "  const uint32_t factor =\n"
    "      65536 +\n"
    "      ((+195766423245049ull * frac + 971821376ull * frac * frac"
    " + 5127ull * frac * frac * frac + (1ull << 47)) >> 48);\n"
)
get_target_anchor = (
    "  if (fNegative || fOverflow || target == 0) {\n"
    "    return arith_uint256(0);\n"
    "  }\n"
)
for label, tok in [
    ("pow.cpp exponent split", split_anchor),
    ("pow.cpp cubic factor", cubic_anchor),
    ("pow.cpp GetTargetFromBits guard", get_target_anchor),
]:
    if tok not in pow_cpp:
        raise SystemExit(f"ERROR: missing {label} in node/src/chainstate/pow.cpp")

arith = texts["node/src/bitcoin_shell/arith_uint256.cpp"]
sc_start = "arith_uint256& arith_uint256::SetCompact(uint32_t nCompact, bool* pfNegative, bool* pfOverflow)\n{"
sc_end = "    return *this;\n}"
s0 = arith.index(sc_start)
s1 = arith.index(sc_end, s0) + len(sc_end)
sc_body = arith[s0 + len(sc_start) - 1 : s1]

# Build a minimal 256-bit wrapper whose shift/assign operators match base_uint<256> bit-for-bit,
# hosting the verbatim SetCompact body plus verbatim pow.cpp exponent/cubic expressions.
(work / "extracted_asert_nbits.hpp").write_text(
    "#pragma once\n"
    "#include <cstdint>\n"
    "struct CbmcU256 {\n"
    "  uint32_t pn[8];\n"
    "  CbmcU256() { for (int i = 0; i < 8; ++i) pn[i] = 0; }\n"
    "  CbmcU256(const CbmcU256& o) { for (int i = 0; i < 8; ++i) pn[i] = o.pn[i]; }\n"
    "  CbmcU256& operator=(const CbmcU256& o) {\n"
    "    for (int i = 0; i < 8; ++i) pn[i] = o.pn[i];\n"
    "    return *this;\n"
    "  }\n"
    "  CbmcU256& operator=(uint64_t b) {\n"
    "    pn[0] = (uint32_t)b; pn[1] = (uint32_t)(b >> 32);\n"
    "    for (int i = 2; i < 8; ++i) pn[i] = 0;\n"
    "    return *this;\n"
    "  }\n"
    "  CbmcU256& operator<<=(unsigned int shift) {\n"
    "    CbmcU256 a(*this);\n"
    "    for (int i = 0; i < 8; ++i) pn[i] = 0;\n"
    "    int k = (int)(shift / 32u);\n"
    "    shift = shift % 32u;\n"
    "    for (int i = 0; i < 8; ++i) {\n"
    "      if (i + k + 1 < 8 && shift != 0) pn[i + k + 1] |= (a.pn[i] >> (32u - shift));\n"
    "      if (i + k < 8) pn[i + k] |= (a.pn[i] << shift);\n"
    "    }\n"
    "    return *this;\n"
    "  }\n"
    "  bool is_zero() const {\n"
    "    for (int i = 0; i < 8; ++i) if (pn[i] != 0) return false;\n"
    "    return true;\n"
    "  }\n"
    "  void to_be32(uint8_t out[32]) const {\n"
    "    for (int i = 0; i < 8; ++i) {\n"
    "      uint32_t w = pn[7 - i];\n"
    "      out[4 * i + 0] = (uint8_t)((w >> 24) & 0xffu);\n"
    "      out[4 * i + 1] = (uint8_t)((w >> 16) & 0xffu);\n"
    "      out[4 * i + 2] = (uint8_t)((w >> 8) & 0xffu);\n"
    "      out[4 * i + 3] = (uint8_t)(w & 0xffu);\n"
    "    }\n"
    "  }\n"
    "  CbmcU256& SetCompact(uint32_t nCompact, bool* pfNegative, bool* pfOverflow)\n"
    + sc_body
    + "\n};\n"
    "inline void cpp_asert_exponent_split(int64_t exponent, int64_t& out_shifts, uint16_t& out_frac) {\n"
    + split_anchor.replace("const auto frac = uint16_t(exponent);", "const uint16_t frac = (uint16_t)exponent;")
    + "  out_shifts = shifts;\n"
    "  out_frac = frac;\n"
    "}\n"
    "inline uint32_t cpp_asert_cubic_factor(uint16_t frac) {\n"
    + cubic_anchor
    + "  return factor;\n"
    "}\n"
    "inline bool cpp_get_target_from_bits_be(uint32_t nBits, uint8_t out[32]) {\n"
    "  CbmcU256 target;\n"
    "  bool fNegative = false, fOverflow = false;\n"
    "  target.SetCompact(nBits, &fNegative, &fOverflow);\n"
    "  if (fNegative || fOverflow || target.is_zero()) return false;\n"
    "  target.to_be32(out);\n"
    "  return true;\n"
    "}\n"
)
print("  verbatim C++ extractions: ledger.hpp (15 fns), pow.cpp (ASERT), arith_uint256.cpp (SetCompact)")
PY

CBMC_FLAGS=(
  --cpp11
  -I"$REPO_ROOT"
  -I"$WORK"
  --bounds-check
  --pointer-check
  --signed-overflow-check
  --unsigned-overflow-check
  --div-by-zero-check
  --undefined-shift-check
  --stop-on-fail
)
if [ -n "$SAT_SOLVER" ] && [ -x "$SAT_SOLVER" ]; then
  CBMC_FLAGS+=(--external-sat-solver "$SAT_SOLVER")
fi

run_proof() {
  local file="$1"
  local fn="$2"
  echo "--- CBMC proof: $fn ($(basename "$file")) ---"
  "$CBMC_BIN" "${CBMC_FLAGS[@]}" --function "$fn" "$SCRIPT_DIR/$file"
}

echo "== 2. CBMC full-domain verification (9 proofs) =="
run_proof cbmc_ledger_econ.cpp proof_base_fee_next
run_proof cbmc_ledger_econ.cpp proof_emission
run_proof cbmc_ledger_econ.cpp proof_fees_and_release_net
run_proof cbmc_ledger_econ.cpp proof_vsize_load_capacity
run_proof cbmc_ledger_econ.cpp proof_realized_fee
run_proof cbmc_signing_domain.cpp proof_signing_domain
run_proof cbmc_asert_nbits.cpp proof_asert_exponent_split
run_proof cbmc_asert_nbits.cpp proof_asert_cubic_factor
run_proof cbmc_asert_nbits.cpp proof_setcompact_nbits_rule

echo "== 3. Negative mutation controls (6 mutants against extracted C++, each must fail) =="
run_mutant() {
  local label="$1"
  local hdr="$2"
  local harness="$3"
  local fn="$4"
  local old="$5"
  local new="$6"
  local mdir="$WORK/mut_$label"
  mkdir -p "$mdir"
  cp "$WORK"/*.hpp "$mdir/"
  python3 - "$mdir/$hdr" "$old" "$new" <<'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
src = p.read_text()
old, new = sys.argv[2], sys.argv[3]
if src.count(old) != 1:
    raise SystemExit(f"ERROR: mutant target did not match uniquely ({src.count(old)} hits): {old!r}")
p.write_text(src.replace(old, new, 1))
PY
  local mut_flags=(
    --cpp11
    -I"$mdir"
    -I"$REPO_ROOT"
    --bounds-check
    --pointer-check
    --signed-overflow-check
    --unsigned-overflow-check
    --div-by-zero-check
    --undefined-shift-check
    --stop-on-fail
  )
  if [ -n "$SAT_SOLVER" ] && [ -x "$SAT_SOLVER" ]; then
    mut_flags+=(--external-sat-solver "$SAT_SOLVER")
  fi
  if "$CBMC_BIN" "${mut_flags[@]}" \
      --function "$fn" "$SCRIPT_DIR/$harness" >/dev/null 2>&1; then
    echo "ERROR: mutant '$label' unexpectedly PASSED CBMC!" >&2
    exit 1
  fi
  echo "  KILLED: $label"
}

run_mutant "base_fee_drop_min_step" extracted_ledger_math.hpp cbmc_ledger_econ.cpp proof_base_fee_next \
  "unsigned __int128 delta = bb * (used - tau) / (tau * d);
    if (delta < 1)
      delta = 1;" \
  "unsigned __int128 delta = bb * (used - tau) / (tau * d);
    if (delta < 1)
      delta = 0;"

run_mutant "base_fee_drop_floor_clamp" extracted_ledger_math.hpp cbmc_ledger_econ.cpp proof_base_fee_next \
  "  if (next < F_FEE)
    next = F_FEE;" \
  "  if (next < 1)
    next = 1;"

run_mutant "emission_drop_shift_guard" extracted_ledger_math.hpp cbmc_ledger_econ.cpp proof_emission \
  "return era >= 64 ? 0 : (EMISSION_INITIAL >> era);" \
  "return (EMISSION_INITIAL >> era);"

run_mutant "release_fee_off_by_one_bps" extracted_ledger_math.hpp cbmc_ledger_econ.cpp proof_fees_and_release_net \
  "return 2 * sec_fee_bps(height);" \
  "return 2 * sec_fee_bps(height) + 1;"

run_mutant "asert_cubic_drop_rounding_bias" extracted_asert_nbits.hpp cbmc_asert_nbits.cpp proof_asert_cubic_factor \
  "+ (1ull << 47)) >> 48);" \
  "+ 0ull) >> 48);"

run_mutant "setcompact_drop_negative_check" extracted_asert_nbits.hpp cbmc_asert_nbits.cpp proof_setcompact_nbits_rule \
  "*pfNegative = nWord != 0 && (nCompact & 0x00800000) != 0;" \
  "*pfNegative = false;"

echo "CBMC C++ CONSENSUS PASS"
