#!/usr/bin/env bash
# Pins each transcribed `assert_zero` expression to exactly one occurrence in
# prover/validity/src/air/block_tx24.rs, the AIR source the Lean models transcribe.
# A text change to a pinned constraint fails this check and forces review of the Lean model
# (grouping, conservation and floor seams) and a pin update.
# The check does not establish semantic equivalence; line numbers in labels are diagnostic only.
# Also fails if the grouping Lean model stops citing block_tx24.rs, and prints a digest of the pins.
# Exit 0: all pins present and unique; 1: drift; 2: a required source file is missing.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
SRC="prover/validity/src/air/block_tx24.rs"
LEAN="formal/Specie/Block/GroupingGates.lean"
LEAN3="formal/Specie/Block/ConservationSeam.lean"
LEANF="formal/Specie/Block/FloorSeam.lean"

fail=0
[ -f "$SRC" ]   || { echo "MISSING  $SRC (the transcription source)"; exit 2; }
[ -f "$LEAN" ]  || { echo "MISSING  $LEAN (the Lean consumer of these pins)"; exit 2; }
[ -f "$LEAN3" ] || { echo "MISSING  $LEAN3 (the Lean consumer of these pins)"; exit 2; }
[ -f "$LEANF" ] || { echo "MISSING  $LEANF (the FLOOR Lean consumer of these pins)"; exit 2; }

PINS=(
  "prevdel_seed  (:1840 PREVDEL first-row seed)|||when_first_row().assert_zero(prevdel.clone());"
  "prevdel_update(:1842 PREVDEL := sdel at smlast)|||smlast.clone() * (next[PREVDEL].into() - sdel.clone())"
  "prevdel_hold  (:1843 PREVDEL held within seg)|||(one.clone() - smlast.clone()) * (next[PREVDEL].into() - prevdel.clone())"
  "txidx_seed    (:1849 TXIDX first-row seed)|||when_first_row().assert_zero(l(TXIDX));"
  "txidx_update  (:1850 next.TXIDX = TXIDX + next.STXSW)|||smlast.clone() * (next[TXIDX].into() - l(TXIDX) - next[STXSW].into())"
  "txidx_hold    (:1851 TXIDX held within seg)|||(one.clone() - smlast.clone()) * (next[TXIDX].into() - l(TXIDX))"
  "stxsw_pin     (:1863 STXSW = sdel*(1-prevdel) — THE PIN)|||stxs.clone() - sdel.clone() * (one.clone() - prevdel.clone())"
  "stxsw_bool    (:1864 STXSW boolean)|||stxs.clone() * (one.clone() - stxs.clone())"
  "stxsw_isdel   (:1865 tx-start => delete)|||stxs.clone() * (one.clone() - sdel.clone())"
  "stxsw_prev    (prior output or bridge terminator)|||stxs.clone() * anydel.clone() * (one.clone() - l(PREVOUT) - prevbrg)"
  "stxsw_suffix  (subsequent tx in bridge suffix)|||stxs.clone() * anybrg * (one.clone() - l(SLKTX) - l(SRGTX))"
  "econ_qborrow  (signed borrow q = FDLO - 2^6)|||recon(builder, FDLO) - AB::Expr::from(F::new(1u32 << 6))"
  "econ_qpin     (FDLO high bits 7..15 pinned 0 => q in [-64,64))|||builder.assert_zero(stxe.clone() * l(FDLO + kk));"
  "econ_lo       (:2455 IAMT_lo-OSUM_lo-alk_lo-rgf_lo-FEE_LO-SEC_LO = q*2^16)|||l(IAMT) - l(OSUM) - alk_lo - rgf_lo - l(FEE_LO) - l(SEC_LO) - q.clone() * p16.clone()"
  "econ_hi       (:2458 IAMT_hi-OSUM_hi-alk_hi-rgf_hi-FEE_HI-SEC_HI + q = 0)|||l(IAMT + 1) - l(OSUM + 1) - alk_hi - rgf_hi - l(FEE_HI) - l(SEC_HI) + q.clone()"
  "fee_weld      (:2275 surplus == native fee digest, FEED)|||stxe.clone() * l(feo(i)) + (one.clone() - stxe.clone()) * l(FEED + i) - fee_digest(i)"
  "floor_lo      (:2111 INO_lo - FLOOR_lo = d_lo - CB1*2^16)|||l(INO) - flo - d_lo + cb1.clone() * p16.clone()"
  "floor_hi      (:2112 INO_hi - FLOOR_hi - CB1 = d_hi - CB2*2^16)|||l(INO + 1) - fhi - cb1 - d_hi + cb2.clone() * p16.clone()"
  "floor_cb2pin  (:2113 CB2 == 0 final borrow => amount >= FLOOR)|||builder.assert_zero(g_floor * cb2);"
  "canon_amt_lo  (INO[0] 16-bit canonical amount limb — AmountOverflow)|||g_amt.clone() * (l(INO) - ar_lo)"
  "canon_amt_hi  (INO[1] 16-bit canonical amount limb — AmountOverflow)|||g_amt * (l(INO + 1) - ar_hi)"
)

echo "==== Lean span pin: $LEAN + $LEAN3 + $LEANF  <->  $SRC ===="
for entry in "${PINS[@]}"; do
  label="${entry%%|||*}"; expr="${entry##*|||}"
  n=$(grep -F -c -- "$expr" "$SRC")
  if [ "$n" -eq 1 ]; then
    ln=$(grep -F -n -- "$expr" "$SRC" | head -1 | cut -d: -f1)
    printf "  ok       %-46s  block_tx24.rs:%s\n" "$label" "$ln"
  elif [ "$n" -eq 0 ]; then
    printf "  DRIFT    %-46s  expression GONE from %s\n" "$label" "$SRC"; fail=1
  else
    printf "  DRIFT    %-46s  expression appears %s times (expected 1)\n" "$label" "$n"; fail=1
  fi
done

if ! grep -q "block_tx24.rs" "$LEAN"; then
  echo "  DRIFT    Lean model no longer cites block_tx24.rs — pins are orphaned"; fail=1
fi

digest=$(for entry in "${PINS[@]}"; do echo "${entry##*|||}"; done | shasum -a 256 | cut -d' ' -f1)
echo "  digest(pinned exprs) = ${digest:0:16}…"

if [ "$fail" -ne 0 ]; then
  echo "==== FAIL: a transcribed gate drifted. Re-verify the Lean model ($LEAN grouping / $LEAN3 conservation / $LEANF FLOOR) still faithfully models the new constraint, then update ci/lean_span_pin.sh. ===="
  exit 1
fi
echo "==== ok: all $((${#PINS[@]})) transcribed gates present & unique ===="
