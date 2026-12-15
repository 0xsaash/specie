/-
  Specie — widening the extract-and-prove loop to the FEE-CEILING region. `Specie.Gen.ExtractedFeeCeiling.lean` is
  AUTO-GENERATED from `BlockAir::eval`; `feeCeilCompareLo`/`feeCeilCb2Pin` are the `realized + security ≤ fee_max`
  (`FMAX ≥ FEE + SEC`) borrow-compare gates the circuit really emits. Proving their load-bearing properties directly
  against them moves the fee-ceiling to tier-1. This is the check the wrap-VK DoS disabled by freeing STXSW (which un-gated the
  FMAX reset); with STXSW derived it is enforced, and now extracted-and-proved. Columns (read from the extracted
  gate): FMAX_lo=3960, FSUM_LO=5943, FDB (d_lo bits)=4026..4041, FCB1=4058, FCB2=4059. Q4 repointed the
  subtrahend from FEE_LO to the CANONICAL FEE + SEC sum, so the compare below is over FSUM, not FEE. The gate guard is now
  just STXEW(2963): the (1 - STX2) factor was dropped, so the ceiling binds on EVERY tx-end row (v1 AND v2
  bridge), not only v1 - a strengthening, so the extracted theorems below no longer take a v1 hypothesis.
-/

import Specie.Gen.ExtractedFeeCeiling
import Specie.Gen.AirColumnSymbols

set_option linter.unusedVariables false

namespace Specie.Extracted.FeeCeil

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- The lo range-limb `d_lo` of `FMAX − FSUM`: the 16 bits at cols 4026..4041, exactly as extracted. -/
def dFee (l : Row) : Int :=
  l c_FDB + 2 * l c_FDB_1 + 4 * l c_FDB_2 + 8 * l c_FDB_3 + 16 * l c_FDB_4 + 32 * l c_FDB_5 + 64 * l c_FDB_6 + 128 * l c_FDB_7
    + 256 * l c_FDB_8 + 512 * l c_FDB_9 + 1024 * l c_FDB_10 + 2048 * l c_FDB_11 + 4096 * l c_FDB_12 + 8192 * l c_FDB_13
    + 16384 * l c_FDB_14 + 32768 * l c_FDB_15

/-- **EXTRACTED FEE-CEILING pin.** The gate `gstxe·FCB2` — GENERATED from `eval` (`feeCeilCb2Pin`) — vanishing
    on a v1 tx-end row (`STXEW = 1`, `STX2 = 0`, so `gstxe = 1`) forces `FCB2 = 0`. `FCB2 == 0 ⇔ FMAX ≥ FEE + SEC ⇔
    realized + security ≤ fee_max` — THE ceiling. Now proved against the extracted constraint (the check the wrap-VK DoS had
    disabled). -/
theorem extracted_fee_ceiling_cb2_zero
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hstxe : l c_STXEW = 1)
    (h : feeCeilCb2Pin l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_FCB2 = 0 := by
  unfold feeCeilCb2Pin ogc4 at h
  rw [hstxe] at h
  omega

/-- **EXTRACTED FEE-CEILING lo compare.** The lo compare gate vanishing (gstxe = 1) forces the borrow identity
    `FMAX_lo − FSUM_lo = d_lo − FCB1·2^16`. With `extracted_fee_ceiling_cb2_zero` (FCB2 = 0), this is the
    2-limb `FMAX ≥ FEE + SEC` proof from the eval-extracted gates. -/
theorem extracted_fee_ceiling_lo
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hstxe : l c_STXEW = 1)
    (h : feeCeilCompareLo l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_FMAX - l c_FSUM_LO = dFee l - l c_FCB1 * 65536 := by
  unfold feeCeilCompareLo ogc3 at h
  unfold dFee
  rw [hstxe] at h
  omega

end Specie.Extracted.FeeCeil
