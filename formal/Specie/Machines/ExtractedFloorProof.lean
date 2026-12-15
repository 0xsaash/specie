/-
  Specie — widening the extract-and-prove loop to the FLOOR / dust region. `Specie.Gen.ExtractedFloor.lean` is
  AUTO-GENERATED from `BlockAir::eval`; `floorCompareLo`/`floorCb2Pin` are the amount ≥ FLOOR borrow-compare
  gates the circuit really emits. Here we prove their load-bearing properties DIRECTLY against them — so
  FloorSeam's borrow premise + the `CB2 == 0` pin (whose vacuity control showed dropping it admits sub-FLOOR
  dust) now rest on the extracted constraints. Cols: amount_lo (INO_lo)=0, FLOOR=21000, CDLO=2919..2934,
  CB1=2951, CB2=2952, g_floor = SFLR(2968) ALONE since Q10 (the lock disjunct `slock·sc0` moved to its own
  compare at F_FEE+FLOOR over its own witness — `ExtractedLockFloor`, consumed by `Specie.Machines.TxEconomics.lock_floor_on_row`); 3a:
  moved out of the preprocessed table - was PRE col 9).
-/

import Specie.Gen.ExtractedFloor
import Specie.Gen.AirColumnSymbols

set_option linter.unusedVariables false

namespace Specie.Extracted.Floor

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- The lo range-limb `d_lo` of `amount − FLOOR`: the 16 bits at cols 2919..2934, exactly as extracted. -/
def dLo (l : Row) : Int :=
  l c_CDLO + 2 * l c_CDLO_1 + 4 * l c_CDLO_2 + 8 * l c_CDLO_3 + 16 * l c_CDLO_4 + 32 * l c_CDLO_5 + 64 * l c_CDLO_6 + 128 * l c_CDLO_7
    + 256 * l c_CDLO_8 + 512 * l c_CDLO_9 + 1024 * l c_CDLO_10 + 2048 * l c_CDLO_11 + 4096 * l c_CDLO_12 + 8192 * l c_CDLO_13
    + 16384 * l c_CDLO_14 + 32768 * l c_CDLO_15

/-- **EXTRACTED FLOOR final-borrow pin.** The gate `g_floor·CB2` — GENERATED from `eval` (`floorCb2Pin`) —
    vanishing, with the floor gate active (`g_floor = 1`), forces `CB2 = 0`. This is the load-bearing pin:
    `Specie.Block.FloorSeam.floor_without_cb2_admits_subfloor` showed that dropping it admits `amount < FLOOR` (the
    ★GAP-1 dust hole). Now proved against the extracted constraint. -/
theorem extracted_floor_cb2_zero
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hg : (l c_SFLRW + l c_OCM0 * l c_SLKTX + lp 0 * l c_SRELW) = 1)
    (h : floorCb2Pin l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_CB2 = 0 := by
  rw [floorCb2Pin_eq] at h
  rw [hg] at h
  omega

/-- **EXTRACTED FLOOR lo compare.** The lo compare gate (`floorCompareLo`) vanishing, with the floor gate
    active (the floor selector `SFLRW + OCM0·SLKTX + lp0·SRELW`, which covers a lock-tx commit row
    and a release row as well as a multi-output tx's outputs), forces the borrow identity `amount_lo − FLOOR = d_lo − CB1·2^16` — exactly
    `Specie.Block.FloorSeam.floor_compare_faithful`'s `elo` premise (FLOOR = 21000). With `extracted_floor_cb2_zero` this is
    the extracted-and-proved version of the dust check. -/
theorem extracted_floor_lo
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hg : (l c_SFLRW + l c_OCM0 * l c_SLKTX + lp 0 * l c_SRELW) = 1)
    (h : floorCompareLo l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_INO - 21000 = dLo l - l c_CB1 * 65536 := by
  rw [floorCompareLo_eq] at h
  unfold dLo
  rw [hg] at h
  omega

end Specie.Extracted.Floor
