
import Specie.Gen.ExtractedConservation
import Specie.Gen.AirColumnSymbols

/-!
Proofs about the value-conservation gates of the block AIR, taken from the extracted constraints.
The gates `consBorrowLo` and `consBorrowHi` are generated from `BlockAir::eval`; these theorems
read them on a transaction-end row. Inputs minus outputs minus fee minus security fee equals a
16-bit borrow term times 2^16 (lo limb), and the negated borrow (hi limb).
A registration transaction (SRGTX = 1) adds the registration fee, 1,050,000, split into the limbs
1424 (lo) and 16 (hi); on a plain transfer (SRGTX = 0) that term vanishes.
Conservation proofs rest on these facts instead of a hand transcription of the circuit.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.Cons

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- The borrow value: the 16 FDLO bits weighted by powers of two, minus 64. -/
def qBorrow (l : Row) : Int :=
  (l c_FDLO + 2 * l c_FDLO_1 + 4 * l c_FDLO_2 + 8 * l c_FDLO_3 + 16 * l c_FDLO_4 + 32 * l c_FDLO_5 + 64 * l c_FDLO_6 + 128 * l c_FDLO_7
    + 256 * l c_FDLO_8 + 512 * l c_FDLO_9 + 1024 * l c_FDLO_10 + 2048 * l c_FDLO_11 + 4096 * l c_FDLO_12 + 8192 * l c_FDLO_13
    + 16384 * l c_FDLO_14 + 32768 * l c_FDLO_15) - 64

/-- Lo limb on a plain tx-end row: in - out - fee - sec equals borrow * 65536. -/
theorem extracted_conservation_lo
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hstxe : l c_STXEW = 1) (hv1 : l c_STXLOCKW = 0) (hv3 : l c_SRGTX = 0)
    (h : consBorrowLo l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_IAMT - l c_OSUM - l c_FEE_LO - l c_SEC_LO = qBorrow l * 65536 := by
  rw [consBorrowLo_eq] at h
  unfold qBorrow
  rw [hstxe, hv1, hv3] at h
  omega

/-- Hi limb on a plain tx-end row: in - out - fee - sec equals minus the borrow. -/
theorem extracted_conservation_hi
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hstxe : l c_STXEW = 1) (hv1 : l c_STXLOCKW = 0) (hv3 : l c_SRGTX = 0)
    (h : consBorrowHi l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_IAMT_1 - l c_OSUM_1 - l c_FEE_HI - l c_SEC_HI = - qBorrow l := by
  rw [consBorrowHi_eq] at h
  unfold qBorrow
  rw [hstxe, hv1, hv3] at h
  omega

/-- Lo limb on a registration tx-end row: as the plain case, plus the 1424 fee limb. -/
theorem extracted_conservation_v3_lo
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hstxe : l c_STXEW = 1) (hv1 : l c_STXLOCKW = 0) (hv3reg : l c_SRGTX = 1)
    (h : consBorrowLo l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_IAMT - l c_OSUM - l c_FEE_LO - l c_SEC_LO = qBorrow l * 65536 + 13392 := by
  rw [consBorrowLo_eq] at h
  unfold qBorrow
  rw [hstxe, hv1, hv3reg] at h
  omega

/-- Hi limb on a registration tx-end row: as the plain case, plus the 16 fee limb. -/
theorem extracted_conservation_v3_hi
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hstxe : l c_STXEW = 1) (hv1 : l c_STXLOCKW = 0) (hv3reg : l c_SRGTX = 1)
    (h : consBorrowHi l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_IAMT_1 - l c_OSUM_1 - l c_FEE_HI - l c_SEC_HI = - qBorrow l + 3 := by
  rw [consBorrowHi_eq] at h
  unfold qBorrow
  rw [hstxe, hv1, hv3reg] at h
  omega

end Specie.Extracted.Cons
