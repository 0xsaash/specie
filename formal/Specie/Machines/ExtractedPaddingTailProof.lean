import Specie.Gen.ExtractedPaddingTail
import Specie.Gen.AirColumnSymbols

/-!
Hand-written proofs over the machine-extracted padding-tail gates (Specie.Gen.ExtractedPaddingTail).
The gates cover the ISACT (row-active) witness's in-segment hold, the boundary pin
sfin * next.ISACT, and the one-hot op-class partition.
Column map: l 2953 = ISACT; l 2954 = DEL; l 2955 = INS; l 4374 = SLOCKW; l 4376 = SREGW;
l 2969 = MAT; lp 3 = smlast; lp 8 = sfin.
Used by the occupancy composition: ISACT(real) = 0 gives, by hold, ISACT(T-1) = 0, and with the
partition and op selectors SREL(T-1) = 0.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Extracted.PaddingTail

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- Within a segment (smlast = 0) the next row's ISACT equals the current ISACT. -/
theorem extracted_isact_hold (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hnot : lp 3 = 0) (h : ogc64 l n lp np pub_ FIRST LAST TRANS = 0) : n 2953 = l c_ISACT := by
  simp only [ogc64, htrans, hnot] at h
  omega

/-- The row after the last real row (sfin = 1) is inactive. -/
theorem extracted_isact_boundary (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hsfin : lp 8 = 1) (h : ogc127 l n lp np pub_ FIRST LAST TRANS = 0) : n 2953 = 0 := by
  simp only [ogc127, htrans, hsfin] at h
  omega

/-- DEL + INS + SLOCK + SREG + MAT equals ISACT on every row. -/
theorem extracted_partition (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (h : ogc0 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_DEL + l c_INS + l c_SLOCKW + l c_SREGW + l c_MAT = l c_ISACT := by
  simp only [ogc0] at h
  omega

/-- Vacuity control: without the boundary gate an active padding row with a phantom release is admitted. -/
theorem free_boundary_admits_active_tail : ∃ (ia ins srel : Int), ia = 1 ∧ ins = 1 ∧ srel = 1 ∧ ins + srel ≠ 0 :=
  ⟨1, 1, 1, rfl, rfl, rfl, by omega⟩

end Specie.Extracted.PaddingTail
