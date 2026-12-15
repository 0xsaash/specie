import Specie.Gen.ExtractedOpSelectors
import Specie.Gen.AirColumnSymbols

/-!
Hand-written proofs over the machine-extracted op-selector gates (Specie.Gen.ExtractedOpSelectors).
The gates make the op-class selectors boolean and force srel * (1 - sins) = 0.
Column map: l 2954 = DEL; l 2955 = INS; l 2969 = MAT; l 4374 = SLOCKW; l 4375 = SRELW;
l 4376 = SREGW.
Used by the occupancy composition on a padding last row, to show no release is counted there.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Extracted.OpSelectors

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- A value x with x * (x - 1) = 0 lies in {0, 1}. -/
theorem bit_bound (x : Int) (h : x * (x - 1) = 0) : 0 ≤ x ∧ x ≤ 1 := by
  rcases Int.mul_eq_zero.mp h with h0 | h1 <;> omega

/-- On an inactive row (ISACT = 0) no op is selected, so INS = 0 and SREL = 0. -/
theorem extracted_inactive_row_no_release (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hpart : l c_DEL + l c_INS + l c_SLOCKW + l c_SREGW + l c_MAT = l c_ISACT) (hia : l c_ISACT = 0)
    (h1 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0) (h2 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0)
    (h7 : ogc8 l n lp np pub_ FIRST LAST TRANS = 0) (h9 : ogc10 l n lp np pub_ FIRST LAST TRANS = 0)
    (h13 : ogc14 l n lp np pub_ FIRST LAST TRANS = 0) (h10 : ogc11 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_INS = 0 ∧ l c_SRELW = 0 := by
  simp only [ogc2, ogc3, ogc8, ogc10, ogc14, ogc11] at h1 h2 h7 h9 h13 h10
  have b1 := bit_bound _ h1
  have b2 := bit_bound _ h2
  have b7 := bit_bound _ h7
  have b9 := bit_bound _ h9
  have b13 := bit_bound _ h13
  have hins : l c_INS = 0 := by omega
  refine ⟨hins, ?_⟩
  rw [hins] at h10
  simp only [Int.sub_zero, Int.mul_one] at h10
  exact h10

end Specie.Extracted.OpSelectors
