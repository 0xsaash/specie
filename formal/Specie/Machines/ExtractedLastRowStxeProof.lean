import Specie.Gen.ExtractedLastRowStxe
import Specie.Gen.AirColumnSymbols

/-!
Proof about the last-row STXE gate of the block AIR, taken from the extracted constraints.
The gate pins STXE to 0 on the padded last row (when_last_row * (1 - smlast) * STXE).
Column map: l 2963 is STXEW and lp 3 is smlast. The composition-occupancy proof uses this result
for the padded last row's STXE * vsize term.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Extracted.LastRowStxe

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- On a padding last row (LAST = 1, smlast = 0), STXE is 0. -/
theorem extracted_a54_padding_stxe_zero (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hlast : LAST = 1) (hnot : lp 3 = 0) (h : ogc14 l n lp np pub_ FIRST LAST TRANS = 0) : l c_STXEW = 0 := by
  simp only [ogc14, hlast, hnot] at h
  omega

/-- The exact-fill backstop: on the last row the products STXEW * SLKTX and STXEW * SRGTX
    vanish, so a lock or register transaction cannot end on the trace's final row
    (`block_tx24.rs`, the two `when_last_row` product gates). Hypotheses are the gate
    polynomials as `Sat` instantiates them at the last row; once the rebake re-extracts the
    region, consumers obtain them from `Specie.Composition.lastRowStxeGates`. -/
theorem extracted_last_row_lock_reg_end (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hlast : LAST = 1)
    (hlk : (LAST * ((l c_STXEW) * (l c_SLKTX))) = 0)
    (hrg : (LAST * ((l c_STXEW) * (l c_SRGTX))) = 0) :
    (l c_STXEW) * (l c_SLKTX) = 0 ∧ (l c_STXEW) * (l c_SRGTX) = 0 := by
  subst hlast
  exact ⟨by omega, by omega⟩

end Specie.Extracted.LastRowStxe
