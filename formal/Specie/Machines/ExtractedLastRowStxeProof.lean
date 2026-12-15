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

end Specie.Extracted.LastRowStxe
