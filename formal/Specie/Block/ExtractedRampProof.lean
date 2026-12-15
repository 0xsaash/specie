import Specie.Gen.ExtractedRamp
import Specie.Gen.AirColumnSymbols

/-!
Proves that an active bridge release occurs only above the aggregation lag, from extracted gates.
The generated module Specie.Gen.ExtractedRamp supplies the ramp-release gate and the
slack-bit booleanity gates. When the release selector SRELW (column 4375) is 1, the gates force
the block height to equal AGG_LAG + 1 plus a non-negative slack made of boolean bits, where
AGG_LAG = 6. This discharges the seam hypothesis
`Specie.Block.BridgeReleaseSeam.nodeRampOk height 6` from the extracted constraints.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace Specie.Extracted.Ramp

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- Booleanity of a selector-gated slack bit: (1*x)*(x-1) = 0 implies 0 <= x <= 1. -/
theorem bit_bound (x : Int) (h : (1 * x) * (x - 1) = 0) : 0 ≤ x ∧ x ≤ 1 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> omega

/-- On an active release the extracted gates force the block height above AGG_LAG = 6. -/
theorem extracted_ramp_height
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hsrel : l c_SRELW = 1)
    (h0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0)
    (h1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (h2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0)
    (h3 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0)
    (h4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0)
    (h6 : ogc6 l n lp np pub_ FIRST LAST TRANS = 0)
    (h7 : ogc7 l n lp np pub_ FIRST LAST TRANS = 0)
    (h8 : ogc8 l n lp np pub_ FIRST LAST TRANS = 0)
    (h9 : ogc9 l n lp np pub_ FIRST LAST TRANS = 0)
    (h10 : ogc10 l n lp np pub_ FIRST LAST TRANS = 0)
    (h11 : ogc11 l n lp np pub_ FIRST LAST TRANS = 0)
    (h12 : ogc12 l n lp np pub_ FIRST LAST TRANS = 0)
    (h13 : ogc13 l n lp np pub_ FIRST LAST TRANS = 0)
    (h14 : ogc14 l n lp np pub_ FIRST LAST TRANS = 0)
    (h15 : ogc15 l n lp np pub_ FIRST LAST TRANS = 0)
    (h16 : ogc16 l n lp np pub_ FIRST LAST TRANS = 0)
    (h17 : ogc17 l n lp np pub_ FIRST LAST TRANS = 0)
    (h18 : ogc18 l n lp np pub_ FIRST LAST TRANS = 0)
    (h19 : ogc19 l n lp np pub_ FIRST LAST TRANS = 0)
    (h20 : ogc20 l n lp np pub_ FIRST LAST TRANS = 0)
    (h21 : ogc21 l n lp np pub_ FIRST LAST TRANS = 0)
    (h22 : ogc22 l n lp np pub_ FIRST LAST TRANS = 0)
    (h23 : ogc23 l n lp np pub_ FIRST LAST TRANS = 0)
    (h24 : ogc24 l n lp np pub_ FIRST LAST TRANS = 0)
    (h25 : ogc25 l n lp np pub_ FIRST LAST TRANS = 0)
    (h26 : ogc26 l n lp np pub_ FIRST LAST TRANS = 0)
    (h27 : ogc27 l n lp np pub_ FIRST LAST TRANS = 0)
    (h28 : ogc28 l n lp np pub_ FIRST LAST TRANS = 0)
    (h29 : ogc29 l n lp np pub_ FIRST LAST TRANS = 0) :
    pub_ 118 + pub_ 119 * 65536 > 6 := by
  simp only [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11, ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23, ogc24, ogc25, ogc26, ogc27, ogc28, ogc29, hsrel] at *
  obtain ⟨hlo0, hhi0⟩ := bit_bound _ h0
  obtain ⟨hlo1, hhi1⟩ := bit_bound _ h1
  obtain ⟨hlo2, hhi2⟩ := bit_bound _ h2
  obtain ⟨hlo3, hhi3⟩ := bit_bound _ h3
  obtain ⟨hlo4, hhi4⟩ := bit_bound _ h4
  obtain ⟨hlo5, hhi5⟩ := bit_bound _ h5
  obtain ⟨hlo6, hhi6⟩ := bit_bound _ h6
  obtain ⟨hlo7, hhi7⟩ := bit_bound _ h7
  obtain ⟨hlo8, hhi8⟩ := bit_bound _ h8
  obtain ⟨hlo9, hhi9⟩ := bit_bound _ h9
  obtain ⟨hlo10, hhi10⟩ := bit_bound _ h10
  obtain ⟨hlo11, hhi11⟩ := bit_bound _ h11
  obtain ⟨hlo12, hhi12⟩ := bit_bound _ h12
  obtain ⟨hlo13, hhi13⟩ := bit_bound _ h13
  obtain ⟨hlo14, hhi14⟩ := bit_bound _ h14
  obtain ⟨hlo15, hhi15⟩ := bit_bound _ h15
  obtain ⟨hlo16, hhi16⟩ := bit_bound _ h16
  obtain ⟨hlo17, hhi17⟩ := bit_bound _ h17
  obtain ⟨hlo18, hhi18⟩ := bit_bound _ h18
  obtain ⟨hlo19, hhi19⟩ := bit_bound _ h19
  obtain ⟨hlo20, hhi20⟩ := bit_bound _ h20
  obtain ⟨hlo21, hhi21⟩ := bit_bound _ h21
  obtain ⟨hlo22, hhi22⟩ := bit_bound _ h22
  obtain ⟨hlo23, hhi23⟩ := bit_bound _ h23
  obtain ⟨hlo24, hhi24⟩ := bit_bound _ h24
  obtain ⟨hlo25, hhi25⟩ := bit_bound _ h25
  obtain ⟨hlo26, hhi26⟩ := bit_bound _ h26
  obtain ⟨hlo27, hhi27⟩ := bit_bound _ h27
  obtain ⟨hlo28, hhi28⟩ := bit_bound _ h28
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  omega

end Specie.Extracted.Ramp
