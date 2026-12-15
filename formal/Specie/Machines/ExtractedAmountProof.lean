import Specie.Gen.ExtractedAmount
import Specie.Gen.AirColumnSymbols
import Specie.Machines.LemmasCore

/-!
Hand-written proof that both amount limbs are canonical (below 2^16).
The two extracted welds (gc0, gc1) and the 32 range-bit booleanity gates (gc2..gc33) together imply
Specie.Block.CanonSeam.canonicalLimbs (l 0) (l 1), which provable_amount_seam turns into
amount <= A_MAX (the node's AmountOverflow check). The seam hypothesis is discharged from the gates.
The weld guard is g_amt = sc0 * (1 - sreg), with lp 0 = sc0 and l 4376 = SREG; on a real amount
segment sc0 = 1 and sreg = 0, so the limb equals its 16-bit reconstruction.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace Specie.Extracted.Amount

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol Specie.Machines.LemmasCore

/-- On a real amount segment, the welds and range-bit gates force both limbs into [0, 2^16). -/
theorem extracted_amount_canonical
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hsc0 : lp 0 = 1) (hsreg : l c_SREGW = 0)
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
    (h29 : ogc29 l n lp np pub_ FIRST LAST TRANS = 0)
    (h30 : ogc30 l n lp np pub_ FIRST LAST TRANS = 0)
    (h31 : ogc31 l n lp np pub_ FIRST LAST TRANS = 0)
    (h32 : ogc32 l n lp np pub_ FIRST LAST TRANS = 0)
    (h33 : ogc33 l n lp np pub_ FIRST LAST TRANS = 0) :
    (0 ≤ l c_INO ∧ l c_INO < 65536) ∧ (0 ≤ l c_INO_1 ∧ l c_INO_1 < 65536) := by
  simp only [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11, ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23, ogc24, ogc25, ogc26, ogc27, ogc28, ogc29, ogc30, ogc31, ogc32, ogc33, hsc0, hsreg] at *
  obtain ⟨hlo2, hhi2⟩ := bit_bound2 _ h2
  obtain ⟨hlo3, hhi3⟩ := bit_bound2 _ h3
  obtain ⟨hlo4, hhi4⟩ := bit_bound2 _ h4
  obtain ⟨hlo5, hhi5⟩ := bit_bound2 _ h5
  obtain ⟨hlo6, hhi6⟩ := bit_bound2 _ h6
  obtain ⟨hlo7, hhi7⟩ := bit_bound2 _ h7
  obtain ⟨hlo8, hhi8⟩ := bit_bound2 _ h8
  obtain ⟨hlo9, hhi9⟩ := bit_bound2 _ h9
  obtain ⟨hlo10, hhi10⟩ := bit_bound2 _ h10
  obtain ⟨hlo11, hhi11⟩ := bit_bound2 _ h11
  obtain ⟨hlo12, hhi12⟩ := bit_bound2 _ h12
  obtain ⟨hlo13, hhi13⟩ := bit_bound2 _ h13
  obtain ⟨hlo14, hhi14⟩ := bit_bound2 _ h14
  obtain ⟨hlo15, hhi15⟩ := bit_bound2 _ h15
  obtain ⟨hlo16, hhi16⟩ := bit_bound2 _ h16
  obtain ⟨hlo17, hhi17⟩ := bit_bound2 _ h17
  obtain ⟨hlo18, hhi18⟩ := bit_bound2 _ h18
  obtain ⟨hlo19, hhi19⟩ := bit_bound2 _ h19
  obtain ⟨hlo20, hhi20⟩ := bit_bound2 _ h20
  obtain ⟨hlo21, hhi21⟩ := bit_bound2 _ h21
  obtain ⟨hlo22, hhi22⟩ := bit_bound2 _ h22
  obtain ⟨hlo23, hhi23⟩ := bit_bound2 _ h23
  obtain ⟨hlo24, hhi24⟩ := bit_bound2 _ h24
  obtain ⟨hlo25, hhi25⟩ := bit_bound2 _ h25
  obtain ⟨hlo26, hhi26⟩ := bit_bound2 _ h26
  obtain ⟨hlo27, hhi27⟩ := bit_bound2 _ h27
  obtain ⟨hlo28, hhi28⟩ := bit_bound2 _ h28
  obtain ⟨hlo29, hhi29⟩ := bit_bound2 _ h29
  obtain ⟨hlo30, hhi30⟩ := bit_bound2 _ h30
  obtain ⟨hlo31, hhi31⟩ := bit_bound2 _ h31
  obtain ⟨hlo32, hhi32⟩ := bit_bound2 _ h32
  obtain ⟨hlo33, hhi33⟩ := bit_bound2 _ h33
  clear h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33
  omega

end Specie.Extracted.Amount
