import Specie.Gen.ExtractedFeeDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Specie.Gen.AirColumnSymbols
import Specie.Machines.LemmasCore

/-!
Proofs that the extracted fee-derivation gates force FEE = floor(baseFee * vsize / 7527).
7527 is the reference virtual size. The gates are generated from `BlockAir::eval`.
A base-2^8 carry chain telescopes into the identity baseFee * vsize = FEE * 7527 + R, and the
remainder bound 0 <= R < 7527 turns that identity into a floored quotient.
The identity is nonlinear, so it uses `linear_combination`; `omega` cannot expand the products.
The final theorem also pins vsize to the protocol size formula, which these results rely on for
the conservation and minimum-fee checks.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Extracted.FeeDeriv

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol Specie.Machines.LemmasCore

/-- An identity m = fee*7527 + r with 0 <= r < 7527 gives fee = m / 7527. -/
theorem fee_floor (m fee r : Int) (hm : 0 ≤ m) (hid : m = fee * 7527 + r) (hr0 : 0 ≤ r) (hr1 : r < 7527) :
    fee = m / 7527 := by omega

/-- The carry-chain gates give baseFee * vsize = FEE * 7527 + R on a tx-end row. -/
theorem fee_deriv_identity
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hstxe : l c_STXEW = 1)
    (h2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0)
    (h3 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0)
    (h4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0)
    (h6 : ogc6 l n lp np pub_ FIRST LAST TRANS = 0) :
    (pub_ 90 + 65536 * pub_ 91) * ((l c_VW0 + l c_VW0_1 * 2 + l c_VW0_2 * 4 + l c_VW0_3 * 8 + l c_VW0_4 * 16 + l c_VW0_5 * 32 + l c_VW0_6 * 64 + l c_VW0_7 * 128) + 256 * (l c_VW1 + l c_VW1_1 * 2 + l c_VW1_2 * 4 + l c_VW1_3 * 8 + l c_VW1_4 * 16 + l c_VW1_5 * 32 + l c_VW1_6 * 64 + l c_VW1_7 * 128) + 65536 * (l c_VW2 + l c_VW2_1 * 2))
      = (l c_FEE_LO + 65536 * l c_FEE_HI) * 7527 + (l c_FDR + l c_FDR_1 * 2 + l c_FDR_2 * 4 + l c_FDR_3 * 8 + l c_FDR_4 * 16 + l c_FDR_5 * 32 + l c_FDR_6 * 64 + l c_FDR_7 * 128 + l c_FDR_8 * 256 + l c_FDR_9 * 512 + l c_FDR_10 * 1024 + l c_FDR_11 * 2048 + l c_FDR_12 * 4096) := by
  simp only [ogc2, ogc3, ogc4, ogc5, ogc6, hstxe] at h2 h3 h4 h5 h6
  linear_combination h3 + 256 * h4 + 65536 * h2 + 16777216 * h5 + 4294967296 * h6

/-- The gates, without the protocol-size pin, force FEE = floor(baseFee * vsize / 7527). -/
theorem fee_derived
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hstxe : l c_STXEW = 1)
    (h0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0)
    (h2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0)
    (h3 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0)
    (h4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0)
    (h6 : ogc6 l n lp np pub_ FIRST LAST TRANS = 0)
    (b25 : ogc25 l n lp np pub_ FIRST LAST TRANS = 0)
    (b26 : ogc26 l n lp np pub_ FIRST LAST TRANS = 0)
    (b27 : ogc27 l n lp np pub_ FIRST LAST TRANS = 0)
    (b28 : ogc28 l n lp np pub_ FIRST LAST TRANS = 0)
    (b29 : ogc29 l n lp np pub_ FIRST LAST TRANS = 0)
    (b30 : ogc30 l n lp np pub_ FIRST LAST TRANS = 0)
    (b31 : ogc31 l n lp np pub_ FIRST LAST TRANS = 0)
    (b32 : ogc32 l n lp np pub_ FIRST LAST TRANS = 0)
    (b33 : ogc33 l n lp np pub_ FIRST LAST TRANS = 0)
    (b34 : ogc34 l n lp np pub_ FIRST LAST TRANS = 0)
    (b35 : ogc35 l n lp np pub_ FIRST LAST TRANS = 0)
    (b36 : ogc36 l n lp np pub_ FIRST LAST TRANS = 0)
    (b37 : ogc37 l n lp np pub_ FIRST LAST TRANS = 0)
    (b38 : ogc38 l n lp np pub_ FIRST LAST TRANS = 0)
    (b39 : ogc39 l n lp np pub_ FIRST LAST TRANS = 0)
    (b40 : ogc40 l n lp np pub_ FIRST LAST TRANS = 0)
    (b41 : ogc41 l n lp np pub_ FIRST LAST TRANS = 0)
    (b42 : ogc42 l n lp np pub_ FIRST LAST TRANS = 0)
    (b43 : ogc43 l n lp np pub_ FIRST LAST TRANS = 0)
    (b44 : ogc44 l n lp np pub_ FIRST LAST TRANS = 0)
    (b45 : ogc45 l n lp np pub_ FIRST LAST TRANS = 0)
    (b46 : ogc46 l n lp np pub_ FIRST LAST TRANS = 0)
    (b47 : ogc47 l n lp np pub_ FIRST LAST TRANS = 0)
    (b48 : ogc48 l n lp np pub_ FIRST LAST TRANS = 0)
    (b49 : ogc49 l n lp np pub_ FIRST LAST TRANS = 0)
    (b50 : ogc50 l n lp np pub_ FIRST LAST TRANS = 0)
    (hnn : 0 ≤ (pub_ 90 + 65536 * pub_ 91) * ((l c_VW0 + l c_VW0_1 * 2 + l c_VW0_2 * 4 + l c_VW0_3 * 8 + l c_VW0_4 * 16 + l c_VW0_5 * 32 + l c_VW0_6 * 64 + l c_VW0_7 * 128) + 256 * (l c_VW1 + l c_VW1_1 * 2 + l c_VW1_2 * 4 + l c_VW1_3 * 8 + l c_VW1_4 * 16 + l c_VW1_5 * 32 + l c_VW1_6 * 64 + l c_VW1_7 * 128) + 65536 * (l c_VW2 + l c_VW2_1 * 2))) :
    l c_FEE_LO + 65536 * l c_FEE_HI = ((pub_ 90 + 65536 * pub_ 91) * ((l c_VW0 + l c_VW0_1 * 2 + l c_VW0_2 * 4 + l c_VW0_3 * 8 + l c_VW0_4 * 16 + l c_VW0_5 * 32 + l c_VW0_6 * 64 + l c_VW0_7 * 128) + 256 * (l c_VW1 + l c_VW1_1 * 2 + l c_VW1_2 * 4 + l c_VW1_3 * 8 + l c_VW1_4 * 16 + l c_VW1_5 * 32 + l c_VW1_6 * 64 + l c_VW1_7 * 128) + 65536 * (l c_VW2 + l c_VW2_1 * 2))) / 7527 := by
  have hid := fee_deriv_identity l n lp np pub_ FIRST LAST TRANS hstxe h2 h3 h4 h5 h6
  simp only [ogc0, hstxe] at h0
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b25; simpa only [ogc25, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b26; simpa only [ogc26, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b27; simpa only [ogc27, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b28; simpa only [ogc28, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b29; simpa only [ogc29, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b30; simpa only [ogc30, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b31; simpa only [ogc31, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b32; simpa only [ogc32, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b33; simpa only [ogc33, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b34; simpa only [ogc34, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b35; simpa only [ogc35, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b36; simpa only [ogc36, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b37; simpa only [ogc37, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b38; simpa only [ogc38, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b39; simpa only [ogc39, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b40; simpa only [ogc40, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b41; simpa only [ogc41, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b42; simpa only [ogc42, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b43; simpa only [ogc43, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b44; simpa only [ogc44, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b45; simpa only [ogc45, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b46; simpa only [ogc46, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b47; simpa only [ogc47, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b48; simpa only [ogc48, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b49; simpa only [ogc49, hstxe] using this)
  obtain ⟨_,_⟩ := bit_bound2 _ (by have := b50; simpa only [ogc50, hstxe] using this)
  omega

/-- With the protocol-size pin added, FEE is the floored fee at the protocol vsize. -/
theorem fee_derived_protocol
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hstxe : l c_STXEW = 1)
    (h1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (h0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0)
    (h2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0)
    (h3 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0)
    (h4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0)
    (h6 : ogc6 l n lp np pub_ FIRST LAST TRANS = 0)
    (b25 : ogc25 l n lp np pub_ FIRST LAST TRANS = 0)
    (b26 : ogc26 l n lp np pub_ FIRST LAST TRANS = 0)
    (b27 : ogc27 l n lp np pub_ FIRST LAST TRANS = 0)
    (b28 : ogc28 l n lp np pub_ FIRST LAST TRANS = 0)
    (b29 : ogc29 l n lp np pub_ FIRST LAST TRANS = 0)
    (b30 : ogc30 l n lp np pub_ FIRST LAST TRANS = 0)
    (b31 : ogc31 l n lp np pub_ FIRST LAST TRANS = 0)
    (b32 : ogc32 l n lp np pub_ FIRST LAST TRANS = 0)
    (b33 : ogc33 l n lp np pub_ FIRST LAST TRANS = 0)
    (b34 : ogc34 l n lp np pub_ FIRST LAST TRANS = 0)
    (b35 : ogc35 l n lp np pub_ FIRST LAST TRANS = 0)
    (b36 : ogc36 l n lp np pub_ FIRST LAST TRANS = 0)
    (b37 : ogc37 l n lp np pub_ FIRST LAST TRANS = 0)
    (b38 : ogc38 l n lp np pub_ FIRST LAST TRANS = 0)
    (b39 : ogc39 l n lp np pub_ FIRST LAST TRANS = 0)
    (b40 : ogc40 l n lp np pub_ FIRST LAST TRANS = 0)
    (b41 : ogc41 l n lp np pub_ FIRST LAST TRANS = 0)
    (b42 : ogc42 l n lp np pub_ FIRST LAST TRANS = 0)
    (b43 : ogc43 l n lp np pub_ FIRST LAST TRANS = 0)
    (b44 : ogc44 l n lp np pub_ FIRST LAST TRANS = 0)
    (b45 : ogc45 l n lp np pub_ FIRST LAST TRANS = 0)
    (b46 : ogc46 l n lp np pub_ FIRST LAST TRANS = 0)
    (b47 : ogc47 l n lp np pub_ FIRST LAST TRANS = 0)
    (b48 : ogc48 l n lp np pub_ FIRST LAST TRANS = 0)
    (b49 : ogc49 l n lp np pub_ FIRST LAST TRANS = 0)
    (b50 : ogc50 l n lp np pub_ FIRST LAST TRANS = 0)
    (hnn : 0 ≤ (pub_ 90 + 65536 * pub_ 91) * ((l c_VW0 + l c_VW0_1 * 2 + l c_VW0_2 * 4 + l c_VW0_3 * 8 + l c_VW0_4 * 16 + l c_VW0_5 * 32 + l c_VW0_6 * 64 + l c_VW0_7 * 128) + 256 * (l c_VW1 + l c_VW1_1 * 2 + l c_VW1_2 * 4 + l c_VW1_3 * 8 + l c_VW1_4 * 16 + l c_VW1_5 * 32 + l c_VW1_6 * 64 + l c_VW1_7 * 128) + 65536 * (l c_VW2 + l c_VW2_1 * 2))) :
    l c_FEE_LO + 65536 * l c_FEE_HI = ((pub_ 90 + 65536 * pub_ 91) * (19 + l c_SLKTX * 156 + l c_SRGTX * 200 + l c_FEEG * 7300 + l c_NOUT * 104)) / 7527 := by
  have hd := fee_derived l n lp np pub_ FIRST LAST TRANS hstxe h0 h2 h3 h4 h5 h6 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 hnn
  have hv : ((l c_VW0 + l c_VW0_1 * 2 + l c_VW0_2 * 4 + l c_VW0_3 * 8 + l c_VW0_4 * 16 + l c_VW0_5 * 32 + l c_VW0_6 * 64 + l c_VW0_7 * 128) + 256 * (l c_VW1 + l c_VW1_1 * 2 + l c_VW1_2 * 4 + l c_VW1_3 * 8 + l c_VW1_4 * 16 + l c_VW1_5 * 32 + l c_VW1_6 * 64 + l c_VW1_7 * 128) + 65536 * (l c_VW2 + l c_VW2_1 * 2)) = (19 + l c_SLKTX * 156 + l c_SRGTX * 200 + l c_FEEG * 7300 + l c_NOUT * 104) := by
    simp only [ogc1, hstxe] at h1
    omega
  rw [← hv]; exact hd

end Specie.Extracted.FeeDeriv
