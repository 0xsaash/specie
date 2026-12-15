import Specie.Gen.ExtractedCap
import Specie.Gen.AirColumnSymbols
import Specie.Machines.LemmasCore

/-!
Hand-written proof that a transaction has at most 32 inputs and at most 32 outputs.
The two extracted cap gates (gc0, gc1) and the 12 slack-bit booleanity gates imply NIN <= 32 and
NOUT <= 32, i.e. TxCap.nodeInCapOk (l 4827) and nodeOutCapOk (l 4828), the node's
TooManyInputs / TooManyOutputs checks.
The guard is the tx-end flag l 2963; on a tx-end row NIN + ninc = 32 with ninc a sum of 6 bits >= 0.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Extracted.Cap

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol Specie.Machines.LemmasCore

/-- On a tx-end row, the cap gates and slack-bit gates force NIN <= 32 and NOUT <= 32. -/
theorem extracted_caps
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hstxe : l c_STXEW = 1)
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
    (h13 : ogc13 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_FEEG ≤ 32 ∧ l c_NOUT ≤ 32 := by
  simp only [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11, ogc12, ogc13, hstxe] at *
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
  clear h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  omega

end Specie.Extracted.Cap
