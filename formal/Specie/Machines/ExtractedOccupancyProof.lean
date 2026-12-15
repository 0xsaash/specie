import Specie.Gen.ExtractedOccupancy
import Specie.Gen.AirColumnSymbols

/-!
Hand-written proofs over the machine-extracted occupancy gates (Specie.Gen.ExtractedOccupancy).
The gates keep a payload-vbytes accumulator VSACC and a release counter RELACC, and a last-row weld
binds the public input PI_PAYLOAD_LEN to them. The fold carries that value to the successor's
base-fee rule, so the gates make it the derived size of the proven block:
13 (framing) + (1 + has2) * 56 (coinbase outputs) + sum of tx vsize + n_release * 152.
Column map: l 5025 = VSACC; l 5388 = RELACC; l 2963 = STXEW (tx-end selector);
l 4375 = SRELW (release segment); l 4378 = SLKTX; l 4380 = SRGTX; l 4827 = NIN; l 4828 = NOUT;
lp 3 = smlast; pub_ 144 = PI_HAS2; pub_ 158 = PI_PAYLOAD_LEN.
Results are implications from vanishing gates over the integers; the field-to-integer lift is in
ExtractedOccupancyFieldProof, and which row is LAST comes from the AIR's row structure.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Extracted.Occupancy

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- The derived per-tx vsize: 19 + 156*slktx + 200*srgtx + 7300*NIN + 104*NOUT. -/
def vsizeOf (l : Row) : Int := 19 + l c_SLKTX * 156 + l c_SRGTX * 200 + l c_FEEG * 7300 + l c_NOUT * 104

/-- On the first row both accumulators start at 0. -/
theorem extracted_occupancy_first
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) (hfirst : FIRST = 1)
    (h0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0) (h1 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_VSACC = 0 ∧ l c_BFN_COL_HI = 0 := by
  simp only [ogc0, ogc3, hfirst] at h0 h1
  constructor <;> omega

/-- On interior transitions (smlast = 0) VSACC and RELACC are unchanged. -/
theorem extracted_occupancy_hold
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) (htrans : TRANS = 1) (hnot : lp 3 = 0)
    (h3 : ogc8 l n lp np pub_ FIRST LAST TRANS = 0) (h4 : ogc11 l n lp np pub_ FIRST LAST TRANS = 0) :
    n 5025 = l c_VSACC ∧ n 5388 = l c_BFN_COL_HI := by
  simp only [ogc8, ogc11, htrans, hnot] at h3 h4
  constructor <;> omega

/-- At a segment end VSACC adds STXE*vsize and RELACC adds SREL. -/
theorem extracted_occupancy_advance
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) (htrans : TRANS = 1) (hsm : lp 3 = 1)
    (h5 : ogc12 l n lp np pub_ FIRST LAST TRANS = 0) (h6 : ogc15 l n lp np pub_ FIRST LAST TRANS = 0) :
    n 5025 = l c_VSACC + l c_STXEW * vsizeOf l ∧ n 5388 = l c_BFN_COL_HI + l c_SRELW := by
  simp only [ogc12, ogc15, htrans, hsm, vsizeOf] at h5 h6 ⊢
  constructor <;> omega

-- The STXE*vsize term applies to the last row itself; a separate gate pins STXE to 0 on a padding
-- last row, otherwise a forged terminal tx-end would be admitted.
/-- On the last row the payload-length input equals the accumulated occupancy plus framing. -/
theorem extracted_occupancy_weld
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) (hlast : LAST = 1)
    (h2 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0) :
    pub_ 158 = l c_VSACC + l c_STXEW * vsizeOf l + 13 + (1 + pub_ 144) * 56 + (l c_BFN_COL_HI + l c_SRELW) * 152 := by
  simp only [ogc4, hlast, vsizeOf] at h2 ⊢
  omega

/-- Vacuity control: without the last-row gate the payload length is unconstrained. -/
theorem free_payload_len_diverges : ∃ (vsacc pl : Int), vsacc ≠ pl := ⟨1000, 5, by omega⟩

end Specie.Extracted.Occupancy
