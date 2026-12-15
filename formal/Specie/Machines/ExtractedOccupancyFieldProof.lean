import Specie.Machines.ExtractedOccupancyProof
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Lifts the occupancy gates from the KoalaBear field to the integers.
The gates vanish modulo p on canonical column values; under documented magnitude bounds each gate
expression has absolute value below p, so it vanishes over the integers and the integer theorems
of ExtractedOccupancyProof apply. Selectors enter as canonical 0/1 columns (they are pinned
boolean in other gate regions). VSACC < 2^25, RELACC < 4096 (a block has few releases, so
(RELACC + SREL) * 152 stays below p), NIN and NOUT < 64, PI_PAYLOAD_LEN < 2^25.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Extracted.Occupancy

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- An integer strictly between -p and p that is divisible by p (p = 2130706433) is zero. -/
theorem lift_small (v : Int) (hv : -2130706433 < v ∧ v < 2130706433) (hm : v % 2130706433 = 0) : v = 0 :=
  Int.eq_zero_of_abs_lt_dvd (Int.dvd_of_emod_eq_zero hm) (abs_lt.mpr hv)

/-- The documented column ranges and 0/1 selector values a canonical occupancy row satisfies. -/
structure CanonRow (l : Row) (pub_ : Row) : Prop where
  vsacc : 0 ≤ l c_VSACC ∧ l c_VSACC < 33554432
  -- The tight RELACC bound is needed: (RELACC + SREL) * 152 would otherwise exceed p.
  relacc : 0 ≤ l c_BFN_COL_HI ∧ l c_BFN_COL_HI < 4096
  stxe : l c_STXEW = 0 ∨ l c_STXEW = 1
  srel : l c_SRELW = 0 ∨ l c_SRELW = 1
  slktx : l c_SLKTX = 0 ∨ l c_SLKTX = 1
  srgtx : l c_SRGTX = 0 ∨ l c_SRGTX = 1
  nin : 0 ≤ l c_FEEG ∧ l c_FEEG < 64
  nout : 0 ≤ l c_NOUT ∧ l c_NOUT < 64
  pl : 0 ≤ pub_ 158 ∧ pub_ 158 < 33554432
  has2 : pub_ 144 = 0 ∨ pub_ 144 = 1

/-- On the last row, the last-row gate mod p yields the integer payload-length weld. -/
theorem extracted_occupancy_weld_field
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) (hlast : LAST = 1)
    (hc : CanonRow l pub_)
    (m2 : ogc4 l n lp np pub_ FIRST LAST TRANS % 2130706433 = 0) :
    pub_ 158 = l c_VSACC + l c_STXEW * vsizeOf l + 13 + (1 + pub_ 144) * 56 + (l c_BFN_COL_HI + l c_SRELW) * 152 := by
  have h2 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0 := by
    refine lift_small _ ?_ m2
    unfold ogc4; rw [hlast]; simp only [one_mul]
    obtain ⟨hv, hr, hs, hsr, hlk, hrg, hn, ho, hp, hh⟩ := hc
    rcases hs with hs | hs <;> rcases hsr with hsr | hsr <;> rcases hlk with hlk | hlk <;> rcases hrg with hrg | hrg
      <;> rcases hh with hh | hh <;> rw [hs, hsr, hlk, hrg, hh] <;> omega
  exact extracted_occupancy_weld l n lp np pub_ FIRST LAST TRANS hlast h2

/-- On a transition into a segment end, the advance gates mod p yield the integer updates. -/
theorem extracted_occupancy_advance_field
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) (htrans : TRANS = 1) (hsm : lp 3 = 1)
    (hc : CanonRow l pub_) (hn5025 : 0 ≤ n 5025 ∧ n 5025 < 33554432) (hn5388 : 0 ≤ n 5388 ∧ n 5388 < 4096)
    (m5 : ogc12 l n lp np pub_ FIRST LAST TRANS % 2130706433 = 0)
    (m6 : ogc15 l n lp np pub_ FIRST LAST TRANS % 2130706433 = 0) :
    n 5025 = l c_VSACC + l c_STXEW * vsizeOf l ∧ n 5388 = l c_BFN_COL_HI + l c_SRELW := by
  obtain ⟨hv, hr, hs, hsr, hlk, hrg, hn, ho, hp, hh⟩ := hc
  have h5 : ogc12 l n lp np pub_ FIRST LAST TRANS = 0 := by
    refine lift_small _ ?_ m5
    unfold ogc12; rw [htrans, hsm]; simp only [one_mul]
    rcases hs with hs | hs <;> rcases hlk with hlk | hlk <;> rcases hrg with hrg | hrg <;> rw [hs, hlk, hrg] <;> omega
  have h6 : ogc15 l n lp np pub_ FIRST LAST TRANS = 0 := by
    refine lift_small _ ?_ m6
    unfold ogc15; rw [htrans, hsm]; simp only [one_mul]
    rcases hsr with hsr | hsr <;> rw [hsr] <;> omega
  exact extracted_occupancy_advance l n lp np pub_ FIRST LAST TRANS htrans hsm h5 h6

end Specie.Extracted.Occupancy
