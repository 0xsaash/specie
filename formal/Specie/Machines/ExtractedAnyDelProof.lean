
import Specie.Gen.ExtractedAnyDel
import Specie.Gen.AirColumnSymbols

/-!
Determinacy proof for ANYDEL, the boolean carry column that records whether a block holds a delete.
ANYDEL gates the delete-digest fold, so it must not be a free witness. Three extracted gates pin it:
a first-row seed (ANYDEL starts at 0), a hold (unchanged within a segment) and an advance (at a
segment end it becomes ANYDEL OR SDEL). Together they make ANYDEL a function of the delete sequence.
The gates are named by the identity-pinned aliases ogc2, ogc3 and ogc4, resolved by exact expression
from the extraction, not by position, so adding constraints elsewhere cannot re-aim the proof.
The last theorem is a local arithmetic hop: with ANYDEL and DEL zero at the last row, the twelve
absent-spend pin gates force the twelve spent_cin public-input limbs to zero.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.AnyDel

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- The first-row seed gate forces ANYDEL to be 0 on row 0. -/
theorem anydel_seed
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hfirst : FIRST = 1) (h : ogc2 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_ANYDEL = 0 := by
  unfold ogc2 at h
  rw [hfirst] at h
  omega

/-- Within a segment the hold gate forces the next ANYDEL to equal the current one. -/
theorem anydel_hold
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hsm : lp 3 = 0) (h : ogc3 l n lp np pub_ FIRST LAST TRANS = 0) :
    n 2961 = l c_ANYDEL := by
  unfold ogc3 at h
  rw [htrans, hsm] at h
  omega

/-- At a segment end the next ANYDEL is forced to ANYDEL OR DEL, leaving no free choice. -/
theorem anydel_advance_forced
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hsm : lp 3 = 1) (h : ogc4 l n lp np pub_ FIRST LAST TRANS = 0) :
    n 2961 = l c_ANYDEL + l c_DEL - l c_ANYDEL * l c_DEL := by
  unfold ogc4 at h
  rw [htrans, hsm] at h
  omega

/-- For boolean a and s, a + s - a*s is boolean and equals the logical OR. -/
theorem anydel_or_boolean
    (a s : Int) (ha : a = 0 ∨ a = 1) (hs : s = 0 ∨ s = 1) :
    (a + s - a * s = 0 ∨ a + s - a * s = 1) ∧ (a + s - a * s = 1 ↔ a = 1 ∨ s = 1) := by
  rcases ha with ha | ha <;> rcases hs with hs | hs <;> subst ha <;> subst hs <;> decide

/-- With ANYDEL and DEL zero at the last row, the pin gates zero the twelve spent_cin limbs. -/
theorem spent_cin_zero_without_active_delete
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hlast : LAST = 1) (hno : l c_ANYDEL = 0 ∧ l c_DEL = 0)
    (h3 : pin_gc3 l n lp np pub_ FIRST LAST TRANS = 0) (h4 : pin_gc4 l n lp np pub_ FIRST LAST TRANS = 0) (h5 : pin_gc5 l n lp np pub_ FIRST LAST TRANS = 0) (h6 : pin_gc6 l n lp np pub_ FIRST LAST TRANS = 0) (h7 : pin_gc7 l n lp np pub_ FIRST LAST TRANS = 0) (h8 : pin_gc8 l n lp np pub_ FIRST LAST TRANS = 0) (h9 : pin_gc9 l n lp np pub_ FIRST LAST TRANS = 0) (h10 : pin_gc10 l n lp np pub_ FIRST LAST TRANS = 0) (h11 : pin_gc11 l n lp np pub_ FIRST LAST TRANS = 0) (h12 : pin_gc12 l n lp np pub_ FIRST LAST TRANS = 0) (h13 : pin_gc13 l n lp np pub_ FIRST LAST TRANS = 0) (h14 : pin_gc14 l n lp np pub_ FIRST LAST TRANS = 0) :
    pub_ 66 = 0 ∧ pub_ 67 = 0 ∧ pub_ 68 = 0 ∧ pub_ 69 = 0 ∧ pub_ 70 = 0 ∧ pub_ 71 = 0 ∧ pub_ 72 = 0 ∧ pub_ 73 = 0 ∧ pub_ 74 = 0 ∧ pub_ 75 = 0 ∧ pub_ 76 = 0 ∧ pub_ 77 = 0 := by
  obtain ⟨ha, hsd⟩ := hno
  simp only [pin_gc3, pin_gc4, pin_gc5, pin_gc6, pin_gc7, pin_gc8, pin_gc9, pin_gc10, pin_gc11, pin_gc12, pin_gc13, pin_gc14, hlast, ha, hsd] at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  omega

end Specie.Extracted.AnyDel
