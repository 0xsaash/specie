import Specie.Gen.ExtractedActive

/-!
Soundness of the class-padding IS_REAL flag against the extracted gates.

IS_REAL (column 1802) is the boolean witness that folds padding groups to identity, so one
class-C verifying key accepts any load up to C. Two structural gates are proved from the extracted
constraints: ogc25 (booleanity, IS_REAL in {0,1}) and ogc12 (IS_REAL is constant within a group).
The conditional fold gates are Poseidon2 consumers and rest on hash injectivity.
The constant-in-group weld is load-bearing: without it a prover could desynchronise the message
and root reads of IS_REAL within a group and pair a victim's address with an attacker's message.
-/

namespace Specie.Extracted.Active

/-- Gate ogc25 forces IS_REAL to be 0 or 1. -/
theorem extracted_is_real_boolean (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (h : ogc25 l n lp np pub_ FIRST LAST TRANS = 0) :
    l 1802 = 0 ∨ l 1802 = 1 := by
  unfold ogc25 at h
  rcases Int.mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by omega)

/-- On a group-internal transition row, the next row's IS_REAL equals this row's. -/
theorem extracted_is_real_uniform (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hg : ogc12 l n lp np pub_ FIRST LAST TRANS = 0) (htr : TRANS = 1) (hgl : lp 12 = 1) :
    n 1802 = l 1802 := by
  unfold ogc12 at hg
  rw [htr, hgl] at hg
  omega

/-- Vacuity control: without ogc12 the two in-group IS_REAL reads can differ. -/
theorem free_is_real_admits_desync :
    ¬ ∀ (nir lir : Int), nir = lir := by
  intro hall
  have : (1 : Int) = 0 := hall 1 0
  omega

end Specie.Extracted.Active
