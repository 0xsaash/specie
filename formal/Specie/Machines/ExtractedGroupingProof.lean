
import Specie.Gen.ExtractedGrouping
import Specie.Gen.AirColumnSymbols

/-!
Proofs about the delete-grouping gate of the block AIR, taken from the extracted constraints.
The gate `stxswDerivation` is generated from `BlockAir::eval`. When it vanishes, the column STXSW
equals DEL * (1 - PREVDEL), so STXSW marks a delete segment that does not follow another delete.
The result rests on the constraint extracted from the circuit, not on a hand transcription.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.Grouping

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- The derivation gate forces STXSW = DEL * (1 - PREVDEL). -/
theorem extracted_derivation_forces_pin
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (h : stxswDerivation l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_STXSW = l c_DEL * (1 - l c_PREVDEL) := by
  rw [stxswDerivation_eq] at h
  omega

/-- For boolean DEL and PREVDEL, STXSW = 1 iff DEL = 1 and PREVDEL = 0. -/
theorem extracted_derivation_is_stxswDerived
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hdel : l c_DEL = 0 ∨ l c_DEL = 1) (hprev : l c_PREVDEL = 0 ∨ l c_PREVDEL = 1)
    (h : stxswDerivation l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_STXSW = 1 ↔ (l c_DEL = 1 ∧ l c_PREVDEL = 0) := by
  have hp := extracted_derivation_forces_pin l n lp np pub_ FIRST LAST TRANS h
  rcases hdel with hd | hd <;> rcases hprev with hpr | hpr <;> rw [hd, hpr] at hp <;> omega

end Specie.Extracted.Grouping
