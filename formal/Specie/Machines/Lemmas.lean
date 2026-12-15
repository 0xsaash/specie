import Mathlib.Tactic
import Specie.Machines.ColBuilder
import Specie.Machines.EnvOf
import Specie.Machines.LayoutJoint

/-!
Small lemmas shared by several machine-proof modules.
They cover the 0/1 value of the preprocessed column 8 (pp 8) and two column-builder
equalities that unfold the generic column function to its closed form for columns 4827 and 4828.
-/




namespace Specie.Machines.Lemmas

theorem pp8_01 (segs h n r : Nat) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 0 ∨ Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 1 := by
  rw [Specie.Machines.EnvOf.pp_8]; split_ifs <;> simp




theorem col4827 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4827 fr pp pub r = Specie.Machines.ColBuilder.c4827 fr pp pub r := rfl


theorem col4828 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 4828 fr pp pub r = Specie.Machines.ColBuilder.c4828 fr pp pub r := rfl



end Specie.Machines.Lemmas
