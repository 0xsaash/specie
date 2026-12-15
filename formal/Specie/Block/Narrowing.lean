import Specie.Machines.GateLedger
import Specie.Machines.EnvOf
import Specie.Machines.PubWeldSat
import Specie.Machines.DerivedRanges

/-!
What assuming `Residuals` costs, stated.

`Residuals t` collects the constraint gates still owed. This module states where assuming it
imposes more than it appears to on the column construction. The backward-load columns carry
their content, so no restriction remains there. Column `c5422` (`HOSTW`) is witness-owned: the
hold gate constrains the witness, and the agreement is a fact supplied with the witness.
It also proves the twelve parent-root welds hold for the construction, and that the new-root
welds stay guarded by the last-row selector.
-/

namespace Specie.Block.Narrowing

open Specie.Trace Specie.Lift Specie.Machines.ConstructProbe




/-- Parent-root weld at limb 0 holds for the construction. -/
theorem parent_root_weld_0
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 515 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 0 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- Parent-root weld at limb 1 holds for the construction. -/
theorem parent_root_weld_1
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 516 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 1 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- Parent-root weld at limb 2 holds for the construction. -/
theorem parent_root_weld_2
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 517 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 2 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- Parent-root weld at limb 3 holds for the construction. -/
theorem parent_root_weld_3
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 518 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 3 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- Parent-root weld at limb 4 holds for the construction. -/
theorem parent_root_weld_4
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 519 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 4 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- Parent-root weld at limb 5 holds for the construction. -/
theorem parent_root_weld_5
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 520 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 5 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- Parent-root weld at limb 6 holds for the construction. -/
theorem parent_root_weld_6
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 521 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 6 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- Parent-root weld at limb 7 holds for the construction. -/
theorem parent_root_weld_7
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 522 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 7 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- Parent-root weld at limb 8 holds for the construction. -/
theorem parent_root_weld_8
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 523 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 8 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- Parent-root weld at limb 9 holds for the construction. -/
theorem parent_root_weld_9
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 524 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 9 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- Parent-root weld at limb 10 holds for the construction. -/
theorem parent_root_weld_10
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 525 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 10 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- Parent-root weld at limb 11 holds for the construction. -/
theorem parent_root_weld_11
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      Specie.Machines.ColBuilder.col 526 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub 11 := by
  intro r hr
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by
    by_cases h : r = 0
    · exact h
    · rw [if_neg h] at hr; exact absurd hr (by norm_num)
  subst hr0
  rfl

/-- On the weld's guarded row the construction's parent-root limbs equal the public root. -/
theorem parent_root_welds_hold
    (T segs h n : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    ∀ i, i < 12 → ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1 →
      (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (515 + i) = pub i := by
  intro i hi r hr
  match i, hi with
  | 0, _ => exact parent_root_weld_0 T segs h n fr pub r hr
  | 1, _ => exact parent_root_weld_1 T segs h n fr pub r hr
  | 2, _ => exact parent_root_weld_2 T segs h n fr pub r hr
  | 3, _ => exact parent_root_weld_3 T segs h n fr pub r hr
  | 4, _ => exact parent_root_weld_4 T segs h n fr pub r hr
  | 5, _ => exact parent_root_weld_5 T segs h n fr pub r hr
  | 6, _ => exact parent_root_weld_6 T segs h n fr pub r hr
  | 7, _ => exact parent_root_weld_7 T segs h n fr pub r hr
  | 8, _ => exact parent_root_weld_8 T segs h n fr pub r hr
  | 9, _ => exact parent_root_weld_9 T segs h n fr pub r hr
  | 10, _ => exact parent_root_weld_10 T segs h n fr pub r hr
  | 11, _ => exact parent_root_weld_11 T segs h n fr pub r hr

/-- The weld guard selects the first row only; the new root stays unpinned. -/
theorem root_weld_guards (segs h n r : Nat) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 7 = (if r = 0 then 1 else 0)
    ∧ Specie.Machines.LayoutJoint.ppAll segs h n r 8 = (if r + 1 = segs * h then 1 else 0) :=
  ⟨Specie.Machines.EnvOf.pp_7 segs h n r, Specie.Machines.EnvOf.pp_8 segs h n r⟩


end Specie.Block.Narrowing
