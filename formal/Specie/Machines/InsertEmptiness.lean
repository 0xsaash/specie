import Specie.Machines.RprevRail
import Specie.Machines.AuthorizationModP
import Mathlib.Tactic

/-!
Insert-target emptiness (ValidBlock `outputs_empty`, def:placement, rejects `OutputSlotOccupied`).
An active INSERT segment opens the walked slot to the EMPTY sentinel ZERO in both roots it is
checked against: the running root entering the segment (the old rail's leaf is SDCM1*ISACT*C and
SDCM1 = sc1*DEL = 0 on an insert) and the block's entering root R (the R_prev rail's leaf is the
same product). A slot freed earlier in the same block is therefore not reusable.
Premises: the modular bundle `ModPremises` (layout, lifted op-selector and state-rail gates,
`RailPermFaithful`), plus the R_prev rail's gates over the integers (`RpSat`) and its
permutation faithfulness.
-/

set_option linter.unusedVariables false

namespace Specie.InsertEmpty
open Specie.Trace Specie.Machines.LockAuth Specie.Machines.StateRail Specie.Machines.RprevRail Specie.AuthModP

variable {t : Trace} {P : Word → Word → Word} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}

/-- The SDCM1 definition gate SDCM1 = sc1*DEL, taken from the modular premise bundle. -/
theorem sat_sdcm1 (M : ModPremises t segs h E P) : Sat t Specie.Extracted.OpSelectors.ogc5 :=
  (sat_op_selectors M) Specie.Extracted.OpSelectors.ogc5 (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])

/-- On an active INSERT segment the commit-row-1 helper SDCM1 is 0. -/
theorem sdcm1_zero_of_ins (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hins : t.main (j * h) 2955 = 1) : t.main (j * h + 1) 2957 = 0 := by
  have L := M.layout
  have hT := hT M
  have S := parseSat M
  have h19 := M.h19
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hdel0 : t.main (j * h) 2954 = 0 := by
    have hoh := (Specie.Machines.Grammar.one_hot S.bools S.partition (j * h) (by omega)).2.2
    rw [hins, mul_one] at hoh; exact hoh
  have hdel1 : t.main (j * h + 1) 2954 = 0 := by
    rw [Specie.Machines.Grammar.del_const L (S.carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hj hT (j * h + 1) (by omega) (by omega)]; exact hdel0
  have hg := (sat_sdcm1 M).row (j * h + 1) (by omega)
  simp only [Specie.Extracted.OpSelectors.ogc5, hdel1, mul_zero] at hg; linarith

/-- An active INSERT segment's slot is empty in both the running root and the block's entering root. -/
theorem insert_slot_empty (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (R : RpSat t) (FR : RpPermFaithful t P)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hins : t.main (j * h) 2955 = 1) :
    leafOld t j h = ZERO ∧ rpLeaf t j h = ZERO
    ∧ pathRoot P ZERO (sibs t j h) (bits t j h) (h - 2) = roots t P h j
    ∧ pathRoot P ZERO (rpSibs t j h) (bits t j h) (h - 2) = (fun i : Fin 12 => t.pub_ i) := by
  have L := M.layout
  have hT := hT M
  have S := parseSat M
  have h19 := M.h19
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hpos : 0 < segs := by
    rcases Nat.eq_zero_or_pos segs with h0 | h0
    · exfalso; rw [h0, Nat.zero_mul] at hj
      have := Nat.le_zero.mp hj; rw [Nat.mul_eq_zero] at this; omega
    · exact h0
  have hs1 := sdcm1_zero_of_ins M j hj hins
  have hold : leafOld t j h = ZERO := by
    have lc := (leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 j hj hT).2.2.2
    rw [lc]; funext i; simp [hs1, ZERO]
  have hins_last : t.main (j * h + h - 1) 2955 = 1 := by
    rw [Specie.Machines.Grammar.ins_const L (pinSat M).hold_ins j hj hT (j * h + h - 1) (by omega) (by omega)]
    exact hins
  have hop : t.main (j * h + h - 1) 2954 + t.main (j * h + h - 1) 2955 + t.main (j * h + h - 1) 2969 ≠ 0 := by
    have hdel : t.main (j * h + h - 1) 2954 = 0 := by
      rw [Specie.Machines.Grammar.del_const L (S.carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hj hT (j * h + h - 1) (by omega) (by omega)]
      have hoh := (Specie.Machines.Grammar.one_hot S.bools S.partition (j * h) (by omega)).2.2
      rw [hins, mul_one] at hoh; exact hoh
    obtain ⟨_, _, _, bm, _⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h + h - 1) (by omega)
    rw [hdel, hins_last]; rcases bm with hm | hm <;> rw [hm] <;> norm_num
  obtain ⟨hpath, hleaf⟩ := consistent_read L FR R h3 j hj hT hop
  have hrp : rpLeaf t j h = ZERO := by rw [hleaf]; funext i; simp [hs1, ZERO]
  refine ⟨hold, hrp, ?_, ?_⟩
  · have hjs : j < segs := Nat.le_of_mul_le_mul_right hj (by omega)
    have st := (state_transition L (AuthModP.perm_rail M) (railSat M) h3 hT hpos).1 j hjs
    rw [← st, oldRoot, hold]
  · rw [← hpath, hrp]

end Specie.InsertEmpty
