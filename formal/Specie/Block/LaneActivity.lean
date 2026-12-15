import Specie.Machines.LockAuthorization
import Mathlib.Tactic

/-!
Shows the lane selector SLO_SEG is 1 on rows 2..18 of a lock or register (bridge) segment.
The proof uses only gates from the lock-authorization premises: the commit-row definition of SLO
and the in-segment hold. Spend segments get the same fact from the v1 authorization lemma.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.LaneActivity

open Specie.Trace Specie.Machines.LockAuth Specie.Layout

variable {t : Trace} {P : Word → Word → Word} {E : Word → Specie.Machines.MsgLane.Lanes} {segs h : Nat}

/-- The lane selector is 1 on rows s+2..s+18 of a segment that is a lock or a register. -/
theorem slo_of_bridge (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P)
    (s : Nat) (hsh : s % h = 0) (hreal : s + h ≤ segs * h)
    (hsel : (t.main (s + 1) 4374 = 1 ∧ t.main (s + 1) 4376 = 0)
          ∨ (t.main (s + 1) 4374 = 0 ∧ t.main (s + 1) 4376 = 1))
    (hnolast : t.main (s + 1) 3445 = 0) :
    ∀ j, j ≤ 16 → t.main (s + 2 + j) 3458 = 1 := by
  have L := Pm.layout
  have hT := Pm.hT
  have h19 := Pm.h19
  have h2 := L.two_le
  have hmod : ∀ j, j < h → (s + j) % h = j := by
    intro j hj; rw [Nat.add_mod, hsh, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  have hsT : s + h ≤ t.T := le_trans hreal hT
  have hslo1 : t.main (s + 1) 3458 = 1 := by
    have hsc1 : t.pp (s + 1) 1 = 1 := by rw [L.sc1]; simp [hmod 1 (by omega)]; omega
    have hg := (Pm.sat_slo_seg Specie.Extracted.SloSeg.ogc13 (by simp)).row (s + 1) (by omega)
    simp only [Specie.Extracted.SloSeg.ogc13, hsc1, hnolast] at hg
    rcases hsel with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> simp only [h1, h2'] at hg <;> linarith
  have hslo_all : ∀ j, 1 ≤ j → j ≤ 18 → t.main (s + j) 3458 = 1 := by
    intro j hj1 hj18
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; exact hslo1
      · have hkl : t.pp (s + k) 3 = 0 := by rw [L.smlast]; simp [hmod k (by omega)]; omega
        have hg := (Pm.sat_slo_seg Specie.Extracted.SloSeg.ogc56 (by simp)).interior (s + k) (by omega)
        simp only [Specie.Extracted.SloSeg.ogc56, hkl] at hg
        have := ih (by omega) (by omega); rw [show s + (k + 1) = s + k + 1 by omega]; linarith
  intro j hj
  rw [show s + 2 + j = s + (2 + j) by omega]
  exact hslo_all (2 + j) (by omega) (by omega)

end Specie.Block.LaneActivity
