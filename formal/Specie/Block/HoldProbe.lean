import Specie.Machines.DefBridge
import Specie.Gen.ExtractedAnyDel
import Specie.Machines.LemmasCore

/-!
Probe: can a hold gate be discharged from the builder's recurrence definition?
A hold gate is TRANS * H * (n C - l C): on transition rows where H is on, column C does not change.
The builder defines recurrence columns as cC (r+1) = G * load + (1 - G) * cC r, so the difference
is G * (load - cC r) and the hold needs H * G = 0. Most hold gates in the premise lists have
H = 1 - G for exactly that G, matched by comparing guards as cell sets.
The family therefore reduces to one lemma plus, per gate, the 0/1-ness of its guard: (1 - G) * G = 0
needs G in {0,1}, so hG is a real hypothesis; for a guard outside {0,1} the hold is false.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.HoldProbe

open Specie.Trace Specie.Lift Specie.Machines.LemmasCore
open Specie.Machines.DefBridge

variable {t : Trace}

/-- The column dispatch meets column 2961. -/
theorem colEq_2961 (free pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2961 free pp pub r = Specie.Machines.ColBuilder.c2961 free pp pub r := rfl

/-- The AnyDel.ogc3 hold holds on a built trace, since its guard complements the builder's load guard. -/
theorem probe_AnyDel_ogc3
    (B : Built t) (hG : ∀ r, t.pp r 3 = 0 ∨ t.pp r 3 = 1) :
    SatModP t Specie.Extracted.AnyDel.ogc3 := by
  intro r hr
  by_cases hT : r + 1 < t.T
  · have hnr : nextRow t.T r = r + 1 := nextRow_succ hT
    have h1 : t.main r 2961 = Specie.Machines.ColBuilder.c2961 t.main t.pp t.pub_ r := by
      rw [B 2961 r, colEq_2961]
    have h2 : t.main (r + 1) 2961 = Specie.Machines.ColBuilder.c2961 t.main t.pp t.pub_ (r + 1) := by
      rw [B 2961 (r + 1), colEq_2961]
    have key : (1 - t.pp r 3) * (t.main (r + 1) 2961 - t.main r 2961) = 0 := by
      rw [h1, h2]
      exact hold_of_rec rfl (hG r)
    simp only [Specie.Extracted.AnyDel.ogc3, hnr, Specie.Trace.trans, if_pos hT, one_mul, key]
    simp
  · have h0 : Specie.Trace.trans t.T r = 0 := by
      unfold Specie.Trace.trans; rw [if_neg hT]
    simp only [Specie.Extracted.AnyDel.ogc3, h0, zero_mul]
    simp

end Specie.Block.HoldProbe
