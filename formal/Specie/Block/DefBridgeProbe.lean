import Specie.Machines.ColBuilder
import Specie.Machines.KoalaLift
import Specie.Gen.ExtractedAcbBind

/-!
Probe: bridging one DEF gate's `SatModP` from the column builder's satisfaction proof.

The builder proves each derived column satisfies its defining equation as an integer equation over
its own environment at rows `r` and `r+1`. `ModPremises` needs `SatModP`: the same gate mod p over
the trace's rows, with a cyclic next row. Three gaps are closed on one gate:
  1. the trace's column must be the builder's column (`Built`);
  2. the dispatch accessor `col N` must be rewritten to the column `cN` (`ring` sees two atoms);
  3. `nextRow t.T r = (r+1) % t.T` must equal `r + 1`, true where the transition selector is on.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.DefBridgeProbe

open Specie.Trace Specie.Lift

variable {t : Trace}

/-- The trace is the construction: every column holds the value the builder derives for it. -/
def Built (t : Trace) : Prop :=
  ∀ c r, t.main r c = Specie.Machines.ColBuilder.col c t.main t.pp t.pub_ r

/-- The cyclic next row is the successor wherever the transition selector is on. -/
theorem nextRow_succ {T r : Nat} (h : r + 1 < T) : nextRow T r = r + 1 :=
  Nat.mod_eq_of_lt h

/-- The dispatch accessor at column 531 equals the builder column `c531`. -/
theorem colEq_531 (free pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 531 free pp pub r = Specie.Machines.ColBuilder.c531 free pp pub r := rfl

/-- `AcbBind.ogc0`, the guarded recurrence on column 531, holds mod p on a built trace. -/
theorem probe_AcbBind_ogc0
    (B : Built t) (E : Specie.Machines.ColBuilder.Env t.main t.pp) :
    SatModP t Specie.Extracted.AcbBind.ogc0 := by
  intro r hr
  by_cases hT : r + 1 < t.T
  · have hnr : nextRow t.T r = r + 1 := nextRow_succ hT
    have hs := Specie.Machines.ColBuilder.sat_c531 (pub := t.pub_) E r
    have h1 : t.main r 531 = Specie.Machines.ColBuilder.c531 t.main t.pp t.pub_ r := by
      rw [B 531 r, colEq_531]
    have h2 : t.main (r + 1) 531 = Specie.Machines.ColBuilder.c531 t.main t.pp t.pub_ (r + 1) := by
      rw [B 531 (r + 1), colEq_531]
    have key : t.main (r + 1) 531
        - (t.main r 531
           + (t.pp (r + 1) 0 * (t.pp (r + 1) 6 + t.main (r + 1) 4608)) * t.main (r + 1) 0) = 0 := by
      rw [h1, h2]; linear_combination hs
    simp only [Specie.Extracted.AcbBind.ogc0, hnr, Specie.Trace.trans, if_pos hT, one_mul, key]
    simp
  · have h0 : Specie.Trace.trans t.T r = 0 := by
      unfold Specie.Trace.trans; rw [if_neg hT]
    simp only [Specie.Extracted.AcbBind.ogc0, h0, zero_mul]
    simp

end Specie.Block.DefBridgeProbe
