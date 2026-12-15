-- Emit formal/Specie/Machines/BoolsOf.lean: `Owed.bools` normalised out of gate form.
--
-- `Owed.bools` asks `SatModP t (bgate c)` for every column of `Specie.Machines.LiftCore.boolColsList`.
-- This module discharges it immediately from booleanity of those trace cells, with no dispatch or
-- case split.
--
-- This is the modest reduction: the condition is about the trace's cells, not about the free
-- assignment a prover chooses, so it turns a gate obligation into a booleanity obligation without
-- pushing it onto the input. A stronger form onto the free assignment (as `BitsOf` does for `bitCols`)
-- splits `c` over all columns, which is quadratic and far too slow to check on the build path.
import Specie.Machines.ColBuilder
import Specie.Machines.KoalaLift
import Specie.Machines.LiftCore
import Specie.Gen.LiftBoolCols
import Specie.Machines.ConstructProbe

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.BoolsOf

open Specie.Trace Specie.Machines.LiftCore Specie.Lift Specie.Machines.ConstructProbe

/-- a cell that is 0 or 1 satisfies its booleanity gate -/
theorem bgate_of_bool {x : Int} (h : x = 0 ∨ x = 1) : x * (x - 1) % 2130706433 = 0 := by
  rcases h with h | h <;> rw [h] <;> simp

/-- **`Owed.bools` FROM BOOLEANITY OF THE 1248 COLUMNS IT CONSTRAINS.** -/
theorem bools_of_bool (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row)
    (pub : Specie.Machines.ColBuilder.Row)
    (hb : ∀ c, c ∈ boolColsList → ∀ r,
      Specie.Machines.ColBuilder.col c fr pp pub r = 0 ∨
      Specie.Machines.ColBuilder.col c fr pp pub r = 1) :
    ∀ c, c ∈ boolColsList → SatModP (traceOfFree T fr pp pub) (bgate c) := by
  intro c hc r _
  simp only [bgate]
  exact bgate_of_bool (hb c hc r)

end Specie.Machines.BoolsOf
