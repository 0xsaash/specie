import Specie.Machines.ColBuilder
import Specie.Machines.KoalaLift

/-!
Exhibits the trace of the block circuit instead of assuming it.

The completeness statement is `∃ t, ModPremises t segs h E P`.

Completeness needs an existential: some trace satisfies all the gates. Soundness-side lemmas take
`Built t` (the trace's columns are the builder's) as a hypothesis, but `Built` is a fixpoint,
`t.main r c = col c t.main t.pp t.pub_ r`. It closes because derived columns reference each other
by name and `col` reads its free-column argument only at genuinely free columns.
So the trace is defined as `col` applied to a free assignment, and `BuiltFrom` holds by `rfl`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.ConstructProbe

open Specie.Trace

/-- The trace whose main half is the builder's columns over a free assignment. -/
def traceOfFree (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) : Trace :=
  { T := T
    main := fun r c => Specie.Machines.ColBuilder.col c fr pp pub r
    pp := pp
    pub_ := pub }

/-- The builder obligation stated against a free assignment rather than as a fixpoint. -/
def BuiltFrom (fr : Nat → Specie.Machines.ColBuilder.Row) (t : Trace) : Prop :=
  ∀ r c, t.main r c = Specie.Machines.ColBuilder.col c fr t.pp t.pub_ r

/-- The constructed trace satisfies the builder obligation by definition. -/
theorem builtFrom_traceOfFree (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row)
    (pub : Specie.Machines.ColBuilder.Row) :
    BuiltFrom fr (traceOfFree T fr pp pub) :=
  fun _ _ => rfl

/-- The preprocessed rows, public inputs and height are exactly those supplied. -/
theorem traceOfFree_pp (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row)
    (pub : Specie.Machines.ColBuilder.Row) :
    (traceOfFree T fr pp pub).pp = pp ∧ (traceOfFree T fr pp pub).pub_ = pub ∧
    (traceOfFree T fr pp pub).T = T :=
  ⟨rfl, rfl, rfl⟩

/-- Columns the builder does not derive keep their free value. -/
theorem free_untouched (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row)
    (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    (traceOfFree T fr pp pub).main r 0 = fr r 0
    ∧ (traceOfFree T fr pp pub).main r 1 = fr r 1
    ∧ (traceOfFree T fr pp pub).main r 4608 = fr r 4608 :=
  ⟨rfl, rfl, rfl⟩

/-- A trace of this shape exists for any free columns, preprocessed rows and public inputs. -/
theorem construction_exists (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row)
    (pub : Specie.Machines.ColBuilder.Row) :
    ∃ t : Trace, BuiltFrom fr t ∧ t.pp = pp ∧ t.pub_ = pub ∧ t.T = T :=
  ⟨traceOfFree T fr pp pub, builtFrom_traceOfFree T fr pp pub, rfl, rfl, rfl⟩

end Specie.Machines.ConstructProbe
