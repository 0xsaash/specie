import Specie.Block.ColBuilt
import Specie.Machines.ConstructProbe
import Specie.Machines.HoldSat
import Specie.Gen.ExtractedAnyDel

/-!
Probe: `Built` parameterised on the free assignment, and a gate proved against it.

The fixpoint form `t.main r c = col c t.main t.pp t.pub_ r` cannot be met by `rfl` and needs a
495-branch argument. Parameterised on the free assignment, `BuiltF fr t` states
`t.main r c = ColBuilder.col c fr t.pp t.pub_ r`, which `traceOfFree` satisfies by `rfl` for every
column. A gate proof then rewrites each cell it reads to `fr r k` (free column) or `cK fr ...`
(derived column); `sat_AnyDel_ogc3` is the worked example of that rewriting.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.BuiltFromProbe

open Specie.Trace Specie.Lift Specie.Machines.ConstructProbe

/-- Every main cell of the trace equals the column builder applied to the free assignment. -/
def BuiltF (fr : Nat → Specie.Machines.ColBuilder.Row) (t : Trace) : Prop :=
  ∀ c r, t.main r c = Specie.Machines.ColBuilder.col c fr t.pp t.pub_ r

/-- The constructed trace satisfies `BuiltF` for every column, by definition. -/
theorem builtF_traceOfFree (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    BuiltF fr (traceOfFree T fr pp pub) :=
  fun _ _ => rfl

/-- Hold gate AnyDel.ogc3 holds on any trace built from `fr` whose selector is boolean. -/
theorem sat_AnyDel_ogc3 {t : Trace} {fr : Nat → Specie.Machines.ColBuilder.Row}
    (B : BuiltF fr t) (hG : ∀ r, t.pp r 3 = 0 ∨ t.pp r 3 = 1) :
    SatModP t Specie.Extracted.AnyDel.ogc3 := by
  intro r hr
  by_cases hT : r + 1 < t.T
  · have hnr : nextRow t.T r = r + 1 := Nat.mod_eq_of_lt hT
    have h1 : t.main r 2961 = Specie.Machines.ColBuilder.c2961 fr t.pp t.pub_ r := by rw [B 2961 r]; rfl
    have h2 : t.main (r + 1) 2961 = Specie.Machines.ColBuilder.c2961 fr t.pp t.pub_ (r + 1) := by rw [B 2961 (r + 1)]; rfl
    have key : (1 - t.pp r 3) * (t.main (r + 1) 2961 - t.main r 2961) = 0 := by
      rw [h1, h2]
      exact Specie.Machines.HoldSat.hold_of_rec rfl (hG r)
    simp only [Specie.Extracted.AnyDel.ogc3, hnr, Specie.Trace.trans, if_pos hT, one_mul, key]
    simp
  · have h0 : Specie.Trace.trans t.T r = 0 := by
      unfold Specie.Trace.trans; rw [if_neg hT]
    simp only [Specie.Extracted.AnyDel.ogc3, h0, zero_mul]
    simp

/-- Gate AnyDel.ogc3 holds on the constructed trace given only its selector is boolean. -/
theorem sat_AnyDel_ogc3_of_construction (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hG : ∀ r, pp r 3 = 0 ∨ pp r 3 = 1) :
    SatModP (traceOfFree T fr pp pub) Specie.Extracted.AnyDel.ogc3 :=
  sat_AnyDel_ogc3 (builtF_traceOfFree T fr pp pub) hG

end Specie.Block.BuiltFromProbe
