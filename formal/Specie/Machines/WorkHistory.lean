import Specie.Machines.WorkWeld

/-!
Cumulative work over a whole chain history, by induction on the list of block targets.
`Run v0 ts vn` applies the per-block advance (entering value plus that block's work) down the list.
Started from genesis (0), the final value is `cumWork` of the whole history, so the per-step
authentication premises reduce to one base condition (genesis carries no work) and the chain
structure (each step's entering value is the previous step's exiting value).
This is a reduction, not a closure: it does not show the deployed recursive verifier supplies that
continuity, nor that its accumulator imposes `AccChain`. It supplies the induction those would feed.
-/

set_option autoImplicit false

namespace Specie.Machines.WorkHistory

open Specie.Trace
open Specie.Machines.WorkSpec


/-- `Run v0 ts vn`: starting at v0 and adding each block's work in order ends at vn. -/
def Run : Nat → List Nat → Nat → Prop
  | v0, [], vn => vn = v0
  | v0, t :: ts, vn => Run (v0 + workFromTarget t) ts vn

/-- Cumulative work of a chain with one more block in front adds that block's work. -/
theorem cumWork_cons (t : Nat) (ts : List Nat) :
    cumWork (t :: ts) = workFromTarget t + cumWork ts := by
  rw [cumWork_eq_sum, cumWork_eq_sum]
  simp [List.map_cons]

/-- Any run from v0 ends at v0 plus the cumulative work of the history. -/
theorem run_eq (ts : List Nat) : ∀ v0 vn, Run v0 ts vn → vn = v0 + cumWork ts := by
  induction ts with
  | nil => intro v0 vn h; simpa [Run, cumWork_nil] using h
  | cons t ts ih =>
    intro v0 vn h
    have := ih (v0 + workFromTarget t) vn h
    rw [this, cumWork_cons]
    omega

/-- A run from genesis (0) ends exactly at the history's cumulative work. -/
theorem run_from_genesis (ts : List Nat) (vn : Nat) (h : Run 0 ts vn) : vn = cumWork ts := by
  simpa using run_eq ts 0 vn h


/-- A run over a longer history follows from a run over its tail after one advance. -/
theorem run_cons {v0 vn t : Nat} {ts : List Nat}
    (hstep : Run (v0 + workFromTarget t) ts vn) : Run v0 (t :: ts) vn := hstep

-- spec: def:chainagg
/-- A run from genesis over one block ends at that block's work. -/
theorem run_single (t vn : Nat) (h : Run 0 [t] vn) : vn = workFromTarget t := by
  have := run_from_genesis [t] vn h
  rw [this, cumWork_eq_sum]; simp


/-- Appending a block never decreases cumulative work. -/
theorem run_monotone (ts : List Nat) (t : Nat) : cumWork ts ≤ cumWork (ts ++ [t]) :=
  cumWork_le_append ts t


end Specie.Machines.WorkHistory
