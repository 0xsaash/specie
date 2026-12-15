import Specie.Machines.TraceSemantics
import Mathlib.Tactic

/-!
List lookups that the gate accessor layer is built from.
Kept in their own module so the generated index module can refer to them as well.
The default for an out-of-range lookup is the zero polynomial (`sat_gZero`), so such a lookup
degrades to a vacuous constraint rather than a false one.
-/

set_option autoImplicit false

namespace Specie.Machines.WorkNth

open Specie.Trace

/-- The all-zero gate, used as the out-of-range default. -/
def gZero : Gate := fun _ _ _ _ _ _ _ _ => 0

/-- Every trace satisfies the zero gate. -/
theorem sat_gZero (t : Trace) : Sat t gZero := by
  intro r _
  rfl


/-- Positional lookup into a gate list, returning the zero gate when out of range. -/
def nth : List Gate → Nat → Gate
  | [], _ => gZero
  | g :: _, 0 => g
  | _ :: t, (i + 1) => nth t i

/-- An in-range lookup returns a member of the list. -/
theorem nth_mem : ∀ (l : List Gate) (i : Nat), i < l.length → nth l i ∈ l
  | [], i, h => by simp at h
  | g :: _, 0, _ => by
      simp only [nth]
      exact List.mem_cons_self
  | _ :: t, (i + 1), h => by
      simp only [nth]
      have ht : i < t.length := by simpa using h
      exact List.mem_cons_of_mem _ (nth_mem t i ht)

/-- Positional lookup into a list of positions, with a zero default. -/
def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: t, (i + 1) => nthN t i

/-- An in-range position lookup returns a member of the list. -/
theorem nthN_mem : ∀ (l : List Nat) (i : Nat), i < l.length → nthN l i ∈ l
  | [], i, h => by simp at h
  | x :: _, 0, _ => by
      simp only [nthN]
      exact List.mem_cons_self
  | _ :: t, (i + 1), h => by
      simp only [nthN]
      have ht : i < t.length := by simpa using h
      exact List.mem_cons_of_mem _ (nthN_mem t i ht)


end Specie.Machines.WorkNth
