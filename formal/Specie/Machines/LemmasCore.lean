
import Mathlib.Tactic

/-!
Import-free small lemmas about integer gates: bit bounds, booleanity, and hold-on-selector.
They sit apart from `Specie.Machines.Lemmas` because their consumers sit deep in the dependency
graph, so a module importing these may not import anything back from them.
-/

namespace Specie.Machines.LemmasCore

theorem bit_bound2 (x : Int) (h : x * (x - 1) = 0) : 0 ≤ x ∧ x ≤ 1 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> omega

theorem bool_of {x : Int} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · left; exact h
  · right; linarith

theorem hold_of_rec {G load prev nxt : Int}
    (hstep : nxt = G * load + (1 - G) * prev) (hG : G = 0 ∨ G = 1) :
    (1 - G) * (nxt - prev) = 0 := by
  rcases hG with h | h <;> rw [hstep, h] <;> ring


end Specie.Machines.LemmasCore
