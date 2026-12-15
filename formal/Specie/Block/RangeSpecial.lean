import Specie.Block.RangeOf
import Specie.Machines.EnvOf

/-!
The columns a generic 0/1 bound cannot reach, and the layout facts they need.
The range proof shows 492 of the builder's 495 columns are identically zero at the all-zero free
assignment for any preprocessed assignment. Three remain. Column c4828 has a negative term
pp 0 * (-pp 6) that vanishes because the two guards only coincide at row 0. Column c5026 adds
pp 3 * pp 6, which fires on at most one row, so it is bounded to 0 or 1 rather than zero.
Column c5025 reads c4828 behind a free cell that the all-zero assignment kills.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Block.RangeSpecial

open Specie.Machines.ColBuilder Specie.Block.RangeOf

/-- pp 0 and pp 6 never fire on the same row past row 0. -/
theorem pp0_pp6_off (segs h n r : Nat) (hr : 0 < r) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 0 * Specie.Machines.LayoutJoint.ppAll segs h n r 6 = 0 := by
  by_cases hh : r < h
  · have hz : Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 0 := by
      rw [Specie.Machines.EnvOf.pp_0]
      have hm : r % h = r := Nat.mod_eq_of_lt hh
      split_ifs with h1
      · exfalso; rw [hm] at h1; omega
      · rfl
    rw [hz]; ring
  · have hz : Specie.Machines.LayoutJoint.ppAll segs h n r 6 = 0 := by
      rw [Specie.Machines.EnvOf.pp_6]; simp [hh]
    rw [hz]; ring

/-- pp 3 is off on every row strictly below h - 1. -/
theorem pp3_off_below (segs h n r : Nat) (hh : r + 1 < h) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 3 = 0 := by
  rw [Specie.Machines.EnvOf.pp_3]
  have hm : r % h = r := Nat.mod_eq_of_lt (by omega)
  split_ifs with h1
  · exfalso; rw [hm] at h1; omega
  · rfl

/-- pp 6 is off from row h on. -/
theorem pp6_off (segs h n r : Nat) (hh : ¬ r < h) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 6 = 0 := by
  rw [Specie.Machines.EnvOf.pp_6]; simp [hh]

/-- The increment column c5026 takes is 0 or 1. -/
theorem pp3_pp6_01 (segs h n r : Nat) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 3 * Specie.Machines.LayoutJoint.ppAll segs h n r 6 = 0 ∨
    Specie.Machines.LayoutJoint.ppAll segs h n r 3 * Specie.Machines.LayoutJoint.ppAll segs h n r 6 = 1 := by
  rw [Specie.Machines.EnvOf.pp_3, Specie.Machines.EnvOf.pp_6]
  split_ifs <;> simp

/-- Column c4828 is zero on every row. -/
theorem z4828 (segs h n : Nat) :
    ∀ r, c4828 fr0 (Specie.Machines.LayoutJoint.ppAll segs h n) pub0 r = 0 := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    have hoff := pp0_pp6_off segs h n (r + 1) (Nat.succ_pos r)
    simp only [c4828, fr0, pub0, ih, z2962]
    linear_combination -hoff

/-- Column c5025 is zero on every row. -/
theorem z5025 (segs h n : Nat) :
    ∀ r, c5025 fr0 (Specie.Machines.LayoutJoint.ppAll segs h n) pub0 r = 0 := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih => simp only [c5025, fr0, pub0, ih]; ring

/-- Invariant bounding c5026: it is 0 or 1, and 0 while pp 6 can fire. -/
theorem c5026_inv (segs h n : Nat) : ∀ r,
    (c5026 fr0 (Specie.Machines.LayoutJoint.ppAll segs h n) pub0 r = 0 ∨
     c5026 fr0 (Specie.Machines.LayoutJoint.ppAll segs h n) pub0 r = 1) ∧
    (r < h → c5026 fr0 (Specie.Machines.LayoutJoint.ppAll segs h n) pub0 r = 0) := by
  intro r
  induction r with
  | zero => exact ⟨Or.inl rfl, fun _ => rfl⟩
  | succ r ih =>
    have step : c5026 fr0 (Specie.Machines.LayoutJoint.ppAll segs h n) pub0 (r + 1)
        = c5026 fr0 (Specie.Machines.LayoutJoint.ppAll segs h n) pub0 r
          + Specie.Machines.LayoutJoint.ppAll segs h n r 3 * Specie.Machines.LayoutJoint.ppAll segs h n r 6 := by
      simp only [c5026, fr0, pub0, z2959]; ring
    refine ⟨?_, ?_⟩
    · rcases ih.1 with h0 | h1
      · rcases pp3_pp6_01 segs h n r with p0 | p1
        · left; rw [step, h0, p0]; ring
        · right; rw [step, h0, p1]; ring
      ·
        have hnh : ¬ r < h := by
          intro hlt
          rw [ih.2 hlt] at h1
          exact absurd h1 (by norm_num)
        have h6 := pp6_off segs h n r hnh
        right; rw [step, h1, h6]; ring
    · intro hlt
      have h0 := ih.2 (by omega)
      have h3 := pp3_off_below segs h n r hlt
      rw [step, h0, h3]; ring

/-- Column c5026 stays within range on every row. -/
theorem c5026_range (segs h n : Nat) : ∀ r,
    0 ≤ c5026 fr0 (Specie.Machines.LayoutJoint.ppAll segs h n) pub0 r ∧
    c5026 fr0 (Specie.Machines.LayoutJoint.ppAll segs h n) pub0 r < 2130706433 := by
  intro r
  rcases (c5026_inv segs h n r).1 with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num

end Specie.Block.RangeSpecial
