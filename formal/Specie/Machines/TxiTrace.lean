import Specie.Machines.ColBuilder
import Specie.Machines.EnvOf
import Mathlib.Tactic

/-!
TXIDX on the constructed trace.

The transaction-index counter TXIDX (column 4373) steps on the last row of a segment by
DEL' * (1 - DEL): the next segment is a delete and this one is not. A latch column holds the
previous segment's DEL. With the record's DEL constant on a segment, row j*h + i holds cntS D j,
the count of delete runs among segments 1..j.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.TxiTrace

open Specie.Machines.ColBuilder (c4373 c2960 c2962)

/-- Delete runs started by segments 1..j; segment 0 is a coinbase and is not counted. -/
def cntS (D : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j + 1 => cntS D j + (if D (j + 1) = true ∧ D j = false then 1 else 0)

variable (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (segs h n : Nat) (D : Nat → Bool)

theorem pp3_in (r : Nat) (hi : r % h ≠ h - 1) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 3 = 0 := by
  rw [Specie.Machines.EnvOf.pp_3]; simp [hi]

theorem pp3_end (j : Nat) (hj : j < segs) (hh : 2 ≤ h) :
    Specie.Machines.LayoutJoint.ppAll segs h n (j * h + (h - 1)) 3 = 1 := by
  have hlt : j * h + (h - 1) < segs * h := by
    have : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hj
    rw [Nat.add_mul] at this; omega
  have hm : (j * h + (h - 1)) % h = h - 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  rw [Specie.Machines.EnvOf.pp_3]; simp [hlt, hm]

theorem mod_seg (j i : Nat) (hi : i < h) : (j * h + i) % h = i := by
  rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi

theorem c2960_val (hh : 2 ≤ h) (hD : ∀ r, fr r 2954 = if D (r / h) = true then 1 else 0) :
    ∀ j i, j < segs → i < h →
      c2960 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + i) = if j = 0 then 0 else (if D (j - 1) = true then 1 else 0) := by
  intro j i hj
  induction i with
  | zero =>
    intro _
    rcases j with _ | j
    · simp [c2960]
    · have e : (j + 1) * h + 0 = (j * h + (h - 1)) + 1 := by rw [Nat.add_mul]; omega
      rw [e]
      have hdiv : (j * h + (h - 1)) / h = j := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
      simp only [c2960, pp3_end segs h n j (by omega) hh, hD, hdiv]
      simp
  | succ i ih =>
    intro hi
    have hpp := pp3_in segs h n (j * h + i) (by rw [mod_seg h j i (by omega)]; omega)
    rw [← Nat.add_assoc]
    simp only [c2960, hpp]
    rw [ih (by omega)]
    simp

theorem c4373_hold (hh : 2 ≤ h) :
    ∀ j i, i < h → c4373 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + i) = c4373 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h) := by
  intro j i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hpp := pp3_in segs h n (j * h + i) (by rw [mod_seg h j i (by omega)]; omega)
    rw [← Nat.add_assoc]
    simp only [c4373, hpp]
    rw [ih (by omega)]
    simp

theorem c4373_val (hh : 2 ≤ h) (hD : ∀ r, fr r 2954 = if D (r / h) = true then 1 else 0) :
    ∀ j, j < segs → c4373 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h) = (cntS D j : Int) := by
  intro j
  induction j with
  | zero => intro _; simp [c4373, cntS]
  | succ j ih =>
    intro hj
    have e : (j + 1) * h = (j * h + (h - 1)) + 1 := by rw [Nat.add_mul]; omega
    have hdiv : (j + 1) * h / h = j + 1 := Nat.mul_div_cancel _ (by omega)
    have h1 := c4373_hold fr pub segs h n hh j (h - 1) (by omega)
    have h2 := c2960_val fr pub segs h n D hh hD (j + 1) 0 hj (by omega)
    rw [e]
    simp only [c4373, pp3_end segs h n j (by omega) hh, h1, ih (by omega), Specie.Machines.ColBuilder.c2962]
    rw [← e] at *
    rw [hD, hdiv]
    simp only [Nat.add_zero, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at h2
    rw [h2]
    simp only [cntS]
    by_cases a : D (j + 1) = true <;> by_cases b : D j = true <;> simp [a, b]

theorem c4373_row (hh : 2 ≤ h) (hD : ∀ r, fr r 2954 = if D (r / h) = true then 1 else 0) (j i : Nat) (hj : j < segs) (hi : i < h) :
    c4373 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + i) = (cntS D j : Int) := by
  rw [c4373_hold fr pub segs h n hh j i hi, c4373_val fr pub segs h n D hh hD j hj]

end Specie.Machines.TxiTrace
