import Specie.Machines.RailSem

/-!
The root register `c515..c526` across segments.
It starts at the parent root (`pub 0..11`), holds through a segment, and on the segment's last
fold row (`pp3`) loads the new perm's output `c478..c489`. So at every row of segment `j` it
carries the root left by segment `j - 1`.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.RailReg

open Specie.Machines.LockAuth
open Specie.Machines.ColBuilder (col)
open Specie.Gen.PubOfBlock (lb)

theorem reg_zero (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (l : Nat) (hl : l < 12) :
    col (515 + l) fr pp pub 0 = pub l := by
  interval_cases l <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c515, Specie.Machines.ColBuilder.c516, Specie.Machines.ColBuilder.c517, Specie.Machines.ColBuilder.c518, Specie.Machines.ColBuilder.c519, Specie.Machines.ColBuilder.c520, Specie.Machines.ColBuilder.c521, Specie.Machines.ColBuilder.c522, Specie.Machines.ColBuilder.c523, Specie.Machines.ColBuilder.c524, Specie.Machines.ColBuilder.c525, Specie.Machines.ColBuilder.c526]

theorem reg_succ (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r l : Nat) (hl : l < 12) :
    col (515 + l) fr pp pub (r + 1) = pp r 3 * fr r (478 + l) + (1 - pp r 3) * col (515 + l) fr pp pub r := by
  interval_cases l <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c515, Specie.Machines.ColBuilder.c516, Specie.Machines.ColBuilder.c517, Specie.Machines.ColBuilder.c518, Specie.Machines.ColBuilder.c519, Specie.Machines.ColBuilder.c520, Specie.Machines.ColBuilder.c521, Specie.Machines.ColBuilder.c522, Specie.Machines.ColBuilder.c523, Specie.Machines.ColBuilder.c524, Specie.Machines.ColBuilder.c525, Specie.Machines.ColBuilder.c526]

theorem pp3_seg (segs h n j x : Nat) (hjs : j < segs) (hx : x < h) :
    Specie.Machines.LayoutJoint.ppAll segs h n (j * h + x) 3 = if x = h - 1 then 1 else 0 := by
  have hlt : j * h + x < segs * h := by
    have : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjs
    rw [Nat.add_mul] at this; omega
  have hm : (j * h + x) % h = x := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hx
  rw [Specie.Machines.EnvOf.pp_3]
  simp only [hm, hlt, true_and]

/-- The register holds segment `j`'s entering root on every row of segment `j`. -/
theorem reg_chain (segs h n : Nat) (hh : 4 ≤ h) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (R : Nat → Word)
    (hpub : ∀ l, l < 12 → pub l = lb (R 0) l)
    (hout : ∀ j, j < segs → ∀ l, l < 12 → fr (j * h + (h - 1)) (478 + l) = lb (R (j + 1)) l) :
    ∀ j, j < segs → ∀ x, x < h → ∀ l, l < 12 →
      col (515 + l) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + x) = lb (R j) l := by
  intro j
  induction j with
  | zero =>
    intro hj x
    induction x with
    | zero => intro hx l hl; simpa [reg_zero _ _ pub l hl] using hpub l hl
    | succ x ihx =>
      intro hx l hl
      rw [show 0 * h + (x + 1) = (0 * h + x) + 1 by omega, reg_succ _ _ _ _ l hl, pp3_seg segs h n 0 x hj (by omega)]
      rw [if_neg (by omega)]
      simpa using ihx (by omega) l hl
  | succ j ihj =>
    intro hj x
    induction x with
    | zero =>
      intro hx l hl
      rw [show (j + 1) * h + 0 = (j * h + (h - 1)) + 1 by rw [Nat.add_mul]; omega, reg_succ _ _ _ _ l hl,
        pp3_seg segs h n j (h - 1) (by omega) (by omega), if_pos rfl, hout j (by omega) l hl]
      simp
    | succ x ihx =>
      intro hx l hl
      rw [show (j + 1) * h + (x + 1) = ((j + 1) * h + x) + 1 by omega, reg_succ _ _ _ _ l hl,
        pp3_seg segs h n (j + 1) x hj (by omega), if_neg (by omega)]
      simpa using ihx (by omega) l hl

end Specie.Machines.RailReg
