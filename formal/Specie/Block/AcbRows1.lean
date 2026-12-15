import Specie.Block.TxExact
import Specie.Block.FloorRows

/-!
Closed forms for the block's non-resetting accumulators.

The coinbase amounts' low and high limb accumulators (c531, c532) add a per-row value at the
first row of each coinbase segment, and the release counter (c5388) is bumped at each segment's
last row. At the block's last row each is the plain sum of its per-segment weights.
acc_first and acc_last prove this for the two update shapes; runSum_snoc is the helper that
extends a prefix sum by one term.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.AcbRows1

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact

/-- The sum over the first m + 1 weights is the sum over m plus weight m. -/
theorem runSum_snoc (W : Nat → Int) (m : Nat) : runSum W 0 (m + 1) = runSum W 0 m + W m := by
  rw [runSum_add W 0 m 1]
  simp [runSum_succ, runSum_zero]

/-- A first-row accumulator equals the sum of segment weights up to the current segment. -/
theorem acc_first (segs h n : Nat) (hh : 2 ≤ h) (A Vrow Wseg : Nat → Int)
    (hA0 : A 0 = Vrow 0)
    (hA : ∀ r, A (r + 1) = A r + (Specie.Machines.LayoutJoint.ppAll segs h n) (r + 1) 0 * Vrow (r + 1))
    (hrow : ∀ q, q < segs → Vrow (q * h) = Wseg q) :
    (∀ q, q < segs → ∀ x, x < h → A (q * h + x) = runSum Wseg 0 (q + 1)) := by
  have inner : ∀ q, q < segs → ∀ x, x < h → A (q * h + x) = A (q * h) := by
    intro q hq x
    induction x with
    | zero => intro _; rfl
    | succ x ih =>
      intro hx
      have hp : Specie.Machines.LayoutJoint.ppAll segs h n (q * h + x + 1) 0 = 0 := Specie.Block.TxCounts.pp0_inner segs h n hh q (x + 1) (by omega) hx
      show A (q * h + x + 1) = _
      rw [hA, hp, zero_mul, add_zero]
      exact ih (by omega)
  have first : ∀ q, q < segs → A (q * h) = runSum Wseg 0 (q + 1) := by
    intro q
    induction q with
    | zero =>
      intro hq
      rw [Nat.zero_mul, hA0, ← Nat.zero_mul h, hrow 0 hq]
      simp [runSum, List.range_succ]
    | succ q ih =>
      intro hq
      have hx : (q + 1) * h = (q * h + (h - 1)) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hx, hA, inner q (by omega) (h - 1) (by omega), ih (by omega), ← hx,
        Specie.Block.TxCounts.pp0_first segs h n hh (q + 1) hq, one_mul, hrow (q + 1) hq]
      exact (runSum_snoc Wseg (q + 1)).symm
  intro q hq x hx
  rw [inner q hq x hx, first q hq]

/-- A last-row accumulator plus that row's value equals the sum of weights through the segment. -/
theorem acc_last (segs h n : Nat) (hh : 2 ≤ h) (A Vrow Wseg : Nat → Int)
    (hA0 : A 0 = 0)
    (hA : ∀ r, A (r + 1) = (Specie.Machines.LayoutJoint.ppAll segs h n) r 3 * (A r + Vrow r) + (1 - (Specie.Machines.LayoutJoint.ppAll segs h n) r 3) * A r)
    (hrow : ∀ q, q < segs → Vrow (q * h + (h - 1)) = Wseg q) :
    (∀ q, q < segs → A (q * h + (h - 1)) + Vrow (q * h + (h - 1)) = runSum Wseg 0 (q + 1)) := by
  have inner : ∀ q, q < segs → ∀ x, x < h → A (q * h + x) = A (q * h) := by
    intro q hq x
    induction x with
    | zero => intro _; rfl
    | succ x ih =>
      intro hx
      have hp : Specie.Machines.LayoutJoint.ppAll segs h n (q * h + x) 3 = 0 := Specie.Block.TxCounts.pp3_inner segs h n hh q x (by omega)
      show A (q * h + x + 1) = _
      rw [hA, hp]
      simp only [zero_mul, zero_add, sub_zero, one_mul]
      exact ih (by omega)
  have first : ∀ q, q ≤ segs → A (q * h) = runSum Wseg 0 q := by
    intro q
    induction q with
    | zero => intro _; rw [Nat.zero_mul, hA0]; simp [runSum]
    | succ q ih =>
      intro hq
      have hx : (q + 1) * h = (q * h + (h - 1)) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hx, hA, Specie.Block.TxCounts.pp3_last segs h n hh q (by omega), inner q (by omega) (h - 1) (by omega), ih (by omega)]
      simp only [one_mul, sub_self, zero_mul, add_zero]
      rw [hrow q (by omega)]
      exact (runSum_snoc Wseg q).symm
  intro q hq
  rw [inner q hq (h - 1) (by omega), first q (by omega), hrow q hq]
  exact (runSum_snoc Wseg q).symm

end Specie.Block.AcbRows1
