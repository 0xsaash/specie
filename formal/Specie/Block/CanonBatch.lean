import Specie.Machines.LayoutJoint

/-!
Weights of the signature-batch schedule: the two facts about preprocessed columns that
`CanonEnv` carries. `geo`: inside a word (`pp 49` fires, rows 0..6 of 8) the digit weight
`pp 50 = 4^(r mod 8)` is positive and the next row's weight is four times it, so a base-4
accumulator that resets at the end of each word stays below the current weight. `hw`: the running
total of the checksum weights `pp 51` on the gate rows (`pp 44 + pp 45`, rows 0..131 of a chain)
is a function of the row in the chain, at most 213, that grows by exactly `pp 51` on a gate row
and does not fall on a hold row (`pp 55`).
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.CanonBatch

open Specie.Machines.LayoutJoint

theorem p44 (segs h n r : Nat) : ppAll segs h n r 44 = if r < n * 256 ∧ r % 256 = 0 then 1 else 0 := rfl
theorem p45 (segs h n r : Nat) : ppAll segs h n r 45 = if r < n * 256 ∧ 1 ≤ r % 256 ∧ r % 256 ≤ 131 then 1 else 0 := rfl
theorem p49 (segs h n r : Nat) : ppAll segs h n r 49 = if r < n * 256 ∧ r % 256 < 128 ∧ r % 256 % 8 ≠ 7 then 1 else 0 := rfl
theorem p50 (segs h n r : Nat) : ppAll segs h n r 50 = if r < n * 256 ∧ r % 256 < 128 then ((4 ^ (r % 256 % 8) : Nat) : Int) else 0 := rfl
theorem p51 (segs h n r : Nat) : ppAll segs h n r 51 =
    (if r < n * 256 ∧ r % 256 < 128 then 1
     else if r < n * 256 ∧ 128 ≤ r % 256 ∧ r % 256 < 133 then ((4 ^ (r % 256 - 128) : Nat) : Int) else 0) := rfl
theorem p55 (segs h n r : Nat) : ppAll segs h n r 55 = if r < n * 256 ∧ r % 256 ≠ 255 then 1 else 0 := rfl

/-- Inside a word the digit weight is positive and the next row's weight is four times it. -/
theorem geo_of (segs h n r : Nat) (hr : ppAll segs h n r 49 = 1) :
    1 ≤ ppAll segs h n r 50 ∧ ppAll segs h n (r + 1) 50 = 4 * ppAll segs h n r 50 := by
  rw [p49] at hr
  by_cases hc : r < n * 256 ∧ r % 256 < 128 ∧ r % 256 % 8 ≠ 7
  · obtain ⟨h1, h2, h3⟩ := hc
    have e1 : (r + 1) % 256 < 128 := by omega
    have e2 : (r + 1) % 256 % 8 = r % 256 % 8 + 1 := by omega
    have e3 : r + 1 < n * 256 := by omega
    rw [p50, p50, if_pos ⟨h1, h2⟩, if_pos ⟨e3, e1⟩, e2, Nat.pow_succ]
    refine ⟨by exact_mod_cast Nat.one_le_pow _ _ (by norm_num), by push_cast; ring⟩
  · rw [if_neg hc] at hr; exact absurd hr (by norm_num)

/-- The running total of the checksum weights after k rows of a chain. -/
def posW (k : Nat) : Int :=
  if k ≤ 128 then (k : Int) else if k = 129 then 129 else if k = 130 then 133 else if k = 131 then 149 else 213

theorem posW_bound (k : Nat) : 0 ≤ posW k ∧ posW k ≤ 213 := by
  unfold posW; split_ifs <;> omega

/-- On a gate row the running total grows by that row's checksum weight. -/
theorem hw_gate (segs h n r : Nat) (hr : ppAll segs h n r 44 + ppAll segs h n r 45 = 1) :
    posW ((r + 1) % 256) = posW (r % 256) + ppAll segs h n r 51 := by
  rw [p44, p45] at hr
  by_cases hn : r < n * 256
  · have hk : r % 256 ≤ 131 := by
      by_contra hk
      rw [if_neg (by omega), if_neg (by omega)] at hr
      omega
    rw [p51]
    generalize hq : r % 256 = k at hk
    have e : (r + 1) % 256 = k + 1 := by omega
    rw [e]
    by_cases hk1 : k < 128
    · rw [if_pos ⟨hn, hk1⟩]; unfold posW; split_ifs <;> omega
    · rw [if_neg (by omega), if_pos ⟨hn, by omega, by omega⟩]
      unfold posW
      interval_cases k <;> simp
  · rw [if_neg (by omega), if_neg (by omega)] at hr
    omega

/-- On a hold row the running total does not fall. -/
theorem hw_hold (segs h n r : Nat) (h0 : ppAll segs h n r 44 + ppAll segs h n r 45 = 0) (h55 : ppAll segs h n r 55 = 1) :
    posW (r % 256) ≤ posW ((r + 1) % 256) := by
  rw [p44, p45] at h0
  rw [p55] at h55
  by_cases hn : r < n * 256
  · have hk : 132 ≤ r % 256 := by
      by_contra hk
      rw [if_pos (by omega)] at h0
      first | omega | (split_ifs at h0 <;> omega)
    have hk2 : r % 256 ≠ 255 := by
      by_contra hk2
      rw [if_neg (by omega)] at h55; omega
    have e : (r + 1) % 256 = r % 256 + 1 := by omega
    rw [e]; unfold posW
    split_ifs <;> omega
  · rw [if_neg (by omega)] at h55; omega

end Specie.Block.CanonBatch
