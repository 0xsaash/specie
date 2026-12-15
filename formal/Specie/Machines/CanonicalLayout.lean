import Specie.Machines.TraceSemantics

/-!
Canonical layout of the block AIR's preprocessed columns, stated once as a proposition.

`Layout segs h pp` says what the preprocessed rows of the block circuit look like: `segs` segments
of `h` rows each, padded with all-zero rows to a power of two. It gives closed forms for the
segment selectors, the fold-row weights, the coinbase flag and the lane position columns.
Extract theorems take this as one premise rather than many bare cell hypotheses.
An executable test evaluates the real generator for the canonical shapes and checks these
closed forms cell by cell. A verifier may assume the layout because the fold pins the
selected class's preprocessed commitment (`FoldWelds.preprocessed_pinned`); that pin is
recorded there, not proved here.
-/

set_option linter.unusedVariables false

namespace Specie.Layout
open Specie.Trace

/-- Closed forms of the block circuit's preprocessed cells for `segs` segments of `h` rows. -/
structure Layout (segs h : Nat) (pp : Nat → Row) : Prop where
  two_le : 2 ≤ h
  sc0    : ∀ r, pp r 0 = if r < segs * h ∧ r % h = 0 then 1 else 0
  sc1    : ∀ r, pp r 1 = if r < segs * h ∧ r % h = 1 then 1 else 0
  sm     : ∀ r, pp r 2 = if r < segs * h ∧ 2 ≤ r % h then 1 else 0
  scb    : ∀ r, pp r 6 = if r < h then 1 else 0
  plo    : ∀ r, pp r 37 = if r < segs * h ∧ 2 ≤ r % h ∧ r % h < 18 then 2 ^ (r % h - 2) else 0
  phi    : ∀ r, pp r 38 = if r < segs * h ∧ 18 ≤ r % h then 2 ^ (r % h - 18) else 0
  fmid   : ∀ r, pp r 39 = if r < segs * h ∧ 2 ≤ r % h ∧ r % h + 1 < h then 1 else 0
  smlast : ∀ r, pp r 3 = if r < segs * h ∧ r % h = h - 1 then 1 else 0
  sgen   : ∀ r, pp r 7 = if r = 0 then 1 else 0
  sfin   : ∀ r, pp r 8 = if r + 1 = segs * h then 1 else 0
  lexp   : ∀ r, pp r 33 = if 19 ≤ h ∧ r < segs * h ∧ r % h = 2 then 1 else 0
  lfold  : ∀ r, pp r 34 = if 19 ≤ h ∧ r < segs * h ∧ 2 ≤ r % h ∧ r % h < 18 then 1 else 0
  lcmp   : ∀ r, pp r 35 = if 19 ≤ h ∧ r < segs * h ∧ r % h = 18 then 1 else 0
  p2     : ∀ r, pp r 40 = if 5 ≤ h ∧ r < segs * h ∧ r % h = 2 then 1 else 0
  p3     : ∀ r, pp r 41 = if 5 ≤ h ∧ r < segs * h ∧ r % h = 3 then 1 else 0
  p4     : ∀ r, pp r 42 = if 5 ≤ h ∧ r < segs * h ∧ r % h = 4 then 1 else 0
  scbc1  : ∀ r, pp r 32 = if r = 1 ∧ r < segs * h then 1 else 0
  is_seg1 : ∀ r, pp r 36 = if h ≤ r ∧ r < 2 * h ∧ r < segs * h then 1 else 0

variable {segs h : Nat} {pp : Nat → Row}

theorem Layout.sc0_zero (L : Layout segs h pp) (hpos : 0 < segs * h) : pp 0 0 = 1 := by
  rw [L.sc0, Nat.zero_mod]; split <;> omega

theorem Layout.sgen_zero (L : Layout segs h pp) : pp 0 7 = 1 := by
  rw [L.sgen]; split <;> omega

theorem Layout.sgen_succ (L : Layout segs h pp) (r : Nat) : pp (r + 1) 7 = 0 := by
  rw [L.sgen]; split <;> omega

theorem Layout.sfin_last_real (L : Layout segs h pp) (hpos : 0 < segs * h) : pp (segs * h - 1) 8 = 1 := by
  rw [L.sfin]; split <;> omega

theorem Layout.sfin_off (L : Layout segs h pp) (r : Nat) (hr : r + 1 ≠ segs * h) : pp r 8 = 0 := by
  rw [L.sfin]; split <;> omega

/-- Padding rows carry no segment-end flag. -/
theorem Layout.smlast_padding (L : Layout segs h pp) (r : Nat) (hr : segs * h ≤ r) : pp r 3 = 0 := by
  rw [L.smlast]; split <;> omega

theorem Layout.sc0_padding (L : Layout segs h pp) (r : Nat) (hr : segs * h ≤ r) : pp r 0 = 0 := by
  rw [L.sc0]; split <;> omega

/-- The last real row is a segment end. -/
theorem Layout.smlast_last_real (L : Layout segs h pp) (hpos : 0 < segs * h) : pp (segs * h - 1) 3 = 1 := by
  have h2 := L.two_le
  rw [L.smlast]
  split
  · omega
  · exfalso
    rename_i hn
    apply hn
    refine ⟨by omega, ?_⟩
    have hsegs : 0 < segs := by
      rcases Nat.eq_zero_or_pos segs with h0 | h0
      · subst h0; simp at hpos
      · exact h0
    have : segs * h - 1 = (segs - 1) * h + (h - 1) := by
      have := Nat.mul_pos hsegs (by omega : 0 < h)
      calc segs * h - 1 = (segs - 1 + 1) * h - 1 := by rw [Nat.sub_add_cancel hsegs]
        _ = (segs - 1) * h + h - 1 := by rw [Nat.succ_mul]
        _ = (segs - 1) * h + (h - 1) := by omega
    rw [this, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- SCBC1 is the product of the two selectors it abbreviates. -/
theorem Layout.scbc1_mul (L : Layout segs h pp) (r : Nat) : pp r 32 = pp r 1 * pp r 6 := by
  have h2 := L.two_le
  rw [L.scbc1, L.sc1, L.scb]
  by_cases hr1 : r = 1
  · subst hr1; simp [Nat.mod_eq_of_lt (by omega : 1 < h)]; split <;> simp_all <;> omega
  · simp only [hr1, false_and, if_false]
    by_cases hlt : r < h
    · rw [Nat.mod_eq_of_lt hlt]; simp [hlt, hr1]
    · simp [hlt]

/-- The coinbase segment 0 flag and the segment 1 flag are disjoint. -/
theorem Layout.scb_seg1_excl (L : Layout segs h pp) (r : Nat) : pp r 6 * pp r 36 = 0 := by
  rw [L.scb, L.is_seg1]; split <;> split <;> simp_all <;> omega

theorem Layout.end_of_next_start (L : Layout segs h pp) (r : Nat) (start : pp (r+1) 0 = 1) :
    pp r 3 = 1 := by
  have two := L.two_le
  have hstart : r+1 < segs*h ∧ (r+1) % h = 0 := by
    by_cases hb : r+1 < segs*h ∧ (r+1) % h = 0
    · exact hb
    · simp [L.sc0, hb] at start
  have rem := Nat.mod_lt r (by omega : 0 < h)
  have last : r % h = h-1 := by
    by_cases eqLast : r % h = h-1
    · exact eqLast
    · have lt : r % h + 1 < h := by omega
      have eq : (r+1) % h = r % h + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < h), Nat.mod_eq_of_lt lt]
      omega
  simp [L.smlast, show r < segs*h by omega, last]

end Specie.Layout
