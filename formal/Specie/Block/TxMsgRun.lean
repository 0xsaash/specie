import Mathlib.Tactic

/-!
The TXMSG register holds the message of the run of deletes it was loaded for.

The TXMSG register loads the MSG lane at a delete's commit row when that delete is the first of
its run (c2962 = DEL * (1 - PREVDEL)) and holds otherwise. The message-lane constraints require
that at every delete's commit row the lane equals the register. For a later delete of a run the
register is the earlier load, so the lane is the same: a delete's lane depends only on its
transaction, and adjacent deletes share one. Stated over abstract columns and selectors, so it
does not depend on the block.
-/

set_option linter.unusedVariables false

namespace Specie.Block.TxMsgRun

theorem div_succ_wrap (r h : Nat) (hh : 0 < h) (hm : r % h = h - 1) : (r + 1) / h = r / h + 1 := by
  have h1 := Nat.div_add_mod r h
  have h2 := Nat.mod_lt r hh
  have e : (r / h + 1) * h = h * (r / h) + h := by ring
  have e2 : (r / h + 1 + 1) * h = h * (r / h) + h + h := by ring
  apply Nat.div_eq_of_lt_le
  · rw [e]; omega
  · show r + 1 < (r / h + 1).succ * h
    rw [Nat.succ_eq_add_one, e2]; omega

theorem div_succ_same (r h : Nat) (hh : 0 < h) (hm : r % h ≠ h - 1) : (r + 1) / h = r / h := by
  have h1 := Nat.div_add_mod r h
  have h2 := Nat.mod_lt r hh
  have e : r / h * h = h * (r / h) := by ring
  have e2 : (r / h).succ * h = h * (r / h) + h := by rw [Nat.succ_eq_add_one]; ring
  apply Nat.div_eq_of_lt_le
  · rw [e]; omega
  · rw [e2]; omega

variable (h segs : Nat) (pp0 pp3 DEL c2960 c2962 m cT : Nat → Int) (isDel : Nat → Bool) (txi : Nat → Nat)

/-- PREVDEL (c2960) at a row of segment k >= 1 is whether segment k - 1 is a delete. -/
theorem prevdel (hh : 2 ≤ h)
    (hp3 : ∀ r, pp3 r = if r < segs * h ∧ r % h = h - 1 then 1 else 0)
    (hD : ∀ r, DEL r = if isDel (r / h) then 1 else 0)
    (h0 : c2960 0 = 0) (hs : ∀ r, c2960 (r + 1) = pp3 r * DEL r + (1 - pp3 r) * c2960 r) :
    ∀ r, r < segs * h → c2960 r = if 1 ≤ r / h ∧ isDel (r / h - 1) = true then 1 else 0 := by
  intro r
  induction r with
  | zero => intro _; rw [h0]; simp
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    rw [hs, hp3, hD]
    have hmod := Nat.mod_lt r (show 0 < h by omega)
    by_cases hm : r % h = h - 1
    · have hdiv : (r + 1) / h = r / h + 1 := div_succ_wrap r h (by omega) hm
      have hc : r < segs * h ∧ r % h = h - 1 := ⟨by omega, hm⟩
      rw [hdiv]
      simp [hc]
    · have hdiv : (r + 1) / h = r / h := div_succ_same r h (by omega) hm
      have hc : ¬ (r < segs * h ∧ r % h = h - 1) := fun hh' => hm hh'.2
      rw [hdiv]
      simp [hc, ih]

/-- The register at a delete's commit row equals the lane. -/
theorem run (hh : 2 ≤ h)
    (hp0 : ∀ r, pp0 r = if r < segs * h ∧ r % h = 0 then 1 else 0)
    (hp3 : ∀ r, pp3 r = if r < segs * h ∧ r % h = h - 1 then 1 else 0)
    (hD : ∀ r, DEL r = if isDel (r / h) then 1 else 0)
    (h60 : c2960 0 = 0) (hs60 : ∀ r, c2960 (r + 1) = pp3 r * DEL r + (1 - pp3 r) * c2960 r)
    (h62 : ∀ r, c2962 r = DEL r * (1 - c2960 r))
    (hseed : cT 0 = m 0) (hstep : ∀ r, cT (r + 1) = (c2962 (r + 1) * pp0 (r + 1)) * m (r + 1) + (1 - c2962 (r + 1) * pp0 (r + 1)) * cT r)
    (hseg : ∀ q, isDel q = true → q < segs)
    (hrun : ∀ q, isDel (q + 1) = true → isDel q = true → txi (q + 1) = txi q)
    (hm : ∀ q q', isDel q = true → isDel q' = true → txi q = txi q' → m (q * h) = m (q' * h)) :
    ∀ q, isDel q = true → cT (q * h) = m (q * h) := by
  have hpv := prevdel h segs pp3 DEL c2960 isDel hh hp3 hD h60 hs60
  have hold : ∀ q j, j < h → cT (q * h + j) = cT (q * h) ∨ (∃ j', 0 < j' ∧ j' ≤ j ∧ pp0 (q * h + j') ≠ 0) := by
    intro q j
    induction j with
    | zero => intro _; left; simp
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h1 | h2
      · by_cases hz : pp0 (q * h + (j + 1)) = 0
        · left
          have : q * h + (j + 1) = (q * h + j) + 1 := by ring
          have hz' := hz
          rw [this] at hz'
          rw [this, hstep, hz']; simp [h1]
        · right; exact ⟨j + 1, by omega, le_refl _, hz⟩
      · obtain ⟨j', a, b, c⟩ := h2
        right; exact ⟨j', a, by omega, c⟩
  have pp0_mid : ∀ q j, 0 < j → j < h → pp0 (q * h + j) = 0 := by
    intro q j hj0 hj
    rw [hp0]
    have : (q * h + j) % h = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have hne : ¬ ((q * h + j) < segs * h ∧ (q * h + j) % h = 0) := fun hh' => by rw [this] at hh'; omega
    simp only [hne, ↓reduceIte]
  intro q
  induction q with
  | zero => intro _; simp [hseed]
  | succ q ih =>
    intro hq
    have hqs := hseg (q + 1) hq
    have hr : (q + 1) * h < segs * h := by nlinarith
    have hmod : ((q + 1) * h) % h = 0 := Nat.mul_mod_left _ _
    have hdiv : ((q + 1) * h) / h = q + 1 := Nat.mul_div_cancel _ (by omega)
    have hpv' := hpv ((q + 1) * h) hr
    rw [hdiv] at hpv'
    have e0 : pp0 ((q + 1) * h) = 1 := by rw [hp0]; simp [hr, hmod]
    have eD : DEL ((q + 1) * h) = 1 := by rw [hD, hdiv]; simp [hq]
    have hge : h ≤ (q + 1) * h := Nat.le_mul_of_pos_left h (Nat.succ_pos q)
    have hstart : (q + 1) * h = ((q + 1) * h - 1) + 1 := by omega
    by_cases hprev : isDel q = true
    ·
      have e60 : c2960 ((q + 1) * h) = 1 := by rw [hpv']; simp [hprev]
      have e62 : c2962 ((q + 1) * h) = 0 := by rw [h62, eD, e60]; ring
      have hh1 : cT ((q + 1) * h) = cT (q * h) := by
        rcases hold q (h - 1) (by omega) with h1 | ⟨j', a, b, c⟩
        · have : q * h + (h - 1) + 1 = (q + 1) * h := by
            have : (q + 1) * h = q * h + h := by ring
            omega
          have e62' : c2962 (q * h + (h - 1) + 1) = 0 := by rw [this]; exact e62
          rw [← this, hstep, e62']; simp [h1]
        · exfalso; exact c (pp0_mid q j' a (by omega))
      rw [hh1, ih hprev]
      exact hm q (q + 1) hprev hq (hrun q hq hprev).symm
    ·
      have e60 : c2960 ((q + 1) * h) = 0 := by rw [hpv']; simp [hprev]
      have e62 : c2962 ((q + 1) * h) = 1 := by rw [h62, eD, e60]; ring
      rw [hstart, hstep]
      have : (q + 1) * h - 1 + 1 = (q + 1) * h := hstart.symm
      rw [this, e62, e0]; simp
end Specie.Block.TxMsgRun
