import Specie.Machines.CanonFree
import Specie.Block.CanonPP
import Specie.Block.CanonBatch

/-!
Builds `CanonEnv` for the constructed trace: the free half (`CanonFree`), the
preprocessed half (`CanonPP`), the public inputs, and the exclusivity of the lock, release and
register flags. The final theorem `canonEnv_of` assembles these pieces; the smaller lemmas
establish the selector facts about segment starts, ends and row 1 that it needs.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.CanonEnvOf

open Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Machines.CanonRange Specie.Machines.CanonFree Specie.Block.CanonPP

theorem fdisj_of {s : SelData} {ot : Specie.Machines.WitnessOps.OpAt} (hp : opPreds ot s) (wired : Nat → Nat → Specie.Poseidon2.St) (r a b : Nat)
    (hab : (a, b) ∈ canonFDisj) : frOf (witOf s) wired r a = 0 ∨ frOf (witOf s) wired r b = 0 := by
  obtain ⟨hD, hI, hM, hL, hG, hR, -⟩ := hp
  have e2954 : frOf (witOf s) wired r 2954 = if s.pDEL r then 1 else 0 := rfl
  have e2955 : frOf (witOf s) wired r 2955 = if s.pINS r then 1 else 0 := rfl
  have e2969 : frOf (witOf s) wired r 2969 = if s.pMAT r then 1 else 0 := rfl
  have e4374 : frOf (witOf s) wired r 4374 = if s.pSLOCKW r then 1 else 0 := rfl
  have e4375 : frOf (witOf s) wired r 4375 = if s.pSRELW r then 1 else 0 := rfl
  have e4376 : frOf (witOf s) wired r 4376 = if s.pSREGW r then 1 else 0 := rfl
  simp only [canonFDisj, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp only [e2954, e2955, e2969, e4374, e4375, e4376, hD, hI, hM, hL, hG, hR]
  all_goals (rcases hv : ot r with _ | v <;> simp [hv] <;> omega)

theorem p32a_of (segs h n r : Nat) (hh2 : 2 ≤ h) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 32 ≤ Specie.Machines.LayoutJoint.ppAll segs h n r 6 := by
  rw [cpp_32, cpp_6]
  split_ifs <;> first | omega | simp_all

theorem p32b_of (segs h n r : Nat) (hh2 : 2 ≤ h) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 32 ≤ Specie.Machines.LayoutJoint.ppAll segs h n r 1 := by
  rw [cpp_32, cpp_1]
  by_cases h1 : r = 1 ∧ r < segs * h
  · have h3 : r % h = 1 := by rw [h1.1]; exact Nat.mod_eq_of_lt (by omega)
    rw [if_pos h1, if_pos ⟨h1.2, h3⟩]
  · rw [if_neg h1]
    split_ifs <;> omega

/-- The segment-end selector fires once per segment, inside the `segs` segments. -/
theorem q3_of (segs h n r : Nat) (hh2 : 2 ≤ h) (hr : Specie.Machines.LayoutJoint.ppAll segs h n r 3 = 1) :
    (r + 1) / h = r / h + 1 ∧ r / h < segs := by
  rw [cpp_3] at hr
  by_cases hc : r < segs * h ∧ r % h = h - 1
  · refine ⟨?_, (Nat.div_lt_iff_lt_mul (by omega)).2 hc.1⟩
    have hm : (r + 1) % h = 0 := by
      rw [Nat.add_mod, hc.2, Nat.mod_eq_of_lt (show 1 < h by omega)]
      have : h - 1 + 1 = h := by omega
      rw [this, Nat.mod_self]
    rw [Nat.succ_div, if_pos (Nat.dvd_of_mod_eq_zero hm)]
  · rw [if_neg hc] at hr; exact absurd hr (by norm_num)

/-- The segment-start selector at the next row fires once per segment, inside the segments. -/
theorem q0_of (segs h n r : Nat) (hh2 : 2 ≤ h) (hr : Specie.Machines.LayoutJoint.ppAll segs h n (r + 1) 0 = 1) :
    (r + 1) / h = r / h + 1 ∧ r / h < segs := by
  rw [cpp_0] at hr
  by_cases hc : r + 1 < segs * h ∧ (r + 1) % h = 0
  · have hd : h ∣ r + 1 := Nat.dvd_of_mod_eq_zero hc.2
    have h1 : (r + 1) / h = r / h + 1 := by rw [Nat.succ_div, if_pos hd]
    have h2 : (r + 1) / h < segs := (Nat.div_lt_iff_lt_mul (by omega)).2 hc.1
    exact ⟨h1, by omega⟩
  · rw [if_neg hc] at hr; exact absurd hr (by norm_num)

/-- The amount limbs at a segment start. -/
theorem lim_of {s : SelData} {ot : Specie.Machines.WitnessOps.OpAt} (hp : opPreds ot s) (wired : Nat → Nat → Specie.Poseidon2.St) (segs h n : Nat) (hh0 : 0 < h)
    (hlim : ∀ r, r % h = 0 → (ot r = some 0 ∨ ot r = some 1 ∨ ot r = some 3) →
      0 ≤ s.dINO r 0 ∧ s.dINO r 0 < 65536 ∧ 0 ≤ s.dINO r 1 ∧ s.dINO r 1 < 65536) :
    ∀ r, (Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1 ∨ r = 0) →
      (frOf (witOf s) wired r 2954 = 1 ∨ (frOf (witOf s) wired r 2955 = 1 ∧ frOf (witOf s) wired r 4375 = 0) ∨ frOf (witOf s) wired r 4374 = 1) →
      0 ≤ frOf (witOf s) wired r 0 ∧ frOf (witOf s) wired r 0 < 65536 ∧ 0 ≤ frOf (witOf s) wired r 1 ∧ frOf (witOf s) wired r 1 < 65536 := by
  intro r hr hfl
  obtain ⟨hD, hI, -, hL, -, hR, -⟩ := hp
  have e2954 : frOf (witOf s) wired r 2954 = if s.pDEL r then 1 else 0 := rfl
  have e2955 : frOf (witOf s) wired r 2955 = if s.pINS r then 1 else 0 := rfl
  have e4375 : frOf (witOf s) wired r 4375 = if s.pSRELW r then 1 else 0 := rfl
  have e4374 : frOf (witOf s) wired r 4374 = if s.pSLOCKW r then 1 else 0 := rfl
  have hm : r % h = 0 := by
    rcases hr with hr | hr
    · rw [cpp_0] at hr
      by_cases hc : r < segs * h ∧ r % h = 0
      · exact hc.2
      · rw [if_neg hc] at hr; exact absurd hr (by norm_num)
    · subst hr; exact Nat.zero_mod h
  have hop : ot r = some 0 ∨ ot r = some 1 ∨ ot r = some 3 := by
    rw [e2954, e2955, e4375, e4374, hD, hI, hR, hL] at hfl
    rcases hfl with h1 | ⟨h1, h2⟩ | h1
    · left; by_contra hn; simp [hn] at h1
    · right; left
      by_contra hn
      by_cases h4 : ot r = some 4
      · simp [h4] at h2
      · simp [hn, h4] at h1
    · right; right; by_contra hn; simp [hn] at h1
  exact hlim r hm hop

/-- The row-1 selector fires once per segment, inside the `segs` segments. -/
theorem q1_of (segs h n r : Nat) (hh : 3 ≤ h) (hr : Specie.Machines.LayoutJoint.ppAll segs h n r 1 = 1) :
    (r + 1 + h - 2) / h = (r + h - 2) / h + 1 ∧ (r + h - 2) / h < segs := by
  rw [cpp_1] at hr
  by_cases hc : r < segs * h ∧ r % h = 1
  · obtain ⟨hlt, hm⟩ := hc
    have e := Nat.div_add_mod r h
    rw [hm] at e
    have hpos : 0 < h := by omega
    generalize hP : h * (r / h) = P at e
    have e1 : r + h - 2 = h * (r / h) + (h - 1) := by rw [hP]; omega
    have e2 : r + 1 + h - 2 = h * (r / h) + h := by rw [hP]; omega
    have d1 : (r + h - 2) / h = r / h := by
      rw [e1, Nat.mul_add_div hpos]
      simp [Nat.div_eq_of_lt (show h - 1 < h by omega)]
    have d2 : (r + 1 + h - 2) / h = r / h + 1 := by
      rw [e2, show h * (r / h) + h = h * (r / h + 1) by ring]
      exact Nat.mul_div_cancel_left _ hpos
    refine ⟨by rw [d1, d2], by rw [d1]; exact (Nat.div_lt_iff_lt_mul hpos).2 hlt⟩
  · rw [if_neg hc] at hr; exact absurd hr (by norm_num)

/-- The last row of a segment is not row 0 of the previous row's segment. -/
theorem x03_of (segs h n r : Nat) (hh4 : 4 ≤ h) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 0 + Specie.Machines.LayoutJoint.ppAll segs h n (r + 1) 3 ≤ 1 := by
  rw [cpp_0, cpp_3]
  have h1 : 1 % h = 1 := Nat.mod_eq_of_lt (by omega)
  by_cases a : r < segs * h ∧ r % h = 0
  · by_cases b : r + 1 < segs * h ∧ (r + 1) % h = h - 1
    · exfalso
      have : (r + 1) % h = 1 := by rw [Nat.add_mod, a.2, Nat.zero_add, h1, Nat.mod_eq_of_lt (show 1 < h by omega)]
      have := b.2
      omega
    · rw [if_pos a, if_neg b]; omega
  · rw [if_neg a]; split_ifs <;> omega

theorem x13_of (segs h n r : Nat) (hh4 : 4 ≤ h) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 1 + Specie.Machines.LayoutJoint.ppAll segs h n (r + 1) 3 ≤ 1 := by
  rw [cpp_1, cpp_3]
  have h1 : 1 % h = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % h = 2 := Nat.mod_eq_of_lt (by omega)
  by_cases a : r < segs * h ∧ r % h = 1
  · by_cases b : r + 1 < segs * h ∧ (r + 1) % h = h - 1
    · exfalso
      have : (r + 1) % h = 2 := by rw [Nat.add_mod, a.2, h1]; exact h2
      have := b.2
      omega
    · rw [if_pos a, if_neg b]; omega
  · rw [if_neg a]; split_ifs <;> omega

/-- The insert-class flag covers three different op types: two coinbase segments and release. -/
theorem side6_of {s : SelData} {ot : Specie.Machines.WitnessOps.OpAt} (hp : opPreds ot s) (wired : Nat → Nat → Specie.Poseidon2.St)
    (segs h n : Nat) (hfirst : ∀ r, r < h → ot r = some 1) (hscb : ∀ r, s.pSCB2 r = true → h ≤ r ∧ ot r = some 1) (r : Nat) :
    frOf (witOf s) wired r 4608 + frOf (witOf s) wired r 4375 + Specie.Machines.LayoutJoint.ppAll segs h n r 6 ≤ frOf (witOf s) wired r 2955 := by
  obtain ⟨-, hI, -, -, -, hR, -⟩ := hp
  have e2955 : frOf (witOf s) wired r 2955 = if s.pINS r then 1 else 0 := rfl
  have e4375 : frOf (witOf s) wired r 4375 = if s.pSRELW r then 1 else 0 := rfl
  have e4608 : frOf (witOf s) wired r 4608 = if s.pSCB2 r then 1 else 0 := rfl
  rw [e2955, e4375, e4608, cpp_6]
  have hi : s.pINS r = decide (ot r = some 1 ∨ ot r = some 4) := by rw [hI]
  have hr : s.pSRELW r = decide (ot r = some 4) := by rw [hR]
  have i1 : s.pSCB2 r = true → s.pINS r = true := fun a => by rw [hi]; simp [(hscb r a).2]
  have i2 : r < h → s.pINS r = true := fun b => by rw [hi]; simp [hfirst r b]
  have i3 : s.pSRELW r = true → s.pINS r = true := fun c => by
    have : ot r = some 4 := by rw [hr] at c; simpa using c
    rw [hi]; simp [this]
  have x1 : s.pSCB2 r = true → ¬ r < h := fun a => by have := (hscb r a).1; omega
  have x2 : s.pSCB2 r = true → s.pSRELW r = false := fun a => by rw [hr]; simp [(hscb r a).2]
  have x3 : r < h → s.pSRELW r = false := fun b => by rw [hr]; simp [hfirst r b]
  split_ifs <;> simp_all

/-- `CanonEnv` holds for the constructed trace. -/
theorem canonEnv_of {s : SelData} {ot : Specie.Machines.WitnessOps.OpAt} (S : SelCanon s) (hp : opPreds ot s) (wired : Nat → Nat → Specie.Poseidon2.St)
    (segs h n : Nat) (hh0 : 0 < h) (hh32 : h ≤ 32) (hh2 : 2 ≤ h) (hh4 : 4 ≤ h) (hh3 : 3 ≤ h) (hsegs : segs ≤ 8191)
    (hlim : ∀ r, r % h = 0 → (ot r = some 0 ∨ ot r = some 1 ∨ ot r = some 3) →
      0 ≤ s.dINO r 0 ∧ s.dINO r 0 < 65536 ∧ 0 ≤ s.dINO r 1 ∧ s.dINO r 1 < 65536)
    (hfirst : ∀ r, r < h → ot r = some 1) (hscb : ∀ r, s.pSCB2 r = true → h ≤ r ∧ ot r = some 1) (pub : Specie.Machines.ColBuilder.Row) (hpub : ∀ k, 0 ≤ pub k ∧ pub k < 2130706433) :
    CanonEnv (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub where
  fval := fun r c => frOf_canon S wired r c
  fbit := fun r c hc => frOf_bit s S wired r c hc
  pubr := hpub
  pbit := fun r k hk => Specie.Block.CanonPP.pbit segs h n r k hk
  pr37 := fun r => prange_37 segs h n r hh0 hh32
  pr38 := fun r => prange_38 segs h n r hh0 hh32
  pr43 := fun r => prange_43 segs h n r hh0 hh32
  pr50 := fun r => prange_50 segs h n r hh0 hh32
  pr51 := fun r => prange_51 segs h n r hh0 hh32
  pr60 := fun r => prange_60 segs h n r hh0 hh32
  side6 := side6_of hp wired segs h n hfirst hscb
  p32a := fun r => p32a_of segs h n r hh2
  p32b := fun r => p32b_of segs h n r hh2
  hq := ⟨fun r => r / h, segs, hsegs, fun r hr => q3_of segs h n r hh2 hr, fun r hr => q0_of segs h n r hh2 hr, fun r => Nat.div_le_div_right (Nat.le_succ r)⟩
  hq1 := ⟨fun r => (r + h - 2) / h, segs, hsegs, fun r hr => q1_of segs h n r hh3 hr, fun r => Nat.div_le_div_right (by omega)⟩
  geo := fun r hr => Specie.Block.CanonBatch.geo_of segs h n r hr
  hw := ⟨fun r => Specie.Block.CanonBatch.posW (r % 256), fun r => Specie.Block.CanonBatch.posW_bound _, fun r hr => Specie.Block.CanonBatch.hw_gate segs h n r hr,
    fun r h0 h55 => Specie.Block.CanonBatch.hw_hold segs h n r h0 h55⟩
  lim := lim_of hp wired segs h n hh0 hlim
  i5391 := fun r => ⟨(frOf_canon S wired r 5391).1, by rw [Specie.Machines.WitnessOf.at_5391]; exact S.dIDXLO_lt r⟩
  i5392 := fun r => ⟨(frOf_canon S wired r 5392).1, by rw [Specie.Machines.WitnessOf.at_5392]; exact S.dIDXHI_lt r⟩
  x03 := fun r => x03_of segs h n r hh4
  x13 := fun r => x13_of segs h n r hh4
  pdisj := by
    intro r a b hab
    simp only [canonPPDisj, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact pdisj_0_1 segs h n r
    · exact pdisj_0_2 segs h n r
    · exact pdisj_1_0 segs h n r
    · exact pdisj_1_40 segs h n r
    · exact pdisj_1_41 segs h n r
    · exact pdisj_1_42 segs h n r
    · exact pdisj_2_0 segs h n r
    · exact pdisj_2_1 segs h n r
    · exact pdisj_40_41 segs h n r
    · exact pdisj_40_42 segs h n r
    · exact pdisj_41_42 segs h n r
    · exact pdisj_44_45 segs h n r
    · exact pdisj_52_49 segs h n r
    · exact pdisj_59_61 segs h n r
  fdisj := fun r a b hab => fdisj_of hp wired r a b hab

end Specie.Block.CanonEnvOf
