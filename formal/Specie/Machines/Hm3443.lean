import Specie.Gen.WitnessBool
import Specie.Machines.WitnessOf
import Specie.Machines.ConstructProbe
import Specie.Machines.EnvOf
import Specie.Machines.WitnessSel

/-!
Proves that the SDIGFOLD column (c3443) is 0 or 1 on the constructed trace.
c3443 = pp1 * (DEL + OUT * OPENED) + HOSTW * (pp40 + (pp41 + pp42) * (1 - SRGTX)),
with OUT = INS * ((1 - pp6) - SCB2 - SRELW). It is a bit for structural reasons:
  - the two summands live on different segment rows (pp1 at residue 1; pp40/41/42 at 2/3/4);
  - at residue 1 the op decides: a delete gives 1; an output gives (1 - pp6 - SCB2) * OPENED, and
    pp6 and SCB2 are never both set; a register-release would give -(pp6 + SCB2), which is 0
    because segment 0 and the second-coinbase segment are coinbases, never op 4;
  - OPENED (c2961) is a recurrence over DEL that stays in {0,1}.
-/

set_option maxRecDepth 100000

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.Hm3443

open Specie.Machines.ColBuilder Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf

theorem c2961_01 (free pp : Nat → Row) (pub : Row) (hd : ∀ r, free r 2954 = 0 ∨ free r 2954 = 1)
    (hp : ∀ r, pp r 3 = 0 ∨ pp r 3 = 1) (r : Nat) :
    c2961 free pp pub r = 0 ∨ c2961 free pp pub r = 1 := by
  induction r with
  | zero => simp [c2961]
  | succ r ih =>
    simp only [c2961]
    rcases hp r with h | h <;> rcases hd r with h' | h' <;> rcases ih with i | i <;> simp [h, h', i]

/-- The host-flag term c4379 of SDIGFOLD is 0 or 1, since its selectors sit on distinct row residues. -/
theorem c4379_01 (segs h n : Nat) (s : SelData) (h5 : 5 ≤ h)
    (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Row) (r : Nat) :
    c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
    c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 := by
  simp only [c4379]
  have e4380 : frOf (witOf s) wired r 4380 = if s.pSRGTX r then 1 else 0 := rfl
  have e5422 : frOf (witOf s) wired r 5422 = if s.pHOSTW r then 1 else 0 := by
    show (witOf s).HOSTW r = _; rfl
  rw [e5422, e4380, Specie.Machines.EnvOf.pp_40, Specie.Machines.EnvOf.pp_41, Specie.Machines.EnvOf.pp_42]
  by_cases p40 : 5 ≤ h ∧ r < segs * h ∧ r % h = 2
  · have c41 : ¬ (5 ≤ h ∧ r < segs * h ∧ r % h = 3) := by omega
    have c42 : ¬ (5 ≤ h ∧ r < segs * h ∧ r % h = 4) := by omega
    by_cases ho : s.pHOSTW r = true <;> simp [p40, c41, c42, ho]
  · by_cases p41 : 5 ≤ h ∧ r < segs * h ∧ r % h = 3
    · have c42 : ¬ (5 ≤ h ∧ r < segs * h ∧ r % h = 4) := by omega
      by_cases ho : s.pHOSTW r = true <;> by_cases sg : s.pSRGTX r = true <;> simp [p40, p41, c42, ho, sg]
    · by_cases p42 : 5 ≤ h ∧ r < segs * h ∧ r % h = 4
      · by_cases ho : s.pHOSTW r = true <;> by_cases sg : s.pSRGTX r = true <;> simp [p40, p41, p42, ho, sg]
      · simp [p40, p41, p42]

/-- SDIGFOLD (c3443) is 0 or 1 on every row of the constructed trace. -/
theorem sdigfold_01 (segs h n : Nat) (ss : List Specie.Protocol.ExecLink.OpSpec) (s : SelData)
    (hop : opPreds (otOf ss h) s) (hpl : PlaceRec ss h s) (h5 : 5 ≤ h)
    (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Row) (r : Nat) :
    c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
    c3443 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  obtain ⟨L, hs2, hs2'⟩ := hpl.scb2
  have hz := c2961_01 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub
    (fun r => by
      show (if s.pDEL r then (1:Int) else 0) = 0 ∨ (if s.pDEL r then (1:Int) else 0) = 1
      by_cases hh : s.pDEL r <;> simp [hh])
    (fun r => by
      rw [Specie.Machines.EnvOf.pp_3]; split_ifs <;> simp) r
  simp only [c3443, c2959, c4379]
  generalize c2961 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = z at hz ⊢
  have e2954 : frOf (witOf s) wired r 2954 = if s.pDEL r then 1 else 0 := rfl
  have e2955 : frOf (witOf s) wired r 2955 = if s.pINS r then 1 else 0 := rfl
  have e4375 : frOf (witOf s) wired r 4375 = if s.pSRELW r then 1 else 0 := rfl
  have e4608 : frOf (witOf s) wired r 4608 = if s.pSCB2 r then 1 else 0 := rfl
  have e5422 : frOf (witOf s) wired r 5422 = if s.pHOSTW r then 1 else 0 := by
    show (witOf s).HOSTW r = _; rfl
  have e4380 : frOf (witOf s) wired r 4380 = if s.pSRGTX r then 1 else 0 := rfl
  rw [e2954, e2955, e4375, e4608, e5422, e4380, Specie.Machines.EnvOf.pp_1, Specie.Machines.EnvOf.pp_6,
    Specie.Machines.EnvOf.pp_40, Specie.Machines.EnvOf.pp_41, Specie.Machines.EnvOf.pp_42]
  have o0 : r < h → otOf ss h r = some 1 := fun hr => by
    have hq : r / h = 0 := Nat.div_eq_of_lt hr
    have e : otOf ss h r = otOf ss h 0 := by simp [otOf, hq]
    rw [e]; exact hpl.ot0
  have o1 : r / h = 1 → 2 ≤ L → otOf ss h r = some 1 := fun hr hL => by
    have e : otOf ss h r = otOf ss h h := by simp [otOf, hr, Nat.div_self (by omega : 0 < h)]
    rw [e]; exact hs2' hL
  rw [hs2, hD, hI, hR]
  simp only [decide_eq_true_eq]
  generalize otOf ss h r = o at o0 o1 ⊢
  by_cases hA1 : r < segs * h ∧ r % h = 1
  · have c40 : ¬ (5 ≤ h ∧ r < segs * h ∧ r % h = 2) := by omega
    have c41 : ¬ (5 ≤ h ∧ r < segs * h ∧ r % h = 3) := by omega
    have c42 : ¬ (5 ≤ h ∧ r < segs * h ∧ r % h = 4) := by omega
    simp only [hA1, c40, c41, c42, if_true, if_false]
    rcases o with _ | k
    · simp
    · by_cases k0 : k = 0
      · subst k0; simp
      · by_cases k1 : k = 1
        · subst k1
          by_cases a : r < h
          · simp [a, Nat.div_eq_of_lt a]
          · by_cases b : r / h = 1 ∧ 2 ≤ L
            · simp [a, b]
            · rcases hz with hz | hz <;> simp [a, b, hz]
        · by_cases k4 : k = 4
          · subst k4
            have a : ¬ r < h := fun a => by have := o0 a; simp at this
            have b : ¬ (r / h = 1 ∧ 2 ≤ L) := fun b => by have := o1 b.1 b.2; simp at this
            simp [a, b]
          · simp [k0, k1, k4]
  · simp only [hA1, if_false]
    by_cases p40 : 5 ≤ h ∧ r < segs * h ∧ r % h = 2
    · have c41 : ¬ (5 ≤ h ∧ r < segs * h ∧ r % h = 3) := by omega
      have c42 : ¬ (5 ≤ h ∧ r < segs * h ∧ r % h = 4) := by omega
      by_cases ho : s.pHOSTW r = true <;> simp [p40, c41, c42, ho]
    · by_cases p41 : 5 ≤ h ∧ r < segs * h ∧ r % h = 3
      · have c42 : ¬ (5 ≤ h ∧ r < segs * h ∧ r % h = 4) := by omega
        by_cases ho : s.pHOSTW r = true <;> by_cases sg : s.pSRGTX r = true <;> simp [p40, p41, c42, ho, sg]
      · by_cases p42 : 5 ≤ h ∧ r < segs * h ∧ r % h = 4
        · by_cases ho : s.pHOSTW r = true <;> by_cases sg : s.pSRGTX r = true <;> simp [p40, p41, p42, ho, sg]
        · simp [p40, p41, p42]

end Specie.Machines.Hm3443
