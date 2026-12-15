import Specie.Machines.Hm3443
import Specie.Machines.HbOf

/-!
The output-floor window flag and its pieces are 0/1 on the constructed trace.
c2959 = INS * ((1 - pp6) - SCB2 - SRELW) is the ordinary-output indicator: the coinbase
segments 0 and 1 are op 1, never op 4, and never both set. c2965 latches it at each
segment's last row, c2967 = pp0 * c2959, and the window flag c2968 = c2967 * (c2965 OR HASNEXT).
Each is shown to be 0 or 1 from the block's record, by case analysis on the operation type.
The same case analysis appears in Specie.Machines.Hm3443.sdigfold_01.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.FloorBool

open Specie.Machines.ColBuilder Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf

/-- The ordinary-output indicator c2959 is 0 or 1 on the constructed trace. -/
theorem c2959_01 (segs h n : Nat) (ss : List Specie.Protocol.ExecLink.OpSpec) (s : SelData)
    (hop : opPreds (otOf ss h) s) (hpl : PlaceRec ss h s) (h5 : 5 ≤ h)
    (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Row) (r : Nat) :
    c2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
    c2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  obtain ⟨L, hs2, hs2'⟩ := hpl.scb2
  simp only [c2959]
  have e2955 : frOf (witOf s) wired r 2955 = if s.pINS r then 1 else 0 := rfl
  have e4375 : frOf (witOf s) wired r 4375 = if s.pSRELW r then 1 else 0 := rfl
  have e4608 : frOf (witOf s) wired r 4608 = if s.pSCB2 r then 1 else 0 := rfl
  rw [e2955, e4375, e4608, Specie.Machines.EnvOf.pp_6]
  have o0 : r < h → otOf ss h r = some 1 := fun hr => by
    have hq : r / h = 0 := Nat.div_eq_of_lt hr
    have e : otOf ss h r = otOf ss h 0 := by simp [otOf, hq]
    rw [e]; exact hpl.ot0
  have o1 : r / h = 1 → 2 ≤ L → otOf ss h r = some 1 := fun hr hL => by
    have e : otOf ss h r = otOf ss h h := by simp [otOf, hr, Nat.div_self (by omega : 0 < h)]
    rw [e]; exact hs2' hL
  rw [hs2, hI, hR]
  simp only [decide_eq_true_eq]
  generalize otOf ss h r = o at o0 o1 ⊢
  rcases o with _ | k
  · simp
  · by_cases k1 : k = 1
    · subst k1
      by_cases a : r < h
      · simp [a, Nat.div_eq_of_lt a]
      · by_cases b : r / h = 1 ∧ 2 ≤ L
        · simp [a, b]
        · simp [a, b]
    · by_cases k4 : k = 4
      · subst k4
        have a : ¬ r < h := fun a => by have := o0 a; simp at this
        have b : ¬ (r / h = 1 ∧ 2 ≤ L) := fun b => by have := o1 b.1 b.2; simp at this
        simp [a, b]
      · by_cases k0 : k = 0
        · subst k0; simp
        · simp [k1, k4, k0]

/-- The latch c2965 is 0 or 1, given c2959 and the pp column 3 are 0/1. -/
theorem c2965_01 (free pp : Nat → Row) (pub : Row) (h59 : ∀ r, c2959 free pp pub r = 0 ∨ c2959 free pp pub r = 1)
    (hp : ∀ r, pp r 3 = 0 ∨ pp r 3 = 1) (r : Nat) :
    c2965 free pp pub r = 0 ∨ c2965 free pp pub r = 1 := by
  induction r with
  | zero => simp [c2965]
  | succ r ih =>
    simp only [c2965]
    rcases hp r with h | h <;> rcases h59 r with h' | h' <;> rcases ih with i | i <;> simp [h, h', i]

/-- The output-floor window flag c2968 is 0 or 1 on the constructed trace. -/
theorem c2968_01 (segs h n : Nat) (ss : List Specie.Protocol.ExecLink.OpSpec) (s : SelData)
    (hop : opPreds (otOf ss h) s) (hpl : PlaceRec ss h s) (h5 : 5 ≤ h)
    (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Row) (r : Nat)
    (h2966 : frOf (witOf s) wired r 2966 = 0 ∨ frOf (witOf s) wired r 2966 = 1) :
    c2968 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
    c2968 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 := by
  have h59 := fun r => c2959_01 segs h n ss s hop hpl h5 wired pub r
  have h65 := c2965_01 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub h59
    (fun r => by rw [Specie.Machines.EnvOf.pp_3]; split_ifs <;> simp) r
  have p0 : Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 0 ∨ Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1 := by
    rw [Specie.Machines.EnvOf.pp_0]; split_ifs <;> simp
  have h59r := h59 r
  simp only [c2968, c2967]
  rcases p0 with a | a <;> rcases h59r with b | b <;> rcases h65 with c | c <;> rcases h2966 with d | d <;> simp [a, b, c, d]

end Specie.Machines.FloorBool
