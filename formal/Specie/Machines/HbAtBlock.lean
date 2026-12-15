import Specie.Machines.HbOf
import Specie.Machines.HbSplit
import Specie.Machines.LaneSat
import Specie.Machines.Hm3443
import Specie.Machines.FloorBool
import Specie.Gen.WitnessBool
import Specie.Machines.WitnessSel

/-!
Every column the AIR declares boolean is 0 or 1 in the constructed trace (`hb`).
`boolColsList` has 1107 columns. Of them, 3 are built (`c4377 = STXEW * SLKTX-ish`, `c4379`,
`c5384`), the witness record supplies the others it names (`Specie.Machines.WitnessCond.Bits`),
and the two chains of `frOf` miss the rest, which are 0.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Specie.Machines.HbAtBlock

open Specie.Machines.ColBuilder Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Machines.WitnessCond Specie.Machines.BitsAtWitness Specie.Machines.WitnessSel Specie.Machines.HbOf

theorem ite_bool {P : Prop} [Decidable P] {G : Int} (hG : G = 0 ∨ G = 1) : (if P then G else 0) = 0 ∨ (if P then G else 0) = 1 := by
  split_ifs
  · exact hG
  · simp

theorem mod2 (v K : Int) : (v / K) % 2 = 0 ∨ (v / K) % 2 = 1 := Int.emod_two_eq_zero_or_one _

theorem gbit (G v K : Int) (hG : G = 0 ∨ G = 1) : G * ((v / K) % 2) = 0 ∨ G * ((v / K) % 2) = 1 := by
  rcases hG with h | h <;> rcases Int.emod_two_eq_zero_or_one (v / K) with h' | h' <;> simp [h, h']

/-- SDIGRST (c3444 = pp1 * c2962) is a bit. -/
theorem c3444_01 (segs h n : Nat) (s : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Row) (r : Nat) :
    c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
    c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 := by
  simp only [c3444]
  have p1 : Specie.Machines.LayoutJoint.ppAll segs h n r 1 = 0 ∨ Specie.Machines.LayoutJoint.ppAll segs h n r 1 = 1 := by
    rw [Specie.Machines.EnvOf.pp_1]; split_ifs <;> simp
  have hD : ∀ r, frOf (witOf s) wired r 2954 = 0 ∨ frOf (witOf s) wired r 2954 = 1 :=
    fun r => free01_of (witOf s) wired (bits_of s) r 2954 (by simp [Specie.Machines.ColBuilder.freeBitCols])
  have h3 : ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 3 = 0 ∨ Specie.Machines.LayoutJoint.ppAll segs h n r 3 = 1 := by
    intro r; rw [Specie.Machines.EnvOf.pp_3]; split_ifs <;> simp
  rcases p1 with a | a <;> rcases Specie.Machines.LaneSat.c2962_01 _ _ pub hD h3 r with b | b <;> simp [a, b]

theorem hG8 (segs h n r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 0 ∨ Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 1 := by
  rw [Specie.Machines.EnvOf.pp_8]; split_ifs <;> simp

theorem hSTXEW {ss : List Specie.Protocol.ExecLink.OpSpec} {h : Nat} {s : SelData} (hpl : PlaceRec ss h s) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    frOf (witOf s) wired r 2963 = 0 ∨ frOf (witOf s) wired r 2963 = 1 := by
  show s.dSTXEW r = 0 ∨ s.dSTXEW r = 1
  rw [hpl.stxew]; unfold stxewAt; split_ifs <;> simp

theorem hG2 (s : SelData) (segs h n : Nat) (wired : Nat → Nat → Specie.Poseidon2.St) (r : Nat) :
    (frOf (witOf s) wired r 4374 * Specie.Machines.LayoutJoint.ppAll segs h n r 0) = 0 ∨ (frOf (witOf s) wired r 4374 * Specie.Machines.LayoutJoint.ppAll segs h n r 0) = 1 := by
  have p0 : Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 0 ∨ Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1 := by
    rw [Specie.Machines.EnvOf.pp_0]; split_ifs <;> simp
  rcases p0 with a | a <;> rcases free01_of (witOf s) wired (bits_of s) r 4374 (by simp [Specie.Machines.ColBuilder.freeBitCols]) with b | b <;> simp [a, b]

theorem mul_mod2_bool (a : Int) (ha : a = 0 ∨ a = 1) (x k : Int) : a * (x / k % 2) = 0 ∨ a * (x / k % 2) = 1 := by
  rcases ha with rfl | rfl <;> omega

theorem hb_rec (segs h n : Nat) (ss : List Specie.Protocol.ExecLink.OpSpec) (s : SelData) (hop : opPreds (Specie.Machines.WitnessSel.otOf ss h) s) (hpl : PlaceRec ss h s) (h5 : 5 ≤ h)
    (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Row) :
    ∀ c, c ∈ Specie.Machines.LiftCore.boolColsList → ∀ r,
      col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
      col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 := by
  intro c hc r
  by_cases hb : c ∈ builtCols
  · rcases Specie.Machines.HbSplit.built_bool_cols c hc hb with rfl | rfl | rfl | hbit | rfl | hAm | hCap | hEx | rfl | rfl | hF1a | hF1b | hF1c | hF1d | hF2a | hF2b | hF2c | hF3 | hE1 | hE2 | hE3 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hFl | rfl
    · show c4377 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c4377 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c4377]
      have e2963 : frOf (witOf s) wired r 2963 = s.dSTXEW r := rfl
      have e4378 : frOf (witOf s) wired r 4378 = if s.pSLKTX r then 1 else 0 := by
        show (witOf s).SLKTX r = _; rfl
      rw [e2963, e4378, hpl.stxew]
      unfold stxewAt
      by_cases a : r % h = h - 1 ∧ lastNonTail ss (r / h) = true <;> by_cases b : s.pSLKTX r = true <;> simp [a, b]
    · exact Specie.Machines.Hm3443.c4379_01 segs h n s h5 wired pub r
    · show c5384 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5384 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5384]
      have g8 := hG8 segs h n r
      have e2 : c5382 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5382 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 := by simp only [c5382]; exact ite_bool g8
      have e3 : c5383 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5383 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 := by simp only [c5383]; exact ite_bool g8
      rcases e2 with a | a <;> rcases e3 with b | b <;> simp [a, b]
    ·
      have e : col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
          = (c3674 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r / 2 ^ (c - 3690)) % 2 := by
        obtain ⟨h1, h2⟩ := hbit
        interval_cases c <;> rfl
      rw [e]
      omega
    · show c5420 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨
        c5420 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5420]
      split_ifs <;> simp
    ·
      have hG : (Specie.Machines.LayoutJoint.ppAll segs h n r 0 * (1 - frOf (witOf s) wired r 4376)) = 0 ∨
          (Specie.Machines.LayoutJoint.ppAll segs h n r 0 * (1 - frOf (witOf s) wired r 4376)) = 1 := by
        have p0 : Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 0 ∨ Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1 := by
          rw [Specie.Machines.EnvOf.pp_0]; split_ifs <;> simp
        rcases p0 with a | a <;> rcases free01_of (witOf s) wired (bits_of s) r 4376 (by simp [Specie.Machines.ColBuilder.freeBitCols]) with b | b <;> simp [a, b]
      obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
          = (Specie.Machines.LayoutJoint.ppAll segs h n r 0 * (1 - frOf (witOf s) wired r 4376)) * ((v / K) % 2) := by
        obtain ⟨h1, h2⟩ := hAm
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact gbit _ _ _ hG
    ·
      have hG : frOf (witOf s) wired r 2963 = 0 ∨ frOf (witOf s) wired r 2963 = 1 := by
        show s.dSTXEW r = 0 ∨ s.dSTXEW r = 1
        rw [hpl.stxew]; unfold stxewAt; split_ifs <;> simp
      obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
          = frOf (witOf s) wired r 2963 * ((v / K) % 2) := by
        obtain ⟨h1, h2⟩ := hCap
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact gbit _ _ _ hG
    ·
      have hG := c3444_01 segs h n s wired pub r
      obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
          = c3444 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r * ((v / K) % 2) := by
        obtain ⟨h1, h2⟩ := hEx
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact gbit _ _ _ hG
    · show c4156 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c4156 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c4156]
      split_ifs
      · exact c3444_01 segs h n s wired pub r
      · simp
    · show c4157 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c4157 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c4157]
      split_ifs
      · exact c3444_01 segs h n s wired pub r
      · simp
    ·
      obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (frOf (witOf s) wired) r 2963 * ((v / K) % 2) := by
        obtain ⟨h1, h2⟩ := hF1a
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact gbit _ _ _ (hSTXEW hpl wired r)
    · obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (frOf (witOf s) wired) r 2963 * ((v / K) % 2) := by
        obtain ⟨h1, h2⟩ := hF1b
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact gbit _ _ _ (hSTXEW hpl wired r)
    · obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (frOf (witOf s) wired) r 2963 * ((v / K) % 2) := by
        obtain ⟨h1, h2⟩ := hF1c
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact gbit _ _ _ (hSTXEW hpl wired r)
    · obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (frOf (witOf s) wired) r 2963 * ((v / K) % 2) := by
        obtain ⟨h1, h2⟩ := hF1d
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact gbit _ _ _ (hSTXEW hpl wired r)
    ·
      obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (Specie.Machines.LayoutJoint.ppAll segs h n) r 8 * ((v / K) % 2) := by
        obtain ⟨h1, h2⟩ := hF2a
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact gbit _ _ _ (hG8 segs h n r)
    · obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (Specie.Machines.LayoutJoint.ppAll segs h n) r 8 * ((v / K) % 2) := by
        obtain ⟨h1, h2⟩ := hF2b
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact gbit _ _ _ (hG8 segs h n r)
    · obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (Specie.Machines.LayoutJoint.ppAll segs h n) r 8 * ((v / K) % 2) := by
        obtain ⟨h1, h2⟩ := hF2c
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact gbit _ _ _ (hG8 segs h n r)
    ·
      have hG : ((frOf (witOf s) wired) r 4374 * (Specie.Machines.LayoutJoint.ppAll segs h n) r 0) = 0 ∨ ((frOf (witOf s) wired) r 4374 * (Specie.Machines.LayoutJoint.ppAll segs h n) r 0) = 1 := hG2 s segs h n wired r
      obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = ((frOf (witOf s) wired) r 4374 * (Specie.Machines.LayoutJoint.ppAll segs h n) r 0) * ((v / K) % 2) := by
        obtain ⟨h1, h2⟩ := hF3
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact gbit _ _ _ hG
    ·
      obtain ⟨P, _, e⟩ : ∃ (P : Prop) (_ : Decidable P), col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = if P then 1 else 0 := by
        obtain ⟨h1, h2⟩ := hE1
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact ite_bool (Or.inr rfl)
    · obtain ⟨P, _, v, K, e⟩ : ∃ (P : Prop) (_ : Decidable P) (v K : Int), col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = if P then ((v / K) % 2) else 0 := by
        rcases hE2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> interval_cases c <;> exact ⟨_, _, _, _, rfl⟩
      rw [e]
      split_ifs
      · exact mod2 v K
      · simp
    · obtain ⟨v, K, e⟩ : ∃ v K : Int, col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (v / K) % 2 := by
        obtain ⟨h1, h2⟩ := hE3
        interval_cases c <;> exact ⟨_, _, rfl⟩
      rw [e]; exact mod2 v K
    · show c5862 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5862 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5862]; exact ite_bool (Or.inr rfl)
    · show c5863 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5863 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5863]; exact ite_bool (Or.inr rfl)
    · show c4058 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c4058 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c4058]; exact ite_bool (hSTXEW hpl wired r)
    · show c4059 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c4059 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c4059]; exact ite_bool (hSTXEW hpl wired r)
    · show c5381 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5381 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5381]; exact ite_bool (hG8 segs h n r)
    · show c5382 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5382 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5382]; exact ite_bool (hG8 segs h n r)
    · show c5383 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5383 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5383]; exact ite_bool (hG8 segs h n r)
    · show c5385 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5385 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5385]; exact ite_bool (hG8 segs h n r)
    · show c5386 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5386 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5386]; exact ite_bool (hG8 segs h n r)
    · show c5387 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5387 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5387]; exact ite_bool (hG8 segs h n r)
    · show c6051 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c6051 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c6051]; exact ite_bool (hG2 s segs h n wired r)
    · show c6052 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c6052 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c6052]; exact ite_bool (hG2 s segs h n wired r)
    · show c5793 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5793 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5793]; split_ifs <;> simp
    · obtain ⟨hFl1, hFl2⟩ := hFl
      have on01 (x : Int) : (if x = 0 then (0 : Int) else 1) = 0 ∨
          (if x = 0 then (0 : Int) else 1) = 1 := by split_ifs <;> simp
      interval_cases c
      · show c2919 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2919 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2919]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2920 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2920 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2920]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2921 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2921 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2921]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2922 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2922 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2922]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2923 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2923 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2923]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2924 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2924 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2924]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2925 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2925 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2925]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2926 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2926 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2926]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2927 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2927 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2927]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2928 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2928 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2928]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2929 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2929 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2929]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2930 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2930 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2930]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2931 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2931 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2931]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2932 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2932 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2932]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2933 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2933 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2933]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2934 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2934 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2934]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2935 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2935 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2935]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2936 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2936 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2936]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2937 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2937 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2937]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2938 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2938 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2938]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2939 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2939 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2939]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2940 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2940 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2940]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2941 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2941 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2941]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2942 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2942 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2942]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2943 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2943 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2943]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2944 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2944 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2944]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2945 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2945 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2945]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2946 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2946 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2946]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2947 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2947 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2947]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2948 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2948 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2948]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2949 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2949 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2949]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2950 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2950 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2950]; exact mul_mod2_bool _ (on01 _) _ _
      · show c2951 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2951 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2951]; exact ite_bool (on01 _)
      · show c2952 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c2952 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
        simp only [c2952]; exact ite_bool (on01 _)
    · show c5945 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 ∨ c5945 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1
      simp only [c5945, c2658, c5864, guardedMul_apply]
      rcases hSTXEW hpl wired r with hf | hf <;> simp only [hf] <;> omega
  · rw [col_unbuilt _ _ _ _ c (boolCols_lt c hc) hb]
    rcases Specie.Machines.HbSplit.boolCols_split c hc with h1 | h1 | ⟨hm, hp⟩
    · exact absurd h1 hb
    · exact free01_of (witOf s) wired (bits_of s) r c h1
    · exact Or.inl (frOf_zero (witOf s) wired r c hm hp)

end Specie.Machines.HbAtBlock
