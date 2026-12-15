import Specie.Block.SecCols
import Specie.Gen.ExtractedFeeCeilFull

/-!
Arithmetic of the five fee-ceiling gates (FeeCeilFull.ogc13, ogc9, ogc14, oid_fsum_lo,
oid_fsum_hi). Together they check FEE + SEC <= FEE_MAX as a two-limb comparison, using the
carry of the low-limb sum (c5945) and two borrows (c4058, c4059).
The witness columns are builder-defined from the limbs of the fee, the security fee and the
ceiling, so each gate holds as plain arithmetic once those limbs are in range and the ceiling
holds. This file has no ledger dependency: it imports only the trace and column lemmas.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.FeeCeilAlg

open Specie.Machines.ColBuilder (col)

theorem col2658 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2658 fr pp pub r = Specie.Machines.ColBuilder.c2658 fr pp pub r := rfl

theorem col2659 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2659 fr pp pub r = Specie.Machines.ColBuilder.c2659 fr pp pub r := rfl

theorem col3960 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 3960 fr pp pub r = Specie.Machines.ColBuilder.c3960 fr pp pub r := rfl

theorem col3961 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 3961 fr pp pub r = Specie.Machines.ColBuilder.c3961 fr pp pub r := rfl

theorem col4058 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4058 fr pp pub r = Specie.Machines.ColBuilder.c4058 fr pp pub r := rfl

theorem col4059 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4059 fr pp pub r = Specie.Machines.ColBuilder.c4059 fr pp pub r := rfl

theorem col5943 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5943 fr pp pub r = Specie.Machines.ColBuilder.c5943 fr pp pub r := rfl

theorem col5944 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5944 fr pp pub r = Specie.Machines.ColBuilder.c5944 fr pp pub r := rfl

theorem col5945 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5945 fr pp pub r = Specie.Machines.ColBuilder.c5945 fr pp pub r := rfl

theorem col4026 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4026 fr pp pub r = Specie.Machines.ColBuilder.c4026 fr pp pub r := rfl

theorem col4027 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4027 fr pp pub r = Specie.Machines.ColBuilder.c4027 fr pp pub r := rfl

theorem col4028 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4028 fr pp pub r = Specie.Machines.ColBuilder.c4028 fr pp pub r := rfl

theorem col4029 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4029 fr pp pub r = Specie.Machines.ColBuilder.c4029 fr pp pub r := rfl

theorem col4030 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4030 fr pp pub r = Specie.Machines.ColBuilder.c4030 fr pp pub r := rfl

theorem col4031 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4031 fr pp pub r = Specie.Machines.ColBuilder.c4031 fr pp pub r := rfl

theorem col4032 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4032 fr pp pub r = Specie.Machines.ColBuilder.c4032 fr pp pub r := rfl

theorem col4033 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4033 fr pp pub r = Specie.Machines.ColBuilder.c4033 fr pp pub r := rfl

theorem col4034 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4034 fr pp pub r = Specie.Machines.ColBuilder.c4034 fr pp pub r := rfl

theorem col4035 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4035 fr pp pub r = Specie.Machines.ColBuilder.c4035 fr pp pub r := rfl

theorem col4036 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4036 fr pp pub r = Specie.Machines.ColBuilder.c4036 fr pp pub r := rfl

theorem col4037 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4037 fr pp pub r = Specie.Machines.ColBuilder.c4037 fr pp pub r := rfl

theorem col4038 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4038 fr pp pub r = Specie.Machines.ColBuilder.c4038 fr pp pub r := rfl

theorem col4039 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4039 fr pp pub r = Specie.Machines.ColBuilder.c4039 fr pp pub r := rfl

theorem col4040 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4040 fr pp pub r = Specie.Machines.ColBuilder.c4040 fr pp pub r := rfl

theorem col4041 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4041 fr pp pub r = Specie.Machines.ColBuilder.c4041 fr pp pub r := rfl

theorem col4042 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4042 fr pp pub r = Specie.Machines.ColBuilder.c4042 fr pp pub r := rfl

theorem col4043 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4043 fr pp pub r = Specie.Machines.ColBuilder.c4043 fr pp pub r := rfl

theorem col4044 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4044 fr pp pub r = Specie.Machines.ColBuilder.c4044 fr pp pub r := rfl

theorem col4045 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4045 fr pp pub r = Specie.Machines.ColBuilder.c4045 fr pp pub r := rfl

theorem col4046 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4046 fr pp pub r = Specie.Machines.ColBuilder.c4046 fr pp pub r := rfl

theorem col4047 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4047 fr pp pub r = Specie.Machines.ColBuilder.c4047 fr pp pub r := rfl

theorem col4048 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4048 fr pp pub r = Specie.Machines.ColBuilder.c4048 fr pp pub r := rfl

theorem col4049 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4049 fr pp pub r = Specie.Machines.ColBuilder.c4049 fr pp pub r := rfl

theorem col4050 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4050 fr pp pub r = Specie.Machines.ColBuilder.c4050 fr pp pub r := rfl

theorem col4051 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4051 fr pp pub r = Specie.Machines.ColBuilder.c4051 fr pp pub r := rfl

theorem col4052 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4052 fr pp pub r = Specie.Machines.ColBuilder.c4052 fr pp pub r := rfl

theorem col4053 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4053 fr pp pub r = Specie.Machines.ColBuilder.c4053 fr pp pub r := rfl

theorem col4054 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4054 fr pp pub r = Specie.Machines.ColBuilder.c4054 fr pp pub r := rfl

theorem col4055 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4055 fr pp pub r = Specie.Machines.ColBuilder.c4055 fr pp pub r := rfl

theorem col4056 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4056 fr pp pub r = Specie.Machines.ColBuilder.c4056 fr pp pub r := rfl

theorem col4057 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4057 fr pp pub r = Specie.Machines.ColBuilder.c4057 fr pp pub r := rfl

theorem bits16 (v : Int) (h0 : 0 ≤ v) (h1 : v < 65536) : 0 + (v / 1 % 2) * 1 + (v / 2 % 2) * 2 + (v / 4 % 2) * 4 + (v / 8 % 2) * 8 + (v / 16 % 2) * 16 + (v / 32 % 2) * 32 + (v / 64 % 2) * 64 + (v / 128 % 2) * 128 + (v / 256 % 2) * 256 + (v / 512 % 2) * 512 + (v / 1024 % 2) * 1024 + (v / 2048 % 2) * 2048 + (v / 4096 % 2) * 4096 + (v / 8192 % 2) * 8192 + (v / 16384 % 2) * 16384 + (v / 32768 % 2) * 32768 = v := by omega

theorem fee_ceil_alg {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hf01 : ∀ r, fr r 2963 = 0 ∨ fr r 2963 = 1)
    (hwin : ∀ r, fr r 2963 = 1 → (0 ≤ Specie.Machines.ColBuilder.c3960 fr pp pub r ∧ Specie.Machines.ColBuilder.c3960 fr pp pub r ≤ 65535) ∧ (0 ≤ Specie.Machines.ColBuilder.c3961 fr pp pub r ∧ Specie.Machines.ColBuilder.c3961 fr pp pub r ≤ 65535)
        ∧ (0 ≤ Specie.Machines.ColBuilder.c2658 fr pp pub r ∧ Specie.Machines.ColBuilder.c2658 fr pp pub r ≤ 65535) ∧ (0 ≤ Specie.Machines.ColBuilder.c2659 fr pp pub r ∧ Specie.Machines.ColBuilder.c2659 fr pp pub r ≤ 65535) ∧ (0 ≤ Specie.Machines.ColBuilder.c5864 fr pp pub r ∧ Specie.Machines.ColBuilder.c5864 fr pp pub r ≤ 65535) ∧ (0 ≤ Specie.Machines.ColBuilder.c5865 fr pp pub r ∧ Specie.Machines.ColBuilder.c5865 fr pp pub r ≤ 65535)
        ∧ (Specie.Machines.ColBuilder.c2658 fr pp pub r + Specie.Machines.ColBuilder.c5864 fr pp pub r) + 65536 * (Specie.Machines.ColBuilder.c2659 fr pp pub r + Specie.Machines.ColBuilder.c5865 fr pp pub r) ≤ Specie.Machines.ColBuilder.c3960 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c3961 fr pp pub r) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub)
      [Specie.Extracted.FeeCeilFull.ogc14, Specie.Extracted.FeeCeilFull.oid_fsum_hi, Specie.Extracted.FeeCeilFull.ogc13,
       Specie.Extracted.FeeCeilFull.ogc9, Specie.Extracted.FeeCeilFull.oid_fsum_lo] := by
  have hP : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · intro r hr
    have hf := hf01 r
    have hw := hwin r
    simp only [Specie.Extracted.FeeCeilFull.ogc14, mc, hP, col2658, col2659, col3960, col3961, col4058, col4059, col5943, col5944, col5945, col4026, col4027, col4028, col4029, col4030, col4031, col4032, col4033, col4034, col4035, col4036, col4037, col4038, col4039, col4040, col4041, col4042, col4043, col4044, col4045, col4046, col4047, col4048, col4049, col4050, col4051, col4052, col4053, col4054, col4055, col4056, col4057, Specie.Block.SecCols.col5864, Specie.Block.SecCols.col5865, Specie.Machines.HbOf.col_unb2963, Specie.Machines.ColBuilder.c4058, Specie.Machines.ColBuilder.c4059, Specie.Machines.ColBuilder.c5943, Specie.Machines.ColBuilder.c5944, Specie.Machines.ColBuilder.c5945, Specie.Machines.ColBuilder.c4026, Specie.Machines.ColBuilder.c4027, Specie.Machines.ColBuilder.c4028, Specie.Machines.ColBuilder.c4029, Specie.Machines.ColBuilder.c4030, Specie.Machines.ColBuilder.c4031, Specie.Machines.ColBuilder.c4032, Specie.Machines.ColBuilder.c4033, Specie.Machines.ColBuilder.c4034, Specie.Machines.ColBuilder.c4035, Specie.Machines.ColBuilder.c4036, Specie.Machines.ColBuilder.c4037, Specie.Machines.ColBuilder.c4038, Specie.Machines.ColBuilder.c4039, Specie.Machines.ColBuilder.c4040, Specie.Machines.ColBuilder.c4041, Specie.Machines.ColBuilder.c4042, Specie.Machines.ColBuilder.c4043, Specie.Machines.ColBuilder.c4044, Specie.Machines.ColBuilder.c4045, Specie.Machines.ColBuilder.c4046, Specie.Machines.ColBuilder.c4047, Specie.Machines.ColBuilder.c4048, Specie.Machines.ColBuilder.c4049, Specie.Machines.ColBuilder.c4050, Specie.Machines.ColBuilder.c4051, Specie.Machines.ColBuilder.c4052, Specie.Machines.ColBuilder.c4053, Specie.Machines.ColBuilder.c4054, Specie.Machines.ColBuilder.c4055, Specie.Machines.ColBuilder.c4056, Specie.Machines.ColBuilder.c4057]
    set F0 := Specie.Machines.ColBuilder.c3960 fr pp pub r with hF0
    set F1 := Specie.Machines.ColBuilder.c3961 fr pp pub r with hF1
    set a := Specie.Machines.ColBuilder.c2658 fr pp pub r with ha
    set u := Specie.Machines.ColBuilder.c2659 fr pp pub r with hu
    set b := Specie.Machines.ColBuilder.c5864 fr pp pub r with hb
    set v := Specie.Machines.ColBuilder.c5865 fr pp pub r with hv
    rcases hf with hf | hf
    · simp [hf]
    · obtain ⟨⟨hF00, hF01⟩, ⟨hF10, hF11⟩, ⟨ha0, ha1⟩, ⟨hu0, hu1⟩, ⟨hb0, hb1⟩, ⟨hv0, hv1⟩, hceil⟩ := hw hf
      simp only [hf, one_mul]
      try simp only [← hF0, ← hF1, ← ha, ← hu, ← hb, ← hv]
      obtain ⟨p, hp⟩ : ∃ p : Int, p = (a + b) % 65536 := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k : Int, k = (a + b) / 65536 := ⟨_, rfl⟩
      try rw [← hp]
      try rw [← hk]
      have hp0 : 0 ≤ p := by omega
      have hp1 : p < 65536 := by omega
      have hsum : a + b = p + 65536 * k := by omega
      by_cases hlt : F0 < p
      · try simp only [if_pos hlt]
        obtain ⟨T2, hT2⟩ : ∃ T2 : Int, T2 = F1 - (u + v + k) - 1 := ⟨_, rfl⟩
        try rw [← hT2]
        obtain ⟨DH, hDH⟩ : ∃ DH : Int, DH = T2 % 65536 := ⟨_, rfl⟩
        try rw [← hDH]
        obtain ⟨DL, hDL⟩ : ∃ DL : Int, DL = (F0 - p) % 65536 := ⟨_, rfl⟩
        try rw [← hDL]
        have bH := bits16 DH (by omega) (by omega)
        have bL := bits16 DL (by omega) (by omega)
        first | (split_ifs <;> omega) | omega

      · try simp only [if_neg hlt]
        obtain ⟨T2, hT2⟩ : ∃ T2 : Int, T2 = F1 - (u + v + k) - 0 := ⟨_, rfl⟩
        try rw [← hT2]
        obtain ⟨DH, hDH⟩ : ∃ DH : Int, DH = T2 % 65536 := ⟨_, rfl⟩
        try rw [← hDH]
        obtain ⟨DL, hDL⟩ : ∃ DL : Int, DL = (F0 - p) % 65536 := ⟨_, rfl⟩
        try rw [← hDL]
        have bH := bits16 DH (by omega) (by omega)
        have bL := bits16 DL (by omega) (by omega)
        first | (split_ifs <;> omega) | omega

  · intro r hr
    have hf := hf01 r
    have hw := hwin r
    simp only [Specie.Extracted.FeeCeilFull.oid_fsum_hi, mc, hP, col2658, col2659, col3960, col3961, col4058, col4059, col5943, col5944, col5945, col4026, col4027, col4028, col4029, col4030, col4031, col4032, col4033, col4034, col4035, col4036, col4037, col4038, col4039, col4040, col4041, col4042, col4043, col4044, col4045, col4046, col4047, col4048, col4049, col4050, col4051, col4052, col4053, col4054, col4055, col4056, col4057, Specie.Block.SecCols.col5864, Specie.Block.SecCols.col5865, Specie.Machines.HbOf.col_unb2963, Specie.Machines.ColBuilder.c4058, Specie.Machines.ColBuilder.c4059, Specie.Machines.ColBuilder.c5943, Specie.Machines.ColBuilder.c5944, Specie.Machines.ColBuilder.c5945, Specie.Machines.ColBuilder.c4026, Specie.Machines.ColBuilder.c4027, Specie.Machines.ColBuilder.c4028, Specie.Machines.ColBuilder.c4029, Specie.Machines.ColBuilder.c4030, Specie.Machines.ColBuilder.c4031, Specie.Machines.ColBuilder.c4032, Specie.Machines.ColBuilder.c4033, Specie.Machines.ColBuilder.c4034, Specie.Machines.ColBuilder.c4035, Specie.Machines.ColBuilder.c4036, Specie.Machines.ColBuilder.c4037, Specie.Machines.ColBuilder.c4038, Specie.Machines.ColBuilder.c4039, Specie.Machines.ColBuilder.c4040, Specie.Machines.ColBuilder.c4041, Specie.Machines.ColBuilder.c4042, Specie.Machines.ColBuilder.c4043, Specie.Machines.ColBuilder.c4044, Specie.Machines.ColBuilder.c4045, Specie.Machines.ColBuilder.c4046, Specie.Machines.ColBuilder.c4047, Specie.Machines.ColBuilder.c4048, Specie.Machines.ColBuilder.c4049, Specie.Machines.ColBuilder.c4050, Specie.Machines.ColBuilder.c4051, Specie.Machines.ColBuilder.c4052, Specie.Machines.ColBuilder.c4053, Specie.Machines.ColBuilder.c4054, Specie.Machines.ColBuilder.c4055, Specie.Machines.ColBuilder.c4056, Specie.Machines.ColBuilder.c4057]
    set F0 := Specie.Machines.ColBuilder.c3960 fr pp pub r with hF0
    set F1 := Specie.Machines.ColBuilder.c3961 fr pp pub r with hF1
    set a := Specie.Machines.ColBuilder.c2658 fr pp pub r with ha
    set u := Specie.Machines.ColBuilder.c2659 fr pp pub r with hu
    set b := Specie.Machines.ColBuilder.c5864 fr pp pub r with hb
    set v := Specie.Machines.ColBuilder.c5865 fr pp pub r with hv
    rcases hf with hf | hf
    · simp [hf]
    · obtain ⟨⟨hF00, hF01⟩, ⟨hF10, hF11⟩, ⟨ha0, ha1⟩, ⟨hu0, hu1⟩, ⟨hb0, hb1⟩, ⟨hv0, hv1⟩, hceil⟩ := hw hf
      simp only [hf, one_mul]
      try simp only [← hF0, ← hF1, ← ha, ← hu, ← hb, ← hv]
      obtain ⟨p, hp⟩ : ∃ p : Int, p = (a + b) % 65536 := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k : Int, k = (a + b) / 65536 := ⟨_, rfl⟩
      try rw [← hp]
      try rw [← hk]
      have hp0 : 0 ≤ p := by omega
      have hp1 : p < 65536 := by omega
      have hsum : a + b = p + 65536 * k := by omega
      by_cases hlt : F0 < p
      · try simp only [if_pos hlt]
        obtain ⟨T2, hT2⟩ : ∃ T2 : Int, T2 = F1 - (u + v + k) - 1 := ⟨_, rfl⟩
        try rw [← hT2]
        obtain ⟨DH, hDH⟩ : ∃ DH : Int, DH = T2 % 65536 := ⟨_, rfl⟩
        try rw [← hDH]
        obtain ⟨DL, hDL⟩ : ∃ DL : Int, DL = (F0 - p) % 65536 := ⟨_, rfl⟩
        try rw [← hDL]
        have bH := bits16 DH (by omega) (by omega)
        have bL := bits16 DL (by omega) (by omega)
        first | (split_ifs <;> omega) | omega

      · try simp only [if_neg hlt]
        obtain ⟨T2, hT2⟩ : ∃ T2 : Int, T2 = F1 - (u + v + k) - 0 := ⟨_, rfl⟩
        try rw [← hT2]
        obtain ⟨DH, hDH⟩ : ∃ DH : Int, DH = T2 % 65536 := ⟨_, rfl⟩
        try rw [← hDH]
        obtain ⟨DL, hDL⟩ : ∃ DL : Int, DL = (F0 - p) % 65536 := ⟨_, rfl⟩
        try rw [← hDL]
        have bH := bits16 DH (by omega) (by omega)
        have bL := bits16 DL (by omega) (by omega)
        first | (split_ifs <;> omega) | omega

  · intro r hr
    have hf := hf01 r
    have hw := hwin r
    simp only [Specie.Extracted.FeeCeilFull.ogc13, mc, hP, col2658, col2659, col3960, col3961, col4058, col4059, col5943, col5944, col5945, col4026, col4027, col4028, col4029, col4030, col4031, col4032, col4033, col4034, col4035, col4036, col4037, col4038, col4039, col4040, col4041, col4042, col4043, col4044, col4045, col4046, col4047, col4048, col4049, col4050, col4051, col4052, col4053, col4054, col4055, col4056, col4057, Specie.Block.SecCols.col5864, Specie.Block.SecCols.col5865, Specie.Machines.HbOf.col_unb2963, Specie.Machines.ColBuilder.c4058, Specie.Machines.ColBuilder.c4059, Specie.Machines.ColBuilder.c5943, Specie.Machines.ColBuilder.c5944, Specie.Machines.ColBuilder.c5945, Specie.Machines.ColBuilder.c4026, Specie.Machines.ColBuilder.c4027, Specie.Machines.ColBuilder.c4028, Specie.Machines.ColBuilder.c4029, Specie.Machines.ColBuilder.c4030, Specie.Machines.ColBuilder.c4031, Specie.Machines.ColBuilder.c4032, Specie.Machines.ColBuilder.c4033, Specie.Machines.ColBuilder.c4034, Specie.Machines.ColBuilder.c4035, Specie.Machines.ColBuilder.c4036, Specie.Machines.ColBuilder.c4037, Specie.Machines.ColBuilder.c4038, Specie.Machines.ColBuilder.c4039, Specie.Machines.ColBuilder.c4040, Specie.Machines.ColBuilder.c4041, Specie.Machines.ColBuilder.c4042, Specie.Machines.ColBuilder.c4043, Specie.Machines.ColBuilder.c4044, Specie.Machines.ColBuilder.c4045, Specie.Machines.ColBuilder.c4046, Specie.Machines.ColBuilder.c4047, Specie.Machines.ColBuilder.c4048, Specie.Machines.ColBuilder.c4049, Specie.Machines.ColBuilder.c4050, Specie.Machines.ColBuilder.c4051, Specie.Machines.ColBuilder.c4052, Specie.Machines.ColBuilder.c4053, Specie.Machines.ColBuilder.c4054, Specie.Machines.ColBuilder.c4055, Specie.Machines.ColBuilder.c4056, Specie.Machines.ColBuilder.c4057]
    set F0 := Specie.Machines.ColBuilder.c3960 fr pp pub r with hF0
    set F1 := Specie.Machines.ColBuilder.c3961 fr pp pub r with hF1
    set a := Specie.Machines.ColBuilder.c2658 fr pp pub r with ha
    set u := Specie.Machines.ColBuilder.c2659 fr pp pub r with hu
    set b := Specie.Machines.ColBuilder.c5864 fr pp pub r with hb
    set v := Specie.Machines.ColBuilder.c5865 fr pp pub r with hv
    rcases hf with hf | hf
    · simp [hf]
    · obtain ⟨⟨hF00, hF01⟩, ⟨hF10, hF11⟩, ⟨ha0, ha1⟩, ⟨hu0, hu1⟩, ⟨hb0, hb1⟩, ⟨hv0, hv1⟩, hceil⟩ := hw hf
      simp only [hf, one_mul]
      try simp only [← hF0, ← hF1, ← ha, ← hu, ← hb, ← hv]
      obtain ⟨p, hp⟩ : ∃ p : Int, p = (a + b) % 65536 := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k : Int, k = (a + b) / 65536 := ⟨_, rfl⟩
      try rw [← hp]
      try rw [← hk]
      have hp0 : 0 ≤ p := by omega
      have hp1 : p < 65536 := by omega
      have hsum : a + b = p + 65536 * k := by omega
      by_cases hlt : F0 < p
      · try simp only [if_pos hlt]
        obtain ⟨T2, hT2⟩ : ∃ T2 : Int, T2 = F1 - (u + v + k) - 1 := ⟨_, rfl⟩
        try rw [← hT2]
        obtain ⟨DH, hDH⟩ : ∃ DH : Int, DH = T2 % 65536 := ⟨_, rfl⟩
        try rw [← hDH]
        obtain ⟨DL, hDL⟩ : ∃ DL : Int, DL = (F0 - p) % 65536 := ⟨_, rfl⟩
        try rw [← hDL]
        have bH := bits16 DH (by omega) (by omega)
        have bL := bits16 DL (by omega) (by omega)
        first | (split_ifs <;> omega) | omega

      · try simp only [if_neg hlt]
        obtain ⟨T2, hT2⟩ : ∃ T2 : Int, T2 = F1 - (u + v + k) - 0 := ⟨_, rfl⟩
        try rw [← hT2]
        obtain ⟨DH, hDH⟩ : ∃ DH : Int, DH = T2 % 65536 := ⟨_, rfl⟩
        try rw [← hDH]
        obtain ⟨DL, hDL⟩ : ∃ DL : Int, DL = (F0 - p) % 65536 := ⟨_, rfl⟩
        try rw [← hDL]
        have bH := bits16 DH (by omega) (by omega)
        have bL := bits16 DL (by omega) (by omega)
        first | (split_ifs <;> omega) | omega

  · intro r hr
    have hf := hf01 r
    have hw := hwin r
    simp only [Specie.Extracted.FeeCeilFull.ogc9, mc, hP, col2658, col2659, col3960, col3961, col4058, col4059, col5943, col5944, col5945, col4026, col4027, col4028, col4029, col4030, col4031, col4032, col4033, col4034, col4035, col4036, col4037, col4038, col4039, col4040, col4041, col4042, col4043, col4044, col4045, col4046, col4047, col4048, col4049, col4050, col4051, col4052, col4053, col4054, col4055, col4056, col4057, Specie.Block.SecCols.col5864, Specie.Block.SecCols.col5865, Specie.Machines.HbOf.col_unb2963, Specie.Machines.ColBuilder.c4058, Specie.Machines.ColBuilder.c4059, Specie.Machines.ColBuilder.c5943, Specie.Machines.ColBuilder.c5944, Specie.Machines.ColBuilder.c5945, Specie.Machines.ColBuilder.c4026, Specie.Machines.ColBuilder.c4027, Specie.Machines.ColBuilder.c4028, Specie.Machines.ColBuilder.c4029, Specie.Machines.ColBuilder.c4030, Specie.Machines.ColBuilder.c4031, Specie.Machines.ColBuilder.c4032, Specie.Machines.ColBuilder.c4033, Specie.Machines.ColBuilder.c4034, Specie.Machines.ColBuilder.c4035, Specie.Machines.ColBuilder.c4036, Specie.Machines.ColBuilder.c4037, Specie.Machines.ColBuilder.c4038, Specie.Machines.ColBuilder.c4039, Specie.Machines.ColBuilder.c4040, Specie.Machines.ColBuilder.c4041, Specie.Machines.ColBuilder.c4042, Specie.Machines.ColBuilder.c4043, Specie.Machines.ColBuilder.c4044, Specie.Machines.ColBuilder.c4045, Specie.Machines.ColBuilder.c4046, Specie.Machines.ColBuilder.c4047, Specie.Machines.ColBuilder.c4048, Specie.Machines.ColBuilder.c4049, Specie.Machines.ColBuilder.c4050, Specie.Machines.ColBuilder.c4051, Specie.Machines.ColBuilder.c4052, Specie.Machines.ColBuilder.c4053, Specie.Machines.ColBuilder.c4054, Specie.Machines.ColBuilder.c4055, Specie.Machines.ColBuilder.c4056, Specie.Machines.ColBuilder.c4057]
    set F0 := Specie.Machines.ColBuilder.c3960 fr pp pub r with hF0
    set F1 := Specie.Machines.ColBuilder.c3961 fr pp pub r with hF1
    set a := Specie.Machines.ColBuilder.c2658 fr pp pub r with ha
    set u := Specie.Machines.ColBuilder.c2659 fr pp pub r with hu
    set b := Specie.Machines.ColBuilder.c5864 fr pp pub r with hb
    set v := Specie.Machines.ColBuilder.c5865 fr pp pub r with hv
    rcases hf with hf | hf
    · simp [hf]
    · obtain ⟨⟨hF00, hF01⟩, ⟨hF10, hF11⟩, ⟨ha0, ha1⟩, ⟨hu0, hu1⟩, ⟨hb0, hb1⟩, ⟨hv0, hv1⟩, hceil⟩ := hw hf
      simp only [hf, one_mul]
      try simp only [← hF0, ← hF1, ← ha, ← hu, ← hb, ← hv]
      obtain ⟨p, hp⟩ : ∃ p : Int, p = (a + b) % 65536 := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k : Int, k = (a + b) / 65536 := ⟨_, rfl⟩
      try rw [← hp]
      try rw [← hk]
      have hp0 : 0 ≤ p := by omega
      have hp1 : p < 65536 := by omega
      have hsum : a + b = p + 65536 * k := by omega
      by_cases hlt : F0 < p
      · try simp only [if_pos hlt]
        obtain ⟨T2, hT2⟩ : ∃ T2 : Int, T2 = F1 - (u + v + k) - 1 := ⟨_, rfl⟩
        try rw [← hT2]
        obtain ⟨DH, hDH⟩ : ∃ DH : Int, DH = T2 % 65536 := ⟨_, rfl⟩
        try rw [← hDH]
        obtain ⟨DL, hDL⟩ : ∃ DL : Int, DL = (F0 - p) % 65536 := ⟨_, rfl⟩
        try rw [← hDL]
        have bH := bits16 DH (by omega) (by omega)
        have bL := bits16 DL (by omega) (by omega)
        first | (split_ifs <;> omega) | omega

      · try simp only [if_neg hlt]
        obtain ⟨T2, hT2⟩ : ∃ T2 : Int, T2 = F1 - (u + v + k) - 0 := ⟨_, rfl⟩
        try rw [← hT2]
        obtain ⟨DH, hDH⟩ : ∃ DH : Int, DH = T2 % 65536 := ⟨_, rfl⟩
        try rw [← hDH]
        obtain ⟨DL, hDL⟩ : ∃ DL : Int, DL = (F0 - p) % 65536 := ⟨_, rfl⟩
        try rw [← hDL]
        have bH := bits16 DH (by omega) (by omega)
        have bL := bits16 DL (by omega) (by omega)
        first | (split_ifs <;> omega) | omega

  · intro r hr
    have hf := hf01 r
    have hw := hwin r
    simp only [Specie.Extracted.FeeCeilFull.oid_fsum_lo, mc, hP, col2658, col2659, col3960, col3961, col4058, col4059, col5943, col5944, col5945, col4026, col4027, col4028, col4029, col4030, col4031, col4032, col4033, col4034, col4035, col4036, col4037, col4038, col4039, col4040, col4041, col4042, col4043, col4044, col4045, col4046, col4047, col4048, col4049, col4050, col4051, col4052, col4053, col4054, col4055, col4056, col4057, Specie.Block.SecCols.col5864, Specie.Block.SecCols.col5865, Specie.Machines.HbOf.col_unb2963, Specie.Machines.ColBuilder.c4058, Specie.Machines.ColBuilder.c4059, Specie.Machines.ColBuilder.c5943, Specie.Machines.ColBuilder.c5944, Specie.Machines.ColBuilder.c5945, Specie.Machines.ColBuilder.c4026, Specie.Machines.ColBuilder.c4027, Specie.Machines.ColBuilder.c4028, Specie.Machines.ColBuilder.c4029, Specie.Machines.ColBuilder.c4030, Specie.Machines.ColBuilder.c4031, Specie.Machines.ColBuilder.c4032, Specie.Machines.ColBuilder.c4033, Specie.Machines.ColBuilder.c4034, Specie.Machines.ColBuilder.c4035, Specie.Machines.ColBuilder.c4036, Specie.Machines.ColBuilder.c4037, Specie.Machines.ColBuilder.c4038, Specie.Machines.ColBuilder.c4039, Specie.Machines.ColBuilder.c4040, Specie.Machines.ColBuilder.c4041, Specie.Machines.ColBuilder.c4042, Specie.Machines.ColBuilder.c4043, Specie.Machines.ColBuilder.c4044, Specie.Machines.ColBuilder.c4045, Specie.Machines.ColBuilder.c4046, Specie.Machines.ColBuilder.c4047, Specie.Machines.ColBuilder.c4048, Specie.Machines.ColBuilder.c4049, Specie.Machines.ColBuilder.c4050, Specie.Machines.ColBuilder.c4051, Specie.Machines.ColBuilder.c4052, Specie.Machines.ColBuilder.c4053, Specie.Machines.ColBuilder.c4054, Specie.Machines.ColBuilder.c4055, Specie.Machines.ColBuilder.c4056, Specie.Machines.ColBuilder.c4057]
    set F0 := Specie.Machines.ColBuilder.c3960 fr pp pub r with hF0
    set F1 := Specie.Machines.ColBuilder.c3961 fr pp pub r with hF1
    set a := Specie.Machines.ColBuilder.c2658 fr pp pub r with ha
    set u := Specie.Machines.ColBuilder.c2659 fr pp pub r with hu
    set b := Specie.Machines.ColBuilder.c5864 fr pp pub r with hb
    set v := Specie.Machines.ColBuilder.c5865 fr pp pub r with hv
    rcases hf with hf | hf
    · simp [hf]
    · obtain ⟨⟨hF00, hF01⟩, ⟨hF10, hF11⟩, ⟨ha0, ha1⟩, ⟨hu0, hu1⟩, ⟨hb0, hb1⟩, ⟨hv0, hv1⟩, hceil⟩ := hw hf
      simp only [hf, one_mul]
      try simp only [← hF0, ← hF1, ← ha, ← hu, ← hb, ← hv]
      obtain ⟨p, hp⟩ : ∃ p : Int, p = (a + b) % 65536 := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k : Int, k = (a + b) / 65536 := ⟨_, rfl⟩
      try rw [← hp]
      try rw [← hk]
      have hp0 : 0 ≤ p := by omega
      have hp1 : p < 65536 := by omega
      have hsum : a + b = p + 65536 * k := by omega
      by_cases hlt : F0 < p
      · try simp only [if_pos hlt]
        obtain ⟨T2, hT2⟩ : ∃ T2 : Int, T2 = F1 - (u + v + k) - 1 := ⟨_, rfl⟩
        try rw [← hT2]
        obtain ⟨DH, hDH⟩ : ∃ DH : Int, DH = T2 % 65536 := ⟨_, rfl⟩
        try rw [← hDH]
        obtain ⟨DL, hDL⟩ : ∃ DL : Int, DL = (F0 - p) % 65536 := ⟨_, rfl⟩
        try rw [← hDL]
        have bH := bits16 DH (by omega) (by omega)
        have bL := bits16 DL (by omega) (by omega)
        first | (split_ifs <;> omega) | omega

      · try simp only [if_neg hlt]
        obtain ⟨T2, hT2⟩ : ∃ T2 : Int, T2 = F1 - (u + v + k) - 0 := ⟨_, rfl⟩
        try rw [← hT2]
        obtain ⟨DH, hDH⟩ : ∃ DH : Int, DH = T2 % 65536 := ⟨_, rfl⟩
        try rw [← hDH]
        obtain ⟨DL, hDL⟩ : ∃ DL : Int, DL = (F0 - p) % 65536 := ⟨_, rfl⟩
        try rw [← hDL]
        have bH := bits16 DH (by omega) (by omega)
        have bL := bits16 DL (by omega) (by omega)
        first | (split_ifs <;> omega) | omega


end Specie.Block.FeeCeilAlg
