import Specie.Machines.PermWiring
import Specie.Machines.PermWired
import Specie.Machines.EnvOf
import Specie.Gen.PubOfBlock
import Specie.Machines.LockAuth

/-!
The commitment chain: a coin segment's perm-72 output on row 1 is `PZ (PZ amount owner) salt`.

Row 0 of a coin segment reads `[amount word || owner]` into the commitment permutation (lanes
0..11 and 12..23 of the built main columns). Row 1 reads `[H.P amount owner || salt]`, the first
operand arriving through the two INO lanes and ten latches of row 0's output. Every hypothesis
is about the built columns at the segment's own rows; the permutation's input/output relation
comes from `PermCarried` and the honest wiring.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.CommitChain

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.ColBuilder

/-- The wired input of the commitment perm packs lanes 0..11 as `a` and lanes 12..23 as `b`. -/
theorem wired72_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (a b : Specie.Machines.LockAuth.Word)
    (hlo : ∀ i, i < 12 → col i fr pp pub r = Specie.Gen.PubOfBlock.lb a i)
    (hhi : ∀ i, i < 12 → col (12 + i) fr pp pub r = Specie.Gen.PubOfBlock.lb b i) :
    wired_72 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord a) (ofWord b) := by
  funext i
  unfold wired_72 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    have := hlo i h1
    interval_cases i <;> simp_all [Specie.Gen.PubOfBlock.lb]
  · simp only [h1, if_false]
    by_cases h2 : i < 24
    · have := hhi (i - 12) (by omega)
      have e : 12 + (i - 12) = i := by omega
      rw [e] at this
      have h3 : i - 12 < 12 := by omega
      interval_cases i <;> simp_all [Specie.Gen.PubOfBlock.lb]
    · have h3 : ¬ (i - 12 < 12) := by omega
      simp only [h3, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

/-- The commitment perm's output cells are `PZ a b` when its input row is `[a || b]`. -/
theorem commit_out (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W72 : Nat → St)
    (hP : PermCarried fr 72 W72)
    (hW : ∀ r, W72 r = wired_72 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) (a b : Specie.Machines.LockAuth.Word)
    (hlo : ∀ i, i < 12 → col i fr pp pub r = Specie.Gen.PubOfBlock.lb a i)
    (hhi : ∀ i, i < 12 → col (12 + i) fr pp pub r = Specie.Gen.PubOfBlock.lb b i) (i : Nat) (hi : i < 12) :
    fr r (263 + i) = Specie.Gen.PubOfBlock.lb (PZ a b) i := by
  have h1 := out_is_perm hP r i hi
  have e : 72 + 191 + i = 263 + i := by omega
  rw [e] at h1
  rw [h1, hW r, wired72_pack fr pp pub r a b hlo hhi]
  simp only [Specie.Gen.PubOfBlock.lb, hi, dif_pos, PZ, compress, permute, toInt]

open Specie.Gen.PubOfBlock in
/-- On row 0 of a coin segment the commitment perm reads `[amount word || owner]`. -/
theorem row0_inputs (segs h n k : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hk : k < segs)
    (f74 : fr (k * h) 4374 = 0) (f76 : fr (k * h) 4376 = 0) (aw ow : Specie.Machines.LockAuth.Word)
    (hz : ∀ i, 2 ≤ i → i < 12 → lb aw i = 0)
    (hi0 : fr (k * h) 0 = lb aw 0) (hi1 : fr (k * h) 1 = lb aw 1)
    (hown : ∀ i, i < 12 → fr (k * h) (12 + i) = lb ow i) :
    (∀ i, i < 12 → col i fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = lb aw i) ∧
    (∀ i, i < 12 → col (12 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = lb ow i) := by
  have hlt : k * h < segs * h := Nat.mul_lt_mul_of_pos_right hk (by omega)
  have p0 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 0 = 1 := by
    rw [Specie.Machines.EnvOf.pp_0]; simp [Nat.mul_mod_left, hlt]
  have p1 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 1 = 0 := by
    rw [Specie.Machines.EnvOf.pp_1]; simp [Nat.mul_mod_left]
  have p2 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 2 = 0 := by
    rw [Specie.Machines.EnvOf.pp_2]; simp [Nat.mul_mod_left]
  have p6 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 6 = Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 6 := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hi2 : i < 2
    · interval_cases i
      · have : col 0 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = fr (k * h) 0 := rfl
        rw [this, hi0]
      · have : col 1 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = fr (k * h) 1 := rfl
        rw [this, hi1]
    · have := hz i (by omega) hi
      rw [this]
      interval_cases i <;> first | omega | (simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c2, Specie.Machines.ColBuilder.c3, Specie.Machines.ColBuilder.c4, Specie.Machines.ColBuilder.c5, Specie.Machines.ColBuilder.c6, Specie.Machines.ColBuilder.c7, Specie.Machines.ColBuilder.c8, Specie.Machines.ColBuilder.c9, Specie.Machines.ColBuilder.c10, Specie.Machines.ColBuilder.c11, p0, p1, p2, f76])
  · have := hown i hi
    rw [← this]
    have c4 : Specie.Machines.ColBuilder.c4824 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = 0 := by
      simp [Specie.Machines.ColBuilder.c4824, p1]
    interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c12, Specie.Machines.ColBuilder.c13, Specie.Machines.ColBuilder.c14, Specie.Machines.ColBuilder.c15, Specie.Machines.ColBuilder.c16, Specie.Machines.ColBuilder.c17, Specie.Machines.ColBuilder.c18, Specie.Machines.ColBuilder.c19, Specie.Machines.ColBuilder.c20, Specie.Machines.ColBuilder.c21, Specie.Machines.ColBuilder.c22, Specie.Machines.ColBuilder.c23, c4, p0, p1, p2, f74, f76]

open Specie.Gen.PubOfBlock in
/-- On row 1 of a coin segment the commitment perm reads `[H.P aw ow || salt]`. -/
theorem row1_inputs (segs h n k : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h)
    (hk0 : 1 ≤ k) (hk : k < segs)
    (f74 : fr (k * h + 1) 4374 = 0) (f76 : fr (k * h + 1) 4376 = 0) (f08 : fr (k * h + 1) 4608 = 0)
    (m salt : Specie.Machines.LockAuth.Word)
    (hm0 : fr (k * h + 1) 0 = lb m 0) (hm1 : fr (k * h + 1) 1 = lb m 1)
    (hmj : ∀ j, 2 ≤ j → j < 12 → fr (k * h) (263 + j) = lb m j)
    (hsalt : ∀ i, i < 12 → fr (k * h + 1) (12 + i) = lb salt i) :
    (∀ i, i < 12 → col i fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h + 1) = lb m i) ∧
    (∀ i, i < 12 → col (12 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h + 1) = lb salt i) := by
  have hlt : k * h + 1 < segs * h := by
    have : (k + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hk
    rw [Nat.add_mul] at this; omega
  have hmod : (k * h + 1) % h = 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hmod0 : (k * h) % h = 0 := Nat.mul_mod_left k h
  have hlt0 : k * h < segs * h := by omega
  have q0 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h + 1) 0 = 0 := by
    rw [Specie.Machines.EnvOf.pp_0]; simp [hmod]
  have q1 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h + 1) 1 = 1 := by
    rw [Specie.Machines.EnvOf.pp_1]; simp [hmod, hlt]
  have q2 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h + 1) 2 = 0 := by
    rw [Specie.Machines.EnvOf.pp_2]; simp [hmod]
  have q6 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h + 1) 6 = 0 := by
    rw [Specie.Machines.EnvOf.pp_6]; have : h ≤ k * h := Nat.le_mul_of_pos_left h hk0
    simp; omega
  have p0 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 0 = 1 := by
    rw [Specie.Machines.EnvOf.pp_0]; simp [hmod0, hlt0]
  have p1 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 1 = 0 := by
    rw [Specie.Machines.EnvOf.pp_1]; simp [hmod0]
  have p2 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 2 = 0 := by
    rw [Specie.Machines.EnvOf.pp_2]; simp [hmod0]
  have c4 : Specie.Machines.ColBuilder.c4824 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h + 1) = 0 := by
    simp [Specie.Machines.ColBuilder.c4824, q1, f08]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hi2 : i < 2
    · interval_cases i
      · have : col 0 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h + 1) = fr (k * h + 1) 0 := rfl
        rw [this, hm0]
      · have : col 1 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h + 1) = fr (k * h + 1) 1 := rfl
        rw [this, hm1]
    · have := hmj i (by omega) hi
      rw [← this]
      interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c2, Specie.Machines.ColBuilder.c3, Specie.Machines.ColBuilder.c4, Specie.Machines.ColBuilder.c5, Specie.Machines.ColBuilder.c6, Specie.Machines.ColBuilder.c7, Specie.Machines.ColBuilder.c8, Specie.Machines.ColBuilder.c9, Specie.Machines.ColBuilder.c10, Specie.Machines.ColBuilder.c11, Specie.Machines.ColBuilder.c50, Specie.Machines.ColBuilder.c51, Specie.Machines.ColBuilder.c52, Specie.Machines.ColBuilder.c53, Specie.Machines.ColBuilder.c54, Specie.Machines.ColBuilder.c55, Specie.Machines.ColBuilder.c56, Specie.Machines.ColBuilder.c57, Specie.Machines.ColBuilder.c58, Specie.Machines.ColBuilder.c59, p0, p1, p2, q0, q1, q2]
  · have := hsalt i hi
    rw [← this]
    interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c12, Specie.Machines.ColBuilder.c13, Specie.Machines.ColBuilder.c14, Specie.Machines.ColBuilder.c15, Specie.Machines.ColBuilder.c16, Specie.Machines.ColBuilder.c17, Specie.Machines.ColBuilder.c18, Specie.Machines.ColBuilder.c19, Specie.Machines.ColBuilder.c20, Specie.Machines.ColBuilder.c21, Specie.Machines.ColBuilder.c22, Specie.Machines.ColBuilder.c23, c4, q0, q1, q2, q6, f74, f76, f08]

open Specie.Gen.PubOfBlock in
/-- The perm-72 output on row 1 of a coin segment is `PZ (PZ aw ow) salt`. -/
theorem commit_chain (segs h n k : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (W72 : Nat → St) (hP : PermCarried fr 72 W72)
    (hW : ∀ r, W72 r = wired_72 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (hh : 4 ≤ h) (hk0 : 1 ≤ k) (hk : k < segs)
    (f74 : fr (k * h) 4374 = 0) (f76 : fr (k * h) 4376 = 0)
    (g74 : fr (k * h + 1) 4374 = 0) (g76 : fr (k * h + 1) 4376 = 0) (g08 : fr (k * h + 1) 4608 = 0)
    (aw ow salt : Specie.Machines.LockAuth.Word)
    (hz : ∀ i, 2 ≤ i → i < 12 → lb aw i = 0)
    (hi0 : fr (k * h) 0 = lb aw 0) (hi1 : fr (k * h) 1 = lb aw 1)
    (hown : ∀ i, i < 12 → fr (k * h) (12 + i) = lb ow i)
    (hm0 : fr (k * h + 1) 0 = lb (PZ aw ow) 0) (hm1 : fr (k * h + 1) 1 = lb (PZ aw ow) 1)
    (hsalt : ∀ i, i < 12 → fr (k * h + 1) (12 + i) = lb salt i)
    (i : Nat) (hi : i < 12) :
    fr (k * h + 1) (263 + i) = lb (PZ (PZ aw ow) salt) i := by
  obtain ⟨a0, a1⟩ := row0_inputs segs h n k fr pub hh hk f74 f76 aw ow hz hi0 hi1 hown
  have o0 : ∀ j, j < 12 → fr (k * h) (263 + j) = lb (PZ aw ow) j :=
    fun j hj => commit_out fr _ pub W72 hP hW (k * h) aw ow a0 a1 j hj
  obtain ⟨b0, b1⟩ := row1_inputs segs h n k fr pub hh hk0 hk g74 g76 g08 (PZ aw ow) salt hm0 hm1
    (fun j _ hj => o0 j hj) hsalt
  exact commit_out fr _ pub W72 hP hW (k * h + 1) (PZ aw ow) salt b0 b1 i hi

end Specie.Machines.CommitChain
