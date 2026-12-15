-- Emit formal/Specie/Machines/OpExcl.lean: `Env.mainDisj` derived from two gates already carried.
--
-- The builder's guard oracle needs `SLOCKW + SRELW + SREGW` and `DEL + INS + MAT` to be 0/1. Boolean
-- members are not enough, since three booleans can sum to 3, so the members must be pairwise
-- exclusive. That follows from premises already in the bundle:
--
--   ogc0   `OpStructure.ogc0` = DEL + INS + SLOCKW + SREGW + MAT - ISACT, listed in `ModPremises`
--   ogc11  `OpSelectors.ogc11` = SRELW * (1 - INS), carried by
--          `Specie.Machines.DerivedRanges.g_rel_ins`, a field of `DerivGates`
--          (which is `Owed.deriv`, a hypothesis of `completeness_of_free`)
--
-- With all members boolean, two partition members cannot both be 1: the other three are non-negative
-- and the total is ISACT <= 1. SRELW <= INS by ogc11, so SRELW is exclusive of every partition
-- member except INS, with which it is set together. The route runs through INS, not ISACT.
import Specie.Machines.ColBuilder

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace Specie.Machines.OpExcl

open Specie.Machines.ColBuilder

/-- two members of a five-way partition totalling 0/1 are never both set. All five members
    and the total are EXPLICIT: with the remainder implicit, its `0 ≤ rest` side goal is a
    metavariable and omega has nothing to work with. -/
theorem pair_zero5 {a b c d e s : Int}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hs : s = 0 ∨ s = 1)
    (hp : a + b + c + d + e = s) : a * b = 0 := by
  rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h, h'] <;> ring_nf <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd <;> rcases he with he | he <;>
    rcases hs with hs | hs <;> omega

/-- `ogc11` gives `SRELW ≤ INS`. -/
theorem srelw_le_ins {a b : Int} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : a * (1 - b) = 0) : a ≤ b := by
  rcases ha with h1 | h1
  · rcases hb with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · rcases hb with h2 | h2
    · rw [h1, h2] at h; norm_num at h
    · rw [h1, h2]

/-- if `u ≤ v` and `v` is exclusive of `w`, so is `u`. -/
theorem le_pair_zero {u v w : Int} (huv : u ≤ v) (hu : u = 0 ∨ u = 1)
    (hv : v = 0 ∨ v = 1) (hvw : v * w = 0) : u * w = 0 := by
  rcases hv with h | h
  · rcases hu with h2 | h2
    · rw [h2]; ring
    · rw [h2, h] at huv; exact absurd huv (by norm_num)
  · rw [h, one_mul] at hvw; rw [hvw, mul_zero]

/-- **`Env.mainDisj`, FROM THE PARTITION AND `SRELW ≤ INS`.** -/
theorem mainDisj_holds (fr : Nat → Row)
    (free01 : ∀ r d, d ∈ freeBitCols → fr r d = 0 ∨ fr r d = 1)
    (hpart : ∀ r, fr r 2954 + fr r 2955 + fr r 4374 + fr r 4376 + fr r 2969 = fr r 2953)
    (hrel : ∀ r, fr r 4375 * (1 - fr r 2955) = 0) :
    ∀ r k₁ k₂, (k₁, k₂) ∈ mainDisjPairs → fr r k₁ * fr r k₂ = 0 := by
  intro r k₁ k₂ hk
  have b2953 := free01 r 2953 (by simp [freeBitCols])
  have b2954 := free01 r 2954 (by simp [freeBitCols])
  have b2955 := free01 r 2955 (by simp [freeBitCols])
  have b2969 := free01 r 2969 (by simp [freeBitCols])
  have b4374 := free01 r 4374 (by simp [freeBitCols])
  have b4375 := free01 r 4375 (by simp [freeBitCols])
  have b4376 := free01 r 4376 (by simp [freeBitCols])
  have hle : fr r 4375 ≤ fr r 2955 := srelw_le_ins b4375 b2955 (hrel r)
  have p2954_2955 : fr r 2954 * fr r 2955 = 0 :=
    pair_zero5 b2954 b2955 b4374 b4376 b2969 b2953 (by linarith [hpart r])
  have p2954_4374 : fr r 2954 * fr r 4374 = 0 :=
    pair_zero5 b2954 b4374 b2955 b4376 b2969 b2953 (by linarith [hpart r])
  have p2954_4376 : fr r 2954 * fr r 4376 = 0 :=
    pair_zero5 b2954 b4376 b2955 b4374 b2969 b2953 (by linarith [hpart r])
  have p2954_2969 : fr r 2954 * fr r 2969 = 0 :=
    pair_zero5 b2954 b2969 b2955 b4374 b4376 b2953 (by linarith [hpart r])
  have p2955_4374 : fr r 2955 * fr r 4374 = 0 :=
    pair_zero5 b2955 b4374 b2954 b4376 b2969 b2953 (by linarith [hpart r])
  have p2955_4376 : fr r 2955 * fr r 4376 = 0 :=
    pair_zero5 b2955 b4376 b2954 b4374 b2969 b2953 (by linarith [hpart r])
  have p2955_2969 : fr r 2955 * fr r 2969 = 0 :=
    pair_zero5 b2955 b2969 b2954 b4374 b4376 b2953 (by linarith [hpart r])
  have p4374_4376 : fr r 4374 * fr r 4376 = 0 :=
    pair_zero5 b4374 b4376 b2954 b2955 b2969 b2953 (by linarith [hpart r])
  have p4374_2969 : fr r 4374 * fr r 2969 = 0 :=
    pair_zero5 b4374 b2969 b2954 b2955 b4376 b2953 (by linarith [hpart r])
  have p4376_2969 : fr r 4376 * fr r 2969 = 0 :=
    pair_zero5 b4376 b2969 b2954 b2955 b4374 b2953 (by linarith [hpart r])
  have q2954 : fr r 4375 * fr r 2954 = 0 :=
    le_pair_zero hle b4375 b2955 (by linear_combination p2954_2955)
  have q4374 : fr r 4375 * fr r 4374 = 0 :=
    le_pair_zero hle b4375 b2955 (by linear_combination p2955_4374)
  have q4376 : fr r 4375 * fr r 4376 = 0 :=
    le_pair_zero hle b4375 b2955 (by linear_combination p2955_4376)
  have q2969 : fr r 4375 * fr r 2969 = 0 :=
    le_pair_zero hle b4375 b2955 (by linear_combination p2955_2969)
  simp only [mainDisjPairs, List.mem_cons, List.not_mem_nil, or_false,
             Prod.mk.injEq] at hk
  rcases hk with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · linear_combination p2954_2955
  · linear_combination p2954_2955
  · linear_combination p2954_4374
  · linear_combination p2954_4374
  · linear_combination p2954_4376
  · linear_combination p2954_4376
  · linear_combination p2954_2969
  · linear_combination p2954_2969
  · linear_combination p2955_4374
  · linear_combination p2955_4374
  · linear_combination p2955_4376
  · linear_combination p2955_4376
  · linear_combination p2955_2969
  · linear_combination p2955_2969
  · linear_combination p4374_4376
  · linear_combination p4374_4376
  · linear_combination p4374_2969
  · linear_combination p4374_2969
  · linear_combination p4376_2969
  · linear_combination p4376_2969
  · linear_combination q2954
  · linear_combination q2954
  · linear_combination q4374
  · linear_combination q4374
  · linear_combination q4376
  · linear_combination q4376
  · linear_combination q2969
  · linear_combination q2969

end Specie.Machines.OpExcl
