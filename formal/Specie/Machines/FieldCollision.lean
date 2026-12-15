import Specie.Machines.FoldPair
import Specie.Machines.MsgLane
import Specie.Machines.Poseidon2Spec
import Mathlib.Tactic

/-!
Field-level compression collisions, not representation artefacts.
A trace-local fold collision only names two lists, and the corpus's Word has integer limbs
while Poseidon2.ofWord reduces them into the field. Two words differing by p in one limb are
distinct as data but identical as field inputs, so distinctness of arguments alone is vacuous.
This module states a collision of the compression over field elements (two distinct 24-limb
inputs whose permutation agrees on the twelve kept limbs) and converts fold collisions into
one, given canonical limbs. It also states the zero-preimage event for folds returning to zero.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.FieldCollision

open Specie.Machines.LockAuth Specie.Poseidon2

instance : NeZero Specie.Poseidon2.p := ⟨by norm_num [Specie.Poseidon2.p]⟩

/-- Two argument pairs differ as field inputs yet compress to the same twelve output limbs. -/
def CompressionCollisionAt (a b c d : Word) : Prop :=
  (∃ i, i < 24 ∧ packW (ofWord a) (ofWord b) i ≠ packW (ofWord c) (ofWord d) i)
  ∧ ∀ i, i < 12 → permute (packW (ofWord a) (ofWord b)) i = permute (packW (ofWord c) (ofWord d)) i

/-- A limb is canonical: an integer in [0, p) for the field modulus p. -/
def Canon (x : Int) : Prop := 0 ≤ x ∧ x < 2130706433

/-- Every limb of a compression output is canonical. -/
theorem pz_canon (a b : Word) (i : Fin 12) : Canon (PZ a b i) := by
  constructor
  · simp only [PZ]; exact Int.natCast_nonneg _
  · simp only [PZ]
    exact_mod_cast ZMod.val_lt (compress (ofWord a) (ofWord b) i.val)

/-- Every limb of the zero word is canonical. -/
theorem zero_canon (i : Fin 12) : Canon (ZERO i) := by
  simp only [ZERO, Canon]; norm_num

/-- A fold of the compression from a canonical seed stays canonical at every step. -/
theorem foldl_canon : ∀ (l : List Word) (acc : Word), (∀ i, Canon (acc i)) →
    ∀ i, Canon ((l.foldl PZ acc) i) := by
  intro l
  induction l with
  | nil => intro acc h i; exact h i
  | cons w l ih => intro acc h i; exact ih (PZ acc w) (fun j => pz_canon acc w j) i

/-- Canonical integers with equal field images are equal. -/
theorem int_of_canon_inj {x y : Int} (hx : Canon x) (hy : Canon y)
    (h : ((x : Int) : K) = ((y : Int) : K)) : x = y := by
  have h2 : (((x : Int) : K).val : Int) = (((y : Int) : K).val : Int) := by rw [h]
  rwa [Poseidon2.val_of_canon (show 0 ≤ x ∧ x < 2130706433 from hx),
       Poseidon2.val_of_canon (show 0 ≤ y ∧ y < 2130706433 from hy)] at h2

/-- Distinct canonical words have distinct field images. -/
theorem ofWord_ne {a b : Word} (ha : ∀ i, Canon (a i)) (hb : ∀ i, Canon (b i)) (hne : a ≠ b) :
    ∃ i, i < 12 ∧ ofWord a i ≠ ofWord b i := by
  by_contra hc
  push_neg at hc
  exact hne (by
    funext i
    have h := hc i.val i.isLt
    simp only [ofWord, dif_pos i.isLt] at h
    exact int_of_canon_inj (ha i) (hb i) h)

/-- The pair (a, b) compresses to the all-zero word, with both inputs named. -/
def ZeroPreimageAt (a b : Word) : Prop :=
  ∀ i, i < 12 → permute (packW (ofWord a) (ofWord b)) i = 0

/-- A nonempty prefix folding back to the zero seed yields a named zero-preimage. -/
theorem zero_preimage_of_returns {l : List Word} (hl : ∀ w ∈ l, ∀ i, Canon (w i))
    (hr : Specie.Machines.FoldPair.ReturnsToSeed PZ ZERO l) :
    ∃ k w, k < l.length ∧ l[k]? = some w
      ∧ ZeroPreimageAt ((l.take k).foldl PZ ZERO) w := by
  obtain ⟨k, w, hk, hw, hret⟩ := hr
  refine ⟨k, w, hk, hw, ?_⟩
  intro i hi
  have h := congrFun hret ⟨i, hi⟩
  simp only [PZ, compress, ZERO] at h
  have hv : (permute (packW (ofWord ((l.take k).foldl PZ ZERO)) (ofWord w)) i).val = 0 := by
    exact_mod_cast h
  exact ZMod.val_injective _ (by simpa using hv)

/-- Two canonical argument pairs that differ and compress equally form a compression collision. -/
theorem pair_collision {a b c d : Word}
    (ha : ∀ i, Canon (a i)) (hb : ∀ i, Canon (b i)) (hc : ∀ i, Canon (c i)) (hd : ∀ i, Canon (d i))
    (hne : a ≠ c ∨ b ≠ d) (heq : PZ a b = PZ c d) : CompressionCollisionAt a b c d := by
  refine ⟨?_, ?_⟩
  · rcases hne with hne | hne
    · obtain ⟨i, hi, h⟩ := ofWord_ne ha hc hne
      exact ⟨i, by omega, by simpa [packW, hi] using h⟩
    · obtain ⟨i, hi, h⟩ := ofWord_ne hb hd hne
      exact ⟨12 + i, by omega, by simpa [packW, hi] using h⟩
  · intro i hi
    have h := congrFun heq ⟨i, hi⟩
    simp only [PZ, compress] at h
    exact ZMod.val_injective _ (by exact_mod_cast h)

/-- A fold collision over canonical words yields a field-level compression collision. -/
theorem compression_collision_of_folds (xs ys : List Word) (n : Nat)
    (hxn : xs.length = n) (hyn : ys.length = n)
    (hx : ∀ w ∈ xs, ∀ i, Canon (w i)) (hy : ∀ w ∈ ys, ∀ i, Canon (w i))
    (hc : Specie.Machines.FoldPair.FoldsCollide PZ ZERO xs ys) :
    ∃ k x y, k < n ∧ xs[k]? = some x ∧ ys[k]? = some y
      ∧ CompressionCollisionAt ((xs.take k).foldl PZ ZERO) x ((ys.take k).foldl PZ ZERO) y := by
  obtain ⟨k, x, y, hk, hxk, hyk, hne, hcol⟩ := Specie.Machines.FoldPair.collision_witness PZ ZERO n xs ys hxn hyn hc
  set A := (xs.take k).foldl PZ ZERO with hA
  set B := (ys.take k).foldl PZ ZERO with hB
  have hAc : ∀ i, Canon (A i) := foldl_canon _ ZERO zero_canon
  have hBc : ∀ i, Canon (B i) := foldl_canon _ ZERO zero_canon
  have hxc : ∀ i, Canon (x i) := hx x (List.mem_of_getElem? hxk)
  have hyc : ∀ i, Canon (y i) := hy y (List.mem_of_getElem? hyk)
  refine ⟨k, x, y, hk, hxk, hyk, ?_, ?_⟩
  ·
    by_cases hAB : A = B
    · have hxy : x ≠ y := by intro h; exact hne (by rw [hAB, h])
      obtain ⟨i, hi, hne'⟩ := ofWord_ne hxc hyc hxy
      exact ⟨12 + i, by omega, by simpa [packW, hi] using hne'⟩
    · obtain ⟨i, hi, hne'⟩ := ofWord_ne hAc hBc hAB
      exact ⟨i, by omega, by simpa [packW, hi] using hne'⟩
  ·
    intro i hi
    have h := congrFun hcol ⟨i, hi⟩
    simp only [PZ, compress] at h
    exact ZMod.val_injective _ (by exact_mod_cast h)

/-- Differing canonical lists with equal folds give a compression collision or a zero preimage. -/
theorem field_events_of_folds (xs ys : List Word)
    (hx : ∀ w ∈ xs, ∀ i, Canon (w i)) (hy : ∀ w ∈ ys, ∀ i, Canon (w i))
    (hne : xs ≠ ys) (heq : xs.foldl PZ ZERO = ys.foldl PZ ZERO) :
    (∃ kx ky x y, kx < xs.length ∧ ky < ys.length ∧ xs[kx]? = some x ∧ ys[ky]? = some y
        ∧ CompressionCollisionAt ((xs.take kx).foldl PZ ZERO) x ((ys.take ky).foldl PZ ZERO) y)
      ∨ (∃ k w, k < xs.length ∧ xs[k]? = some w
          ∧ ZeroPreimageAt ((xs.take k).foldl PZ ZERO) w)
      ∨ (∃ k w, k < ys.length ∧ ys[k]? = some w
          ∧ ZeroPreimageAt ((ys.take k).foldl PZ ZERO) w) := by
  rcases Specie.Machines.FoldPair.eq_or_collision_or_return PZ ZERO (xs.length + ys.length) xs ys le_rfl heq with
    he | hc | hr | hr
  · exact absurd he hne
  · obtain ⟨kx, ky, x, y, hk1, hk2, ha, hb, hdiff, hcol⟩ := hc
    refine Or.inl ⟨kx, ky, x, y, hk1, hk2, ha, hb, ?_⟩
    exact pair_collision (foldl_canon _ ZERO zero_canon) (hx x (List.mem_of_getElem? ha))
      (foldl_canon _ ZERO zero_canon) (hy y (List.mem_of_getElem? hb))
      (by by_cases h : (xs.take kx).foldl PZ ZERO = (ys.take ky).foldl PZ ZERO
          · exact Or.inr (fun hxy => hdiff (by rw [h, hxy]))
          · exact Or.inl h) hcol
  · exact Or.inr (Or.inl (zero_preimage_of_returns hx hr))
  · exact Or.inr (Or.inr (zero_preimage_of_returns hy hr))

end Specie.Machines.FieldCollision
