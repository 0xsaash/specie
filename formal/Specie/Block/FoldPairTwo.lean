import Specie.Machines.FoldPair
import Mathlib.Tactic

/-!
Two-seed fold pairs: a collision lemma for lists folded from different seeds.
The single-seed fold lemmas compare two lists folded from the same seed. The digest fold
alternative allows the seeds to differ. Folding two lists to a common value from seeds s1, s2
gives one of: (1) equal seeds and equal lists; (2) a compression collision at named positions;
(3) a nonempty prefix of xs folds from s1 to s2; (4) a nonempty prefix of ys folds from s2 to s1.
Cases (3) and (4) are the cost of unequal lengths. The proof inducts on a length budget and
destructures both lists from the end. Nothing is assumed about the compression function P.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.FoldPairTwo

/-- A compression collision at named positions of two lists folded from two seeds. -/
def CollidesAt2 {α : Type*} (P : α → α → α) (s₁ s₂ : α) (xs ys : List α) : Prop :=
  ∃ kx ky x y, kx < xs.length ∧ ky < ys.length ∧ xs[kx]? = some x ∧ ys[ky]? = some y
    ∧ ((xs.take kx).foldl P s₁, x) ≠ ((ys.take ky).foldl P s₂, y)
    ∧ P ((xs.take kx).foldl P s₁) x = P ((ys.take ky).foldl P s₂) y

/-- A nonempty prefix of l, folded from `from_`, lands on `onto`. -/
def ReachesSeed {α : Type*} (P : α → α → α) (from_ onto : α) (l : List α) : Prop :=
  ∃ k w, k < l.length ∧ l[k]? = some w ∧ P ((l.take k).foldl P from_) w = onto

/-- Equal folds from two seeds give equality, a collision, or a cross-seed landing. -/
theorem eq_or_collision_or_cross {α : Type*} (P : α → α → α) (s₁ s₂ : α) :
    ∀ (m : Nat) (xs ys : List α), xs.length + ys.length ≤ m →
      xs.foldl P s₁ = ys.foldl P s₂ →
      (s₁ = s₂ ∧ xs = ys) ∨ CollidesAt2 P s₁ s₂ xs ys
        ∨ ReachesSeed P s₁ s₂ xs ∨ ReachesSeed P s₂ s₁ ys := by
  intro m
  induction m with
  | zero =>
    intro xs ys hm hf
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst hx; subst hy
    simp only [List.foldl_nil] at hf
    exact Or.inl ⟨hf, rfl⟩
  | succ m ih =>
    intro xs ys hm hf
    rcases List.eq_nil_or_concat xs with rfl | ⟨X, x, rfl⟩
    · rcases List.eq_nil_or_concat ys with rfl | ⟨Y, y, rfl⟩
      · simp only [List.foldl_nil] at hf
        exact Or.inl ⟨hf, rfl⟩
      ·
        simp only [List.concat_eq_append] at hf ⊢
        refine Or.inr (Or.inr (Or.inr ⟨Y.length, y, by simp, by simp, ?_⟩))
        rw [List.take_left]
        simpa [List.foldl_append] using hf.symm
    · rcases List.eq_nil_or_concat ys with rfl | ⟨Y, y, rfl⟩
      ·
        simp only [List.concat_eq_append] at hf ⊢
        refine Or.inr (Or.inr (Or.inl ⟨X.length, x, by simp, by simp, ?_⟩))
        rw [List.take_left]
        simpa [List.foldl_append] using hf
      · simp only [List.concat_eq_append] at hm hf ⊢
        have hstep : P (X.foldl P s₁) x = P (Y.foldl P s₂) y := by
          simpa [List.foldl_append] using hf
        by_cases hlast : (X.foldl P s₁, x) = (Y.foldl P s₂, y)
        · have h1 : X.foldl P s₁ = Y.foldl P s₂ := congrArg Prod.fst hlast
          have h2 : x = y := congrArg Prod.snd hlast
          rcases ih X Y (by simp at hm; omega) h1 with ⟨hs, he⟩ | hc | hr | hr
          · exact Or.inl ⟨hs, by rw [he, h2]⟩
          · obtain ⟨kx, ky, a, b, hk1, hk2, ha, hb, hne, hcol⟩ := hc
            refine Or.inr (Or.inl ⟨kx, ky, a, b, by simp; omega, by simp; omega, ?_, ?_, ?_, ?_⟩)
            · rw [List.getElem?_append_left hk1]; exact ha
            · rw [List.getElem?_append_left hk2]; exact hb
            · rwa [List.take_append_of_le_length (by omega),
                   List.take_append_of_le_length (by omega)]
            · rwa [List.take_append_of_le_length (by omega),
                   List.take_append_of_le_length (by omega)]
          · obtain ⟨k, w, hk, hw, hret⟩ := hr
            refine Or.inr (Or.inr (Or.inl ⟨k, w, by simp; omega, ?_, ?_⟩))
            · rw [List.getElem?_append_left hk]; exact hw
            · rwa [List.take_append_of_le_length (by omega)]
          · obtain ⟨k, w, hk, hw, hret⟩ := hr
            refine Or.inr (Or.inr (Or.inr ⟨k, w, by simp; omega, ?_, ?_⟩))
            · rw [List.getElem?_append_left hk]; exact hw
            · rwa [List.take_append_of_le_length (by omega)]
        · refine Or.inr (Or.inl ⟨X.length, Y.length, x, y, by simp, by simp, by simp, by simp, ?_, ?_⟩)
          · rw [List.take_left, List.take_left]; exact hlast
          · rw [List.take_left, List.take_left]; exact hstep

end Specie.Block.FoldPairTwo
