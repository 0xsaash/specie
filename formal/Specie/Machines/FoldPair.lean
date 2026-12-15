import Mathlib.Tactic

/-!
Equal folds of equal-length lists give equal lists, or a concrete collision.
This is the reduction step every "two welded folds" argument needs, stated once and
assumption-free: if two lists of the same length fold to the same value from the same seed
under the same compression `P`, then either the lists are equal or the proof exhibits two
distinct compression inputs with the same output.
Nothing is assumed about `P`: not injectivity, not collision resistance, not that it is a hash.
The disjunct is a witness a forger would have had to produce, so it is usable as the output of
a reduction. It has the same shape as `Specie.Machines.LockAuth.FoldCollision` and
`Specie.Block.HistoryAccumulator.collision_of_distinct_openings`, factored out so the
inner-message connection can use it directly.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.FoldPair

def FoldsCollide {α : Type*} (P : α → α → α) (seed : α) (xs ys : List α) : Prop :=
  xs ≠ ys ∧ xs.foldl P seed = ys.foldl P seed

/-- Equal-length lists with equal folds from the same seed are equal, or yield a P collision. -/
theorem eq_or_collision {α : Type*} (P : α → α → α) (seed : α) :
    ∀ (n : Nat) (xs ys : List α), xs.length = n → ys.length = n →
      xs.foldl P seed = ys.foldl P seed → xs = ys ∨ FoldsCollide P seed xs ys := by
  intro n
  induction n with
  | zero =>
    intro xs ys hx hy _
    left
    rw [List.length_eq_zero_iff.mp hx, List.length_eq_zero_iff.mp hy]
  | succ n ih =>
    intro xs ys hx hy hf
    rcases List.eq_nil_or_concat xs with rfl | ⟨X, x, rfl⟩
    · simp at hx
    rcases List.eq_nil_or_concat ys with rfl | ⟨Y, y, rfl⟩
    · simp at hy
    simp only [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil] at hf
    have hxl : X.length = n := by
      simp only [List.concat_eq_append, List.length_append, List.length_cons, List.length_nil] at hx
      omega
    have hyl : Y.length = n := by
      simp only [List.concat_eq_append, List.length_append, List.length_cons, List.length_nil] at hy
      omega
    by_cases hc : (X.foldl P seed, x) = (Y.foldl P seed, y)
    · have h1 : X.foldl P seed = Y.foldl P seed := congrArg Prod.fst hc
      have h2 : x = y := congrArg Prod.snd hc
      rcases ih X Y hxl hyl h1 with h | h
      · left; rw [h, h2]
      ·
        refine Or.inr ⟨fun he => h.1 ?_, by simpa [List.concat_eq_append, List.foldl_append] using hf⟩
        simp only [List.concat_eq_append] at he
        exact (List.append_inj_left' he rfl)
    ·
      refine Or.inr ⟨fun he => hc ?_, by simpa [List.concat_eq_append, List.foldl_append] using hf⟩
      simp only [List.concat_eq_append] at he
      have hX : X = Y := List.append_inj_left' he rfl
      have hx : x = y := by
        have := List.append_inj_right' he rfl
        simpa using this
      rw [hX, hx]

/-- Extracts the colliding pair, with its position and running folds, from the trace-local event. -/
theorem collision_witness {α : Type*} (P : α → α → α) (seed : α) :
    ∀ (n : Nat) (xs ys : List α), xs.length = n → ys.length = n → FoldsCollide P seed xs ys →
      ∃ k x y, k < n ∧ xs[k]? = some x ∧ ys[k]? = some y
        ∧ ((xs.take k).foldl P seed, x) ≠ ((ys.take k).foldl P seed, y)
        ∧ P ((xs.take k).foldl P seed) x = P ((ys.take k).foldl P seed) y := by
  intro n
  induction n with
  | zero =>
    intro xs ys hx hy hc
    exact absurd (by rw [List.length_eq_zero_iff.mp hx, List.length_eq_zero_iff.mp hy]) hc.1
  | succ n ih =>
    intro xs ys hx hy hc
    rcases List.eq_nil_or_concat xs with rfl | ⟨X, x, rfl⟩
    · simp at hx
    rcases List.eq_nil_or_concat ys with rfl | ⟨Y, y, rfl⟩
    · simp at hy
    simp only [List.concat_eq_append] at hx hy hc ⊢
    have hxl : X.length = n := by simp at hx; omega
    have hyl : Y.length = n := by simp at hy; omega
    have hf : P (X.foldl P seed) x = P (Y.foldl P seed) y := by
      simpa [List.foldl_append] using hc.2
    by_cases hlast : (X.foldl P seed, x) = (Y.foldl P seed, y)
    ·
      have h1 : X.foldl P seed = Y.foldl P seed := congrArg Prod.fst hlast
      have h2 : x = y := congrArg Prod.snd hlast
      have hne : X ≠ Y := by
        intro he; exact hc.1 (by rw [he, h2])
      obtain ⟨k, a, b, hk, ha, hb, hne2, hcol⟩ := ih X Y hxl hyl ⟨hne, h1⟩
      refine ⟨k, a, b, by omega, ?_, ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left (by omega)]; exact ha
      · rw [List.getElem?_append_left (by omega)]; exact hb
      · rwa [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      · rwa [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    ·
      have e1 : (X ++ [x]).take n = X := by rw [← hxl]; simp
      have e2 : (Y ++ [y]).take n = Y := by rw [← hyl]; simp
      refine ⟨n, x, y, by omega, ?_, ?_, ?_, ?_⟩
      · simp [← hxl]
      · simp [← hyl]
      · rw [e1, e2]; exact hlast
      · rw [e1, e2]; exact hf


def CollidesAt {α : Type*} (P : α → α → α) (seed : α) (xs ys : List α) : Prop :=
  ∃ kx ky x y, kx < xs.length ∧ ky < ys.length ∧ xs[kx]? = some x ∧ ys[ky]? = some y
    ∧ ((xs.take kx).foldl P seed, x) ≠ ((ys.take ky).foldl P seed, y)
    ∧ P ((xs.take kx).foldl P seed) x = P ((ys.take ky).foldl P seed) y

def ReturnsToSeed {α : Type*} (P : α → α → α) (seed : α) (l : List α) : Prop :=
  ∃ k w, k < l.length ∧ l[k]? = some w ∧ P ((l.take k).foldl P seed) w = seed

/-- Any two lists folding equally from one seed are equal, collide, or a prefix returns to the seed. -/
theorem eq_or_collision_or_return {α : Type*} (P : α → α → α) (seed : α) :
    ∀ (m : Nat) (xs ys : List α), xs.length + ys.length ≤ m →
      xs.foldl P seed = ys.foldl P seed →
      xs = ys ∨ CollidesAt P seed xs ys ∨ ReturnsToSeed P seed xs ∨ ReturnsToSeed P seed ys := by
  intro m
  induction m with
  | zero =>
    intro xs ys hm _
    left
    rw [List.length_eq_zero_iff.mp (by omega : xs.length = 0),
        List.length_eq_zero_iff.mp (by omega : ys.length = 0)]
  | succ m ih =>
    intro xs ys hm hf
    rcases List.eq_nil_or_concat xs with rfl | ⟨X, x, rfl⟩
    · rcases List.eq_nil_or_concat ys with rfl | ⟨Y, y, rfl⟩
      · exact Or.inl rfl
      · simp only [List.concat_eq_append] at hf ⊢
        refine Or.inr (Or.inr (Or.inr ⟨Y.length, y, by simp, by simp, ?_⟩))
        rw [List.take_left]
        simpa [List.foldl_append] using hf.symm
    · rcases List.eq_nil_or_concat ys with rfl | ⟨Y, y, rfl⟩
      · simp only [List.concat_eq_append] at hf ⊢
        refine Or.inr (Or.inr (Or.inl ⟨X.length, x, by simp, by simp, ?_⟩))
        rw [List.take_left]
        simpa [List.foldl_append] using hf
      · simp only [List.concat_eq_append] at hm hf ⊢
        have hstep : P (X.foldl P seed) x = P (Y.foldl P seed) y := by
          simpa [List.foldl_append] using hf
        by_cases hlast : (X.foldl P seed, x) = (Y.foldl P seed, y)
        · have h1 : X.foldl P seed = Y.foldl P seed := congrArg Prod.fst hlast
          have h2 : x = y := congrArg Prod.snd hlast
          rcases ih X Y (by simp at hm; omega) h1 with he | hc | hr | hr
          · exact Or.inl (by rw [he, h2])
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
        ·
          refine Or.inr (Or.inl ⟨X.length, Y.length, x, y, by simp, by simp, by simp, by simp, ?_, ?_⟩)
          · rw [List.take_left, List.take_left]; exact hlast
          · rw [List.take_left, List.take_left]; exact hstep

/-- Message-connection form: folds of lists embedded by an injective f give equality or collision. -/
theorem eq_or_collision_map {α β : Type*} (P : β → β → β) (seed : β) (f : α → β)
    (hf : Function.Injective f) (xs ys : List α) (hlen : xs.length = ys.length)
    (h : (xs.map f).foldl P seed = (ys.map f).foldl P seed) :
    xs = ys ∨ FoldsCollide P seed (xs.map f) (ys.map f) := by
  rcases eq_or_collision P seed (ys.map f).length (xs.map f) (ys.map f)
      (by simpa using hlen) rfl h with hm | hc
  · exact Or.inl (List.map_injective_iff.mpr hf hm)
  · exact Or.inr hc

/-- A fold written as the recursion acc (j+1) = P (acc j) (w j) is a foldl over List.range. -/
theorem rec_eq_foldl {β : Type*} (P : β → β → β) (seed : β) (w : Nat → β) (acc : Nat → β)
    (h0 : acc 0 = seed) (hs : ∀ j, acc (j + 1) = P (acc j) (w j)) :
    ∀ j, acc j = ((List.range j).map w).foldl P seed := by
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih => rw [hs j, ih, List.range_succ, List.map_append, List.foldl_append]; rfl

/-- Equal-length folds from the same seed, stated directly as a disjunction. -/
theorem eq_or_collision' {α : Type*} (P : α → α → α) (seed : α) (xs ys : List α)
    (hlen : xs.length = ys.length) (hf : xs.foldl P seed = ys.foldl P seed) :
    xs = ys ∨ FoldsCollide P seed xs ys :=
  eq_or_collision P seed ys.length xs ys hlen rfl hf

end Specie.Machines.FoldPair
