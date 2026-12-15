import Mathlib.Tactic

/-!
Structural model of the history accumulator: a 24-slot frontier (a Merkle mountain range peak set).
Append is a closed-form carry chain: with t trailing ones in the entering count, slots below t are
emptied, slot t receives the merged running value, and slots above t are untouched. An append at
count 2^24 - 1 is rejected; below that every append succeeds.
Membership binding is constructive: two distinct openings at the same derived position that reach
the same peak exhibit a node collision, with no hash assumption. A variant under an idealized
injective hash is labelled as a model result, since injectivity is stronger than collision
resistance and impossible for a compressing hash.
-/

namespace Specie.History

/-- Number of frontier slots. -/
abbrev PEAKS : ℕ := 24
/-- Largest representable leaf count: every slot occupied. -/
abbrev MAX_COUNT : ℕ := 2 ^ PEAKS - 1

/-- Number of trailing one-bits of n within k slots; the carry length of n to n+1. -/
def trailingOnes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n % 2 = 1 then trailingOnes k (n / 2) + 1 else 0

/-- A frontier over word type α: each slot holds a peak or nothing, plus the leaf count. -/
structure Frontier (α : Type) where
  slot : ℕ → Option α
  count : ℕ

variable {α : Type} (node : α → α → α)

/-- The running carry value after j merges starting from x at slot 0. -/
def mergeUp (F : Frontier α) (x : α) : ℕ → α
  | 0 => x
  | j + 1 => match F.slot j with
      | some p => node p (mergeUp F x j)
      | none => mergeUp F x j

/-- Append x via the closed-form carry chain; none when the carry survives all slots. -/
def append (F : Frontier α) (x : α) : Option (Frontier α) :=
  if trailingOnes PEAKS F.count < PEAKS then
    some { slot := fun i =>
             if i < trailingOnes PEAKS F.count then none
             else if i = trailingOnes PEAKS F.count then some (mergeUp node F x (trailingOnes PEAKS F.count))
             else F.slot i,
           count := F.count + 1 }
  else none

theorem count_append (F : Frontier α) (x : α) (G : Frontier α) (h : append node F x = some G) :
    G.count = F.count + 1 := by
  simp only [append] at h
  split_ifs at h with ht
  · have e := Option.some.inj h
    subst e
    rfl

theorem append_det (F : Frontier α) (x : α) : ∀ G₁ G₂, append node F x = some G₁ → append node F x = some G₂ → G₁ = G₂ := by
  intro G₁ G₂ h₁ h₂; rw [h₁] at h₂; exact Option.some.inj h₂

/-- The carry chain changes exactly slots 0..t and leaves higher slots unchanged. -/
theorem append_closed_form (F : Frontier α) (x : α) (G : Frontier α) (h : append node F x = some G) :
    (∀ i, i < trailingOnes PEAKS F.count → G.slot i = none) ∧
    G.slot (trailingOnes PEAKS F.count) = some (mergeUp node F x (trailingOnes PEAKS F.count)) ∧
    (∀ i, trailingOnes PEAKS F.count < i → G.slot i = F.slot i) := by
  simp only [append] at h
  split_ifs at h with ht
  · have e := Option.some.inj h
    subst e
    refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
    · simp [hi]
    · simp
    · have h1 : ¬ i < trailingOnes PEAKS F.count := by omega
      have h2 : i ≠ trailingOnes PEAKS F.count := by omega
      simp [h1, h2]

theorem trailingOnes_le (k n : ℕ) : trailingOnes k n ≤ k := by
  induction k generalizing n with
  | zero => simp [trailingOnes]
  | succ k ih =>
    unfold trailingOnes
    split_ifs
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

/-- A carry through all k slots means the low k bits of n are all ones. -/
theorem mod_of_trailingOnes_eq (k n : ℕ) (h : trailingOnes k n = k) : n % 2 ^ k = 2 ^ k - 1 := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    unfold trailingOnes at h
    split_ifs at h with hb
    have ih' := ih (n / 2) (Nat.succ_injective h)
    have hm : n % (2 * 2 ^ k) = n % 2 + 2 * (n / 2 % 2 ^ k) := Nat.mod_mul
    rw [pow_succ', hm, ih', hb]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- At entering count 2^24 - 1 the append is rejected. -/
theorem append_full_fails (F : Frontier α) (x : α) (hc : F.count = MAX_COUNT) : append node F x = none := by
  have hfull : trailingOnes PEAKS MAX_COUNT = PEAKS := by decide
  simp [append, hc, hfull]

/-- Below the capacity boundary every append succeeds. -/
theorem append_ok_of_lt (F : Frontier α) (x : α) (hc : F.count < MAX_COUNT) : ∃ G, append node F x = some G := by
  have hne : trailingOnes PEAKS F.count ≠ PEAKS := by
    intro h
    have hm := mod_of_trailingOnes_eq PEAKS F.count h
    simp only [MAX_COUNT] at hc
    have hlt : F.count < 2 ^ PEAKS := by omega
    rw [Nat.mod_eq_of_lt hlt] at hm
    omega
  have hlt : trailingOnes PEAKS F.count < PEAKS := lt_of_le_of_ne (trailingOnes_le _ _) hne
  refine ⟨{ slot := fun i =>
              if i < trailingOnes PEAKS F.count then none
              else if i = trailingOnes PEAKS F.count then some (mergeUp node F x (trailingOnes PEAKS F.count))
              else F.slot i,
            count := F.count + 1 }, ?_⟩
  unfold append
  rw [if_pos hlt]

/-- Fold a leaf up a path of siblings with left/right directions to a peak. -/
def foldPath (x : α) : List (α × Bool) → α
  | [] => x
  | (s, b) :: rest => foldPath (if b then node s x else node x s) rest

/-- Idealized model: node never maps two different ordered input pairs to one output. -/
def InjectiveNode : Prop := ∀ a b c d, node a b = node c d → a = c ∧ b = d

/-- Two distinct ordered input pairs of node with equal outputs. -/
def NodeCollision : Prop := ∃ a b c d, node a b = node c d ∧ (a ≠ c ∨ b ≠ d)

-- Directions must be fixed by the position: node x s = node s x swaps leaf and sibling,
-- so equal path length alone does not bind.
/-- Under injective node, equal directions and equal peak imply equal leaf and path. -/
theorem binding_in_injective_model (hcr : InjectiveNode node) (x y : α) :
    ∀ (p q : List (α × Bool)), p.map Prod.snd = q.map Prod.snd → foldPath node x p = foldPath node y q → x = y ∧ p = q := by
  intro p
  induction p generalizing x y with
  | nil => intro q hl h; cases q with
    | nil => simpa [foldPath] using h
    | cons _ _ => simp at hl
  | cons sb rest ih =>
    intro q hl h
    cases q with
    | nil => simp at hl
    | cons sb' rest' =>
      obtain ⟨s, b⟩ := sb; obtain ⟨s', b'⟩ := sb'
      simp only [foldPath] at h
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨hb, hrest⟩ := hl
      subst hb
      obtain ⟨h1, h2⟩ := ih _ _ _ hrest h
      cases b <;> simp at h1 <;> obtain ⟨e1, e2⟩ := hcr _ _ _ _ h1 <;> subst e1 <;> subst e2 <;> simp_all

/-- Distinct openings with equal directions reaching the same peak exhibit a node collision. -/
theorem collision_of_distinct_openings (x y : α) :
    ∀ (p q : List (α × Bool)), p.map Prod.snd = q.map Prod.snd → foldPath node x p = foldPath node y q →
      (x ≠ y ∨ p ≠ q) → NodeCollision node := by
  intro p
  induction p generalizing x y with
  | nil =>
    intro q hl h hne
    cases q with
    | nil => simp [foldPath] at h; subst h; simp at hne
    | cons _ _ => simp at hl
  | cons sb rest ih =>
    intro q hl h hne
    cases q with
    | nil => simp at hl
    | cons sb' rest' =>
      obtain ⟨s, b⟩ := sb; obtain ⟨s', b'⟩ := sb'
      simp only [foldPath] at h
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨hb, hrest⟩ := hl
      subst hb
      by_cases hsame : (if b then node s x else node x s) = (if b then node s' y else node y s') ∧ rest = rest'
      · obtain ⟨heq, hr⟩ := hsame
        subst hr
        by_cases hin : x = y ∧ s = s'
        · obtain ⟨rfl, rfl⟩ := hin; simp at hne
        · cases b <;> simp at heq
          · exact ⟨x, s, y, s', heq, by tauto⟩
          · exact ⟨s, x, s', y, heq, by tauto⟩
      · exact ih _ _ _ hrest h (not_and_or.mp hsame)

end Specie.History
