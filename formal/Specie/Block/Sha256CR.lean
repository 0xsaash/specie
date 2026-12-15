import Specie.Block.CV2PayloadInst

/-!
SHA-256 collision resistance as an explicit premise, and the Merkle forking lemma.
Sha256CR is the negation of 'two distinct inputs share a digest'. As a closed statement it is
false (pigeonhole), so it is an externally reviewed cryptographic premise, never an axiom.
The content that needs no premise is the reduction form: a failed binding claim exhibits two
distinct byte strings with the same SHA-256 digest.
mth_inj_or_coll: equal RFC-6962 Merkle tree hashes of two leaf lists force equal lists or a
collision. Lengths are not assumed equal; the recursion splits by position and rebuilds the
lists as take ++ drop, so the split points need not be compared.
-/

set_option autoImplicit false

namespace Specie.HP3

open Specie.CV2.Sha256 Specie.CV2.Enc

/-- Two distinct byte strings with the same SHA-256 digest exist. -/
def Sha256Collision : Prop := ∃ a b : Array UInt8, a ≠ b ∧ sha256 a = sha256 b

/-- The premise that no SHA-256 collision exists (not provable; externally reviewed). -/
def Sha256CR : Prop := ¬ Sha256Collision

theorem sha256_size (m : Array UInt8) : (sha256 m).size = 32 := by
  unfold sha256
  generalize (List.foldl (fun s i => compress s (pad m) (i * 64)) H0 (List.range ((pad m).size / 64))) = st
  simp [List.range, List.range.loop, List.foldl]

theorem mthFuel_size (f : Nat) (L : List (Array UInt8)) : (mthFuel f L).size = 32 := by
  rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp [mthFuel, sha256_size]
  · simp [mthFuel, sha256_size]
  · rcases f with _ | f <;> simp [mthFuel, sha256_size]

theorem mth_size (L : List (Array UInt8)) : (mth L).size = 32 := mthFuel_size _ _

theorem go_bounds (n : Nat) : ∀ k acc, 1 ≤ acc → acc < n + 2 →
    1 ≤ splitPoint.go n k acc ∧ splitPoint.go n k acc < n + 2 := by
  intro k
  induction k with
  | zero => intro acc h1 h2; simp only [splitPoint.go]; omega
  | succ k ih =>
    intro acc h1 h2
    simp only [splitPoint.go]
    split
    · exact ih _ (by omega) (by omega)
    · omega

theorem splitPoint_bounds (n : Nat) (h : 2 ≤ n) : 1 ≤ splitPoint n ∧ splitPoint n < n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [splitPoint]
  exact go_bounds m (m+2) 1 le_rfl (by omega)

theorem mthFuel_node (f : Nat) (L : List (Array UInt8)) (h : 2 ≤ L.length) :
    mthFuel (f+1) L = sha256 (#[(1:UInt8)] ++ mthFuel f (L.take (splitPoint L.length))
      ++ mthFuel f (L.drop (splitPoint L.length))) := by
  rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h
  · simp at h
  · simp [mthFuel]

theorem pre_eq_or_coll {x y : Array UInt8} (h : sha256 x = sha256 y) : x = y ∨ Sha256Collision := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  · exact Or.inr ⟨x, y, hxy, h⟩

theorem mthFuel_nil (f : Nat) : mthFuel f ([] : List (Array UInt8)) = sha256 #[] := by
  simp [mthFuel]

theorem mthFuel_single (f : Nat) (d : Array UInt8) : mthFuel f [d] = sha256 (#[(0:UInt8)] ++ d) := by
  simp [mthFuel]

theorem tag_ne {a b c : Array UInt8} : (#[(0:UInt8)] ++ a) ≠ (#[(1:UInt8)] ++ b ++ c) := by
  intro h
  have := congrArg (fun x : Array UInt8 => x[0]?) h
  simp at this

theorem nil_ne_leaf {a : Array UInt8} : (#[] : Array UInt8) ≠ #[(0:UInt8)] ++ a := by
  intro h
  have := congrArg Array.size h
  simp at this
  omega

theorem nil_ne_node {a b : Array UInt8} : (#[] : Array UInt8) ≠ #[(1:UInt8)] ++ a ++ b := by
  intro h
  have := congrArg Array.size h
  simp at this
  omega

theorem node_pre_inj {l1 r1 l2 r2 : Array UInt8} (hl1 : l1.size = 32) (hl2 : l2.size = 32)
    (h : #[(1:UInt8)] ++ l1 ++ r1 = #[(1:UInt8)] ++ l2 ++ r2) : l1 = l2 ∧ r1 = r2 := by
  have h1 := congrArg Array.toList h
  simp only [Array.toList_append, List.append_assoc] at h1
  have h2 : l1.toList ++ r1.toList = l2.toList ++ r2.toList := by simpa using h1
  have hlen : l1.toList.length = l2.toList.length := by simp [hl1, hl2]
  obtain ⟨e1, e2⟩ := List.append_inj h2 hlen
  exact ⟨Array.toList_inj.mp e1, Array.toList_inj.mp e2⟩

/-- Forking lemma with explicit fuel: equal digests give equal lists or a collision. -/
theorem mthFuel_inj_or_coll : ∀ (n : Nat) (L1 L2 : List (Array UInt8)) (f1 f2 : Nat),
    L1.length ≤ n → L1.length ≤ f1 + 1 → L2.length ≤ f2 + 1 →
    mthFuel f1 L1 = mthFuel f2 L2 → L1 = L2 ∨ Sha256Collision := by
  intro n
  induction n with
  | zero =>
    intro L1 L2 f1 f2 h0 hf1 hf2 h
    have : L1 = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    rcases L2 with _ | ⟨b, _ | ⟨c, t⟩⟩
    · exact Or.inl rfl
    · rw [mthFuel_nil, mthFuel_single] at h
      rcases pre_eq_or_coll h with h | h
      · exact absurd h nil_ne_leaf
      · exact Or.inr h
    · rcases f2 with _ | f2
      · simp at hf2
      · rw [mthFuel_nil, mthFuel_node _ _ (by simp)] at h
        rcases pre_eq_or_coll h with h | h
        · exact absurd h nil_ne_node
        · exact Or.inr h
  | succ n ih =>
    intro L1 L2 f1 f2 h0 hf1 hf2 h
    have hcase1 : L1.length = 0 ∨ L1.length = 1 ∨ 2 ≤ L1.length := by omega
    have hcase2 : L2.length = 0 ∨ L2.length = 1 ∨ 2 ≤ L2.length := by omega
    rcases hcase1 with h1 | h1 | h1 <;> rcases hcase2 with h2 | h2 | h2
    · have e1 := List.length_eq_zero_iff.mp h1
      have e2 := List.length_eq_zero_iff.mp h2
      exact Or.inl (by rw [e1, e2])
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h2
      have e1 := List.length_eq_zero_iff.mp h1
      subst e1
      rw [mthFuel_nil, mthFuel_single] at h
      rcases pre_eq_or_coll h with h | h
      · exact absurd h nil_ne_leaf
      · exact Or.inr h
    · rcases f2 with _ | f2
      · omega
      · have e1 := List.length_eq_zero_iff.mp h1
        subst e1
        rw [mthFuel_nil, mthFuel_node _ _ h2] at h
        rcases pre_eq_or_coll h with h | h
        · exact absurd h nil_ne_node
        · exact Or.inr h
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      have e2 := List.length_eq_zero_iff.mp h2
      subst e2
      rw [mthFuel_nil, mthFuel_single] at h
      rcases pre_eq_or_coll h.symm with h | h
      · exact absurd h nil_ne_leaf
      · exact Or.inr h
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h2
      rw [mthFuel_single, mthFuel_single] at h
      rcases pre_eq_or_coll h with h | h
      · have : a = b := by
          have := congrArg Array.toList h
          simpa using this
        exact Or.inl (by rw [this])
      · exact Or.inr h
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      rcases f2 with _ | f2
      · omega
      · rw [mthFuel_single, mthFuel_node _ _ h2] at h
        rcases pre_eq_or_coll h with h | h
        · exact absurd h tag_ne
        · exact Or.inr h
    · rcases f1 with _ | f1
      · omega
      · have e2 := List.length_eq_zero_iff.mp h2
        subst e2
        rw [mthFuel_nil, mthFuel_node _ _ h1] at h
        rcases pre_eq_or_coll h.symm with h | h
        · exact absurd h nil_ne_node
        · exact Or.inr h
    · rcases f1 with _ | f1
      · omega
      · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h2
        rw [mthFuel_single, mthFuel_node _ _ h1] at h
        rcases pre_eq_or_coll h.symm with h | h
        · exact absurd h tag_ne
        · exact Or.inr h
    · rcases f1 with _ | f1
      · omega
      · rcases f2 with _ | f2
        · omega
        · rw [mthFuel_node _ _ h1, mthFuel_node _ _ h2] at h
          rcases pre_eq_or_coll h with h | h
          · obtain ⟨hl, hr⟩ := node_pre_inj (mthFuel_size _ _) (mthFuel_size _ _) h
            obtain ⟨p1, q1⟩ := splitPoint_bounds _ h1
            obtain ⟨p2, q2⟩ := splitPoint_bounds _ h2
            have A := ih (L1.take (splitPoint L1.length)) (L2.take (splitPoint L2.length)) f1 f2
              (by simp; omega) (by simp; omega) (by simp; omega) hl
            have B := ih (L1.drop (splitPoint L1.length)) (L2.drop (splitPoint L2.length)) f1 f2
              (by simp; omega) (by simp; omega) (by simp; omega) hr
            rcases A with A | A
            · rcases B with B | B
              · left
                rw [← List.take_append_drop (splitPoint L1.length) L1, A, B, List.take_append_drop]
              · exact Or.inr B
            · exact Or.inr A
          · exact Or.inr h

/-- Equal Merkle tree hashes give equal leaf lists or a SHA-256 collision. -/
theorem mth_inj_or_coll (L1 L2 : List (Array UInt8)) (h : mth L1 = mth L2) :
    L1 = L2 ∨ Sha256Collision :=
  mthFuel_inj_or_coll L1.length L1 L2 _ _ le_rfl (by omega) (by omega) h

/-- Under Sha256CR, equal Merkle tree hashes imply equal leaf lists. -/
theorem mth_inj_of_cr (hcr : Sha256CR) (L1 L2 : List (Array UInt8)) (h : mth L1 = mth L2) : L1 = L2 :=
  (mth_inj_or_coll L1 L2 h).resolve_right hcr

end Specie.HP3
