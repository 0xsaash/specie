/-!
Order faithfulness of the n-limb lexicographic comparison.

For lists of canonical limbs (each below 2^31), the big-endian packed integer order coincides with
the most-significant-limb-first lexicographic decision. This is the general form of the 12-limb
`word_lt_12` comparison that `word_cmp24.rs` arithmetizes as a flattened scan over 12*31 = 372
bit pairs, so the scan neither over- nor under-reports `<` for any limb count.
It generalizes the 2-limb kernel `lex2_faithful`. Core lemmas and `omega` only; no Mathlib.
-/

set_option linter.unusedVariables false

namespace Specie

/-- Limb radix 2^31; canonical limbs are below it. -/
def R : Nat := 2147483648

/-- Big-endian pack of a limb list; the head is the most significant limb. -/
def packBE : List Nat → Nat
  | [] => 0
  | x :: xs => x * R ^ xs.length + packBE xs

/-- Lexicographic `<`, most significant limb first. -/
def lexLt : List Nat → List Nat → Bool
  | x :: xs, y :: ys => if x < y then true else if x = y then lexLt xs ys else false
  | _, _ => false

/-- A packed list of canonical limbs is below the radix raised to its length. -/
theorem packBE_lt : ∀ (xs : List Nat), (∀ x ∈ xs, x < R) → packBE xs < R ^ xs.length
  | [], _ => by simp [packBE]
  | a :: as, h => by
    have ha : a < R := h a (List.mem_cons_self)
    have has : ∀ x ∈ as, x < R := fun x hx => h x (List.mem_cons_of_mem a hx)
    have ihb : packBE as < R ^ as.length := packBE_lt as has
    show a * R ^ as.length + packBE as < R ^ (a :: as).length
    rw [List.length_cons, Nat.pow_succ]
    have key : a * R ^ as.length + packBE as < (a + 1) * R ^ as.length := by
      rw [Nat.succ_mul]; omega
    have key2 : (a + 1) * R ^ as.length ≤ R ^ as.length * R := by
      calc (a + 1) * R ^ as.length
          = R ^ as.length * (a + 1) := Nat.mul_comm _ _
        _ ≤ R ^ as.length * R := Nat.mul_le_mul (Nat.le_refl _) (by omega : a + 1 ≤ R)
    omega

/-- For equal-length canonical limb lists, packed integer `<` holds iff `lexLt` does. -/
theorem lex_faithful :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      (∀ x ∈ xs, x < R) → (∀ y ∈ ys, y < R) →
      ((packBE xs < packBE ys) ↔ lexLt xs ys = true)
  | [], [], _, _, _ => by simp [packBE, lexLt]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hx, hy => by
    have hlen' : as.length = bs.length := by simpa using hlen
    have ha : a < R := hx a (List.mem_cons_self)
    have hb : b < R := hy b (List.mem_cons_self)
    have hxs : ∀ x ∈ as, x < R := fun x hx' => hx x (List.mem_cons_of_mem a hx')
    have hys : ∀ y ∈ bs, y < R := fun y hy' => hy y (List.mem_cons_of_mem b hy')
    have hpa : packBE as < R ^ as.length := packBE_lt as hxs
    have hpb : packBE bs < R ^ bs.length := packBE_lt bs hys
    show a * R ^ as.length + packBE as < b * R ^ bs.length + packBE bs ↔ lexLt (a :: as) (b :: bs) = true
    rw [← hlen'] at hpb ⊢
    generalize hP : R ^ as.length = P at hpa hpb ⊢
    by_cases hab : a < b
    ·
      have key : a * P + packBE as < (a + 1) * P := by rw [Nat.succ_mul]; omega
      have key2 : (a + 1) * P ≤ b * P := Nat.mul_le_mul (by omega : a + 1 ≤ b) (Nat.le_refl P)
      simp only [lexLt, if_pos hab]
      exact iff_of_true (by omega) trivial
    · by_cases hab2 : a = b
      ·
        subst hab2
        have ih := lex_faithful as bs hlen' hxs hys
        have hll : lexLt (a :: as) (a :: bs) = lexLt as bs := by simp [lexLt]
        rw [hll]
        constructor
        · intro h; exact ih.mp (by omega)
        · intro h; have := ih.mpr h; omega
      ·
        have hba : b < a := by omega
        have key : b * P + packBE bs < (b + 1) * P := by rw [Nat.succ_mul]; omega
        have key2 : (b + 1) * P ≤ a * P := Nat.mul_le_mul (by omega : b + 1 ≤ a) (Nat.le_refl P)
        simp only [lexLt, if_neg hab, if_neg hab2]
        exact iff_of_false (by omega) (by simp)

end Specie
