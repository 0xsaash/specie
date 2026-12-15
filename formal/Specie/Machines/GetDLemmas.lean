import Mathlib.Tactic

/-!
Lemmas about `List.getD` restated for use across the formal development.

The core library keeps only `List.getD_eq_getElem?_getD`, `getD_cons_*`, `getD_nil`,
`getD_getElem?` and `getD_inj`. The four lemmas below are proved here from that surviving
lemma and the `getElem?` lemmas, in the `Specie.GetD` namespace.
-/

namespace Specie.GetD
variable {α : Type _}

/-- In bounds, `getD` returns the element. -/
theorem eq_getElem (l : List α) (d : α) {i : Nat} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Out of bounds, `getD` returns the default. -/
theorem eq_default (l : List α) (d : α) {i : Nat} (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- An index inside the left part of an append reads the left part. -/
theorem append (l l' : List α) (d : α) (n : Nat) (h : n < l.length) : (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- An index past the left part of an append reads the right part, shifted. -/
theorem append_right (l l' : List α) (d : α) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

end Specie.GetD
