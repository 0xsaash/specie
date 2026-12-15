import Specie.Gen.ExtractedMembership

/-!
Proves properties of the membership AIR (a coin is in the set R) from its extracted gates.
The generated module Specie.Gen.ExtractedMembership is produced from `Membership24Air::eval`.
`memSeedsLeaf` is the first-row weld that seeds the Merkle fold at the claimed leaf. The fold
then reproduces the committed root through the last-row weld, which gives membership; that step
relies on Poseidon2 injectivity, an external assumption. Columns: NODE[0] is column 1, and
leaf[0] is public input 0.
The path-direction bit BIT (column 0) is only constrained to be boolean. The theorems show it
cannot be chosen freely: the order gates fix the permutation input as (node, sib) for BIT = 0 and
as the swap (sib, node) for BIT = 1, so a wrong bit folds to a different root.
-/

set_option linter.unusedVariables false
namespace Specie.Extracted.Mem

/-- On the first row the fold starts at the claimed leaf: NODE[0] equals public input 0. -/
theorem extracted_membership_seeds_leaf
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hfirst : FIRST = 1)
    (h : memSeedsLeaf l n lp np pub_ FIRST LAST TRANS = 0) :
    l 1 = pub_ 0 := by
  rw [memSeedsLeaf_eq] at h
  rw [hfirst] at h
  omega


/-- With BIT = 0 the order gates make the permutation input (node, sib). -/
theorem bit0_input_is_node_sib
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hbit : l 0 = 0)
    (hL : ogc24 l n lp np pub_ FIRST LAST TRANS = 0)
    (hR : ogc36 l n lp np pub_ FIRST LAST TRANS = 0) :
    l 25 = l 1 ∧ l 37 = l 13 := by
  unfold ogc24 at hL
  unfold ogc36 at hR
  rw [hbit] at hL hR
  constructor <;> omega

/-- With BIT = 1 the order gates make the permutation input the swap (sib, node). -/
theorem bit1_input_is_sib_node
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hbit : l 0 = 1)
    (hL : ogc24 l n lp np pub_ FIRST LAST TRANS = 0)
    (hR : ogc36 l n lp np pub_ FIRST LAST TRANS = 0) :
    l 25 = l 13 ∧ l 37 = l 1 := by
  unfold ogc24 at hL
  unfold ogc36 at hR
  rw [hbit] at hL hR
  constructor <;> omega

/-- Flipping BIT over the same distinct node and sib changes the permutation input. -/
theorem bit_flip_changes_perm_input
    (l0 l1 n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hb0 : l0 0 = 0) (hb1 : l1 0 = 1)
    (hnode : l1 1 = l0 1) (hsib : l1 13 = l0 13) (hne : l0 1 ≠ l0 13)
    (hL0 : ogc24 l0 n lp np pub_ FIRST LAST TRANS = 0) (hR0 : ogc36 l0 n lp np pub_ FIRST LAST TRANS = 0)
    (hL1 : ogc24 l1 n lp np pub_ FIRST LAST TRANS = 0) (hR1 : ogc36 l1 n lp np pub_ FIRST LAST TRANS = 0) :
    l1 25 ≠ l0 25 := by
  have h0 := (bit0_input_is_node_sib l0 n lp np pub_ FIRST LAST TRANS hb0 hL0 hR0).1
  have h1 := (bit1_input_is_sib_node l1 n lp np pub_ FIRST LAST TRANS hb1 hL1 hR1).1
  rw [h0, h1, hsib]
  exact fun h => hne h.symm

end Specie.Extracted.Mem
