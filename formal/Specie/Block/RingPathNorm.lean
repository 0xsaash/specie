import Specie.Machines.StateRail
import Specie.Machines.Merkle
import Specie.Machines.FieldCollision
import Mathlib.Tactic

/-!
Normalization of ring-path siblings: reducing each limb mod p leaves every path root unchanged.
`RingWelds.path` quantifies existentially over siblings that need not be canonical, and
`PathCollision` on the original siblings need not imply a field collision (a representation-only
difference is a word inequality but not a field one). That implication is not needed: the witness
is rebuilt with `sibs' l i = sibs l i % p`, which is canonical by construction.
This module proves why the rebuild is legitimate: `ofWord`, `PZ`, `orderL`/`orderR` and `pathRoot`
all ignore the reduction, so both root equations and the index conjunct survive. The congruence
holds for any bit value, not only 0 or 1, because `orderL`/`orderR` are linear in the sibling.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace Specie.Block.RingPathNorm

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.StateRail

/-- Reduces every limb of a word to its canonical representative mod p. -/
def normW (w : Word) : Word := fun i => w i % 2130706433

/-- Normalizes a family of sibling words level by level. -/
def normSibs (sibs : Nat → Word) : Nat → Word := fun l => normW (sibs l)

/-- Normalized limbs are canonical. -/
theorem normW_canon (w : Word) (i : Fin 12) : Specie.Machines.FieldCollision.Canon (normW w i) := by
  refine ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

/-- Normalized siblings are canonical. -/
theorem normSibs_canon (sibs : Nat → Word) (l : Nat) (i : Fin 12) :
    Specie.Machines.FieldCollision.Canon (normSibs sibs l i) := normW_canon _ i

/-- The modulus, as a numeral in the field, is zero. -/
theorem numeral_p_zero : (2130706433 : K) = 0 := by
  have h : ((p : Nat) : K) = 0 := ZMod.natCast_self p
  norm_num [p] at h
  exact h

/-- An integer and its residue mod p have the same image in the field. -/
theorem cast_emod (x : Int) : ((x % 2130706433 : Int) : K) = ((x : Int) : K) := by
  conv_rhs => rw [← Int.emod_add_mul_ediv x 2130706433]
  push_cast
  rw [numeral_p_zero]
  ring

/-- Mapping a word into the field cannot see normalization. -/
theorem ofWord_normW (w : Word) : ofWord (normW w) = ofWord w := by
  funext i
  simp only [ofWord, normW]
  split
  · exact cast_emod _
  · rfl

/-- `PZ` depends only on the field images of its arguments. -/
theorem PZ_congr {a a' b b' : Word} (ha : ofWord a = ofWord a') (hb : ofWord b = ofWord b') :
    PZ a b = PZ a' b' := by
  funext i; simp only [PZ, ha, hb]

/-- `PZ` is unchanged by normalizing either argument. -/
theorem PZ_normW (a b : Word) : PZ (normW a) (normW b) = PZ a b :=
  PZ_congr (ofWord_normW a) (ofWord_normW b)

/-- `orderL` preserves field-image equality of the sibling, for any bit. -/
theorem ofWord_orderL (b : Int) {x y y' : Word} (hy : ofWord y = ofWord y') :
    ofWord (orderL b x y) = ofWord (orderL b x y') := by
  funext i
  simp only [ofWord, orderL]
  split
  · rename_i h
    have := congrFun hy i
    simp only [ofWord, dif_pos h] at this
    push_cast
    rw [this]
  · rfl

/-- `orderR` preserves field-image equality of the sibling, for any bit. -/
theorem ofWord_orderR (b : Int) {x y y' : Word} (hy : ofWord y = ofWord y') :
    ofWord (orderR b x y) = ofWord (orderR b x y') := by
  funext i
  simp only [ofWord, orderR]
  split
  · rename_i h
    have := congrFun hy i
    simp only [ofWord, dif_pos h] at this
    push_cast
    rw [this]
  · rfl

/-- The path root is unchanged at every depth when the siblings are normalized. -/
theorem pathRoot_normSibs (leaf : Word) (sibs : Nat → Word) (bits : Nat → Int) :
    ∀ D, pathRoot PZ leaf (normSibs sibs) bits D = pathRoot PZ leaf sibs bits D := by
  intro D
  induction D with
  | zero => rfl
  | succ k ih =>
    simp only [pathRoot]
    refine PZ_congr ?_ ?_
    · rw [ih]; exact ofWord_orderL _ (ofWord_normW (sibs k))
    · rw [ih]; exact ofWord_orderR _ (ofWord_normW (sibs k))

end Specie.Block.RingPathNorm
