import Specie.Machines.MerklePath
import Specie.Machines.AuthPathFold

/-!
Constructs the tweaked XMSS tree and the witness path a signature verifier walks.
Each node is hashed over its two children and again against a tweak binding the height and parent
index, so the sibling at each level is the root of a different tree than the plain Merkle one.
The module builds that tree from the real `xnode` and `tweakW`, proves the path climbs to the root,
and proves the two AIR index gates of the construction: `gidx == 2*pidx + bit` and
`next.gidx == pidx`.
Index convention: the node index at step k is `i >>> k` and the tweak carries `i >>> (k+1)`.
-/

set_option linter.unusedVariables false

namespace Specie.Block.TweakedPath

open Specie.Machines.LockAuth
open Specie.Machines.StateRail
open Specie.Machines.SigState
open Specie.Machines.MerklePath

/-- Root of the tweaked subtree of a given height whose leftmost leaf is at the given base. -/
def xsub (P : Word → Word → Word) (kp : Fin 4 → Int) (st : Nat → Word) : Nat → Nat → Word
  | 0,     b => st b
  | k + 1, b => P (P (xsub P kp st k b) (xsub P kp st k (b + 2 ^ k)))
                  (tweakW kp (k : Int) ((b / 2 ^ (k + 1) : Nat) : Int))

/-- Root of the whole tweaked tree of depth D. -/
def xroot (P : Word → Word → Word) (kp : Fin 4 → Int) (st : Nat → Word) (D : Nat) : Word :=
  xsub P kp st D 0

/-- Tweaked siblings of slot i: plain-path subtree bases, roots taken in the tweaked recursion. -/
def xsibsOf (P : Word → Word → Word) (kp : Fin 4 → Int) (st : Nat → Word) (i : Nat) : Nat → Word :=
  fun l => xsub P kp st l (sibBase i l)

/-- The parent index the AIR records at height k. -/
def xidxOf (i : Nat) : Nat → Int := fun k => ((i >>> (k + 1) : Nat) : Int)

/-- The node index at height k. -/
def gidxOf (i : Nat) : Nat → Int := fun k => ((i >>> k : Nat) : Int)


/-- The path bit is the low bit of the index, so a walk cannot pick its direction freely. -/
theorem gidx_gate (i l : Nat) : gidxOf i l = 2 * xidxOf i l + bitsOf i l := by
  have hs := shiftRight_succ i l
  have hdm := Nat.div_add_mod (i >>> l) 2
  unfold gidxOf xidxOf bitsOf
  rcases Nat.mod_two_eq_zero_or_one (i >>> l) with hq | hq
  · rw [if_neg (show ¬ (i >>> l % 2 = 1) by omega), hs]; omega
  · rw [if_pos hq, hs]; omega

/-- The index at the next height is the parent index recorded at this one. -/
theorem pidx_ascends (i l : Nat) : gidxOf i (l + 1) = xidxOf i l := rfl


/-- At every height the climbing node is the tweaked subtree root holding the slot. -/
theorem xnode_xsub (P : Word → Word → Word) (kp : Fin 4 → Int) (st : Nat → Word) (i : Nat) :
    ∀ l, xnode P kp (st i) (xsibsOf P kp st i) (bitsOf i) (xidxOf i) l
          = xsub P kp st l ((i >>> l) * 2 ^ l) := by
  intro l
  induction l with
  | zero => simp [xnode, xsub]
  | succ l ih =>
      have hs := shiftRight_succ i l
      have hpos : 0 < (2:Nat) ^ (l + 1) := Nat.pow_pos (by omega)
      have e3 : (i >>> (l + 1)) * 2 ^ (l + 1) / 2 ^ (l + 1) = i >>> (l + 1) :=
        Nat.mul_div_cancel _ hpos
      rcases Nat.mod_two_eq_zero_or_one (i >>> l) with hp | hp
      ·
        have hq2 : (i >>> l) / 2 * 2 = i >>> l := by omega
        have hb : bitsOf i l = 0 := by unfold bitsOf; rw [if_neg (by omega)]
        have hsb : sibBase i l = ((i >>> l) + 1) * 2 ^ l := by unfold sibBase; rw [if_pos hp]
        have e1 : (i >>> (l + 1)) * 2 ^ (l + 1) = (i >>> l) * 2 ^ l := by
          rw [hs, pow_succ]
          calc (i >>> l) / 2 * (2 ^ l * 2) = (i >>> l) / 2 * 2 * 2 ^ l := by ring
            _ = (i >>> l) * 2 ^ l := by rw [hq2]
        have e2 : (i >>> l) * 2 ^ l + 2 ^ l = ((i >>> l) + 1) * 2 ^ l := by ring
        simp only [xnode, ih, hb, xsibsOf, hsb, Specie.Machines.Merkle.orderL_zero, Specie.Machines.Merkle.orderR_zero, xidxOf]
        rw [xsub, e3, e1, e2]
      ·
        have hq1 : 1 ≤ i >>> l := Nat.pos_of_ne_zero (fun h => by simp [h] at hp)
        have hq2 : (i >>> l) / 2 * 2 = (i >>> l) - 1 := by omega
        have hb : bitsOf i l = 1 := by unfold bitsOf; rw [if_pos hp]
        have hsb : sibBase i l = ((i >>> l) - 1) * 2 ^ l := by
          unfold sibBase; rw [if_neg (by omega)]
        have e1 : (i >>> (l + 1)) * 2 ^ (l + 1) = ((i >>> l) - 1) * 2 ^ l := by
          rw [hs, pow_succ]
          calc (i >>> l) / 2 * (2 ^ l * 2) = (i >>> l) / 2 * 2 * 2 ^ l := by ring
            _ = ((i >>> l) - 1) * 2 ^ l := by rw [hq2]
        have e2 : ((i >>> l) - 1) * 2 ^ l + 2 ^ l = (i >>> l) * 2 ^ l := by
          have h3 : 1 * 2 ^ l ≤ (i >>> l) * 2 ^ l := Nat.mul_le_mul_right _ hq1
          rw [Nat.sub_one_mul]
          simp only [one_mul] at h3
          omega
        simp only [xnode, ih, hb, xsibsOf, hsb, Specie.Machines.Merkle.orderL_one, Specie.Machines.Merkle.orderR_one, xidxOf]
        rw [xsub, e3, e1, e2]

/-- The constructed tweaked path reproduces the tweaked root. -/
theorem xnode_xroot (P : Word → Word → Word) (kp : Fin 4 → Int) (st : Nat → Word) (D i : Nat)
    (hi : i < 2 ^ D) :
    xnode P kp (st i) (xsibsOf P kp st i) (bitsOf i) (xidxOf i) D = xroot P kp st D := by
  have h := xnode_xsub P kp st i D
  have hz : i >>> D = 0 := by
    simp only [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hi
  rw [h, hz, xroot]
  simp

/-- Siblings, boolean bits and parent indices exist that climb to the tree root. -/
theorem xpath_exists (P : Word → Word → Word) (kp : Fin 4 → Int) (st : Nat → Word) (D i : Nat)
    (hi : i < 2 ^ D) :
    ∃ sibs bits idx,
        (∀ l, bits l = 0 ∨ bits l = 1)
      ∧ (∀ l, gidxOf i l = 2 * idx l + bits l)
      ∧ (∀ l, gidxOf i (l + 1) = idx l)
      ∧ xnode P kp (st i) sibs bits idx D = xroot P kp st D :=
  ⟨xsibsOf P kp st i, bitsOf i, xidxOf i,
   fun l => bitsOf_01 i l, fun l => gidx_gate i l, fun l => pidx_ascends i l,
   xnode_xroot P kp st D i hi⟩


/-- A tweaked subtree not spanning the written slot is unchanged by the write. -/
theorem xsub_write_outside (P : Word → Word → Word) (kp : Fin 4 → Int) (st : Nat → Word) (i : Nat)
    (v : Word) :
    ∀ k b, (i < b ∨ b + 2 ^ k ≤ i) →
      xsub P kp (fun j => if j = i then v else st j) k b = xsub P kp st k b := by
  intro k
  induction k with
  | zero =>
      intro b hb
      have hne : b ≠ i := by
        rcases hb with h | h
        · omega
        · simp only [pow_zero] at h; omega
      simp [xsub, hne]
  | succ k ih =>
      intro b hb
      have hpk : 0 < (2:Nat) ^ k := Nat.pow_pos (by omega)
      have hspan : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      have hl : i < b ∨ b + 2 ^ k ≤ i := by omega
      have hr : i < b + 2 ^ k ∨ b + 2 ^ k + 2 ^ k ≤ i := by omega
      simp only [xsub, ih b hl, ih (b + 2 ^ k) hr]

/-- The tweaked siblings of a slot survive a write at that slot. -/
theorem xsibsOf_write (P : Word → Word → Word) (kp : Fin 4 → Int) (st : Nat → Word) (i : Nat)
    (v : Word) (l : Nat) :
    xsibsOf P kp (fun j => if j = i then v else st j) i l = xsibsOf P kp st i l := by
  have hb := slot_bracket i l
  unfold xsibsOf sibBase
  rcases Nat.mod_two_eq_zero_or_one (i >>> l) with hp | hp
  · rw [if_pos hp]
    exact xsub_write_outside P kp st i v l _ (Or.inl (by omega))
  · rw [if_neg (by omega)]
    refine xsub_write_outside P kp st i v l _ (Or.inr ?_)
    have hq1 : 1 ≤ i >>> l := Nat.pos_of_ne_zero (fun h => by simp [h] at hp)
    have h3 : 1 * 2 ^ l ≤ (i >>> l) * 2 ^ l := Nat.mul_le_mul_right _ hq1
    rw [Nat.sub_one_mul]
    simp only [one_mul] at h3
    omega

end Specie.Block.TweakedPath
