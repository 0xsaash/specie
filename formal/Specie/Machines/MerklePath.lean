import Specie.Machines.Merkle
import Mathlib.Tactic

/-!
Constructs a Merkle authentication path from the slot map itself.
`Specie.Machines.Merkle` shows a path that reproduces the root opens the map; this file builds one.
The sibling at level l is the root of the sibling subtree, which `Merkle.sub` computes, so the
path is a function of the map and the slot, and `pathRoot_root` shows it reproduces the root.
The same siblings serve both sides of a write, since a slot written outside a subtree leaves its
root unchanged (`sub_write_outside`): one path opens the old leaf at the old root and the new
leaf at the new root (`path_opens_both`). `no_collision` shows the path is never a collision.
This witnesses the path premise that block structures otherwise assume.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.MerklePath

open Specie.Machines.LockAuth
open Specie.Machines.StateRail
open Specie.Machines.Merkle

variable {P : Word → Word → Word} {st : Nat → Word}

/-- the path bits of slot i: bit l is the l-th binary digit, as 0/1 integers -/
def bitsOf (i : Nat) : Nat → Int := fun l => if (i >>> l) % 2 = 1 then 1 else 0

def sibBase (i l : Nat) : Nat :=
  if (i >>> l) % 2 = 0 then ((i >>> l) + 1) * 2 ^ l else ((i >>> l) - 1) * 2 ^ l

/-- the sibling at level l: the root of the sibling subtree -/
def sibsOf (P : Word → Word → Word) (st : Nat → Word) (i : Nat) : Nat → Word :=
  fun l => sub P st l (sibBase i l)

theorem bitsOf_01 (i l : Nat) : bitsOf i l = 0 ∨ bitsOf i l = 1 := by
  unfold bitsOf; split <;> simp

theorem shiftRight_succ (i l : Nat) : i >>> (l + 1) = (i >>> l) / 2 := by
  simp [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]

/-- at every level the running root is the root of the subtree holding the slot -/
theorem pathRoot_sibsOf (P : Word → Word → Word) (st : Nat → Word) (i : Nat) :
    ∀ l, pathRoot P (st i) (sibsOf P st i) (bitsOf i) l = sub P st l ((i >>> l) * 2 ^ l) := by
  intro l
  induction l with
  | zero => simp [pathRoot, sub]
  | succ l ih =>
      have hs := shiftRight_succ i l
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
        simp only [pathRoot, ih, hb, sibsOf, hsb, orderL_zero, orderR_zero]
        rw [e1, sub, e2]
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
        simp only [pathRoot, ih, hb, sibsOf, hsb, orderL_one, orderR_one]
        rw [e1, sub, e2]

/-- for a slot inside the tree, the constructed path reproduces the Merkle root -/
theorem pathRoot_root (P : Word → Word → Word) (st : Nat → Word) (D i : Nat) (hi : i < 2 ^ D) :
    pathRoot P (st i) (sibsOf P st i) (bitsOf i) D = merkle P D st := by
  have h := pathRoot_sibsOf P st i D
  have hz : i >>> D = 0 := by
    simp only [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hi
  rw [h, hz, merkle]
  simp


/-- the slot lies inside its own level-l subtree and strictly below the next one -/
theorem slot_bracket (i l : Nat) :
    (i >>> l) * 2 ^ l ≤ i ∧ i < ((i >>> l) + 1) * 2 ^ l := by
  have hp : 0 < 2 ^ l := Nat.pow_pos (by omega)
  have hdm := Nat.div_add_mod i (2 ^ l)
  have hm : i % 2 ^ l < 2 ^ l := Nat.mod_lt _ hp
  have hsr : i >>> l = i / 2 ^ l := Nat.shiftRight_eq_div_pow i l
  rw [hsr]
  constructor
  · calc i / 2 ^ l * 2 ^ l = 2 ^ l * (i / 2 ^ l) := by ring
      _ ≤ i := by omega
  · calc i < 2 ^ l * (i / 2 ^ l) + 2 ^ l := by omega
      _ = (i / 2 ^ l + 1) * 2 ^ l := by ring

/-- rewriting the slot changes none of the siblings -/
theorem sibsOf_write (P : Word → Word → Word) (st : Nat → Word) (i : Nat) (v : Word) (l : Nat) :
    sibsOf P (fun j => if j = i then v else st j) i l = sibsOf P st i l := by
  have hb := slot_bracket i l
  simp only [sibsOf, sibBase]
  rcases Nat.mod_two_eq_zero_or_one (i >>> l) with hp | hp
  · rw [if_pos hp]
    exact sub_write_outside P st i v l _ (Or.inl (by omega))
  · rw [if_neg (by omega)]
    have hq1 : 1 ≤ i >>> l := Nat.pos_of_ne_zero (fun h => by simp [h] at hp)
    have he : ((i >>> l) - 1) * 2 ^ l + 2 ^ l = (i >>> l) * 2 ^ l := by
      have h3 : 1 * 2 ^ l ≤ (i >>> l) * 2 ^ l := Nat.mul_le_mul_right _ hq1
      rw [Nat.sub_one_mul]; simp only [one_mul] at h3; omega
    exact sub_write_outside P st i v l _ (Or.inr (by omega))

/-- the same siblings and bits take the old leaf to the old root and the new leaf to the new -/
theorem path_opens_both (P : Word → Word → Word) (st : Nat → Word) (D i : Nat) (v : Word)
    (hi : i < 2 ^ D) :
    pathRoot P (st i) (sibsOf P st i) (bitsOf i) D = merkle P D st
      ∧ pathRoot P v (sibsOf P st i) (bitsOf i) D
          = merkle P D (fun j => if j = i then v else st j) := by
  refine ⟨pathRoot_root P st D i hi, ?_⟩
  have hs : sibsOf P st i = sibsOf P (fun j => if j = i then v else st j) i := by
    funext l; exact (sibsOf_write P st i v l).symm
  have hv : (fun j => if j = i then v else st j) i = v := by simp
  have h := pathRoot_root P (fun j => if j = i then v else st j) D i hi
  rw [if_pos rfl] at h
  rw [hs]
  exact h

/-- a path exists, in the shape a structure field asks for -/
theorem path_exists (P : Word → Word → Word) (st : Nat → Word) (D i : Nat) (hi : i < 2 ^ D) :
    ∃ sibs bits, (∀ l, l < D → bits l = 0 ∨ bits l = 1)
      ∧ pathRoot P (st i) sibs bits D = merkle P D st :=
  ⟨sibsOf P st i, bitsOf i, fun l _ => bitsOf_01 i l, pathRoot_root P st D i hi⟩


/-- the l-th bit's contribution as arithmetic rather than a branch -/
theorem bitsOf_contrib (i k : Nat) :
    (if bitsOf i k = 1 then 2 ^ k else 0) = 2 ^ k * ((i >>> k) % 2) := by
  unfold bitsOf
  rcases Nat.mod_two_eq_zero_or_one (i >>> k) with hq | hq <;> simp [hq]

/-- the low D bits plus what remains above them recompose the slot -/
theorem idx_bitsOf_add (i : Nat) : ∀ D, i = Specie.Machines.Merkle.idx (bitsOf i) D + 2 ^ D * (i >>> D) := by
  intro D
  induction D with
  | zero => simp [Specie.Machines.Merkle.idx]
  | succ k ih =>
      have hs := shiftRight_succ i k
      have hdm := Nat.div_add_mod (i >>> k) 2
      have e : 2 ^ k * ((i >>> k) % 2) + 2 ^ (k + 1) * (i >>> (k + 1)) = 2 ^ k * (i >>> k) := by
        rw [hs, pow_succ]
        calc 2 ^ k * ((i >>> k) % 2) + 2 ^ k * 2 * ((i >>> k) / 2)
            = 2 ^ k * ((i >>> k) % 2 + 2 * ((i >>> k) / 2)) := by ring
          _ = 2 ^ k * (i >>> k) := by
              rw [show (i >>> k) % 2 + 2 * ((i >>> k) / 2) = i >>> k by omega]
      simp only [Specie.Machines.Merkle.idx, bitsOf_contrib]
      rw [show Specie.Machines.Merkle.idx (bitsOf i) k + 2 ^ k * ((i >>> k) % 2) + 2 ^ (k + 1) * (i >>> (k + 1))
            = Specie.Machines.Merkle.idx (bitsOf i) k + (2 ^ k * ((i >>> k) % 2) + 2 ^ (k + 1) * (i >>> (k + 1)))
          from by ring, e]
      exact ih

/-- the bits decode back to the slot the path was built for -/
theorem idx_bitsOf (i D : Nat) (hi : i < 2 ^ D) : Specie.Machines.Merkle.idx (bitsOf i) D = i := by
  have h := idx_bitsOf_add i D
  have hz : i >>> D = 0 := by
    simp only [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hi
  rw [hz] at h
  simpa using h.symm

/-- the path reproduces the root and records the slot it opened -/
theorem path_records_slot (P : Word → Word → Word) (st : Nat → Word) (D i : Nat) (hi : i < 2 ^ D) :
    Specie.Machines.Merkle.idx (bitsOf i) D = i
      ∧ pathRoot P (st i) (sibsOf P st i) (bitsOf i) D = merkle P D st :=
  ⟨idx_bitsOf i D hi, pathRoot_root P st D i hi⟩


/-- the bits above level l form the slot's level-(l+1) subtree base -/
theorem idx_add_hiIdx (i l : Nat) :
    ∀ D, l < D →
      Specie.Machines.Merkle.idx (bitsOf i) (l + 1) + Specie.Machines.Merkle.hiIdx (bitsOf i) l D = Specie.Machines.Merkle.idx (bitsOf i) D := by
  intro D
  induction D with
  | zero => intro h; omega
  | succ D ih =>
      intro hD1
      rcases Nat.lt_or_ge l D with hlD | hlD
      ·
        have hA := ih hlD
        have hr1 : Specie.Machines.Merkle.hiIdx (bitsOf i) l (D + 1)
            = Specie.Machines.Merkle.hiIdx (bitsOf i) l D + (if l < D ∧ bitsOf i D = 1 then 2 ^ D else 0) := rfl
        have hr2 : Specie.Machines.Merkle.idx (bitsOf i) (D + 1)
            = Specie.Machines.Merkle.idx (bitsOf i) D + (if bitsOf i D = 1 then 2 ^ D else 0) := rfl
        rw [hr1, hr2]
        by_cases hb : bitsOf i D = 1
        · rw [if_pos ⟨hlD, hb⟩, if_pos hb]; omega
        · rw [if_neg (fun h => hb h.2), if_neg hb]; omega
      ·
        have heq : l = D := by omega
        subst heq
        have hz : Specie.Machines.Merkle.hiIdx (bitsOf i) l (l + 1) = 0 := by
          simp only [Specie.Machines.Merkle.hiIdx]
          rw [Specie.Machines.Merkle.hiIdx_le_self (bitsOf i) l l le_rfl,
              if_neg (fun h => absurd h.1 (lt_irrefl l))]
        omega

/-- the collision base is the slot's subtree -/
theorem hiIdx_bitsOf (i l D : Nat) (hl : l < D) (hi : i < 2 ^ D) :
    Specie.Machines.Merkle.hiIdx (bitsOf i) l D = 2 ^ (l + 1) * (i >>> (l + 1)) := by
  have hA := idx_add_hiIdx i l D hl
  have hD := idx_bitsOf i D hi
  have hl1 := idx_bitsOf_add i (l + 1)
  omega

/-- for a left child, the level-(l+1) subtree base is the slot's level-l child -/
theorem base_even (i l : Nat) (hp : (i >>> l) % 2 = 0) :
    2 ^ (l + 1) * (i >>> (l + 1)) = (i >>> l) * 2 ^ l
    ∧ 2 ^ (l + 1) * (i >>> (l + 1)) + 2 ^ l = sibBase i l := by
  have hs := shiftRight_succ i l
  have hq2 : (i >>> l) / 2 * 2 = i >>> l := by omega
  have e1 : 2 ^ (l + 1) * (i >>> (l + 1)) = (i >>> l) * 2 ^ l := by
    rw [hs, pow_succ]
    calc 2 ^ l * 2 * ((i >>> l) / 2) = (i >>> l) / 2 * 2 * 2 ^ l := by ring
      _ = (i >>> l) * 2 ^ l := by rw [hq2]
  have hsb : sibBase i l = ((i >>> l) + 1) * 2 ^ l := by unfold sibBase; rw [if_pos hp]
  exact ⟨e1, by rw [e1, hsb]; ring⟩

/-- for a right child, the level-(l+1) subtree base is the sibling's base -/
theorem base_odd (i l : Nat) (hp : (i >>> l) % 2 = 1) :
    2 ^ (l + 1) * (i >>> (l + 1)) = sibBase i l
    ∧ 2 ^ (l + 1) * (i >>> (l + 1)) + 2 ^ l = (i >>> l) * 2 ^ l := by
  have hs := shiftRight_succ i l
  have hq1 : 1 ≤ i >>> l := Nat.pos_of_ne_zero (fun h => by simp [h] at hp)
  have hq2 : (i >>> l) / 2 * 2 = (i >>> l) - 1 := by omega
  have hsb : sibBase i l = ((i >>> l) - 1) * 2 ^ l := by unfold sibBase; rw [if_neg (by omega)]
  have e1 : 2 ^ (l + 1) * (i >>> (l + 1)) = ((i >>> l) - 1) * 2 ^ l := by
    rw [hs, pow_succ]
    calc 2 ^ l * 2 * ((i >>> l) / 2) = (i >>> l) / 2 * 2 * 2 ^ l := by ring
      _ = ((i >>> l) - 1) * 2 ^ l := by rw [hq2]
  refine ⟨by rw [e1, hsb], ?_⟩
  have h3 : 1 * 2 ^ l ≤ (i >>> l) * 2 ^ l := Nat.mul_le_mul_right _ hq1
  rw [e1, Nat.sub_one_mul]
  simp only [one_mul] at h3
  omega

/-- the constructed path is never a collision, since its children are the map's subtrees -/
theorem no_collision (P : Word → Word → Word) (st : Nat → Word) (D i : Nat) (hi : i < 2 ^ D) :
    ¬ Specie.Machines.Merkle.PathCollision P (st i) (sibsOf P st i) (bitsOf i) st 0 D := by
  rintro ⟨l, hl, hne, -⟩
  have hb : (0 : Nat) + Specie.Machines.Merkle.hiIdx (bitsOf i) l D = 2 ^ (l + 1) * (i >>> (l + 1)) := by
    rw [Nat.zero_add]; exact hiIdx_bitsOf i l D hl hi
  have hpr := pathRoot_sibsOf P st i l
  rcases Nat.mod_two_eq_zero_or_one (i >>> l) with hp | hp
  · obtain ⟨e1, e2⟩ := base_even i l hp
    have hbit : bitsOf i l = 0 := by unfold bitsOf; rw [if_neg (by omega)]
    rw [hbit, Specie.Machines.Merkle.orderL_zero, Specie.Machines.Merkle.orderR_zero, hpr, hb] at hne
    rcases hne with h | h
    · exact h (by rw [e1])
    · exact h (by unfold sibsOf; rw [e2])
  · obtain ⟨e1, e2⟩ := base_odd i l hp
    have hbit : bitsOf i l = 1 := by unfold bitsOf; rw [if_pos hp]
    rw [hbit, Specie.Machines.Merkle.orderL_one, Specie.Machines.Merkle.orderR_one, hpr, hb] at hne
    rcases hne with h | h
    · exact h (by unfold sibsOf; rw [e1])
    · exact h (by rw [e2])

/-- the full witness for one write: opens both roots and collides with neither -/
theorem path_witness (P : Word → Word → Word) (st : Nat → Word) (D i : Nat) (v : Word)
    (hi : i < 2 ^ D) :
    pathRoot P (st i) (sibsOf P st i) (bitsOf i) D = merkle P D st
  ∧ pathRoot P v (sibsOf P st i) (bitsOf i) D
      = merkle P D (fun n => if n = i then v else st n)
  ∧ ¬ Specie.Machines.Merkle.PathCollision P (st i) (sibsOf P st i) (bitsOf i) st 0 D
  ∧ ¬ Specie.Machines.Merkle.PathCollision P v (sibsOf P st i) (bitsOf i) (fun n => if n = i then v else st n) 0 D := by
  refine ⟨(path_opens_both P st D i v hi).1, (path_opens_both P st D i v hi).2,
          no_collision P st D i hi, ?_⟩
  have hs : sibsOf P (fun n => if n = i then v else st n) i = sibsOf P st i :=
    funext (fun l => sibsOf_write P st i v l)
  have h := no_collision P (fun n => if n = i then v else st n) D i hi
  rw [hs] at h
  simpa using h

end Specie.Machines.MerklePath
