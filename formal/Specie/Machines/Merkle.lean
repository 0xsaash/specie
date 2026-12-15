import Specie.Machines.StateRail
import Specie.Machines.Placement
import Mathlib.Tactic

/-!
Relates a slot map to Merkle authentication paths.
`merkle P D st` is the depth-D root of a slot map (leaf k at position k, left child = lower half),
the indexed tree whose root is `Prim.treeRoot`. `path_opens` is path soundness: a path whose walk
(`pathRoot`) reproduces the root opens the map at the walked index `idx bits D`, unless some level
exhibits a concrete compression collision (`PathCollision`, local to the trace). `path_update`
shows the same siblings carry a new leaf to the root of the map with that slot rewritten.
`idx_of_limbs` ties the index to the recorded slot limbs, so a wire slot equal to them is the
walked index.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.Merkle
open Specie.Machines.LockAuth Specie.Machines.StateRail

variable {P : Word → Word → Word}

/-- the root of the height-D subtree whose leaves are st base .. st (base + 2^D - 1) -/
def sub (P : Word → Word → Word) (st : Nat → Word) : Nat → Nat → Word
  | 0, base => st base
  | D + 1, base => P (sub P st D base) (sub P st D (base + 2 ^ D))

/-- the depth-D Merkle root of a slot map -/
def merkle (P : Word → Word → Word) (D : Nat) (st : Nat → Word) : Word := sub P st D 0

/-- the walked index: the sum of 2^l over levels l < D whose bit is 1 -/
def idx (bits : Nat → Int) : Nat → Nat
  | 0 => 0
  | l + 1 => idx bits l + (if bits l = 1 then 2 ^ l else 0)

/-- the index bits above level l, below D -/
def hiIdx (bits : Nat → Int) (l : Nat) : Nat → Nat
  | 0 => 0
  | D + 1 => hiIdx bits l D + (if l < D ∧ bits D = 1 then 2 ^ D else 0)

theorem hiIdx_le_self (bits : Nat → Int) (l : Nat) : ∀ D, D ≤ l → hiIdx bits l D = 0 := by
  intro D; induction D with
  | zero => intro _; rfl
  | succ D ih => intro h; simp only [hiIdx]; rw [ih (by omega), if_neg (by omega)]

/-- at some level the path's pair and the tree's pair differ but hash to the same output -/
def PathCollision (P : Word → Word → Word) (leaf : Word) (sibs : Nat → Word) (bits : Nat → Int) (st : Nat → Word) (base D : Nat) : Prop :=
  ∃ l, l < D ∧
    let b := base + hiIdx bits l D
    (orderL (bits l) (pathRoot P leaf sibs bits l) (sibs l) ≠ sub P st l b ∨ orderR (bits l) (pathRoot P leaf sibs bits l) (sibs l) ≠ sub P st l (b + 2 ^ l))
    ∧ P (orderL (bits l) (pathRoot P leaf sibs bits l) (sibs l)) (orderR (bits l) (pathRoot P leaf sibs bits l) (sibs l))
      = P (sub P st l b) (sub P st l (b + 2 ^ l))

theorem orderL_zero (x y : Word) : orderL 0 x y = x := by funext i; simp [orderL]
theorem orderR_zero (x y : Word) : orderR 0 x y = y := by funext i; simp [orderR]
theorem orderL_one (x y : Word) : orderL 1 x y = y := by funext i; simp [orderL]
theorem orderR_one (x y : Word) : orderR 1 x y = x := by funext i; simp [orderR]

/-- path soundness for a subtree at a generic base -/
theorem path_opens_sub (leaf : Word) (sibs : Nat → Word) (bits : Nat → Int) (st : Nat → Word) :
    ∀ D, (∀ l, l < D → bits l = 0 ∨ bits l = 1) → ∀ base, pathRoot P leaf sibs bits D = sub P st D base →
      leaf = st (base + idx bits D) ∨ PathCollision P leaf sibs bits st base D := by
  intro D
  induction D with
  | zero => intro _ base h; left; simpa [pathRoot, sub, idx] using h
  | succ D ih =>
    intro hb base h
    have ih := ih (fun l hl => hb l (by omega))
    simp only [pathRoot, sub] at h
    by_cases hpair : orderL (bits D) (pathRoot P leaf sibs bits D) (sibs D) = sub P st D base
      ∧ orderR (bits D) (pathRoot P leaf sibs bits D) (sibs D) = sub P st D (base + 2 ^ D)
    · obtain ⟨hL, hR⟩ := hpair
      rcases hb D (by omega) with h0 | h1
      ·
        rw [h0, orderL_zero] at hL
        rcases ih base hL with heq | hcol
        · left; rw [heq]; simp only [idx]; rw [if_neg (by rw [h0]; norm_num), add_zero]
        · right
          obtain ⟨l, hl, hc⟩ := hcol
          refine ⟨l, by omega, ?_⟩
          have : base + hiIdx bits l (D + 1) = base + hiIdx bits l D := by
            simp only [hiIdx]; rw [if_neg (by rw [h0]; omega), add_zero]
          simp only [this]; exact hc
      ·
        rw [h1, orderR_one] at hR
        rcases ih (base + 2 ^ D) hR with heq | hcol
        · left; rw [heq]; simp only [idx]; rw [if_pos h1]; congr 1; ring
        · right
          obtain ⟨l, hl, hc⟩ := hcol
          refine ⟨l, by omega, ?_⟩
          have : base + hiIdx bits l (D + 1) = base + 2 ^ D + hiIdx bits l D := by
            simp only [hiIdx]; rw [if_pos ⟨hl, h1⟩]; ring
          simp only [this]; exact hc
    · right
      refine ⟨D, by omega, ?_⟩
      have hz : hiIdx bits D (D + 1) = 0 := by simp only [hiIdx]; rw [hiIdx_le_self bits D D le_rfl, if_neg (by omega)]
      simp only [hz, add_zero]
      refine ⟨?_, h⟩
      by_contra hno; push_neg at hno; exact hpair ⟨hno.1, hno.2⟩

/-- a path reproducing the depth-D root opens the map at the walked index, or collides -/
theorem path_opens (leaf : Word) (sibs : Nat → Word) (bits : Nat → Int) (st : Nat → Word) (D : Nat)
    (hb : ∀ l, l < D → bits l = 0 ∨ bits l = 1) (h : pathRoot P leaf sibs bits D = merkle P D st) :
    leaf = st (idx bits D) ∨ PathCollision P leaf sibs bits st 0 D := by
  have := path_opens_sub leaf sibs bits st D hb 0 h
  simpa using this

/-- the recorded index limbs of a segment reassemble the walked index -/
theorem idx_of_limbs (t : Specie.Trace.Trace) (j h : Nat) :
    ∀ m, (∀ l, l < m → t.main (j * h + 2 + l) 514 = 0 ∨ t.main (j * h + 2 + l) 514 = 1) →
      Specie.Machines.Placement.idxLo t j h m + 65536 * Specie.Machines.Placement.idxHi t j h m = (idx (bits t j h) m : Int) := by
  intro m
  induction m with
  | zero => intro _; simp [Specie.Machines.Placement.idxLo, Specie.Machines.Placement.idxHi, idx]
  | succ m ih =>
    intro hb
    have ih := ih (fun l hl => hb l (by omega))
    simp only [Specie.Machines.Placement.idxLo, Specie.Machines.Placement.idxHi, idx, bits]
    rcases hb m (by omega) with h0 | h1
    · simp only [h0, zero_mul, add_zero, ite_self]
      simp [ih]
    · simp only [h1, one_mul, eq_self_iff_true, ite_true, if_true]
      by_cases hlt : m < 16
      · rw [if_pos hlt, if_neg (by omega)]; push_cast; linarith [ih]
      · have e : (2 : Int) ^ m = 65536 * 2 ^ (m - 16) := by
          rw [show m = m - 16 + 16 by omega, pow_add]; norm_num; ring
        rw [if_neg hlt, if_pos (by omega)]; push_cast; rw [e]; linarith [ih]

theorem idx_lt (bits : Nat → Int) : ∀ D, (∀ l, l < D → bits l = 0 ∨ bits l = 1) → idx bits D < 2 ^ D := by
  intro D; induction D with
  | zero => intro _; simp [idx]
  | succ D ih =>
    intro hb
    have := ih (fun l hl => hb l (by omega))
    simp only [idx, pow_succ]
    split_ifs <;> omega

/-- writing a slot outside a subtree leaves that subtree's root unchanged -/
theorem sub_write_outside (P : Word → Word → Word) (st : Nat → Word) (k : Nat) (v : Word) :
    ∀ D base, (k < base ∨ base + 2 ^ D ≤ k) → sub P (fun j => if j = k then v else st j) D base = sub P st D base := by
  intro D; induction D with
  | zero => intro base hk; simp only [sub]; rw [if_neg (by omega)]
  | succ D ih =>
    intro base hk
    simp only [sub, pow_succ] at *
    rw [ih base (by omega), ih (base + 2 ^ D) (by omega)]

/-- a collision-free path lets the same siblings carry a new leaf to the rewritten subtree root -/
theorem path_update_sub (leaf leaf' : Word) (sibs : Nat → Word) (bits : Nat → Int) (st : Nat → Word) :
    ∀ D, (∀ l, l < D → bits l = 0 ∨ bits l = 1) → ∀ base, pathRoot P leaf sibs bits D = sub P st D base →
      ¬ PathCollision P leaf sibs bits st base D →
      pathRoot P leaf' sibs bits D = sub P (fun j => if j = base + idx bits D then leaf' else st j) D base := by
  intro D
  induction D with
  | zero => intro _ base _ _; simp [pathRoot, sub, idx]
  | succ D ih =>
    intro hb base h hnc
    have ih := ih (fun l hl => hb l (by omega))
    simp only [pathRoot, sub] at h ⊢
    have hpair : orderL (bits D) (pathRoot P leaf sibs bits D) (sibs D) = sub P st D base
        ∧ orderR (bits D) (pathRoot P leaf sibs bits D) (sibs D) = sub P st D (base + 2 ^ D) := by
      by_contra hne
      apply hnc
      refine ⟨D, by omega, ?_⟩
      have hz : hiIdx bits D (D + 1) = 0 := by simp only [hiIdx]; rw [hiIdx_le_self bits D D le_rfl, if_neg (by omega)]
      simp only [hz, add_zero]
      refine ⟨?_, h⟩
      by_contra hno; push_neg at hno; exact hne ⟨hno.1, hno.2⟩
    obtain ⟨hL, hR⟩ := hpair
    have hlt := idx_lt bits D (fun l hl => hb l (by omega))
    have hnc' : ∀ b, (∀ l, l < D → base + hiIdx bits l (D + 1) = b + hiIdx bits l D) →
        ¬ PathCollision P leaf sibs bits st b D := by
      intro b hb' hcol
      obtain ⟨l, hl, hc⟩ := hcol
      apply hnc
      refine ⟨l, by omega, ?_⟩
      rw [hb' l hl]; exact hc
    rcases hb D (by omega) with h0 | h1
    ·
      rw [h0, orderL_zero] at hL
      rw [h0, orderR_zero] at hR
      have hupd := ih base hL (hnc' base (fun l hl => by simp only [hiIdx]; rw [if_neg (by rw [h0]; omega), add_zero]))
      simp only [idx, h0]; rw [if_neg (by norm_num), add_zero]
      rw [orderL_zero, orderR_zero, hupd, hR, sub_write_outside P st _ leaf' D (base + 2 ^ D) (Or.inl (by omega))]
    ·
      rw [h1, orderL_one] at hL
      rw [h1, orderR_one] at hR
      have hupd := ih (base + 2 ^ D) hR (hnc' (base + 2 ^ D) (fun l hl => by simp only [hiIdx]; rw [if_pos ⟨hl, h1⟩]; ring))
      simp only [idx, h1, eq_self_iff_true, if_true]
      rw [orderL_one, orderR_one, hL]
      rw [show base + (idx bits D + 2 ^ D) = base + 2 ^ D + idx bits D by ring] at *
      rw [hupd, sub_write_outside P st _ leaf' D base (Or.inr (by omega))]

/-- path update for the whole depth-D tree -/
theorem path_update (leaf leaf' : Word) (sibs : Nat → Word) (bits : Nat → Int) (st : Nat → Word) (D : Nat)
    (hb : ∀ l, l < D → bits l = 0 ∨ bits l = 1) (h : pathRoot P leaf sibs bits D = merkle P D st)
    (hnc : ¬ PathCollision P leaf sibs bits st 0 D) :
    pathRoot P leaf' sibs bits D = merkle P D (fun j => if j = idx bits D then leaf' else st j) := by
  have := path_update_sub leaf leaf' sibs bits st D hb 0 h hnc
  simpa [merkle] using this

end Specie.Machines.Merkle
