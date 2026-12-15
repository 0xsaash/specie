import Specie.Machines.PermFaithful
import Mathlib.Tactic

/-!
Poseidon2 completeness: the perm-block constraints are satisfiable for every input state.

`PermBlock c off x` says the 215 cells at `off` are the permutation's round states on the wired
input `x`. Soundness reads it forwards; this file shows it is not vacuous by constructing a witness.
A block trace carries one perm block per entry of the AIR's `PERM_BASES` (twenty), all instances of
this one structure, so one generic construction covers the block's whole hashing surface.
The witness is the specification: the cells are set to the states `Poseidon2Spec` defines, so the
fields hold by unfolding. `x` stays symbolic and no field element is computed.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.PermComplete

open Specie.Poseidon2
open Specie.Machines.PermFaithful

/-- The 215 cells of one perm block indexed from its base: begin, partial cubes, end. -/
def cellAt (x : St) : Nat → K := fun d =>
  if d < 96 then begState x (d / 24 + 1) (d % 24)
  else if d < 119 then (partState x (d - 96) 0 + partC (d - 96)) ^ 3
  else if d < 215 then endState x ((d - 119) / 24 + 1) ((d - 119) % 24)
  else 0

/-- The block cells placed at base `off`, the way the AIR addresses them. -/
def cellsOf (x : St) (off : Nat) : Nat → K := fun j => cellAt x (j - off)

theorem cells_beg (x : St) (off k i : Nat) (hk : k < 4) (hi : i < 24) :
    cellsOf x off (off + k * 24 + i) = begState x (k + 1) i := by
  have hd : off + k * 24 + i - off = k * 24 + i := by omega
  simp only [cellsOf, hd, cellAt]
  rw [if_pos (by omega : k * 24 + i < 96)]
  have e1 : (k * 24 + i) / 24 = k := by omega
  have e2 : (k * 24 + i) % 24 = i := by omega
  rw [e1, e2]

theorem cells_part (x : St) (off k : Nat) (hk : k < 23) :
    cellsOf x off (off + 96 + k) = (partState x k 0 + partC k) ^ 3 := by
  have hd : off + 96 + k - off = 96 + k := by omega
  simp only [cellsOf, hd, cellAt]
  rw [if_neg (by omega : ¬ (96 + k < 96)), if_pos (by omega : 96 + k < 119)]
  have e : 96 + k - 96 = k := by omega
  rw [e]

theorem cells_end (x : St) (off k i : Nat) (hk : k < 4) (hi : i < 24) :
    cellsOf x off (off + 119 + k * 24 + i) = endState x (k + 1) i := by
  have hd : off + 119 + k * 24 + i - off = 119 + k * 24 + i := by omega
  simp only [cellsOf, hd, cellAt]
  rw [if_neg (by omega : ¬ (119 + k * 24 + i < 96)),
      if_neg (by omega : ¬ (119 + k * 24 + i < 119)),
      if_pos (by omega : 119 + k * 24 + i < 215)]
  have e1 : (119 + k * 24 + i - 119) / 24 = k := by omega
  have e2 : (119 + k * 24 + i - 119) % 24 = i := by omega
  rw [e1, e2]

/-- The carried partial-round state of the built cells is the spec's partial state. -/
theorem ps_eq (x : St) (off : Nat) :
    ∀ k, k ≤ 23 → EqOn24 (psCells (cellsOf x off) off k) (partState x k) := by
  intro k
  induction k with
  | zero =>
      intro _ i hi
      show begCells (cellsOf x off) off 3 i = partState x 0 i
      simpa [begCells, partState] using cells_beg x off 3 i (by omega) hi
  | succ k ih =>
      intro hk i hi
      have hprev := ih (by omega)
      show intLin (fun j => if j = 0 then cellsOf x off (off + 96 + k)
                            else psCells (cellsOf x off) off k j) i = partState x (k + 1) i
      have hagree : EqOn24
          (fun j => if j = 0 then cellsOf x off (off + 96 + k)
                    else psCells (cellsOf x off) off k j)
          (fun j => if j = 0 then (partState x k 0 + partC k) ^ 3 else partState x k j) := by
        intro j hj
        by_cases hj0 : j = 0
        · simp only [hj0, if_pos rfl]
          exact cells_part x off k (by omega)
        · simp only [if_neg hj0]; exact hprev j hj
      simpa [partState, partRound] using intLin_congr hagree i hi

/-- The perm block's constraints hold on the cells built from the spec's states. -/
theorem permBlock_cellsOf (x : St) (off : Nat) : PermBlock (cellsOf x off) off x where
  beg0 := fun i hi => by
    simpa [begCells, begState] using cells_beg x off 0 i (by omega) hi
  begS := fun k i hk hi => by
    have hl : begCells (cellsOf x off) off (k + 1) i = begState x (k + 2) i := by
      simpa [begCells] using cells_beg x off (k + 1) i (by omega) hi
    have hr : EqOn24 (begCells (cellsOf x off) off k) (begState x (k + 1)) := fun j hj => by
      simpa [begCells] using cells_beg x off k j (by omega) hj
    rw [hl]
    simpa [begState] using (fullRound_congr (begC (k + 1)) hr i hi).symm
  part := fun k hk => by
    rw [cells_part x off k hk, (ps_eq x off k (by omega)) 0 (by omega)]
  end0 := fun i hi => by
    have hl : endCells (cellsOf x off) off 0 i = endState x 1 i := by
      simpa [endCells] using cells_end x off 0 i (by omega) hi
    rw [hl]
    simpa [endState] using (fullRound_congr (endC 0) (ps_eq x off 23 (by omega)) i hi).symm
  endS := fun k i hk hi => by
    have hl : endCells (cellsOf x off) off (k + 1) i = endState x (k + 2) i := by
      simpa [endCells] using cells_end x off (k + 1) i (by omega) hi
    have hr : EqOn24 (endCells (cellsOf x off) off k) (endState x (k + 1)) := fun j hj => by
      simpa [endCells] using cells_end x off k j (by omega) hj
    rw [hl]
    simpa [endState] using (fullRound_congr (endC (k + 1)) hr i hi).symm

/-- Non-vacuity: every theorem taking a `PermBlock` quantifies over a non-empty set. -/
theorem permBlock_satisfiable (x : St) (off : Nat) : ∃ c, PermBlock c off x :=
  ⟨cellsOf x off, permBlock_cellsOf x off⟩



/-- The partial-round state depends only on cells in `[off, off + 215)`. -/
theorem psCells_congr {c c' : Nat → K} {off : Nat}
    (h : ∀ j, off ≤ j → j < off + 215 → c j = c' j) :
    ∀ k, k ≤ 23 → EqOn24 (psCells c off k) (psCells c' off k) := by
  intro k
  induction k with
  | zero =>
      intro _ i hi
      show begCells c off 3 i = begCells c' off 3 i
      simp only [begCells]; exact h _ (by omega) (by omega)
  | succ k ih =>
      intro hk i hi
      have hprev := ih (by omega)
      show intLin (fun j => if j = 0 then c (off + 96 + k) else psCells c off k j) i
         = intLin (fun j => if j = 0 then c' (off + 96 + k) else psCells c' off k j) i
      refine intLin_congr (fun j hj => ?_) i hi
      by_cases hj0 : j = 0
      · simp only [hj0, if_pos rfl]; exact h _ (by omega) (by omega)
      · simp only [if_neg hj0]; exact hprev j hj

/-- `PermBlock` depends on the cells only through `[off, off + 215)`. -/
theorem permBlock_congr {c c' : Nat → K} {off : Nat} {x : St}
    (h : ∀ j, off ≤ j → j < off + 215 → c j = c' j) (B : PermBlock c' off x) :
    PermBlock c off x where
  beg0 := fun i hi => by
    simp only [begCells]; rw [h _ (by omega) (by omega)]; exact B.beg0 i hi
  begS := fun k i hk hi => by
    have hbc : EqOn24 (begCells c off k) (begCells c' off k) := fun j hj => by
      simp only [begCells]; exact h _ (by omega) (by omega)
    have hl : begCells c off (k + 1) i = begCells c' off (k + 1) i := by
      simp only [begCells]; exact h _ (by omega) (by omega)
    rw [hl, B.begS k i hk hi]
    exact (fullRound_congr (begC (k + 1)) hbc i hi).symm
  part := fun k hk => by
    rw [h _ (by omega) (by omega), B.part k hk,
        (psCells_congr h k (by omega)) 0 (by omega)]
  end0 := fun i hi => by
    have hl : endCells c off 0 i = endCells c' off 0 i := by
      simp only [endCells]; exact h _ (by omega) (by omega)
    rw [hl, B.end0 i hi]
    exact (fullRound_congr (endC 0) (psCells_congr h 23 (by omega)) i hi).symm
  endS := fun k i hk hi => by
    have hec : EqOn24 (endCells c off k) (endCells c' off k) := fun j hj => by
      simp only [endCells]; exact h _ (by omega) (by omega)
    have hl : endCells c off (k + 1) i = endCells c' off (k + 1) i := by
      simp only [endCells]; exact h _ (by omega) (by omega)
    rw [hl, B.endS k i hk hi]
    exact (fullRound_congr (endC (k + 1)) hec i hi).symm

/-- The block base whose 215-cell range contains cell `j`. -/
def baseOf (bases : List Nat) (j : Nat) : Nat :=
  (bases.find? (fun b => decide (b ≤ j ∧ j < b + 215))).getD 0

/-- One cell function for all bases, each block reading its own wired input. -/
def jointCells (wired : Nat → St) (bases : List Nat) : Nat → K :=
  fun j => cellsOf (wired (baseOf bases j)) (baseOf bases j) j

theorem baseOf_eq {bases : List Nat} {off j : Nat} (hoff : off ∈ bases)
    (h1 : off ≤ j) (h2 : j < off + 215)
    (sep : ∀ a ∈ bases, ∀ b ∈ bases, a ≠ b → a + 215 ≤ b ∨ b + 215 ≤ a) :
    baseOf bases j = off := by
  have hp : (fun b => decide (b ≤ j ∧ j < b + 215)) off = true := by
    simp only [decide_eq_true_eq]; omega
  cases hf : bases.find? (fun b => decide (b ≤ j ∧ j < b + 215)) with
  | none =>
      rw [List.find?_eq_none] at hf
      exact absurd hp (by simpa using hf off hoff)
  | some b =>
      have hmem : b ∈ bases := List.mem_of_find?_eq_some hf
      have hbp : b ≤ j ∧ j < b + 215 := by simpa using List.find?_some hf
      have hbo : b = off := by
        by_contra hne2
        rcases sep b hmem off hoff hne2 with hs | hs <;> omega
      simp only [baseOf, hf, Option.getD_some, hbo]

/-- One cell function satisfies every perm block of a separated base list. -/
theorem joint_permBlocks {bases : List Nat} (wired : Nat → St)
    (sep : ∀ a ∈ bases, ∀ b ∈ bases, a ≠ b → a + 215 ≤ b ∨ b + 215 ≤ a) :
    ∀ off ∈ bases, PermBlock (jointCells wired bases) off (wired off) := by
  intro off hoff
  refine permBlock_congr (fun j h1 h2 => ?_) (permBlock_cellsOf (wired off) off)
  simp only [jointCells, baseOf_eq hoff h1 h2 sep]

end Specie.Machines.PermComplete
