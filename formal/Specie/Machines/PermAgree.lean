import Specie.Machines.PermComplete

/-!
Agreement between exported perm-block cells and the constructed cells.

For one block and one wired input, any cells satisfying the block's constraints are exactly the
215 cells `permBlock_cellsOf` constructs. No permutation is evaluated: `PermBlock` determines each
cell from `x` and the earlier cells, the faithfulness lemmas identify each region with the spec's
states, and what remains is layout arithmetic matching a block-relative offset to its region.
Evaluating the permutation cell by cell in the kernel is far too expensive; this costs nothing.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 20000

namespace Specie.Machines.PermComplete

open Specie.Poseidon2
open Specie.Machines.PermFaithful

/-- Cells satisfying a block's constraints equal the constructed cells on its span. -/
theorem permBlock_eq_cellsOf {c : Nat → K} {off : Nat} {x : St}
    (B : PermBlock c off x) :
    ∀ j, off ≤ j → j < off + 215 → c j = cellsOf x off j := by
  intro j h1 h2
  obtain ⟨d, hd, rfl⟩ : ∃ d, d < 215 ∧ j = off + d := ⟨j - off, by omega, by omega⟩
  have hsub : off + d - off = d := by omega
  simp only [cellsOf, hsub, cellAt]
  by_cases hb : d < 96
  ·
    rw [if_pos hb]
    have hk : d / 24 < 4 := by omega
    have hi : d % 24 < 24 := by omega
    have hcell : c (off + d) = begCells c off (d / 24) (d % 24) := by
      simp only [begCells]; congr 1; omega
    rw [hcell]
    exact beg_eq B (d / 24) hk (d % 24) hi
  · rw [if_neg hb]
    by_cases hp : d < 119
    ·
      rw [if_pos hp]
      have hk : d - 96 < 23 := by omega
      have hcell : off + d = off + 96 + (d - 96) := by omega
      rw [hcell, B.part (d - 96) hk]
      rw [part_eq B (d - 96) (by omega) 0 (by omega)]
    ·
      rw [if_neg hp, if_pos hd]
      have hk : (d - 119) / 24 < 4 := by omega
      have hi : (d - 119) % 24 < 24 := by omega
      have hcell : c (off + d) = endCells c off ((d - 119) / 24) ((d - 119) % 24) := by
        simp only [endCells]; congr 1; omega
      rw [hcell]
      exact end_eq B ((d - 119) / 24) hk ((d - 119) % 24) hi

/-- The same agreement as an equality of the two cell functions on the span. -/
theorem permBlock_agrees_on_span {c : Nat → K} {off : Nat} {x : St}
    (B : PermBlock c off x) :
    ∀ j, off ≤ j → j < off + 215 → c j = cellAt x (j - off) :=
  fun j h1 h2 => permBlock_eq_cellsOf B j h1 h2

end Specie.Machines.PermComplete
