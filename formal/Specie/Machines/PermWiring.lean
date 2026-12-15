import Specie.Machines.PermComplete
import Specie.Machines.ColBuilder
import Mathlib.Tactic

/-!
Connects the column builder's permutation-output columns to the permutation's actual output.

Of the 363 columns the column builder reads but does not define, 132 are permutation outputs: the
first twelve lanes of a permutation's final state, at offset 191 in one of eleven 215-cell blocks.
`Specie.Machines.PermComplete` constructs those cells and proves the perm-block constraints on them.
`PermCarried` states that the witness carries the permutation at a base. It is a hypothesis, because
it is a fact about the supplied trace that the gates do not imply. Given it, the twelve output
columns equal the permutation's output lane for lane, and every cell is canonical: the cells are
`ZMod p` values, so `toInt_canon` holds by type and `CanonCells` owes nothing for them.
Open: the wired input of each base is an abstract `wired` function, not yet tied to the linear forms
in `formal/extracted/perm_block_inputs.txt`, so the permuted input is some input, not yet the AIR's.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.PermWiring

open Specie.Poseidon2
open Specie.Machines.PermComplete
open Specie.Machines.PermFaithful

/-- The canonical integer representative of a field element. -/
def toInt (k : K) : Int := (k.val : Int)

/-- Every `ZMod p` value is canonical, so these cells owe nothing to `CanonCells`. -/
theorem toInt_canon (k : K) : 0 ≤ toInt k ∧ toInt k < 2130706433 := by
  haveI : NeZero p := ⟨by norm_num [p]⟩
  have h : k.val < 2130706433 := by simpa [p] using ZMod.val_lt k
  unfold toInt
  omega

/-- The witness holds all 215 cells of the perm block at `off`, as built from each row's wired input. -/
def PermCarried (free : Nat → Specie.Machines.ColBuilder.Row) (off : Nat) (wired : Nat → St) : Prop :=
  ∀ r d, d < 215 → free r (off + d) = toInt (cellsOf (wired r) off (off + d))

variable {free : Nat → Specie.Machines.ColBuilder.Row} {off : Nat} {wired : Nat → St}

/-- The twelve output columns equal the permutation's output lanes on every row. -/
theorem out_is_perm (h : PermCarried free off wired) (r i : Nat) (hi : i < 12) :
    free r (off + 191 + i) = toInt (endState (wired r) 4 i) := by
  have hc := cells_end (wired r) off 3 i (by omega) (by omega)
  have hw := h r (191 + i) (by omega)
  have he : off + 119 + 3 * 24 + i = off + (191 + i) := by omega
  rw [he] at hc
  rw [show off + 191 + i = off + (191 + i) from by omega, hw, hc]

/-- The twelve output columns are canonical, with nothing assumed. -/
theorem out_canonical (h : PermCarried free off wired) (r i : Nat) (hi : i < 12) :
    0 ≤ free r (off + 191 + i) ∧ free r (off + 191 + i) < 2130706433 := by
  rw [out_is_perm h r i hi]; exact toInt_canon _

/-- All 215 cells of a carried perm block are canonical. -/
theorem block_canonical (h : PermCarried free off wired) (r d : Nat) (hd : d < 215) :
    0 ≤ free r (off + d) ∧ free r (off + d) < 2130706433 := by
  rw [h r d hd]; exact toInt_canon _

/-- The perm-block constraints hold on a trace that carries the permutation. -/
theorem permBlock_on_carrier (h : PermCarried free off wired) (r : Nat) :
    PermBlock (cellsOf (wired r) off) off (wired r) :=
  permBlock_cellsOf (wired r) off

/-- A list of bases, each carrying its permutation, satisfies every perm block on every row. -/
theorem carried_bases {bases : List Nat} (wired : Nat → Nat → St)
    (h : ∀ off ∈ bases, PermCarried free off (wired off)) (r : Nat) :
    ∀ off ∈ bases, PermBlock (cellsOf (wired off r) off) off (wired off r) :=
  fun off _ => permBlock_cellsOf (wired off r) off

end Specie.Machines.PermWiring
