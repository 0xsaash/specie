import Specie.Block.ConstPins
import Specie.Block.PermRawComplete
import Specie.Gen.GenPermConnect
import Specie.Machines.PermAgree

/-!
Eliminates the RCFOLD permutation window from the wide block relation, so the compact layout can
omit its 215 cells. The window's input is PO's output word and the bridge-coin domain word, which
the rest of the matrix fixes; hence any matrix extends uniquely to satisfy the window. Adding the
RCFOLD equations therefore admits exactly the assignments a relation on retained columns admits.
A companion AIR check confirms that no other assertion reads the window.
-/

namespace Specie.Block.CompactOmitted

open Specie.Poseidon2 Specie.Machines.PermComplete Specie.Gen.GenPermRaw

private abbrev base := 2228
def InWindow (j : Nat) : Prop := base ≤ j ∧ j < base + 215

/-- The window input: PO's output word followed by the bridge-coin domain word. -/
def input (r : Nat → K) (j : Nat) : K :=
  if j < 12 then r (263+j) else if j = 12 then (ConstPins.DOM_BRIDGE_COIN : Nat) else 0

/-- The input matches the extractor's published wiring on all 24 lanes. -/
theorem input_eq_wired (free pp : Nat → Nat → Int) (pub : Nat → Int) (n i : Nat) (hi : i < 24) :
    input (fun j => (free n j : K)) i = Specie.Machines.PermWired.wired_2228 free pp pub n i := by
  interval_cases i <;> rfl

abbrev Matrix (T : Nat) := Fin T → Nat → K

def SameOutside (a b : Matrix T) : Prop := ∀ n j, ¬InWindow j → a n j = b n j

def Blocks (a : Matrix T) : Prop := ∀ n, RawPermBlock (a n) base (input (a n))

private theorem input_eq {a b : Matrix T} (h : SameOutside a b) (n : Fin T) : input (a n) = input (b n) := by
  funext j
  unfold input
  split
  · apply h; unfold InWindow base; omega
  · rfl

/-- Fill the omitted 215 cells on each row; the previous values there are irrelevant. -/
def restore (a : Matrix T) : Matrix T := fun n j =>
  if base ≤ j ∧ j < base + 215 then cellsOf (input (a n)) base j else a n j

theorem outside_restore (a : Matrix T) : SameOutside (restore a) a :=
  fun _ _ h => ite_eq_right h

theorem blocks_restore (a : Matrix T) : Blocks (restore a) := by
  intro n
  rw [input_eq (outside_restore a) n]
  exact PermRawComplete.perm_to_raw (permBlock_congr (fun _ lo hi => ite_eq_left ⟨lo,hi⟩)
    (permBlock_cellsOf (input (a n)) base))

/-- Every matrix has exactly one extension that satisfies the window, whatever else holds. -/
theorem unique_extension (a : Matrix T) : ∃! b, SameOutside b a ∧ Blocks b := by
  refine ⟨restore a, ⟨outside_restore a, blocks_restore a⟩, ?_⟩
  rintro b ⟨outside, blocks⟩
  funext n j
  by_cases inside : InWindow j
  · have eq := permBlock_eq_cellsOf (Specie.Gen.GenPermConnect.raw_to_perm (blocks n)) j inside.1 inside.2
    rw [input_eq outside n] at eq
    exact eq.trans (ite_eq_left inside).symm
  · exact (outside n j inside).trans ((outside_restore a) n j inside).symm

/-- A matrix restricted to retained columns; rows may be read freely, omitted columns not at all. -/
abbrev Retained (T : Nat) := Fin T → {j : Nat // ¬InWindow j} → K

def retain (a : Matrix T) : Retained T := fun n j => a n j.val

/-- Adding the RCFOLD equations preserves exactly the assignments any retained-column relation admits. -/
theorem project_iff (P : Retained T → Prop) (a : Retained T) :
    (∃ b : Matrix T, retain b = a ∧ Blocks b ∧ P (retain b)) ↔ P a := by
  constructor
  · rintro ⟨b,h,_,hb⟩
    rwa [h] at hb
  · intro ha
    let seed : Matrix T := fun n j => if h : base ≤ j ∧ j < base + 215 then 0 else a n ⟨j,h⟩
    have same : retain (restore seed) = a := by
      funext n j
      exact ((outside_restore seed) n j.val j.property).trans (dite_eq_right j.property)
    exact ⟨restore seed,same,blocks_restore seed,same.symm ▸ ha⟩

end Specie.Block.CompactOmitted
