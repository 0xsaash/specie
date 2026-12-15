import Specie.Block.PayloadOcc
import Specie.Block.ClassShape
import Specie.Machines.WitnessFold
import Mathlib.Tactic

/-!
Shows that a block's op fold always finds an empty state slot, given that the state has room.

The fold changes at most one slot per op and a valid block has fewer than 4096 ops, so if fewer
than 2^30 - 4096 slots of the entering state are live, a slot below 2^30 stays empty at every
position of the fold. Room states this as a property of the chain's state rather than of the fold.
Room is a protocol assumption, not a consequence of validity: coins above the floor number at most
10^9, but floor-exempt coinbase dust is not bounded by supply, so the state is only assumed never
to be nearly full.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.FreeSlot

open Specie.Protocol Specie.Machines.LockAuth Specie.Protocol.ExecLink

/-- The number of non-empty slots of the state below 2^30. -/
noncomputable def liveCount (st : State) : Nat :=
  ((Finset.range (2 ^ 30)).filter (fun i => st i ≠ ZERO)).card

/-- Fewer than 2^30 - 4096 slots are live, enough for any block's op fold. -/
def Room (st : State) : Prop := liveCount st + 4096 < 2 ^ 30

/-- One op changes at most the slot it names. -/
theorem specStep_support (s : State) (a : OpSpec) (i : Nat) (h : specStep s a i ≠ ZERO) : s i ≠ ZERO ∨ i = a.slot := by
  unfold specStep at h
  by_cases hi : i = a.slot
  · exact Or.inr hi
  · left
    split_ifs at h with h0 h1
    · simpa [State.clear, hi] using h
    · simpa [State.write, hi] using h
    · exact h

/-- After a fold, non-empty slots are entering ones or slots the ops name. -/
theorem fold_support (ops : List OpSpec) :
    ∀ (s : State) (i : Nat), (ops.foldl specStep s) i ≠ ZERO → s i ≠ ZERO ∨ i ∈ ops.map (·.slot) := by
  induction ops with
  | nil => intro s i h; exact Or.inl h
  | cons a t ih =>
    intro s i h
    simp only [List.foldl_cons] at h
    rcases ih _ i h with h1 | h1
    · rcases specStep_support s a i h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by rw [List.map_cons]; exact List.mem_cons.2 (Or.inl h2))
    · exact Or.inr (by rw [List.map_cons]; exact List.mem_cons.2 (Or.inr h1))

/-- Room for the ops guarantees an empty slot below 2^30 after the fold. -/
theorem free_slot_of_room {ops : List OpSpec} {s : State} (hr : liveCount s + ops.length < 2 ^ 30) :
    ∃ i, i < 2 ^ 30 ∧ (ops.foldl specStep s) i = ZERO := by
  by_contra hno0
  have hno : ∀ i, i < 2 ^ 30 → (ops.foldl specStep s) i ≠ ZERO := fun i hi h => hno0 ⟨i, hi, h⟩
  have hsub : Finset.range (2 ^ 30) ⊆
      ((Finset.range (2 ^ 30)).filter (fun i => s i ≠ ZERO)) ∪ (ops.map (·.slot)).toFinset := by
    intro i hi
    have hi' : i < 2 ^ 30 := Finset.mem_range.1 hi
    rcases fold_support ops s i (hno i hi') with h | h
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨hi, h⟩))
    · exact Finset.mem_union.2 (Or.inr (List.mem_toFinset.2 h))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((Finset.range (2 ^ 30)).filter (fun i => s i ≠ ZERO)) (ops.map (·.slot)).toFinset
  have h3 : (ops.map (·.slot)).toFinset.card ≤ ops.length := by
    have := List.toFinset_card_le (ops.map (·.slot))
    simpa using this
  rw [Finset.card_range] at h1
  unfold liveCount at hr
  omega

/-- A block within the capacity rule has fewer than 4096 state ops. -/
theorem ops_lt {Sig : Type} {Q : Params} {H : Prim} (F : Specie.Block.ClassShape.CapacityFormula H)
    (hmax : Q.MAX_BLOCK_LOAD = 512) {b : Body Sig}
    (hcap : H.blockCapacityLoad b.coinbase.length (totalInputs b) (totalOutputs b) (countKind b 2) (countKind b 3)
      b.matured.length b.releases.length ≤ Q.MAX_BLOCK_LOAD) :
    (opSpecs H b).length < 4096 := by
  rw [F.load_def, hmax] at hcap
  have h1 := Specie.Block.ClassShape.segSpecsOf_length H b
  have h2 : (Specie.Machines.WitnessSel.segSpecsOf H b).length = b.coinbase.length + (opSpecs H b).length := by
    unfold Specie.Machines.WitnessSel.segSpecsOf
    simp only [List.length_append, List.length_map]
  omega

/-- With room, an empty slot below 2^30 exists at every position of the block's op fold. -/
theorem hfree_of_room {Sig : Type} {Q : Params} {H : Prim} (F : Specie.Block.ClassShape.CapacityFormula H)
    (hmax : Q.MAX_BLOCK_LOAD = 512) {b : Body Sig} {st : State}
    (hcap : H.blockCapacityLoad b.coinbase.length (totalInputs b) (totalOutputs b) (countKind b 2) (countKind b 3)
      b.matured.length b.releases.length ≤ Q.MAX_BLOCK_LOAD)
    (hroom : Room st) :
    ∀ j, ∃ i, i < 2 ^ 30 ∧ Specie.Machines.WitnessFold.liveBefore H b st j i = ZERO := by
  intro j
  have hl := ops_lt F hmax hcap
  have htake : ((opSpecs H b).take (j - b.coinbase.length)).length ≤ (opSpecs H b).length := by
    simp
  unfold Room at hroom
  exact free_slot_of_room (ops := (opSpecs H b).take (j - b.coinbase.length)) (s := st) (by omega)

/-- A state whose live slots all lie in a short list has room. -/
theorem room_of_support (st : State) (L : List Nat) (hL : ∀ i, st i ≠ ZERO → i ∈ L)
    (hlen : L.length + 4096 < 2 ^ 30) : Room st := by
  unfold Room liveCount
  have hsub : (Finset.range (2 ^ 30)).filter (fun i => st i ≠ ZERO) ⊆ L.toFinset := by
    intro i hi
    exact List.mem_toFinset.2 (hL i (Finset.mem_filter.1 hi).2)
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le L
  omega

end Specie.Block.FreeSlot
