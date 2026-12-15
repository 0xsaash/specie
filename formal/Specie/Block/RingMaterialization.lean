import Specie.Machines.LeafConversion
import Mathlib.Tactic

/-!
Supplies the canonicality of matured coinbase commitments from how the validator builds them.
The validator takes the matured commitments from its own ring (pop of the height's slot); the block
body carries only destination slots, and the node checks only that the counts agree.
`MaturedMaterialized` states that construction as a premise. It is deliberately independent of the
block composition's own matured-from-ring lemma, which depends on leaf-collision freedom and would
make the canonicality argument circular. The remaining obligation is that the native ring
materialization refines this premise.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.RingMaterialization

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol

/-- The body's matured commitments are exactly the popped ring entries, with matching count. -/
structure MaturedMaterialized {Sig : Type} (b : Body Sig) (ring : RingModel.RingM) (ht : Int) : Prop where
  from_ring : b.matured.map (·.1) = RingModel.ringPopM 7 ring ht
  count : b.matured.length = (RingModel.ringPopM 7 ring ht).length

/-- Every matured commitment is canonical, given the ring invariant and the materialization premise. -/
theorem matured_canon {Sig : Type} {H : Prim} {b : Body Sig}
    {coins : Specie.Block.BlockComposition.RingCoins} {ring : RingModel.RingM} {ht : Int}
    (hP : H.P = PZ) (inv : Specie.Block.BlockComposition.RingInv H coins ring)
    (M : MaturedMaterialized b ring ht) :
    ∀ m ∈ b.matured, ∀ i, Canon (m.1 i) :=
  Specie.Machines.LeafConversion.matured_word_canon hP inv 7 M.from_ring

/-- The matured count is at most MAXCB, derived from the ring invariant and the count equality. -/
theorem matured_count_le_maxcb {Sig : Type} {H : Prim} {Q : Params} {b : Body Sig}
    {coins : Specie.Block.BlockComposition.RingCoins} {ring : RingModel.RingM} {ht : Int}
    (inv : Specie.Block.BlockComposition.RingInv H coins ring)
    (M : MaturedMaterialized b ring ht) (hmaxcb : Q.MAXCB = 2) :
    b.matured.length ≤ Q.MAXCB := by
  rw [M.count, hmaxcb]
  exact inv.len (RingModel.slotOf 7 ht)


/-- Pops the height's ring slot and pairs each popped commitment with its wire slot, in order. -/
def materialize (ring : RingModel.RingM) (ht : Int) (slots : List Nat) : List (Word × Nat) :=
  (RingModel.ringPopM 7 ring ht).zip slots

/-- The materialization premise follows from the body equalling `materialize` and equal counts. -/
theorem materialized_of_materialize {Sig : Type} {b : Body Sig} {ring : RingModel.RingM} {ht : Int}
    {slots : List Nat}
    (hb : b.matured = materialize ring ht slots)
    (hlen : (RingModel.ringPopM 7 ring ht).length = slots.length) :
    MaturedMaterialized b ring ht := by
  constructor
  · rw [hb]; simp only [materialize]
    exact List.map_fst_zip (le_of_eq hlen)
  · rw [hb]; simp only [materialize, List.length_zip, hlen, min_self]

end Specie.Block.RingMaterialization
