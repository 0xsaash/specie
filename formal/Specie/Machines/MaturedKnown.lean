import Specie.Block.BlockComposition

/-!
States the known-preimage property of matured commitments at the ring, not at the block.
The body's matured list is the ring's pop (`matured_from_ring`), so "every matured commitment is
some coin's" is a fact about the context: every commitment the ring can pop is a coin's. This is
the `hring_known` hypothesis of `modPremises_of_valid`, quantified over every height. The abstract
reading (any ring, any pop) is the hypothesis itself; for the endpoint chain, `ring_known_of_inv`
shows the ring model of every ring satisfying `RingInv` meets it, and `RingInv` is preserved by
`ringInv_genesis` and `ringInv_next`.
-/

namespace Specie.Machines.MaturedKnown

open Specie.Protocol Specie.Block.BlockComposition

/-- every commitment the ring can pop at any height is the commitment of some coin -/
def RingKnown {Ring : Type} (H : Prim) (ringPop : Ring → Int → List Specie.Machines.LockAuth.Word) (ring : Ring) : Prop :=
  ∀ (ht : Int) (w : Specie.Machines.LockAuth.Word), w ∈ ringPop ring ht → ∃ c : Coin, commit H c = w

/-- a ring satisfying the chained invariant RingInv satisfies RingKnown in the ring model -/
theorem ring_known_of_inv {H : Prim} {coins : RingCoins} {ring : Specie.RingModel.RingM} (inv : RingInv H coins ring) (d : Nat) :
    RingKnown H (Specie.RingModel.ringPopM d) ring := by
  intro ht w hw
  obtain ⟨e, -, -⟩ := inv.shape (Specie.RingModel.slotOf d ht)
  have hw' : w ∈ ring (Specie.RingModel.slotOf d ht) := hw
  rw [e, List.mem_map] at hw'
  obtain ⟨c, -, hc⟩ := hw'
  exact ⟨c, hc⟩

/-- the genesis ring satisfies RingKnown -/
theorem ring_known_genesis (H : Prim) (d : Nat) : RingKnown H (Specie.RingModel.ringPopM d) genesisRing :=
  ring_known_of_inv (ringInv_genesis H) d

/-- RingKnown is preserved by a block: the next ring satisfies it again -/
theorem ring_known_next {H : Prim} {coins : RingCoins} {ring : Specie.RingModel.RingM} (inv : RingInv H coins ring) (d : Nat) (ht : Int) (cbs : List Coin)
    (hcb : cbs.length ≤ 2) (hnz : ∀ c ∈ cbs, commit H c ≠ Specie.Machines.LockAuth.ZERO) :
    RingKnown H (Specie.RingModel.ringPopM d) (ringNext d ring ht (cbs.map (commit H))) :=
  ring_known_of_inv (ringInv_next inv d ht cbs hcb hnz) d

/-- the body's matured commitments have known preimages, given RingKnown -/
theorem matured_known_of_ring {Ring : Type} {H : Prim} {ringPop : Ring → Int → List Specie.Machines.LockAuth.Word} {ring : Ring}
    (hk : RingKnown H ringPop ring) (matured : List (Specie.Machines.LockAuth.Word × Nat)) (ht : Int)
    (hm : matured.map (·.1) = ringPop ring ht) :
    ∀ m ∈ matured, ∃ c : Coin, commit H c = m.1 := fun m hmem =>
  hk ht m.1 (by rw [← hm]; exact List.mem_map.2 ⟨m, hmem, rfl⟩)

end Specie.Machines.MaturedKnown
