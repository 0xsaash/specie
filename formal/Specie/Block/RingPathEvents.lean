import Specie.Block.RingPathNorm
import Specie.Block.PathConversion
import Specie.Block.BlockComposition
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Field-level collision events for the coinbase ring path, and construction of `RingWelds` from them.
`RingWelds.path` carries integer-level no-path-collision exclusions over an unbounded existential
sibling witness. This module restates them as field events over the normalized siblings of the
supplied witness, then builds `RingWelds` from that interface.
No sibling-canonicality assumption is added: normalization supplies it by construction. Leaf-map
canonicality reads only the ring invariant's shape, never a path-opening result, and the outgoing
side takes no outgoing ring invariant, which would otherwise make the block theorem circular.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace Specie.Block.RingPathEvents

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol
open Specie.Machines.StateRail Specie.Block.RingPathNorm Specie.Block.BlockComposition

variable {t : Trace}


/-- A compression collision at some level below 7 of the normalized path against a leaf map. -/
def RingPathEvent (leaf : Word) (sibs : Nat → Word) (bits : Nat → Int) (map : Nat → Word) : Prop :=
  ∃ l, l < 7 ∧ CompressionCollisionAt
    (orderL (bits l) (pathRoot PZ leaf (normSibs sibs) bits l) (normSibs sibs l))
    (orderR (bits l) (pathRoot PZ leaf (normSibs sibs) bits l) (normSibs sibs l))
    (Specie.Machines.Merkle.sub PZ map l (0 + Specie.Machines.Merkle.hiIdx bits l 7))
    (Specie.Machines.Merkle.sub PZ map l (0 + Specie.Machines.Merkle.hiIdx bits l 7 + 2 ^ l))

/-- The ring-path event for the popped leaf against the parent's modelled ring. -/
def EnteringRingEvent (t : Trace) (sibs : Nat → Word) (bits : Nat → Int)
    (ring : RingModel.RingM) : Prop :=
  RingPathEvent (Specie.Machines.CoinbaseLink.leafOld t PZ) sibs bits (fun k => RingModel.leafOf PZ (ring k))

/-- The ring-path event for the pushed leaf against the block's modelled ring. -/
def ExitingRingEvent (t : Trace) (sibs : Nat → Word) (bits : Nat → Int)
    (ring' : RingModel.RingM) : Prop :=
  RingPathEvent (Specie.Machines.CoinbaseLink.leafNew t PZ) sibs bits (fun k => RingModel.leafOf PZ (ring' k))


/-- A path witness with both root equations, the slot index weld, and no entering or exiting event. -/
def RingPathEvidence (t : Trace) (hdr : Header) (parentRingRoot : Word)
    (ring ring' : RingModel.RingM) : Prop :=
  ∃ sibs bits, (∀ l, l < 7 → bits l = 0 ∨ bits l = 1)
    ∧ (Specie.Machines.Merkle.idx bits 7 : Int) = hdr.height % 128
    ∧ pathRoot PZ (Specie.Machines.CoinbaseLink.leafOld t PZ) (normSibs sibs) bits 7 = parentRingRoot
    ∧ pathRoot PZ (Specie.Machines.CoinbaseLink.leafNew t PZ) (normSibs sibs) bits 7 = hdr.ringRoot
    ∧ ¬ EnteringRingEvent t sibs bits ring
    ∧ ¬ ExitingRingEvent t sibs bits ring'

/-- A raw path's root equations give the evidence interface, since normalizing siblings keeps the roots. -/
theorem ringPathEvidence_of_raw {hdr : Header} {parentRingRoot : Word}
    {ring ring' : RingModel.RingM} (sibs : Nat → Word) (bits : Nat → Int)
    (hb : ∀ l, l < 7 → bits l = 0 ∨ bits l = 1)
    (hidx : (Specie.Machines.Merkle.idx bits 7 : Int) = hdr.height % 128)
    (hold : pathRoot PZ (Specie.Machines.CoinbaseLink.leafOld t PZ) sibs bits 7 = parentRingRoot)
    (hnew : pathRoot PZ (Specie.Machines.CoinbaseLink.leafNew t PZ) sibs bits 7 = hdr.ringRoot)
    (hE : ¬ EnteringRingEvent t sibs bits ring)
    (hX : ¬ ExitingRingEvent t sibs bits ring') :
    RingPathEvidence t hdr parentRingRoot ring ring' :=
  ⟨sibs, bits, hb, hidx, by rw [pathRoot_normSibs]; exact hold,
    by rw [pathRoot_normSibs]; exact hnew, hE, hX⟩


/-- The popped leaf is canonical, being a single compression output. -/
theorem leafOld_canon (C : Specie.Machines.LiftCore.CanonCells t) (i : Fin 12) :
    Canon (Specie.Machines.CoinbaseLink.leafOld t PZ i) := by
  simp only [Specie.Machines.CoinbaseLink.leafOld]; exact pz_canon _ _ i

/-- The pushed leaf is canonical, being a single compression output. -/
theorem leafNew_canon (C : Specie.Machines.LiftCore.CanonCells t) (i : Fin 12) :
    Canon (Specie.Machines.CoinbaseLink.leafNew t PZ i) := by
  simp only [Specie.Machines.CoinbaseLink.leafNew]; exact pz_canon _ _ i

/-- A coin commitment is canonical when the primitive's compression is `PZ`. -/
theorem commit_canon {H : Prim} (hP : H.P = PZ) (c : Coin) (j : Fin 12) :
    Canon (commit H c j) := by simp only [commit, hP]; exact pz_canon _ _ j

/-- The leaf of a list of commitments is canonical. -/
theorem leafOf_commits_canon {H : Prim} (hP : H.P = PZ) (cs : List Coin) (i : Fin 12) :
    Canon (RingModel.leafOf PZ (cs.map (commit H)) i) := by
  rw [RingModel.leafOf_lanes]; exact pz_canon _ _ i

-- Does not use `Merkle.path_opens`, whose alternative is the collision being excluded.
/-- A modelled ring's leaf map is canonical, read from the ring invariant's shape. -/
theorem ringMap_canon {H : Prim} (hP : H.P = PZ) {coins : RingCoins} {ring : RingModel.RingM}
    (inv : RingInv H coins ring) :
    Specie.Block.PathConversion.StateCanon (fun k => RingModel.leafOf PZ (ring k)) := by
  intro k i
  obtain ⟨hshape, -, -⟩ := inv.shape k
  show Canon (RingModel.leafOf PZ (ring k) i)
  rw [hshape]
  exact leafOf_commits_canon hP _ i

/-- The outgoing ring's leaf map is canonical without needing the outgoing ring invariant. -/
theorem ringNextMap_canon {H : Prim} (hP : H.P = PZ) {coins : RingCoins} {ring : RingModel.RingM}
    (inv : RingInv H coins ring) (d : Nat) (ht : Int) (cbs : List Coin) :
    Specie.Block.PathConversion.StateCanon
      (fun k => RingModel.leafOf PZ (ringNext d ring ht (cbs.map (commit H)) k)) := by
  intro k i
  show Canon (RingModel.leafOf PZ (ringNext d ring ht (cbs.map (commit H)) k) i)
  simp only [ringNext]
  split
  · exact leafOf_commits_canon hP cbs i
  · exact ringMap_canon hP inv k i

/-- Builds `RingWelds` from the evidence, using the normalized siblings as the witness. -/
theorem ringWelds_of_evidence {hdr : Header} {parentRingRoot : Word}
    {ring ring' : RingModel.RingM}
    (C : Specie.Machines.LiftCore.CanonCells t)
    (hmapE : Specie.Block.PathConversion.StateCanon (fun k => RingModel.leafOf PZ (ring k)))
    (hmapX : Specie.Block.PathConversion.StateCanon (fun k => RingModel.leafOf PZ (ring' k)))
    (RE : RingPathEvidence t hdr parentRingRoot ring ring') :
    RingWelds t PZ hdr parentRingRoot ring ring' := by
  obtain ⟨sibs, bits, hb, hidx, hold, hnew, hE, hX⟩ := RE
  refine ⟨⟨normSibs sibs, bits, hb, hidx, hold, hnew, ?_, ?_⟩⟩
  · intro hc
    exact hE (Specie.Block.PathConversion.pathCollision_field_event (leafOld_canon C)
      (fun l i => normSibs_canon sibs l i) hb hmapE hc)
  · intro hc
    exact hX (Specie.Block.PathConversion.pathCollision_field_event (leafNew_canon C)
      (fun l i => normSibs_canon sibs l i) hb hmapX hc)

end Specie.Block.RingPathEvents
