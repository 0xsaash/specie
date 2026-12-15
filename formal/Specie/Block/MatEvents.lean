import Specie.Block.RingCoinsCanon
import Specie.Block.RingPathEvents
import Specie.Block.CbConversion
import Mathlib.Tactic

/-!
Maturation conversion: from word-level hash events to field-level events.

The maturation assumption excludes a hash event whose disjuncts are collisions of the
compression function between a popped slot's coin commitments and the matured trace segments,
or a matured segment hashing to ZERO. This module converts that event into the field-level
form (one compression collision between four canonical lane words, or a zero preimage), which
is what the field assumptions exclude. Canonicity of the lanes comes from commitments and
segment hashes being compression outputs. The coins of the popped slot must satisfy the
historical coin bounds, a retained premise for a single block.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace Specie.Block.MatEvents

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol
open Specie.Block.BlockComposition Specie.Block.RingCoinsCanon

variable {t : Trace} {H : Prim} {h segs : Nat} {cbs : List Coin}

/-- Field-level maturation event: one lane collision, or a matured segment equal to ZERO. -/
def MatEvent (t : Trace) (H : Prim) (h segs : Nat) (cbs : List Coin) : Prop :=
  CompressionCollisionAt
    (RingModel.lane0 (cbs.map (commit H))) (RingModel.lane1 (cbs.map (commit H)))
    (RingModel.lane0 ((Specie.Machines.MaturationLink.matSegs t h segs).map (Specie.Machines.SlotUniqueness.segC PZ t h)))
    (RingModel.lane1 ((Specie.Machines.MaturationLink.matSegs t h segs).map (Specie.Machines.SlotUniqueness.segC PZ t h)))
  ∨ (∃ j ∈ Specie.Machines.MaturationLink.matSegs t h segs, Specie.Machines.SlotUniqueness.segC PZ t h j = ZERO)

/-- A trace word's limbs are canonical. -/
theorem word_canon (C : Specie.Machines.LiftCore.CanonCells t) (r c : Nat) (i : Fin 12) :
    Canon (word t r c i) := C.main _ _

/-- Both lanes of a mapped list are canonical when the mapped function has canonical outputs. -/
theorem lane_canon {α : Type} (f : α → Word) (hf : ∀ a : α, ∀ i : Fin 12, Canon (f a i)) (l : List α) :
    (∀ i : Fin 12, Canon (RingModel.lane0 (l.map f) i))
    ∧ (∀ i : Fin 12, Canon (RingModel.lane1 (l.map f) i)) := by
  rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, RingModel.lane0, RingModel.lane1] <;>
    exact ⟨fun i => by first | exact zero_canon i | exact hf _ i,
           fun i => by first | exact zero_canon i | exact hf _ i⟩

/-- A word-level maturation hash event gives a field-level maturation event. -/
theorem matHashEvent_field_events (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = PZ)
    (hcb : ∀ c ∈ cbs, CoinBounds c) (hc : MatHashEvent t PZ H h segs cbs) :
    MatEvent t H h segs cbs := by
  have hcom : ∀ c : Coin, ∀ i : Fin 12, Canon (commit H c i) :=
    fun c i => Specie.Block.RingPathEvents.commit_canon hP c i
  have hseg : ∀ j : Nat, ∀ i : Fin 12, Canon (Specie.Machines.SlotUniqueness.segC PZ t h j i) :=
    fun j i => pz_canon _ _ i
  obtain ⟨hx0, hx1⟩ := lane_canon (commit H) hcom cbs
  obtain ⟨hy0, hy1⟩ := lane_canon (Specie.Machines.SlotUniqueness.segC PZ t h) hseg (Specie.Machines.MaturationLink.matSegs t h segs)
  rcases hc with hcol | hz
  · exact Or.inl (Specie.Block.CbConversion.hashCollision_field_event hx0 hx1 hy0 hy1 hcol)
  · exact Or.inr hz

/-- Excluding the field-level maturation event yields the maturation assumptions. -/
theorem matAssumptions_of_no_event (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = PZ)
    (hcb : ∀ c ∈ cbs, CoinBounds c) (N : ¬ MatEvent t H h segs cbs) :
    MatAssumptions t PZ H h segs cbs :=
  ⟨fun hc => N (matHashEvent_field_events C hP hcb hc)⟩

end Specie.Block.MatEvents
