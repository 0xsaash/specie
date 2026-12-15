import Specie.Machines.Merkle
import Specie.Machines.StateSeq
import Specie.Machines.FieldCollision
import Mathlib.Tactic

/-!
Converts Merkle path collisions into compression-function collisions on canonical words.

A path collision (`PathCollision`, and its two instances `RpPathCollision` and
`RunPathCollision`) says a Merkle path and the state tree disagree at some level yet compress
to the same value. Distinctness is stated over integer-limbed words, so a hash collision is only
exhibited once the words are known to be canonical. Above level 0 every word is a compression
output, a trace cell or a bit-selected pair of those, so canonicality is free. At level 0 the
state map's own leaves must be canonical: that is the input `StateCanon st`, which must be
supplied with the root equation and cannot be derived from the block's validity. The running
state map inherits `StateCanon` from the entering one, since overwritten slots are trace cells.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.PathConversion

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Machines.StateRail
open Specie.AuthModP

variable {t : Trace} {P : Word → Word → Word} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}

/-- Every slot of the state map holds a canonical word. -/
def StateCanon (st : Nat → Word) : Prop := ∀ k i, Canon (st k i)

/-- Ordering a pair by a 0/1 bit preserves canonicality of both sides. -/
theorem order_canon {b : Int} {x y : Word} (hb : b = 0 ∨ b = 1)
    (hx : ∀ i, Canon (x i)) (hy : ∀ i, Canon (y i)) :
    (∀ i, Canon (orderL b x y i)) ∧ (∀ i, Canon (orderR b x y i)) := by
  rcases hb with hz | ho
  · subst hz
    exact ⟨fun i => by rw [Specie.Machines.Merkle.orderL_zero]; exact hx i,
           fun i => by rw [Specie.Machines.Merkle.orderR_zero]; exact hy i⟩
  · subst ho
    exact ⟨fun i => by rw [Specie.Machines.Merkle.orderL_one]; exact hy i,
           fun i => by rw [Specie.Machines.Merkle.orderR_one]; exact hx i⟩

/-- Every subtree root of a canonical state map is canonical. -/
theorem sub_canon {st : Nat → Word} (hst : StateCanon st) :
    ∀ D base i, Canon (Specie.Machines.Merkle.sub PZ st D base i) := by
  intro D
  cases D with
  | zero => intro base i; exact hst base i
  | succ D => intro base i; simp only [Specie.Machines.Merkle.sub]; exact pz_canon _ _ i

/-- A path root over a canonical leaf is canonical at every level. -/
theorem pathRoot_canon {leaf : Word} {sibs : Nat → Word} {bits : Nat → Int}
    (hleaf : ∀ i, Canon (leaf i)) :
    ∀ l i, Canon (pathRoot PZ leaf sibs bits l i) := by
  intro l
  cases l with
  | zero => intro i; exact hleaf i
  | succ k => intro i; simp only [pathRoot]; exact pz_canon _ _ i

/-- A path collision yields a compression collision at some level below the depth. -/
theorem pathCollision_field_event {leaf : Word} {sibs : Nat → Word} {bits : Nat → Int}
    {st : Nat → Word} {base D : Nat}
    (hleaf : ∀ i, Canon (leaf i)) (hsibs : ∀ l i, Canon (sibs l i))
    (hbits : ∀ l, l < D → bits l = 0 ∨ bits l = 1) (hst : StateCanon st)
    (hc : Specie.Machines.Merkle.PathCollision PZ leaf sibs bits st base D) :
    ∃ l, l < D ∧ CompressionCollisionAt
      (orderL (bits l) (pathRoot PZ leaf sibs bits l) (sibs l))
      (orderR (bits l) (pathRoot PZ leaf sibs bits l) (sibs l))
      (Specie.Machines.Merkle.sub PZ st l (base + Specie.Machines.Merkle.hiIdx bits l D))
      (Specie.Machines.Merkle.sub PZ st l (base + Specie.Machines.Merkle.hiIdx bits l D + 2 ^ l)) := by
  obtain ⟨l, hl, hne, heq⟩ := hc
  refine ⟨l, hl, ?_⟩
  obtain ⟨hoL, hoR⟩ := order_canon (hbits l hl) (pathRoot_canon hleaf l) (hsibs l)
  exact pair_collision hoL hoR (sub_canon hst l _) (sub_canon hst l _) hne heq


/-- The running state map is canonical whenever the entering one is. -/
theorem stSeq_canon (C : Specie.Machines.LiftCore.CanonCells t) {st : Nat → Word} (hst : StateCanon st) :
    ∀ j, StateCanon (Specie.Machines.StateSeq.stSeq t h st j) := by
  intro j
  induction j with
  | zero => exact hst
  | succ j ih =>
    intro k i
    simp only [Specie.Machines.StateSeq.stSeq]
    split
    · exact C.main _ _
    · exact ih k i


/-- The all-ZERO genesis state map is canonical. -/
theorem stateCanon_genesis : StateCanon (fun _ => ZERO) := fun k i => zero_canon i

/-- The state map after all segments is canonical if the entering one is. -/
theorem stateCanon_exiting (C : Specie.Machines.LiftCore.CanonCells t) {st : Nat → Word} (hst : StateCanon st) :
    StateCanon (Specie.Machines.StateSeq.stSeq t h st segs) := stSeq_canon C hst segs


/-- An `RpPathCollision` yields a compression collision in some segment and level. -/
theorem rpPathCollision_field_events (M : ModPremises t segs h E P)
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (h3 : 3 ≤ h)
    {st : Nat → Word} (hst : StateCanon st)
    (hc : Specie.Machines.StateSeq.RpPathCollision t P h st segs) :
    ∃ j, j < segs ∧ ∃ l, l < h - 2 ∧ CompressionCollisionAt
      (orderL (bits t j h l) (pathRoot PZ (Specie.Machines.RprevRail.rpLeaf t j h) (Specie.Machines.RprevRail.rpSibs t j h) (bits t j h) l)
        (Specie.Machines.RprevRail.rpSibs t j h l))
      (orderR (bits t j h l) (pathRoot PZ (Specie.Machines.RprevRail.rpLeaf t j h) (Specie.Machines.RprevRail.rpSibs t j h) (bits t j h) l)
        (Specie.Machines.RprevRail.rpSibs t j h l))
      (Specie.Machines.Merkle.sub PZ st l (0 + Specie.Machines.Merkle.hiIdx (bits t j h) l (h - 2)))
      (Specie.Machines.Merkle.sub PZ st l (0 + Specie.Machines.Merkle.hiIdx (bits t j h) l (h - 2) + 2 ^ l)) := by
  subst hPZ
  obtain ⟨j, hj, hpc⟩ := hc
  exact ⟨j, hj, pathCollision_field_event (fun i => C.main _ _) (fun l i => C.main _ _)
    (fun l hl => Specie.Protocol.ExecLink.bit01 M j (Nat.mul_le_mul_right h hj) l (by omega)) hst hpc⟩

/-- A `RunPathCollision` yields a compression collision in some segment and level. -/
theorem runPathCollision_field_events (M : ModPremises t segs h E P)
    (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ) (h3 : 3 ≤ h)
    {st : Nat → Word} (hst : StateCanon st)
    (hc : Specie.Machines.StateSeq.RunPathCollision t P h st segs) :
    ∃ j, j < segs ∧ ∃ l, l < h - 2 ∧ CompressionCollisionAt
      (orderL (bits t j h l) (pathRoot PZ (leafOld t j h) (sibs t j h) (bits t j h) l) (sibs t j h l))
      (orderR (bits t j h l) (pathRoot PZ (leafOld t j h) (sibs t j h) (bits t j h) l) (sibs t j h l))
      (Specie.Machines.Merkle.sub PZ (Specie.Machines.StateSeq.stSeq t h st j) l (0 + Specie.Machines.Merkle.hiIdx (bits t j h) l (h - 2)))
      (Specie.Machines.Merkle.sub PZ (Specie.Machines.StateSeq.stSeq t h st j) l
        (0 + Specie.Machines.Merkle.hiIdx (bits t j h) l (h - 2) + 2 ^ l)) := by
  subst hPZ
  obtain ⟨j, hj, hpc⟩ := hc
  exact ⟨j, hj, pathCollision_field_event (fun i => C.main _ _) (fun l i => C.main _ _)
    (fun l hl => Specie.Protocol.ExecLink.bit01 M j (Nat.mul_le_mul_right h hj) l (by omega))
    (stSeq_canon C hst j) hpc⟩

end Specie.Block.PathConversion
