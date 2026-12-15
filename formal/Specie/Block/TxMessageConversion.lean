import Specie.Machines.MsgConnection
import Specie.Machines.DigestLink
import Mathlib.Tactic

/-!
Converts the message-expansion collision alternative into collision events.

TxMessageCollision says two different digests have equal message expansions. The message is a
sixteen-step fold from ZERO over 16-bit residues of the expansion lanes, so both sides are
canonical. Either the two sixteen-word lists differ, giving a compression collision at a named
position, or they agree: the digests differ yet all sixteen low-16-bit lanes match, which is
LaneProjectionCollision. That residual is a separate assumption about the expansion, not
implied by compression collision resistance; no theorem here discharges it.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.TxMessageConversion

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol

variable {t : Trace} {H : Prim} {Sig : Type} {E : Word → Specie.Machines.MsgLane.Lanes}

/-- Two distinct digests whose low-16-bit lane projections of the expansion agree. -/
def LaneProjectionCollision (E : Word → Specie.Machines.MsgLane.Lanes) (d d' : Word) : Prop :=
  d ≠ d' ∧ Specie.Machines.MsgConnection.txWords E d = Specie.Machines.MsgConnection.txWords E d'

/-- Equal messages give equal low-16 lane words or a collision in the message fold. -/
theorem message_eq_split {P : Word → Word → Word} (hPZ : P = PZ) {d d' : Word}
    (hmsg : Specie.Machines.MsgLane.txMessage E P d = Specie.Machines.MsgLane.txMessage E P d') :
    Specie.Machines.MsgConnection.txWords E d = Specie.Machines.MsgConnection.txWords E d'
      ∨ Specie.Machines.FoldPair.FoldsCollide P ZERO ((Specie.Machines.MsgConnection.txWords E d).map Specie.Machines.MsgLane.single)
          ((Specie.Machines.MsgConnection.txWords E d').map Specie.Machines.MsgLane.single) := by
  rw [Specie.Machines.MsgConnection.tx_fold E P d, Specie.Machines.MsgConnection.tx_fold E P d'] at hmsg
  exact Specie.Machines.FoldPair.eq_or_collision_map P ZERO Specie.Machines.MsgLane.single Specie.Machines.MsgConnection.single_inj
    (Specie.Machines.MsgConnection.txWords E d) (Specie.Machines.MsgConnection.txWords E d')
    (by simp [Specie.Machines.MsgConnection.txWords]) hmsg

/-- A fold collision over the lane words gives a compression collision at a named position. -/
theorem message_compression {d d' : Word}
    (hc : Specie.Machines.FoldPair.FoldsCollide PZ ZERO ((Specie.Machines.MsgConnection.txWords E d).map Specie.Machines.MsgLane.single)
            ((Specie.Machines.MsgConnection.txWords E d').map Specie.Machines.MsgLane.single)) :
    ∃ k x y, k < 16
      ∧ ((Specie.Machines.MsgConnection.txWords E d).map Specie.Machines.MsgLane.single)[k]? = some x
      ∧ ((Specie.Machines.MsgConnection.txWords E d').map Specie.Machines.MsgLane.single)[k]? = some y
      ∧ CompressionCollisionAt
          ((((Specie.Machines.MsgConnection.txWords E d).map Specie.Machines.MsgLane.single).take k).foldl PZ ZERO) x
          ((((Specie.Machines.MsgConnection.txWords E d').map Specie.Machines.MsgLane.single).take k).foldl PZ ZERO) y := by
  refine compression_collision_of_folds _ _ 16 (by simp [Specie.Machines.MsgConnection.txWords])
    (by simp [Specie.Machines.MsgConnection.txWords]) ?_ ?_ hc
  · intro wd hw
    simp only [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact Specie.Machines.MsgConnection.single_canon (Specie.Machines.MsgConnection.txWords_canon E d v hv)
  · intro wd hw
    simp only [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact Specie.Machines.MsgConnection.single_canon (Specie.Machines.MsgConnection.txWords_canon E d' v hv)

/-- A TxMessageCollision yields a message-fold compression collision or a LaneProjectionCollision. -/
theorem txMessageCollision_events {Q : Params} {b : Body Sig} {h segs : Nat}
    (hgt : Int) (hc : Specie.Machines.DigestLink.TxMessageCollision E PZ Q hgt H b t h segs) :
    ∃ (k : Nat) (tx : Tx Sig) (sd : Word) (L : List Word), b.txs[k]? = some tx
      ∧ Specie.Machines.DigestLink.IsTraceDig t h segs sd L
      ∧ (LaneProjectionCollision E (dig Q hgt H tx) (L.foldl PZ sd)
         ∨ ∃ j x y, j < 16
             ∧ ((Specie.Machines.MsgConnection.txWords E (dig Q hgt H tx)).map Specie.Machines.MsgLane.single)[j]? = some x
             ∧ ((Specie.Machines.MsgConnection.txWords E (L.foldl PZ sd)).map Specie.Machines.MsgLane.single)[j]? = some y
             ∧ CompressionCollisionAt
                 ((((Specie.Machines.MsgConnection.txWords E (dig Q hgt H tx)).map Specie.Machines.MsgLane.single).take j).foldl PZ ZERO) x
                 ((((Specie.Machines.MsgConnection.txWords E (L.foldl PZ sd)).map Specie.Machines.MsgLane.single).take j).foldl PZ ZERO)
                   y) := by
  obtain ⟨k, tx, sd, L, htx, hdig, hne, hmsg⟩ := hc
  refine ⟨k, tx, sd, L, htx, hdig, ?_⟩
  rcases message_eq_split (E := E) rfl hmsg with hwords | hcol
  · exact Or.inl ⟨hne, hwords⟩
  · exact Or.inr (message_compression hcol)

end Specie.Block.TxMessageConversion
