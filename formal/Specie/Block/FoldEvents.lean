import Specie.Machines.FieldCollision
import Specie.Machines.LockAuth
import Specie.Machines.SigState
import Specie.Machines.BatchMsgFold
import Specie.Protocol.ExecLink
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Converts the fold-shaped collision alternatives of the soundness corpus into field-level events.
Four alternatives state that two differing lists have equal `foldl P ZERO`. None carries a length
equality, so the equal-length fold lemma does not apply; `field_events_of_folds` does, at arbitrary
lengths, and yields a field compression collision or a field zero-output preimage with provenance.
This module supplies the remaining input per alternative: canonicality of the folded entries.
For the lock, owner and message folds the entries are trace cells, canonical by the canonical-cells
fact. For the op fold both lists hold compression outputs, which are canonical by construction.
No length fact and no probability bound is derived: both events are primitive failure events.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.FoldEvents

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol

variable {t : Trace} {P : Word → Word → Word}

/-- The tx-side fold list's entries are trace cells, hence canonical. -/
theorem txList_canon (C : Specie.Machines.LiftCore.CanonCells t) :
    ∀ r, ∀ w ∈ Specie.Machines.LockAuth.txList t r, ∀ i, Canon (w i) := by
  intro r
  induction r with
  | zero => intro w hw; simp [Specie.Machines.LockAuth.txList] at hw
  | succ r ih =>
    intro w hw
    simp only [Specie.Machines.LockAuth.txList, List.mem_append] at hw
    rcases hw with hw | hw
    · exact ih w hw
    · by_cases hg : t.main r c_SLF = 0
      · simp [hg] at hw
      · simp only [if_neg hg, List.mem_singleton] at hw
        subst hw; intro i; exact C.main r (3431 + i.val)

/-- The lock-side fold list's entries are trace cells, hence canonical. -/
theorem lockList_canon (C : Specie.Machines.LiftCore.CanonCells t) :
    ∀ r, ∀ w ∈ Specie.Machines.LockAuth.lockList t r, ∀ i, Canon (w i) := by
  intro r
  induction r with
  | zero => intro w hw; simp [Specie.Machines.LockAuth.lockList] at hw
  | succ r ih =>
    intro w hw
    simp only [Specie.Machines.LockAuth.lockList, List.mem_append] at hw
    rcases hw with hw | hw
    · exact ih w hw
    · by_cases hg : Specie.Machines.LockAuth.lockGate t r = 0
      · simp [hg] at hw
      · simp only [if_neg hg, List.mem_singleton] at hw
        subst hw; intro i; exact C.main r (5396 + i.val)

/-- A list of trace words at a fixed column is canonical entrywise. -/
theorem map_word_canon (C : Specie.Machines.LiftCore.CanonCells t) (c : Nat) (rows : List Nat) :
    ∀ w ∈ rows.map (fun q => word t q c), ∀ i, Canon (w i) := by
  intro w hw
  simp only [List.mem_map] at hw
  obtain ⟨q, _, rfl⟩ := hw
  intro i; exact C.main q (c + i.val)

/-- A mapped list is canonical entrywise when the accessor is. -/
theorem map_canon {f : Nat → Word} (hf : ∀ q i, Canon (f q i)) (rows : List Nat) :
    ∀ w ∈ rows.map f, ∀ i, Canon (w i) := by
  intro w hw
  simp only [List.mem_map] at hw
  obtain ⟨q, _, rfl⟩ := hw
  exact hf q

/-- The lock-word fold alternative yields a field collision or zero-output preimage, at any lengths. -/
theorem lockFold_field_events (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ)
    (hc : Specie.Machines.LockAuth.FoldCollision t P) :
    (∃ kx ky x y, kx < (Specie.Machines.LockAuth.txList t (t.T - 1)).length ∧ ky < (Specie.Machines.LockAuth.lockList t (t.T - 1)).length
        ∧ (Specie.Machines.LockAuth.txList t (t.T - 1))[kx]? = some x ∧ (Specie.Machines.LockAuth.lockList t (t.T - 1))[ky]? = some y
        ∧ CompressionCollisionAt (((Specie.Machines.LockAuth.txList t (t.T - 1)).take kx).foldl PZ ZERO) x
            (((Specie.Machines.LockAuth.lockList t (t.T - 1)).take ky).foldl PZ ZERO) y)
      ∨ (∃ k w, k < (Specie.Machines.LockAuth.txList t (t.T - 1)).length ∧ (Specie.Machines.LockAuth.txList t (t.T - 1))[k]? = some w
          ∧ ZeroPreimageAt (((Specie.Machines.LockAuth.txList t (t.T - 1)).take k).foldl PZ ZERO) w)
      ∨ (∃ k w, k < (Specie.Machines.LockAuth.lockList t (t.T - 1)).length ∧ (Specie.Machines.LockAuth.lockList t (t.T - 1))[k]? = some w
          ∧ ZeroPreimageAt (((Specie.Machines.LockAuth.lockList t (t.T - 1)).take k).foldl PZ ZERO) w) := by
  subst hPZ
  exact field_events_of_folds _ _ (txList_canon C _) (lockList_canon C _) hc.1 hc.2

/-- The owner fold alternative yields a field collision or zero-output preimage. -/
theorem ownerFold_field_events (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ)
    (hc : Specie.Machines.SigState.OwnerFoldCollision t P) :
    (∃ kx ky x y, kx < ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.ownerAt t)).length
        ∧ ky < ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.rootAt t)).length
        ∧ ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.ownerAt t))[kx]? = some x
        ∧ ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.rootAt t))[ky]? = some y
        ∧ CompressionCollisionAt
            ((((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.ownerAt t)).take kx).foldl PZ ZERO) x
            ((((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.rootAt t)).take ky).foldl PZ ZERO) y)
      ∨ (∃ k w, k < ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.ownerAt t)).length
          ∧ ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.ownerAt t))[k]? = some w
          ∧ ZeroPreimageAt
              ((((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.ownerAt t)).take k).foldl PZ ZERO) w)
      ∨ (∃ k w, k < ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.rootAt t)).length
          ∧ ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.rootAt t))[k]? = some w
          ∧ ZeroPreimageAt
              ((((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.rootAt t)).take k).foldl PZ ZERO) w) := by
  subst hPZ
  exact field_events_of_folds _ _
    (map_word_canon C 12 _) (map_word_canon C c_XM_OPERM_191 _) hc.1 hc.2

/-- The message fold alternative yields a field collision or zero-output preimage. -/
theorem msgFold_field_events (C : Specie.Machines.LiftCore.CanonCells t) (hPZ : P = PZ)
    (hc : Specie.Machines.SigState.MsgFoldCollision t P (Specie.Machines.SigState.msgOfGroup t)) :
    (∃ kx ky x y, kx < ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.msgAt t)).length
        ∧ ky < ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.msgOfGroup t)).length
        ∧ ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.msgAt t))[kx]? = some x
        ∧ ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.msgOfGroup t))[ky]? = some y
        ∧ CompressionCollisionAt
            ((((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.msgAt t)).take kx).foldl PZ ZERO) x
            ((((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.msgOfGroup t)).take ky).foldl PZ ZERO) y)
      ∨ (∃ k w, k < ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.msgAt t)).length
          ∧ ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.msgAt t))[k]? = some w
          ∧ ZeroPreimageAt
              ((((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.msgAt t)).take k).foldl PZ ZERO) w)
      ∨ (∃ k w, k < ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.msgOfGroup t)).length
          ∧ ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.msgOfGroup t))[k]? = some w
          ∧ ZeroPreimageAt
              ((((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.msgOfGroup t)).take k).foldl PZ ZERO) w) := by
  subst hPZ
  exact field_events_of_folds _ _
    (map_canon (fun q i => C.main q (1520 + i.val)) _)
    (map_canon (fun q i => C.main (q - 21) (c_MB_MSP_191 + i.val)) _) hc.1 hc.2


-- Op fold entries are hashes of the body, not raw body words, so no canonicality supplier is needed.
/-- The op-digest fold list's entries are compression outputs, hence canonical. -/
theorem opList_canon : ∀ r, ∀ w ∈ Specie.Machines.OpDigest.opList t PZ r, ∀ i, Canon (w i) := by
  intro r
  induction r with
  | zero => intro w hw; simp [Specie.Machines.OpDigest.opList] at hw
  | succ r ih =>
    intro w hw
    simp only [Specie.Machines.OpDigest.opList, List.mem_append] at hw
    rcases hw with hw | hw
    · exact ih w hw
    · by_cases hg : Specie.Machines.OpDigest.opGate t r = 0
      · simp [hg] at hw
      · simp only [if_neg hg, List.mem_singleton] at hw
        subst hw; intro i; exact pz_canon _ _ i

/-- The op table's entries are compression outputs, hence canonical. -/
theorem opTable_canon {H : Prim} {b : Body Sig} (hP : H.P = PZ) :
    ∀ w ∈ opTable H b, ∀ i, Canon (w i) := by
  intro w hw
  rw [Specie.Protocol.ExecLink.opTable_eq_map] at hw
  simp only [List.mem_map] at hw
  obtain ⟨s, _, rfl⟩ := hw
  intro i; simp only [Specie.Protocol.ExecLink.specLeaf, hP]; exact pz_canon _ _ i

/-- The execution-root fold alternative yields a field collision or zero-output preimage. -/
theorem opFold_field_events {H : Prim} {b : Body Sig} (hPZ : P = PZ) (hP : H.P = P)
    (hc : Specie.Protocol.ExecLink.OpFoldCollision t P H b) :
    (∃ kx ky x y, kx < (Specie.Machines.OpDigest.opList t PZ (t.T - 1)).length
        ∧ ky < (opTable H b).length
        ∧ (Specie.Machines.OpDigest.opList t PZ (t.T - 1))[kx]? = some x
        ∧ (opTable H b)[ky]? = some y
        ∧ CompressionCollisionAt
            (((Specie.Machines.OpDigest.opList t PZ (t.T - 1)).take kx).foldl PZ ZERO) x
            (((opTable H b).take ky).foldl PZ ZERO) y)
      ∨ (∃ k w, k < (Specie.Machines.OpDigest.opList t PZ (t.T - 1)).length
          ∧ (Specie.Machines.OpDigest.opList t PZ (t.T - 1))[k]? = some w
          ∧ ZeroPreimageAt (((Specie.Machines.OpDigest.opList t PZ (t.T - 1)).take k).foldl PZ ZERO) w)
      ∨ (∃ k w, k < (opTable H b).length
          ∧ (opTable H b)[k]? = some w
          ∧ ZeroPreimageAt (((opTable H b).take k).foldl PZ ZERO) w) := by
  subst hPZ
  exact field_events_of_folds _ _ (opList_canon _) (opTable_canon hP) hc.1 hc.2

end Specie.Block.FoldEvents
