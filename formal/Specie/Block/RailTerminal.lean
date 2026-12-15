import Specie.Block.Assembly

/-!
What the block's record wrappers leave untouched in the rail cells.
The block-level selector data overrides the op predicates, the path bit on state-op rows and the
INO cells of the two commit rows, and nothing else of the rail cells. A record whose SIB, fold-row
INO and non-state BIT cells are the rail's own therefore keeps them after the wrappers, so the rail
record property holds of the block selector data built from it. Also small root and slot lemmas.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.RailTerminal

open Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.CompletenessAtBlock Specie.Machines.LockAuth

variable {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) (h pl ld sel : Nat)

/-- On fold rows the block INO cells are the underlying record's. -/
theorem inoOf_fold (rest : Nat → Nat → Int) (r l : Nat) (hr : 2 ≤ r % h) : inoOf H b h rest r l = rest r l := by
  unfold inoOf
  have h0 : r % h ≠ 0 := by omega
  have h1 : r % h ≠ 1 := by omega
  split <;> simp_all

theorem selB_dSIB (rest : SelData) (r l : Nat) : (selB H b h pl ld sel rest).dSIB r l = rest.dSIB r l := rfl

theorem selB_dINO_fold (rest : SelData) (r l : Nat) (hr : 2 ≤ r % h) : (selB H b h pl ld sel rest).dINO r l = rest.dINO r l :=
  inoOf_fold H b h rest.dINO r l hr

/-- Rows without a block slot keep the underlying record's path bit. -/
theorem selB_pBIT_other (rest : SelData) (r : Nat) (hn : hasBlockSlot (segSpecsOf H b) h r = false) :
    (selB H b h pl ld sel rest).pBIT r = rest.pBIT r := by
  show (if hasBlockSlot (segSpecsOf H b) h r then slotBit (segSpecsOf H b) h r else rest.pBIT r) = _
  rw [hn]; rfl

open Specie.Gen.PubOfBlock (lb) in
/-- The block's public state-root lanes are the parent header's state root. -/
theorem pubB_root (parent hdr : Specie.Protocol.Header) (A : Specie.Gen.PubOfBlock.PubAux) (l : Nat) (hl : l < 12) :
    pubB H parent hdr b A l = lb parent.stateRoot l := by
  show Specie.Gen.PubOfBlock.pubOf (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) l = _
  unfold Specie.Gen.PubOfBlock.pubOf
  simp [hl, Specie.Gen.PubOfBlock.pubValsOf]

/-- The live state before segment 0 is the parent state. -/
theorem live_zero (st : Specie.Protocol.State) : Specie.Machines.WitnessFold.liveBefore H b st 0 = st := by
  simp [Specie.Machines.WitnessFold.liveBefore]

/-- If every state-op slot and every free slot is below D, so is every segment slot. -/
theorem slotOf_lt (fs : Nat → Nat) (D : Nat)
    (hs : ∀ a ∈ Specie.Protocol.ExecLink.opSpecs H b, Specie.Machines.LiveSlots.IsStateOp a → a.slot < D) (hf : ∀ j, fs j < D) (j : Nat) :
    Specie.Machines.LiveSlots.slotOf H b fs j < D := by
  unfold Specie.Machines.LiveSlots.slotOf
  cases ha : (segSpecsOf H b)[j]? with
  | none => exact hf j
  | some a =>
    simp only []
    by_cases hc : Specie.Machines.LiveSlots.IsStateOp a ∧ b.coinbase.length ≤ j
    · rw [if_pos hc]
      have hmem : a ∈ Specie.Protocol.ExecLink.opSpecs H b :=
        List.mem_of_getElem? (by rw [← Specie.Machines.LiveSlots.seg_op_index H b j hc.2]; exact ha)
      exact hs a hmem hc.1
    · rw [if_neg hc]; exact hf j

end Specie.Block.RailTerminal
