import Specie.Machines.CompletenessAtBlock
import Specie.Block.LaneTxmsg
import Specie.Machines.SigLanes
import Specie.Machines.EnvOf

/-!
Run data of the constructed trace for the lane transaction-message check.
Reads off the block's segment list and record the data that `LaneTxmsg.TxRunData` asks for:
which segments are delete segments, each segment's transaction index, and that every delete
row's message lanes hold the message of its transaction.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace Specie.Block.LaneRun

open Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.CompletenessAtBlock

/-- Whether segment q of the list is a delete segment (op code 0). -/
def isDelOf (ss : List Specie.Protocol.ExecLink.OpSpec) (q : Nat) : Bool := decide ((ss[q]?.map (·.op)) = some 0)
/-- The transaction index of segment q, or 0 when q is out of range. -/
def txiOfSeg (ss : List Specie.Protocol.ExecLink.OpSpec) (q : Nat) : Nat := (ss[q]?.map (·.txi)).getD 0

/-- Builds the `TxRunData` of the block's trace from its segment list and placement record. -/
def txRunData {Sig : Type} (Q : Specie.Protocol.Params) (height : Int) (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig)
    (segs h n pl ld sel : Nat) (rest : SelData) (W : Nat → Nat → Specie.Poseidon2.St)
    (hh : 2 ≤ h) (hseg : (segSpecsOf H b).length ≤ segs)
    (hop : opPreds (otOf (segSpecsOf H b) h) (selB H b h pl ld sel rest))
    (ps : PlaceRec (segSpecsOf H b) h (selB H b h pl ld sel rest))
    (hmsg : (selB H b h pl ld sel rest).dMSG = Specie.Machines.SigLanes.msgLaneTx Q height H b (segSpecsOf H b) h) :
    Specie.Block.LaneTxmsg.TxRunData h segs (frB H b h pl ld sel rest W) (Specie.Machines.LayoutJoint.ppAll segs h n) where
  hh := hh
  isDel := isDelOf (segSpecsOf H b)
  txi := txiOfSeg (segSpecsOf H b)
  hp0 := fun r => Specie.Machines.EnvOf.pp_0 segs h n r
  hp3 := fun r => Specie.Machines.EnvOf.pp_3 segs h n r
  hD := fun r => by
    show (if (selB H b h pl ld sel rest).pDEL r = true then (1 : Int) else 0) = _
    rw [hop.1]
    rfl
  hseg := fun q hq => by
    unfold isDelOf at hq
    simp only [decide_eq_true_eq] at hq
    cases hs : (segSpecsOf H b)[q]? with
    | none => simp [hs] at hq
    | some a =>
      have := (List.getElem?_eq_some_iff.mp hs).1
      omega
  hrun := fun q hq hp => by
    unfold isDelOf at hq hp
    simp only [decide_eq_true_eq] at hq hp
    cases ha : (segSpecsOf H b)[q]? with
    | none => simp [ha] at hp
    | some a =>
      cases hb : (segSpecsOf H b)[q + 1]? with
      | none => simp [hb] at hq
      | some bb =>
        obtain ⟨ver, hadj, -⟩ := ps.seg
        have hgr := hadj q a bb ha hb
        have ha0 : a.op = 0 := by simpa [ha] using hp
        have := (hgr.2.2.1 ha0).1
        simp [txiOfSeg, ha, hb, this]
  hm := fun k hk q q' hq hq' e => by
    have f : ∀ x, isDelOf (segSpecsOf H b) x = true → frB H b h pl ld sel rest W (x * h) (1520 + k)
        = Specie.Gen.PubOfBlock.lb (Specie.Machines.SigLanes.txMsgOf Q height H b (txiOfSeg (segSpecsOf H b) x)) k := by
      intro x hx
      have e : frB H b h pl ld sel rest W (x * h) (1520 + k) = (selB H b h pl ld sel rest).dMSG (x * h) k := by
        interval_cases k <;> rfl
      rw [e, hmsg]
      unfold Specie.Machines.SigLanes.msgLaneTx
      have hm0 : (x * h) % h = 0 := Nat.mul_mod_left _ _
      have hd : x * h / h = x := Nat.mul_div_cancel _ (by omega)
      unfold isDelOf at hx
      simp only [decide_eq_true_eq] at hx
      simp [hm0, hd, hx, txiOfSeg]
    rw [f q hq, f q' hq', e]

end Specie.Block.LaneRun
