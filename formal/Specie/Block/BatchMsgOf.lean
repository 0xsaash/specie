import Specie.Block.Assembly
import Specie.Block.WeldsMsgSplit
import Specie.Block.BatchPermOf
import Specie.Block.BatchMsg

/-!
The BatchMsg welds at the block's record.

Proves `BatchMsgWeldsStmt` for the constructed block trace: the message-lane welds that tie the
batch signature's message to the block's own data. The proof takes the honest wiring of the two
batch perms (sponge and message-set), the authorization hypothesis `hsw` (as `hauth`) and the
record's signature lanes.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.BatchMsgOf

open Specie.Machines.CompletenessAtBlock Specie.Machines.WitnessSel Specie.Protocol Specie.Machines.SigLanes Specie.Protocol.SigVerifyInst

theorem sigsOf_length {Sig : Type} (sw : Sig → SigWitness) (b : Body Sig) : (sigsOf sw b).length = totalInputs b := by
  unfold sigsOf totalInputs
  simp [List.length_flatMap, Function.comp_def]

theorem stmt_of_free (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hW : ∀ k, k < 12 → ∀ r, pp r 54 = 1 → fr r 8005 * fr r (7766 + k) + (1 - fr r 8005) * Specie.Machines.ColBuilder.col (7563 + k) fr pp pub r = pub (78 + k)) :
    Specie.Machines.PubWeldSat.BatchMsgWeldsStmt (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) := by
  intro k hk r hr
  have e1 : Specie.Machines.ColBuilder.col (7766 + k) fr pp pub r = fr r (7766 + k) := by interval_cases k <;> rfl
  have e2 : Specie.Machines.ColBuilder.col 8005 fr pp pub r = fr r 8005 := rfl
  have hr' : pp r 54 = 1 := hr
  show Specie.Machines.ColBuilder.col 8005 fr pp pub r * Specie.Machines.ColBuilder.col (7766 + k) fr pp pub r
      + (1 - Specie.Machines.ColBuilder.col 8005 fr pp pub r) * Specie.Machines.ColBuilder.col (7563 + k) fr pp pub r = pub (78 + k)
  rw [e1, e2]
  exact hW k hk r hr'

theorem msg_stmt_of_block {Sig : Type} (H : Prim) (parent hdr : Header) (b : Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (T segs h n pl ld sel : Nat) (rest : Specie.Gen.WitnessBool.SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (Q : Params) (height : Int) (sw : Sig → SigWitness) (hh : 0 < h)
    (hW7348 : ∀ r, wired 7348 r = Specie.Machines.PermWired.wired_7348
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hW7575 : ∀ r, wired 7575 r = Specie.Machines.PermWired.wired_7575
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hn : 1 ≤ n) (hK : (sigsOf sw b).length ≤ n)
    (hD0 : rest.pMB_D0 = mbD0 (sigsOf sw b)) (hD1 : rest.pMB_D1 = mbD1 (sigsOf sw b)) (hIR : rest.pMB_IS_REAL = isReal (sigsOf sw b))
    (hauth : ∀ tx ∈ b.txs, ∀ i ∈ tx.inputs, VerifyReconstructed Specie.Poseidon2.PZ i.coin.owner (message Q height H tx) (sw i.sig))
    (hAm : A.msgDigest = ((Specie.Block.MsgWeld.msgLeaves (selB H b h pl ld sel rest).dMSG (segSpecsOf H b) h).foldl Specie.Poseidon2.PZ Specie.Machines.LockAuth.ZERO))
    (hmsg : rest.dMSG = msgLaneTx Q height H b (segSpecsOf H b) h) :
    Specie.Machines.PubWeldSat.BatchMsgWeldsStmt (tB T segs h n H parent hdr b A pl ld sel rest wired) := by
  intro k hk r hr
  have hmsp := fun r (_ : r < n * 256) => Specie.Block.BatchPermOf.msp_faith (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A)
    (wired 7348) (Specie.Machines.WitnessOf.frOf_carries (Specie.Gen.WitnessBool.witOf (selB H b h pl ld sel rest)) wired 7348 (by decide)) hW7348 r
  have hmsdP := fun r (_ : r < n * 256) => Specie.Block.BatchPermOf.msdp_faith (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A)
    (wired 7575) (Specie.Machines.WitnessOf.frOf_carries (Specie.Gen.WitnessBool.witOf (selB H b h pl ld sel rest)) wired 7575 (by decide)) hW7575 r
  have hpub : ∀ k (hk : k < 12), pubB H parent hdr b A (78 + k) = Specie.Gen.PubOfBlock.lb
      ((b.txs.flatMap (fun tx => tx.inputs.map (fun _ => message Q height H tx))).foldl Specie.Poseidon2.PZ Specie.Machines.LockAuth.ZERO) k := by
    intro k hk
    show Specie.Gen.PubOfBlock.pubOf (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) (78 + k) = _
    rw [show k = (⟨k, hk⟩ : Fin 12).val from rfl, Specie.Block.Assembly.pub_msg_lane]
    show Specie.Gen.PubOfBlock.lb A.msgDigest _ = _
    rw [hAm]
    have : (selB H b h pl ld sel rest).dMSG = msgLaneTx Q height H b (segSpecsOf H b) h := hmsg
    rw [this, Specie.Block.BatchMsg.BlockLeaves.leaves_block Q height H b h hh]
  exact stmt_of_free T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A)
    (fun k hk r hr => Specie.Block.BatchMsg.Welds.batch_msg_weld (segs := segs) (h := h) (n := n) (s := selB H b h pl ld sel rest) (wired := wired) (pub := pubB H parent hdr b A)
      Q height H b sw hn hK hD0 hD1 hIR hmsp hmsdP hauth hpub k hk r hr) k hk r hr

end Specie.Block.BatchMsgOf
