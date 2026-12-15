import Specie.Block.Assembly
import Specie.Block.WeldsMsgSplit
import Specie.Block.BatchSig
import Specie.Block.BatchMsgOf

/-!
The Sig welds at the block's record.

Proves `SigWeldsStmt` for the constructed block trace: the signature-owner welds that tie each
verified batch signature's XMSS root to the owner of the coin it spends. The proof takes the
honest wiring of the eight batch perms, the record's signature lanes (`withSig`) and the
authorization hypothesis `hsw` (as `hauth`).
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.BatchSigOf

open Specie.Machines.CompletenessAtBlock Specie.Machines.WitnessSel Specie.Protocol Specie.Machines.SigLanes Specie.Protocol.SigVerifyInst Specie.Machines.PermWired Specie.Block.BatchSig.ChainSteps Specie.Block.BatchSig.RootAndWelds

theorem stmt_of_free (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hW : ∀ k, k < 12 → ∀ r, pp r 62 = 1 → fr r 8005 * fr r (8694 + k) + (1 - fr r 8005) * Specie.Machines.ColBuilder.col (8491 + k) fr pp pub r = pub (54 + k)) :
    Specie.Machines.PubWeldSat.SigWeldsStmt (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) := by
  intro k hk r hr
  have e1 : Specie.Machines.ColBuilder.col (8694 + k) fr pp pub r = fr r (8694 + k) := by interval_cases k <;> rfl
  have e2 : Specie.Machines.ColBuilder.col 8005 fr pp pub r = fr r 8005 := rfl
  have hr' : pp r 62 = 1 := hr
  show Specie.Machines.ColBuilder.col 8005 fr pp pub r * Specie.Machines.ColBuilder.col (8694 + k) fr pp pub r
      + (1 - Specie.Machines.ColBuilder.col 8005 fr pp pub r) * Specie.Machines.ColBuilder.col (8491 + k) fr pp pub r = pub (54 + k)
  rw [e1, e2]
  exact hW k hk r hr'

theorem sig_stmt_of_block {Sig : Type} (H : Prim) (parent hdr : Header) (b : Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (T segs h n pl ld sel : Nat) (rest : Specie.Gen.WitnessBool.SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (Q : Params) (height : Int) (sw : Sig → SigWitness)
    (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (hW6215 : ∀ r, wired 6215 r = wired_6215 (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r') (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hW6430 : ∀ r, wired 6430 r = wired_6430 (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r') (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hW6645 : ∀ r, wired 6645 r = wired_6645 (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r') (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hW6891 : ∀ r, wired 6891 r = wired_6891 (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r') (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hW7790 : ∀ r, wired 7790 r = wired_7790 (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r') (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hW8061 : ∀ r, wired 8061 r = wired_8061 (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r') (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hW8276 : ∀ r, wired 8276 r = wired_8276 (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r') (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hW8503 : ∀ r, wired 8503 r = wired_8503 (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r') (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hn : 1 ≤ n) (hK : (sigsOf sw b).length ≤ n)
    (hD0 : rest.pMB_D0 = mbD0 (sigsOf sw b)) (hD1 : rest.pMB_D1 = mbD1 (sigsOf sw b)) (hIR : rest.pMB_IS_REAL = isReal (sigsOf sw b))
    (hA0 : rest.dMB_A0 = mbA0 (sigsOf sw b)) (hKPW : rest.dMB_KPW = mbKPW (sigsOf sw b))
    (hSib : rest.dXM_SIB = xmSib (sigsOf sw b)) (hBit : rest.pXM_BIT = xmBit (sigsOf sw b)) (hPidx : rest.dXM_PIDX = xmPidx (sigsOf sw b)) (hKpx : rest.dXM_KPX = xmKpx (sigsOf sw b))
    (hauth : ∀ tx ∈ b.txs, ∀ i ∈ tx.inputs, VerifyReconstructed Specie.Poseidon2.PZ i.coin.owner (message Q height H tx) (sw i.sig)) :
    Specie.Machines.PubWeldSat.SigWeldsStmt (tB T segs h n H parent hdr b A pl ld sel rest wired) := by
  have car := fun base (hb : base ∈ Specie.Machines.WitnessPerm.permBases) => Specie.Machines.WitnessOf.frOf_carries (Specie.Gen.WitnessBool.witOf (selB H b h pl ld sel rest)) wired base hb
  have F : BatchFaith (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) (n * 256) :=
    { c1 := fun r _ => chain1_faith _ _ _ (wired 6215) (car 6215 (by decide)) hW6215 r
      c2 := fun r _ => chain2_faith _ _ _ (wired 6430) (car 6430 (by decide)) hW6430 r
      c3 := fun r _ => chain3_faith _ _ _ (wired 6645) (car 6645 (by decide)) hW6645 r
      en := fun r _ => ends_faith _ _ _ (wired 6891) (car 6891 (by decide)) hW6891 r
      pk := fun r _ => pk_faith _ _ _ (wired 7790) (car 7790 (by decide)) hW7790 r
      ip := fun r _ => ipm_faith _ _ _ (wired 8061) (car 8061 (by decide)) hW8061 r
      op := fun r _ => opm_faith _ _ _ (wired 8276) (car 8276 (by decide)) hW8276 r
      rs := fun r _ => rsdp_faith _ _ _ (wired 8503) (car 8503 (by decide)) hW8503 r }
  have hpub : ∀ k (hk : k < 12), pubB H parent hdr b A (54 + k) = Specie.Gen.PubOfBlock.lb ((Specie.Gen.PubOfBlock.deleteOwners b).foldl Specie.Poseidon2.PZ Specie.Machines.LockAuth.ZERO) k := by
    intro k hk
    show Specie.Gen.PubOfBlock.pubOf (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) (54 + k) = _
    rw [show k = (⟨k, hk⟩ : Fin 12).val from rfl, Specie.Block.Assembly.pub_own_lane]
    show Specie.Gen.PubOfBlock.lb ((Specie.Gen.PubOfBlock.deleteOwners b).foldl H.P Specie.Machines.LockAuth.ZERO) _ = _
    have : H.P = Specie.Poseidon2.PZ := funext fun x => funext fun y => hHP x y
    rw [this]
  exact stmt_of_free T (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A)
    (fun k hk r hr => sig_weld (segs := segs) (h := h) (n := n) (s := selB H b h pl ld sel rest) (wired := wired) (pub := pubB H parent hdr b A)
      Q height H b sw hn hK hD0 hD1 hIR hA0 hKPW hSib hBit hPidx hKpx F hauth hpub k hk r hr)

end Specie.Block.BatchSigOf
