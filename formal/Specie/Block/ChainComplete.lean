import Specie.Block.ClassComplete
import Specie.Machines.ChainInv
import Specie.Block.SelCanonOfValid
import Specie.Block.DecodeGate
import Specie.Machines.MaturedRest
import Specie.Machines.MaturedKnown
import Specie.Block.HeaderRanges
import Specie.Block.PayloadOcc
import Specie.Block.FreeSlot
import Mathlib.Tactic

/-!
Terminal theorem over histories: a block at the tip of a valid history supplies the premises.
The history is a Chained run from an invariant starting state (genesis), and the block extends
it. From that and from pins on the deployed primitive and the decoder, this module derives the
canonicality, matured-slot, ring, signature and leaf premises that the class completeness
theorem otherwise takes by hand.
Still inputs, by name: the primitive's pins and formulas, the decoder identification, the
release-salt pin, the strengthened signature soundness, the genesis pins, the three payload
pins, the fee digest, the room-in-state bound, and the time horizon (height fits 32 bits).
The header range facts and the payload and public-input occupancy premises are derived.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Block.ChainComplete

open Specie.Trace Specie.Lift Specie.AuthModP Specie.Machines.ConstructProbe
open Specie.Machines.WitnessInput Specie.Machines.WitnessCond Specie.Gen.WitnessBool
open Specie.Machines.CompletenessAtBlock Specie.Block.ClassShape Specie.Machines.LockAuth
open Specie.Block.ClassComplete Specie.Protocol

/-- Derives the class-completeness premises for a block extending a valid history. -/
theorem modPremises_of_chain
    {Sig : Type}
    {d : Nat}
    {ringRoot : Specie.RingModel.RingM → Word}
    {bridgeRoot : Specie.Machines.BridgeModel.BridgeM → Word}
    {ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Specie.Protocol.Release → Prop}
    {ctx : Specie.Protocol.Context Sig Specie.RingModel.RingM Specie.Machines.BridgeModel.BridgeM}
    {Q : Specie.Protocol.Params}
    {H : Specie.Protocol.Prim}
    {SigVerify : Word → Word → Sig → Prop}
    {headerId : Specie.Protocol.Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Specie.Protocol.Tx Sig)         × List Specie.Protocol.Release)}
    {PoWValid : Specie.Protocol.Header → Prop}
    {st : Specie.Protocol.State}
    {hdr : Specie.Protocol.Header}
    {body : Specie.Protocol.Body Sig}
    {st' : Specie.Protocol.State}
    {ring' : Specie.RingModel.RingM}
    {bridge' : Specie.Machines.BridgeModel.BridgeM}
    (V : Specie.Protocol.ValidBlock Q H SigVerify headerId decode PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d) ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (F : CapacityFormula H)
    (hmax : Q.MAX_BLOCK_LOAD = 512)
    (hmaxcb : Q.MAXCB ≤ 2)
    (A0 : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat)
    {h0 : Specie.Protocol.Header} {st0 : Specie.Protocol.State} {ring0 : Specie.RingModel.RingM} {br0 : Specie.Machines.BridgeModel.BridgeM}
    {sc0 : Specie.Protocol.SupplyLedger.StateCoins} {coins0 : Specie.Block.BlockComposition.RingCoins} {g0 : List Nat}
    {ring : Specie.RingModel.RingM} {br : Specie.Machines.BridgeModel.BridgeM} {sc : Specie.Protocol.SupplyLedger.StateCoins} {coins : Specie.Block.BlockComposition.RingCoins} {gN : List Nat}
    {bs : List (Specie.Protocol.Header × Specie.Protocol.Body Sig × Nat)} {hN : Specie.Protocol.Header}
    (ch : Specie.Protocol.ChainHistory.Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted h0 st0 ring0 br0 sc0 coins0 g0 hN st ring br sc coins gN bs)
    (I0 : Specie.Machines.ChainInv.HistInv H st0 ring0 coins0)
    (hpar : ctx.parent = hN) (hring : ctx.ring = ring) (hbr : ctx.bridge = br)
    (hgen : Specie.Block.HeaderRanges.BFOk h0)
    (hP1 : Specie.Block.PayloadOcc.PayloadLenFormula H decode)
    (hP2 : Specie.Block.PayloadOcc.LoadFormula H)
    (hP3 : Specie.Block.PayloadOcc.PayloadRootBinds H decode)
    (hgenOcc : Specie.Block.PayloadOcc.ParentOcc H decode h0)
    (hA0 : Specie.Block.PubCanonProof.CW A0.feeDigest)
    (hroom : Specie.Block.FreeSlot.Room st)
    (hinz : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ i ∈ tx.inputs, Specie.Protocol.commit H i.coin ≠ Specie.Machines.LockAuth.ZERO)
    (hdecode : ∃ base, ∀ rv words, decode rv words = Specie.Block.DecodeGate.decodeCheckedWire base rv words)
    (hRSc : ∀ nf, Specie.Machines.SelCanon.CommitRows.WCanon (H.releaseSalt nf))
    (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (hCS : ∀ (ht : Int) (k : Nat), H.coinbaseSalt ht k = Specie.Poseidon2.PZ (fun i => if i.val = 0 then ht else 0) (Specie.Machines.BlockPermLift.indexW k))
    (htree : ∀ s : Specie.Protocol.State, H.treeRoot s = Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 s)
    (hcap : Q.CAPACITY ≤ 2 ^ 30)
    (hamax : Q.A_MAX = 4294967295)
    (hfloor : Q.FLOOR = 21000)
    (hffee : Q.F_FEE = 2)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hhmax : hdr.height ≤ 4294967295)
    (hnetid : 0 ≤ Q.netId ∧ Q.netId ≤ 4294967295)
    (hform : Specie.Block.BlockComposition.ProtocolFormulas H)
    (hregfee : Q.REGISTRATION_FEE = 210000)
    (sw : Sig → Specie.Protocol.SigVerifyInst.SigWitness)
    (hdom : Q.DOM_DIGEST = 1397773400)
    (hfork : Q.forkIdAt hdr.height = 0)
    (hlot : Specie.Protocol.lastOutTag Q = Specie.Machines.LockAuth.lastOutW)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ)
    (hsw : Specie.Block.SelCanonOfValid.SigSound SigVerify sw)
    :
    ∃ C, classOf (capLoad H body) = some C ∧ ∃ wired : Nat → Nat → Specie.Poseidon2.St,
          (ClassCarried C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (Specie.Machines.SigLanes.withSig Q hdr.height H sw body classH (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (Specie.Block.FreeSlot.hfree_of_room F hmax V.capacity hroom j)) classH (Specie.Machines.MaturedRest.matRest H body))) wired) wired →
            (ModPremises (tB (classT C) (classSegs C) classH C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (Specie.Machines.SigLanes.withSig Q hdr.height H sw body classH (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (Specie.Block.FreeSlot.hfree_of_room F hmax V.capacity hroom j)) classH (Specie.Machines.MaturedRest.matRest H body))) wired) wired)
              (classSegs C) classH Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ
              ∧ Specie.Machines.SigPermLiftRaw.SigPermBlocks (tB (classT C) (classSegs C) classH C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (Specie.Machines.SigLanes.withSig Q hdr.height H sw body classH (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (Specie.Block.FreeSlot.hfree_of_room F hmax V.capacity hroom j)) classH (Specie.Machines.MaturedRest.matRest H body))) wired) wired)))
  := by
  obtain ⟨base, hbase⟩ := hdecode
  have hCSc : ∀ (ht : Int) (k : Nat), ∃ a c, H.coinbaseSalt ht k = Specie.Poseidon2.PZ a c := fun ht k => ⟨_, _, hCS ht k⟩
  have I := Specie.Machines.ChainInv.histInv_of_chained d hHP hCSc hamax ⟨base, hbase⟩ ch I0
  have hg := Specie.Block.DecodeGate.gates_of_decodeCheckedWire (base := base) (by rw [← hbase]; exact V.parses)
  have hpop : body.matured.map (·.1) = Specie.RingModel.ringPopM d ring hdr.height := by rw [V.matured_from_ring, hring]
  obtain ⟨hM, hmatC⟩ := Specie.Machines.ChainInv.matured_canon_of_histInv d I hHP hpop
  have BC := Specie.Block.DecodeGate.bodyCanon_of_wire (run := runState H st body.txs) hg rfl hHP hCSc hRSc hamax hfloor
    V.cb_amounts V.cb_salt V.txs hmatC
  have TC := Specie.Block.SelCanonOfValid.txCn_of_valid (run := runState H st body.txs) V.txs hamax hmaxio
  have hu32 := Specie.Block.SelCanonOfValid.hu32_of_valid (run := runState H st body.txs) V.txs hamax
  have hSig := Specie.Block.SelCanonOfValid.sigCn_of_valid (run := runState H st body.txs) hsw V.txs
  have hB : Specie.Machines.DecodeRefinement.BodyRanges body := by
    obtain ⟨ht, hm, hr, hn, hgross⟩ := hg.1
    exact ⟨ht, fun m hmem => hm m.2 (List.mem_map_of_mem hmem), hr, hn, hgross⟩
  have hbN : Specie.Block.HeaderRanges.BFOk hN := Specie.Block.HeaderRanges.bfOk_of_chained hform ch hgen
  have hbP : Specie.Block.HeaderRanges.BFOk ctx.parent := by rw [hpar]; exact hbN
  have hbH := Specie.Block.HeaderRanges.bfOk_step hform V hbP
  have hhpos := Specie.Block.HeaderRanges.height_nonneg_of_valid V
  have hpay := Specie.Block.PayloadOcc.hpay_of_valid V hmaxcb hP1
  have hfree := Specie.Block.FreeSlot.hfree_of_room F hmax V.capacity hroom
  have hpOcc : Specie.Block.PayloadOcc.ParentOcc H decode ctx.parent := by
    rw [hpar]; exact Specie.Block.PayloadOcc.parentOcc_of_chained F hmax hmaxio hP1 hP2 hP3 ch hgenOcc
  have hprR := Specie.Block.PayloadOcc.pubRangeRest_of_occ V F hmax hmaxcb hmaxio hP1 hP2 hpOcc hA0
  have hmat2 : body.matured.length ≤ 2 := by
    have h1 := congrArg List.length hpop
    simp only [List.length_map] at h1
    have h2 := I.ri.len (Specie.RingModel.slotOf d hdr.height)
    unfold Specie.RingModel.ringPopM at h1
    omega
  exact Specie.Block.ClassComplete.modPremises_of_valid (rest0 := Specie.Machines.MaturedRest.matRest H body) F hmax hmaxcb V A0 pl ld sel
    hHP hB hCS (Specie.Machines.MaturedRest.matRest_hmat0 H body hM) hfree htree hcap
    (fun k tx h => hinz k tx (by rw [h]; rfl)) hamax hfloor hffee hmaxio hu32 hhpos hhmax (by have := hbH.1; omega) hbH.2 hbP.1 hmat2 hpay
    (Specie.Block.HeaderRanges.pubRange_of_rest hbP.2 hprR)
    hnetid hform hregfee (Specie.Machines.MaturedRest.matRest_hmatR0 H body hM) sw
    (Specie.Block.SelCanonOfValid.hleaf_of_sigCn hSig) hdom hfork hlot same_txMessage
    (by rw [hring]; exact Specie.Machines.ChainInv.hring_known_of_histInv d I)
    (fun o m s h => (hsw o m s h).1) BC TC hSig I.sc (Specie.Machines.MaturedRest.matRest_cn H body hHP hM)

end Specie.Block.ChainComplete
