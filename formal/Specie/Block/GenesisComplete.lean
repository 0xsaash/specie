import Specie.Block.RoomHistory
import Specie.Block.ChainComplete

/-!
History completeness from an empty genesis. A valid chain from genesis keeps a free state slot
available through the mainnet occupancy horizon, which lets the completeness construction supply
model premises for every block of the chain, including a free slot at each prefix of the actual
block operations.
-/

namespace Specie.Block.RoomHistory

open Specie.Protocol Specie.Protocol.SupplyLedger Specie.Protocol.ChainHistory
open Specie.Machines.BridgeModel Specie.Block.BlockComposition Specie.Block.HeaderRanges

-- The lock rule applies the floor to every change output, including a single output,
-- and independently to each lock in a bridge suffix.
private theorem locks_of_chain {Q : Params} {H : Prim} (floor : Q.FLOOR = 21000) {bs : List (Header × Body Sig × Nat)}
    (ch : Chained d Q H sv hid dec pow rr br ra g₁ st₁ ring₁ br₁ sc₁ coins₁ is₁
      tip₁ st₂ ring₂ br₂ sc₂ coins₂ os₂ bs) :
    ∀ b ∈ bs, ∀ tx ∈ b.2.1.txs, LockChangeFloor tx := by
  induction ch with
  | nil => simp
  | step hpar hr hb V cb inz relnz sa work tail ih =>
    intro b mem tx ht
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ht
      intro a op mc kind out ho
      exact floor ▸ (V.txs k tx hk).floor (Or.inr (by simp [kind, Kind.version])) out ho
    · exact ih b later tx ht

/-- A valid chain from genesis within the height horizon leaves a free state slot. -/
theorem room_of_valid_chain {Q : Params} {H : Prim} {bs : List (Header × Body Sig × Nat)}
    (chain : Chained d Q H sv hid dec pow rr br ra g emptyState genesisRing genesisBridge
      genesisLedger genesisCoins zeroGroups tip st ring bridge sc coins os bs)
    (F : ProtocolFormulas H) (capF : ClassShape.CapacityFormula H) (floor : Q.FLOOR = 21000)
    (reg : 0 ≤ Q.REGISTRATION_FEE) (maxLoad : Q.MAX_BLOCK_LOAD = 512) (cap : Q.CAPACITY = 1073741824)
    (genesis : g.height = 0) (genFee : BFOk g) (height : tip.height ≤ 16777214) : FreeSlot.Room st := by
  apply room_of_chain chain F capF floor reg maxLoad cap genesis genFee height
  exact locks_of_chain floor chain

end Specie.Block.RoomHistory

namespace Specie.Block.ChainComplete

open Specie.Trace Specie.Lift Specie.AuthModP Specie.Machines.ConstructProbe
open Specie.Protocol Specie.Protocol.SupplyLedger Specie.Protocol.ChainHistory
open Specie.Machines.BridgeModel Specie.Machines.LockAuth Specie.Block.BlockComposition
open Specie.Block.ClassShape Specie.Block.ClassComplete Specie.Machines.CompletenessAtBlock
open Specie.Machines.WitnessInput Specie.Machines.WitnessCond Specie.Gen.WitnessBool

/-- History completeness from empty genesis through the mainnet occupancy horizon. -/
theorem modPremises_from_genesis
    {body : Body Sig} {ctx : Context Sig Specie.RingModel.RingM BridgeM}
    (V : Specie.Protocol.ValidBlock Q H SigVerify headerId decode PoWValid (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d) ringRoot (Specie.Machines.BridgeModel.BridgeStepM Q H) bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (F : CapacityFormula H)
    (hmax : Q.MAX_BLOCK_LOAD = 512)
    (hmaxcb : Q.MAXCB ≤ 2)
    (A0 : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat)
    {h0 : Header}
    {ring : Specie.RingModel.RingM} {br : Specie.Machines.BridgeModel.BridgeM} {sc : Specie.Protocol.SupplyLedger.StateCoins} {coins : Specie.Block.BlockComposition.RingCoins} {gN : List Nat}
    {bs : List (Specie.Protocol.Header × Specie.Protocol.Body Sig × Nat)} {hN : Specie.Protocol.Header}
    (ch : Specie.Protocol.ChainHistory.Chained d Q H SigVerify headerId decode PoWValid ringRoot bridgeRoot ReleaseAccepted h0 emptyState genesisRing genesisBridge genesisLedger genesisCoins zeroGroups hN st ring br sc coins gN bs)
    (genesis : h0.height = 0) (horizon : hN.height ≤ 16777214)
    (hpar : ctx.parent = hN) (hring : ctx.ring = ring) (hbr : ctx.bridge = br)
    (hgen : Specie.Block.HeaderRanges.BFOk h0)
    (hP1 : Specie.Block.PayloadOcc.PayloadLenFormula H decode)
    (hP2 : Specie.Block.PayloadOcc.LoadFormula H)
    (hP3 : Specie.Block.PayloadOcc.PayloadRootBinds H decode)
    (hgenOcc : Specie.Block.PayloadOcc.ParentOcc H decode h0)
    (hA0 : Specie.Block.PubCanonProof.CW A0.feeDigest)
    (hinz : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ i ∈ tx.inputs, Specie.Protocol.commit H i.coin ≠ Specie.Machines.LockAuth.ZERO)
    (hdecode : ∃ base, ∀ rv words, decode rv words = Specie.Block.DecodeGate.decodeCheckedWire base rv words)
    (hRSc : ∀ nf, Specie.Machines.SelCanon.CommitRows.WCanon (H.releaseSalt nf))
    (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (hCS : ∀ (ht : Int) (k : Nat), H.coinbaseSalt ht k = Specie.Poseidon2.PZ (fun i => if i.val = 0 then ht else 0) (Specie.Machines.BlockPermLift.indexW k))
    (htree : ∀ s : Specie.Protocol.State, H.treeRoot s = Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 s)
    (hcap : Q.CAPACITY = 1073741824)
    (hamax : Q.A_MAX = 4294967295)
    (hfloor : Q.FLOOR = 21000)
    (hffee : Q.F_FEE = 2)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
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
    ∃ freeSlot : Nat → Nat,
      (∀ j, freeSlot j < 2^30 ∧ Specie.Machines.WitnessFold.liveBefore H body st j (freeSlot j) = ZERO) ∧
      ∃ C, classOf (capLoad H body) = some C ∧ ∃ wired : Nat → Nat → Specie.Poseidon2.St,
        let aux := auxOf Q hdr.height H body ctx.parentBody A0
        let mat := Specie.Machines.MaturedRest.matRest H body
        let rail := Specie.Machines.RailRecord.railRest H body st freeSlot classH mat
        let sig := Specie.Machines.SigLanes.withSig Q hdr.height H sw body classH rail
        let rest := restInv C H ctx.parent hdr body aux pl ld sel sig wired
        let trace := tB (classT C) (classSegs C) classH C H ctx.parent hdr body aux pl ld sel rest wired
        ClassCarried C H ctx.parent hdr body aux pl ld sel rest wired →
          ModPremises trace (classSegs C) classH Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ ∧
          Specie.Machines.SigPermLiftRaw.SigPermBlocks trace := by
  have room := RoomHistory.room_of_valid_chain ch hform F hfloor (by omega)
    hmax hcap genesis hgen horizon
  have free := FreeSlot.hfree_of_room F hmax V.capacity room
  refine ⟨fun j => Classical.choose (free j), fun j => Classical.choose_spec (free j), ?_⟩
  have hhmax : hdr.height ≤ 4294967295 := by
    have := V.height
    rw [hpar] at this
    omega
  exact modPremises_of_chain V F hmax hmaxcb A0 pl ld sel ch (Specie.Machines.ChainInv.histInv_genesis H)
    hpar hring hbr hgen hP1 hP2 hP3 hgenOcc hA0 room hinz hdecode hRSc hHP hCS htree hcap.le
    hamax hfloor hffee hmaxio hhmax hnetid hform hregfee sw hdom hfork hlot same_txMessage hsw

end Specie.Block.ChainComplete
