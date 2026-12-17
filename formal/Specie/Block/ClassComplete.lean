import Specie.Block.ReleasePricingAtBlock
import Specie.Machines.ReleaseCanonAtBlock
import Specie.Block.Assembly
import Specie.Block.FeeSem
import Specie.Block.AuthPathHold
import Specie.Block.ConsSem
import Specie.Block.AcbSem
import Specie.Block.RailTerminal
import Specie.Machines.CompletenessAtBlock
import Specie.Machines.ReleaseFeeAtBlock
import Specie.Block.BridgeSuffixRows
import Specie.Block.ClassShape
import Specie.Gen.PermWindowsOf
import Specie.Machines.SigLanes
import Specie.Block.AuthPathIdx
import Specie.Block.LaneOff
import Specie.Block.LaneXOf
import Specie.Block.LaneRun
import Specie.Block.BaseFeeAlg
import Specie.Block.BaseFeeRows
import Specie.Block.DerivRestAll
import Specie.Block.MatRestAll
import Specie.Block.PayloadAll
import Specie.Block.WeldsAll
import Specie.Block.PubCanonAll
import Specie.Block.LaneOpenOf
import Specie.Block.LaneMsgOf
import Specie.Machines.MaturedKnown
import Specie.Block.BatchMsgOf
import Specie.Block.BatchSigOf
import Specie.Machines.RestInv
import Specie.Machines.SelCanon
import Specie.Block.CanonMainOf

/-!
The terminal completeness statement, indexed by the block's capacity class.

`modPremises_at_class` states `ModPremises` at the shape the capacity class C fixes (see
`ClassShape`): trace height 256 C, 8 C - 1 segments, segment height 32 and C signature groups.
The shape and link conditions are derived rather than assumed.

`ClassCarried` lists the conditions the statement still assumes about the block's own trace.
`modPremises_of_valid` (form B) takes a valid block, obtains its class from the capacity rule
through `ClassShape.place`, and concludes `ModPremises` from the carried conditions at that class.
The module is maintained by hand.
-/

set_option maxRecDepth 100000

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Block.ClassComplete

open Specie.Trace Specie.Lift Specie.AuthModP Specie.Machines.ConstructProbe
open Specie.Machines.WitnessInput Specie.Machines.WitnessCond Specie.Gen.WitnessBool
open Specie.Machines.CompletenessAtBlock Specie.Block.ClassShape Specie.Machines.LockAuth

private theorem feeRangeResiduals {t : Trace}
    (all : SatAllModP t Specie.Machines.ReleaseFeeRanges.rangeGates) :
    SatAllModP t Specie.Machines.GateLedger.residual_release_fee_range_gates := by
  intro g hg
  apply all g
  simp only [Specie.Machines.ReleaseFeeRanges.rangeGates,
    Specie.Machines.GateLedger.residual_release_fee_range_gates,
    List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
  tauto

private theorem suffixResiduals {t : Trace}
    (all : SatAllModP t Specie.Machines.BridgeSuffix.gates) :
    SatAllModP t Specie.Machines.GateLedger.residual_bridge_suffix_gates := by
  intro g hg
  apply all g
  simp only [Specie.Machines.BridgeSuffix.gates, Specie.Machines.GateLedger.residual_bridge_suffix_gates,
    List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
  tauto

/-- The residual bundle is vacuous: every residual gate list is empty, so it holds of any trace. -/
theorem resC_trivial (t : Specie.Trace.Trace) : Specie.Machines.GateLedger.ResidualsC t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg; simp [Specie.Machines.GateLedger.residual_salt_gates] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_salt1_gates] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_rightb_gates] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_placement_gates] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_carry_bools] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_fee_deriv_gates_C] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_tx_sums_gates] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_merkle_rails_gates] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_grouping_gates] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_auth_path_gates_C] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_sig_gates] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_slf_host] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_change_word] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_w0_mux] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_slo_seg] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_tx_version] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_op_selectors] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_padding_tail] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_anydel] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_lock_content] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_dig_fold] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_state_rail_C] at hg
  · intro g hg; simp [Specie.Machines.GateLedger.residual_rail_seeds] at hg

/-- Range facts about the parent header, parent body and aux data that the public inputs need. -/
structure PubRangePremises {Sig : Type} (H : Specie.Protocol.Prim) (parent : Specie.Protocol.Header) (pb b : Specie.Protocol.Body Sig)
    (A0 : Specie.Gen.PubOfBlock.PubAux) : Prop where
  parent_bf : parent.baseFee ≤ 4294967295
  parent_pl : H.payloadLen pb.words < 2130706433
  parent_ld : H.blockLoad pb.coinbase.length (Specie.Protocol.totalInputs pb) (Specie.Protocol.totalOutputs pb)
    (Specie.Protocol.countKind pb 2) (Specie.Protocol.countKind pb 3) pb.releases.length < 2130706433
  own_ld : H.blockLoad b.coinbase.length (Specie.Protocol.totalInputs b) (Specie.Protocol.totalOutputs b)
    (Specie.Protocol.countKind b 2) (Specie.Protocol.countKind b 3) b.releases.length < 2130706433
  aux_fee : Specie.Block.PubCanonProof.CW A0.feeDigest

/-- The conditions on the block's own trace that the terminal statement still carries at class C. -/
structure ClassCarried {Sig : Type} (C : Nat) (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header)
    (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St) : Prop where


/-- `ModPremises` at the class the capacity placing names. -/
theorem modPremises_at_class {Sig : Type} (C : Nat) (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header)
    (b : Specie.Protocol.Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St)
    (F : CapacityFormula H) (hcl : classOf (capLoad H b) = some C)
    (DP : Specie.Block.Assembly.DigestPremises H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hcb2 : b.coinbase.length ≤ 2) (K : ClassCarried C H parent hdr b A pl ld sel rest wired)
    (hS : Specie.Machines.CanonFree.SelCanon (selB H b classH pl ld sel rest)) (BC : Specie.Machines.SelCanon.CommitRows.BodyCanon H b)
    (hinv : ∀ r, frB H b classH pl ld sel rest wired r 5421 = Specie.Machines.LaneInv.mwinvOf (Specie.Machines.LaneInv.Sbits
      (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r))
    (hRD : Specie.Block.LaneTxmsg.TxRunData classH (classSegs C) (frB H b classH pl ld sel rest wired)
      (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C))
    (hap : SatModP (tB (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired)
      Specie.Extracted.AuthPath.ogc1)
    (hah : Specie.Lift.SatAllModP (tB (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired)
      [Specie.Extracted.AuthPath.ogc26, Specie.Extracted.AuthPath.ogc39, Specie.Extracted.AuthPath.ogc40,
       Specie.Extracted.AuthPath.ogc41, Specie.Extracted.AuthPath.ogc42, Specie.Extracted.AuthPath.ogc43])
    (hbm : Specie.Lift.SatAllModP (tB (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired) [Specie.Extracted.BatchMsg.ogc48])
    (hperm : Specie.Machines.ExpandLiftRaw.ExpandPermBlock (tB (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired)
      ∧ Specie.Machines.BlockPermLift.RailPermBlocks (tB (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired)
      ∧ Specie.Machines.BlockPermLift.BlockPermBlocks (tB (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired)
      ∧ Specie.Machines.BlockPermLift.BlockPermBlocks2 (tB (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired))
    (st0 : Specie.Protocol.State) (fs : Nat → Nat)
    (RI : Specie.Block.RailGates.RailIn H b (classSegs C) classH C (selB H b classH pl ld sel rest) wired (pubB H parent hdr b A) st0 fs)
    (hcbA : ∀ c ∈ b.coinbase, 0 ≤ c.amount ∧ c.amount ≤ 4294967295)
    (htxA : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (hrelA : ∀ r ∈ b.releases, 0 ≤ (Specie.Protocol.releaseCoin H r).amount ∧ (Specie.Protocol.releaseCoin H r).amount ≤ 4294967295)
    (relBounds : ∀ a ∈ b.releases, 21000 ≤ a.net ∧ a.net ≤ 4294967295)
    (prices : Specie.Block.ReleasePricingAtBlock.Priced b hdr.height)
    (releaseCount : b.releases.length ≤ 32)
    (hmatR : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (Specie.Machines.WitnessSel.segSpecsOf H b)[j]? = some a → a.op = 2 →
      0 ≤ rest.dINO (j * classH) 0 ∧ rest.dINO (j * classH) 0 < 65536 ∧ 0 ≤ rest.dINO (j * classH) 1 ∧ rest.dINO (j * classH) 1 < 65536)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hpos : 0 ≤ hdr.height) (hhmax : hdr.height ≤ 4294967295) (hbf0 : 0 ≤ hdr.baseFee) (hbf1 : hdr.baseFee ≤ 4294967295)
    (hfeeTx : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      hdr.baseFee * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527 < 4294967296)
    (hEm : H.emission hdr.height = 50000000 / 2 ^ (hdr.height / 210000).toNat)
    (hacbE : (b.coinbase.map (fun c => c.amount)).sum
      = H.emission hdr.height + (b.txs.map (fun tx => (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight hdr.height / 10000)).sum
        + (b.releases.map (fun a => a.gross-a.net)).sum)
    (hcons : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      (tx.inputs.map (fun x => x.coin.amount)).sum - (tx.outputs.map (fun x => x.coin.amount)).sum - Specie.Block.ConsRows.tailAmt tx.kind
        = hdr.baseFee * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
          + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527
          + (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight hdr.height / 10000)
    (hfl : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx → (2 ≤ tx.outputs.length ∨ tx.kind.version = 2) → ∀ o ∈ tx.outputs, 21000 ≤ o.coin.amount)
    (hlf : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx → ∀ a o mc, tx.kind = .lock a o mc → Specie.Protocol.MIN_LOCK_AMOUNT ≤ a)
    (hfm : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx → 0 ≤ tx.feeMax ∧ tx.feeMax ≤ 4294967295)
    (hceil : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      hdr.baseFee * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527
        + (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight hdr.height / 10000 ≤ tx.feeMax)
    (hexp : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx → hdr.height ≤ tx.expiry ∧ tx.expiry ≤ 4294967295)
    (hpb : 2 ≤ parent.baseFee) (hpl0 : 0 ≤ A.parentPayloadLen) (hld0 : 0 ≤ A.parentLoad)
    (hbfv : hdr.baseFee = min (max (Specie.Block.BaseFeeAlg.bfE parent.baseFee A.parentPayloadLen A.parentLoad) 2) 4294967295)
    (hmat2 : b.matured.length ≤ 2)
    (hpay : H.payloadLen b.words = 13 + (1 + (if 2 ≤ b.coinbase.length then 1 else 0)) * 56
      + (b.txs.map (fun tx => 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
          + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int))).sum + 152 * (b.releases.length : Int))
    (hfin : ∀ l, l < 12 → Specie.Gen.PubOfBlock.lb hdr.stateRoot l
      = Specie.Gen.PubOfBlock.lb (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ (classH - 2) (Specie.Machines.WitnessFold.liveBefore H b st0 (classSegs C))) l)
    (hpcanon : Specie.Gen.PubOfBlock.PubCanon (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A))
    (Q : Specie.Protocol.Params) (height : Int)
    (hdom : Q.DOM_DIGEST = 1397773400)
    (hnet0 : pubB H parent hdr b A 164 = Specie.Protocol.lo16 Q.netId) (hnet1 : pubB H parent hdr b A 165 = Specie.Protocol.hi16 Q.netId)
    (hfork : Q.forkIdAt height = 0) (hlot : Specie.Protocol.lastOutTag Q = Specie.Machines.LockAuth.lastOutW)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ)
    (hmsg : rest.dMSG = Specie.Machines.SigLanes.msgLaneTx Q height H b (Specie.Machines.WitnessSel.segSpecsOf H b) classH)
    (hmk : ∀ m ∈ b.matured, ∃ c : Specie.Protocol.Coin, Specie.Protocol.commit H c = m.1)
    (sw : Sig → Specie.Protocol.SigVerifyInst.SigWitness)
    (hW7348 : ∀ r, wired 7348 r = Specie.Machines.PermWired.wired_7348
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r)
    (hW7575 : ∀ r, wired 7575 r = Specie.Machines.PermWired.wired_7575
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r)
    (hD0 : rest.pMB_D0 = Specie.Machines.SigLanes.mbD0 (Specie.Machines.SigLanes.sigsOf sw b)) (hD1 : rest.pMB_D1 = Specie.Machines.SigLanes.mbD1 (Specie.Machines.SigLanes.sigsOf sw b))
    (hIR : rest.pMB_IS_REAL = Specie.Machines.SigLanes.isReal (Specie.Machines.SigLanes.sigsOf sw b))
    (hauth : ∀ tx ∈ b.txs, ∀ i ∈ tx.inputs, Specie.Protocol.SigVerifyInst.VerifyReconstructed Specie.Poseidon2.PZ i.coin.owner (Specie.Protocol.message Q height H tx) (sw i.sig))
    (hW6215 : ∀ r, wired 6215 r = Specie.Machines.PermWired.wired_6215
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r)
    (hW6430 : ∀ r, wired 6430 r = Specie.Machines.PermWired.wired_6430
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r)
    (hW6645 : ∀ r, wired 6645 r = Specie.Machines.PermWired.wired_6645
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r)
    (hW6891 : ∀ r, wired 6891 r = Specie.Machines.PermWired.wired_6891
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r)
    (hW7790 : ∀ r, wired 7790 r = Specie.Machines.PermWired.wired_7790
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r)
    (hW8061 : ∀ r, wired 8061 r = Specie.Machines.PermWired.wired_8061
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r)
    (hW8276 : ∀ r, wired 8276 r = Specie.Machines.PermWired.wired_8276
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r)
    (hW8503 : ∀ r, wired 8503 r = Specie.Machines.PermWired.wired_8503
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r)
    (hA0 : rest.dMB_A0 = Specie.Machines.SigLanes.mbA0 (Specie.Machines.SigLanes.sigsOf sw b)) (hKPW : rest.dMB_KPW = Specie.Machines.SigLanes.mbKPW (Specie.Machines.SigLanes.sigsOf sw b))
    (hSib : rest.dXM_SIB = Specie.Machines.SigLanes.xmSib (Specie.Machines.SigLanes.sigsOf sw b)) (hBit : rest.pXM_BIT = Specie.Machines.SigLanes.xmBit (Specie.Machines.SigLanes.sigsOf sw b))
    (hPidx : rest.dXM_PIDX = Specie.Machines.SigLanes.xmPidx (Specie.Machines.SigLanes.sigsOf sw b)) (hKpx : rest.dXM_KPX = Specie.Machines.SigLanes.xmKpx (Specie.Machines.SigLanes.sigsOf sw b)) :
    ModPremises (tB (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired) (classSegs C) classH
      Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ :=
  have hC : C ∈ sigClasses := List.mem_of_find?_eq_some hcl
  have hs := shape_of_class C hC
  have hseg : (Specie.Machines.WitnessSel.segSpecsOf H b).length ≤ classSegs C := by
    have := (place_at H F b hcl).1; unfold classSegs; omega
  have hpl := placeRec_at_block H b classH pl ld sel rest hcb (by unfold classH; omega) htx hbr hcb2
  have hC1024 : C ≤ 1024 := by
    have hC0 : C ∈ sigClasses := List.mem_of_find?_eq_some hcl
    simp only [sigClasses, List.mem_cons, List.not_mem_nil, or_false] at hC0; omega
  have hpubc : ∀ k, 0 ≤ pubB H parent hdr b A k ∧ pubB H parent hdr b A k < 2130706433 := fun i => by
    have := Specie.Gen.PubOfBlock.canon_of _ hpcanon i; simpa [Specie.Machines.LiftCore.P] using this
  have hE := Specie.Block.CanonMainOf.canonEnv_at C H parent hdr b A pl ld sel rest wired hS hcb hC1024 BC hpubc
  have h5025 := Specie.Block.PayloadAll.c5025_range H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg
    (by have := class_pos C hC; unfold classSegs; omega) (by unfold classSegs; omega) hS
    (fun r => by have := (Specie.Block.CanonMain.cm_4827 hE r).1; rwa [Specie.Machines.ColBuilder.col_4827] at this)
    (fun r => by have := (Specie.Block.CanonMain.cm_4828 hE r).1; rwa [Specie.Machines.ColBuilder.col_4828] at this)
  have hfail : ∀ c ∈ Specie.Block.CanonMain.failCols, ∀ r,
      0 ≤ Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r ∧
      Specie.Machines.ColBuilder.col c (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H parent hdr b A) r < 2130706433 := by
    intro c hc r
    change c ∈ 5025 :: [6056,6057,6058,6059,6060,6061] at hc
    rcases List.mem_cons.mp hc with rfl | rel
    · rw [Specie.Machines.ColBuilder.col_5025]; exact h5025 r
    · exact Specie.Machines.ReleaseCanonAtBlock.range H b (classSegs C) classH C
        (selB H b classH pl ld sel rest) wired _ (by decide) hs.1
        (by unfold classSegs; omega) hseg rfl rfl c rel r
  have hgross := Specie.Machines.ReleaseGrossAtBlock.gates H b (Specie.Machines.WitnessSel.segSpecsOf H b)
    (classT C) (classSegs C) classH C pl ld sel rest wired (pubB H parent hdr b A) (by decide) hs.1
  have hfeeGates := Specie.Machines.ReleaseFeeAtBlock.gates H b (Specie.Machines.WitnessSel.segSpecsOf H b)
    (classT C) (classSegs C) classH C pl ld sel rest wired (pubB H parent hdr b A) (by decide) hseg
  have heightPI : pubB H parent hdr b A 118 + 65536*pubB H parent hdr b A 119 = hdr.height := by
    have e := congrFun (Specie.Block.Assembly.hwOf_pubB H parent hdr b A) (⟨0,by decide⟩ : Fin 12)
    simpa [Specie.Machines.CbWeld.hwOf] using e
  have hpricing := Specie.Block.ReleasePricingAtBlock.gates H b (classT C) (classSegs C)
    classH C pl ld sel rest wired (pubB H parent hdr b A) hdr.height hpos heightPI (by decide)
    hs.1 hseg prices
  have hsuffix := Specie.Block.BridgeSuffixRows.gates H b (classT C) (classSegs C)
    classH C pl ld sel rest wired (pubB H parent hdr b A) hbr hpl
  have hcm := Specie.Block.CanonMainOf.canon_main_at C H parent hdr b A pl ld sel rest wired hS hcb hC1024 BC hpubc hfail
  have Cc : Specie.Machines.LiftCore.CanonCells (tB (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired) :=
    ⟨Specie.Machines.MsgLane.koala_prime, hcm, fun i => Specie.Gen.PubOfBlock.canon_of _ hpcanon i⟩
  have hmux := Specie.Block.Assembly.rail_mux_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hs.2.1 st0 fs RI
  have hslast := Specie.Block.Assembly.slastout_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg
  have hopst := Specie.Block.Assembly.op_structure_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg st0 fs RI
  have hbl := Specie.Block.Assembly.block_load_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired
  have hab := Specie.Block.Assembly.acb_bind_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired
  have hamt := Specie.Block.Assembly.amount_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hcbA htxA hrelA hmatR
  have hcap := Specie.Block.Assembly.cap_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hbound hpl.stxew
  have hhead := Specie.Block.Assembly.head_counts_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hpl.stxew
  have hexpg := Specie.Block.Assembly.expiry_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hpos hexp
  have hemis := Specie.Block.Assembly.emission_all_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hpos hhmax hEm hcbA htxA hrelA hmatR hbound hpl.stxew
  have hfd := Specie.Block.Assembly.fee_deriv_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hbound hpl.stxew hbf0 hbf1 hfeeTx
  have hapf : Specie.Lift.SatAllModP (tB (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.completeness_extra_auth_path_gates := by
    intro g hg
    apply hah g
    simp only [Specie.Machines.GateLedger.completeness_extra_auth_path_gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg ⊢
    tauto
  have hbmf : Specie.Lift.SatAllModP (tB (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_batch_msg_gates := by
    intro g hg
    apply hbm g
    simpa [Specie.Machines.GateLedger.residual_batch_msg_gates] using hg
  have hconsf := Specie.Block.Assembly.cons_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hbound hpl.stxew hpos hbf0 hbf1 htxA hfeeTx hcons
  have hceilf := Specie.Block.Assembly.fee_ceil_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hbound hpl.stxew hpos hbf0 hbf1 htxA hfeeTx hfm hceil
  have hfloorf := Specie.Block.Assembly.floor_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hpl htxA hfl relBounds
  have hlockf := Specie.Block.Assembly.lock_floor_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg htxA hlf
  have hCle : C ≤ 1024 := by
    simp only [sigClasses, List.mem_cons, List.not_mem_nil, or_false] at hC; omega
  have hsegs2 : 2 ≤ classSegs C := by
    simp only [sigClasses, List.mem_cons, List.not_mem_nil, or_false] at hC; unfold classSegs; omega
  have hplace := place_at H F b hcl
  have hntx : b.txs.length ≤ 1024 :=
    le_trans (Specie.Block.AcbSem.ntx_le b.txs (fun tx ht => (htx tx ht).1)) (le_trans hplace.2 hCle)
  have feeBound : ∀ a ∈ b.releases, 0 ≤ a.gross-a.net ∧ a.gross-a.net < 4294967296 := by
    intro a mem
    obtain ⟨gz,cap,nz,price⟩ := prices a mem
    have rates := Specie.Machines.SecFee.rate_cases hdr.height
    have positive : 0 ≤ 2*Specie.Machines.SecFee.bpsAtHeight hdr.height := by omega
    exact ⟨price ▸ Int.ediv_nonneg (mul_nonneg positive gz) (by decide), by omega⟩
  have hacbf := Specie.Block.Assembly.acb_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hsegs2 hbound hpl.stxew hpos
    (fun k tx hk => (htxA k tx hk).1) hacbE hntx releaseCount feeBound
  have hT1 : 1 ≤ classT C := by have := hs.1; have := hs.2.1; omega
  have hbw := Specie.Block.Assembly.bridge_welds_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hpl hs.2.1 hT1
  have hrail := Specie.Block.Assembly.rail_extra_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hs.2.1 st0 fs RI
  have hdig := Specie.Block.Assembly.digest_residuals H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr
    hseg hs.2.1 Cc hperm.2.2.2 hRD
  modPremises_at_block (classT C) (classSegs C) classH C H parent hdr b A pl ld sel rest wired
    (Specie.Machines.WrapOf.linkClear_of_group_height C C (class_pos C hC))
    (Specie.Machines.PubWeldSat.pubWelds_of_rest _ (Specie.Machines.PubWeldSat.pubWeldsRest_of _ (Specie.Machines.PubWeldSat.sigWeldsRest_of _
          (Specie.Block.BatchSigOf.sig_stmt_of_block H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired Q height sw DP.hHP
            hW6215 hW6430 hW6645 hW6891 hW7790 hW8061 hW8276 hW8503 (by have := class_pos C hC; omega)
            (by rw [Specie.Block.BatchMsgOf.sigsOf_length]; exact (place_at H F b hcl).2) hD0 hD1 hIR hA0 hKPW hSib hBit hPidx hKpx hauth))
        (Specie.Block.BatchMsgOf.msg_stmt_of_block H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired Q height sw (by unfold classH; omega)
          hW7348 hW7575 (by have := class_pos C hC; omega)
          (by rw [Specie.Block.BatchMsgOf.sigsOf_length]; exact (place_at H F b hcl).2) hD0 hD1 hIR hauth DP.hAm hmsg))
      (Specie.Block.WeldsAll.txsums_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg
        (by have := class_pos C hC; unfold classSegs; omega)).1
      (Specie.Block.WeldsAll.txsums_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg
        (by have := class_pos C hC; unfold classSegs; omega)).2.1
      (Specie.Block.WeldsAll.txsums_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg
        (by have := class_pos C hC; unfold classSegs; omega)).2.2.1
      (Specie.Block.WeldsAll.txsums_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg
        (by have := class_pos C hC; unfold classSegs; omega)).2.2.2
      (Specie.Block.WeldsAll.state_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg
        (by have := class_pos C hC; unfold classSegs; omega) st0 fs RI hfin).1
      (Specie.Block.WeldsAll.state_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg
        (by have := class_pos C hC; unfold classSegs; omega) st0 fs RI hfin).2)
    (Specie.Machines.GateLedger.Residuals.ofC (resC_trivial _) hdig.1 hdig.2.1 hdig.2.2 hmux hslast hopst hbl hab hamt hcap hhead hexpg hemis.2.1 hemis.2.2 hbmf hemis.1 hconsf hceilf.1 hceilf.2 hfloorf.1 hfloorf.2 hlockf.1 hlockf.2 hacbf hbw hgross (feeRangeResiduals hfeeGates) hpricing (suffixResiduals hsuffix) hrail hfd hapf) hcm hpcanon
    hs.1 hseg hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    (Specie.Block.DerivRestAll.derivRest_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg
      (by have := class_pos C hC; unfold classSegs; omega) hs.2.1 hpl hbound htxA hfm
      (fun k tx hk => ⟨by have := (hexp k tx hk).1; omega, (hexp k tx hk).2⟩) hpos hhmax hpb hpl0 hld0 hbfv)
    (Specie.Block.MatRestAll.matRest_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg hs.2.1 hmat2)
    (Specie.Block.PayloadAll.accRest_B H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg
      (by have := class_pos C hC; unfold classSegs; omega) hs.2.1 hpay)
    hap
    (Specie.Block.LaneAssemble.laneMod_of (classT C) classH (classSegs C) (frB H b classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C)
      (pubB H parent hdr b A) (Specie.Block.LaneOff.slo_bit H b classH pl ld sel rest wired) (Specie.Block.LaneOff.del_bit H b classH pl ld sel rest wired)
      (Specie.Block.LaneXOf.laneX (classSegs C) classH C) hRD (Specie.Block.LaneOff.perm_canon H b classH pl ld sel rest wired) hinv C rfl (by unfold classH; omega)
      (Specie.Block.LaneOff.slo_const H b classH pl ld sel rest wired hpl (by unfold classH; omega))
      (Specie.Block.LaneOff.slo_live H b classH pl ld sel (classSegs C) rest wired hpl hseg (by unfold classH; omega)) (Specie.Block.LaneOpenOf.laneOpen_construct (classT C) classH (classSegs C) C (frB H b classH pl ld sel rest wired) (pubB H parent hdr b A)
        (Specie.Block.LaneOff.slo_bit H b classH pl ld sel rest wired) (Specie.Block.LaneOff.del_bit H b classH pl ld sel rest wired)
        (Specie.Block.LaneXOf.laneX (classSegs C) classH C) hRD (Specie.Block.LaneOff.perm_canon H b classH pl ld sel rest wired) hinv (by unfold classH; omega)
        (Specie.Block.LaneOff.slo_const H b classH pl ld sel rest wired hpl (by unfold classH; omega))
        (Specie.Block.LaneOff.slo_live H b classH pl ld sel (classSegs C) rest wired hpl hseg (by unfold classH; omega))
        hs.2.1 hcm (Specie.Machines.ExpandLiftRaw.expand_of_blocks Cc hperm.1) (Specie.Machines.BlockPermLift.mfold_perm_of_blocks Cc hperm.2.2.1)
        (Specie.Block.LaneMsgOf.lane_msg_of_block H parent hdr b A (classT C) (classSegs C) classH C pl ld sel rest wired DP hcb hcb2 htx hbr hseg
          hs.2.1 Cc hperm.2.2.1 Q height hdom hnet0 hnet1 hfork hlot same_txMessage hmsg)))
    hperm.1 hperm.2.1
    hperm.2.2.1 hperm.2.2.2 hmk hcb htx hbr hcb2

/-- The public aux data with message and bridge-op digests set to folds of the body's own leaves. -/
def auxOf {Sig : Type} (Q : Specie.Protocol.Params) (height : Int) (H : Specie.Protocol.Prim) (b pb : Specie.Protocol.Body Sig)
    (A0 : Specie.Gen.PubOfBlock.PubAux) : Specie.Gen.PubOfBlock.PubAux :=
  { A0 with
    parentPayloadLen := H.payloadLen pb.words
    parentLoad := H.blockLoad pb.coinbase.length (Specie.Protocol.totalInputs pb) (Specie.Protocol.totalOutputs pb)
      (Specie.Protocol.countKind pb 2) (Specie.Protocol.countKind pb 3) pb.releases.length
    msgDigest := (Specie.Block.MsgWeld.msgLeaves (Specie.Machines.SigLanes.msgLaneTx Q height H b (Specie.Machines.WitnessSel.segSpecsOf H b) classH)
      (Specie.Machines.WitnessSel.segSpecsOf H b) classH).foldl Specie.Poseidon2.PZ ZERO
    bridgeOpDigest := (Specie.Machines.BdWeld.bdLeaves H b).foldl Specie.Poseidon2.PZ ZERO
    network := fun i => if i = 0 then Specie.Protocol.lo16 Q.netId else if i = 1 then Specie.Protocol.hi16 Q.netId else 0 }

/-- The header's base fee in the form the base-fee gates read, via the native rule. -/
theorem bfv_of {H : Specie.Protocol.Prim} (hform : Specie.Block.BlockComposition.ProtocolFormulas H) (b pl ld hb : Int)
    (hb2 : 2 ≤ b) (hpl : 0 ≤ pl) (hld : 0 ≤ ld) (h : hb = H.baseFeeNext b pl ld) :
    hb = min (max (Specie.Block.BaseFeeAlg.bfE b pl ld) 2) 4294967295 := by
  have e := Specie.Block.BaseFeeRows.native_eq b.toNat pl.toNat ld.toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hpl, Int.toNat_of_nonneg hld] at e
  rw [h, hform.baseFeeNext_def b pl ld hb2 hpl hld]
  exact e

/-- A valid block has a class, and at it the carried conditions give `ModPremises`. -/
theorem modPremises_of_valid {Sig Ring Bridge : Type} {Q : Specie.Protocol.Params} {H : Specie.Protocol.Prim}
    {SigVerify : Word → Word → Sig → Prop} {headerId : Specie.Protocol.Header → Word}
    {decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Specie.Protocol.Tx Sig)
        × List Specie.Protocol.Release)}
    {PoWValid : Specie.Protocol.Header → Prop} {ringPop : Ring → Int → List Word}
    {RingStep : Ring → Int → List Word → Ring → Prop} {ringRoot : Ring → Word}
    {BridgeStep : Bridge → List (Specie.Protocol.Tx Sig) → List Specie.Protocol.Release → Bridge → Prop}
    {bridgeRoot : Bridge → Word} {ReleaseAccepted : Bridge → Specie.Protocol.Release → Prop}
    {ctx : Specie.Protocol.Context Sig Ring Bridge} {st : Specie.Protocol.State}
    {hdr : Specie.Protocol.Header} {body : Specie.Protocol.Body Sig} {st' : Specie.Protocol.State}
    {ring' : Ring} {bridge' : Bridge}
    (F : CapacityFormula H) (hmax : Q.MAX_BLOCK_LOAD = 512) (hmaxcb : Q.MAXCB ≤ 2)
    (V : Specie.Protocol.ValidBlock Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep
          bridgeRoot ReleaseAccepted ctx st hdr body st' ring' bridge')
    (A0 : Specie.Gen.PubOfBlock.PubAux) (pl ld sel : Nat) (rest0 : SelData)
    (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y) (hB : Specie.Machines.DecodeRefinement.BodyRanges body)
    (hCS : ∀ (ht : Int) (k : Nat), H.coinbaseSalt ht k = Specie.Poseidon2.PZ (fun i => if i.val = 0 then ht else 0) (Specie.Machines.BlockPermLift.indexW k))
    (hmat0 : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (Specie.Machines.WitnessSel.segSpecsOf H body)[j]? = some a → a.op = 2 →
      ∃ aw ow sl : Specie.Machines.LockAuth.Word, (∃ amt, aw = Specie.Protocol.amountWord amt) ∧ a.right = H.P (H.P aw ow) sl
        ∧ (∀ l, l < 24 → rest0.dINO (j * classH) l = if l < 12 then Specie.Machines.WitnessSel.wlimb aw l else Specie.Machines.WitnessSel.wlimb ow (l - 12))
        ∧ (∀ l, l < 24 → rest0.dINO (j * classH + 1) l = if l < 12 then Specie.Machines.WitnessSel.wlimb (H.P aw ow) l else Specie.Machines.WitnessSel.wlimb sl (l - 12)))
    (hfree : ∀ j, ∃ i, i < 2 ^ 30 ∧ Specie.Machines.WitnessFold.liveBefore H body st j i = Specie.Machines.LockAuth.ZERO)
    (htree : ∀ s : Specie.Protocol.State, H.treeRoot s = Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 s)
    (hcap : Q.CAPACITY ≤ 2 ^ 30)
    (hnz : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), body.txs[k]? = some tx → ∀ i ∈ tx.inputs, Specie.Protocol.commit H i.coin ≠ Specie.Machines.LockAuth.ZERO)
    (hamax : Q.A_MAX = 4294967295) (hfloor : Q.FLOOR = 21000) (hffee : Q.F_FEE = 2)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hu32 : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), body.txs[k]? = some tx → tx.expiry ≤ 4294967295)
    (hhpos : 0 ≤ hdr.height) (hhmax : hdr.height ≤ 4294967295) (hbf0 : 0 ≤ hdr.baseFee) (hbf1 : hdr.baseFee ≤ 4294967295)
    (hpbf : 2 ≤ ctx.parent.baseFee) (hmat2 : body.matured.length ≤ 2)
    (hpay : H.payloadLen body.words = 13 + (1 + (if 2 ≤ body.coinbase.length then 1 else 0)) * 56
      + (body.txs.map (fun tx => 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
          + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int))).sum + 152 * (body.releases.length : Int))
    (hpr : PubRangePremises H ctx.parent ctx.parentBody body A0) (hnetid : 0 ≤ Q.netId ∧ Q.netId ≤ 4294967295)
    (hform : Specie.Block.BlockComposition.ProtocolFormulas H) (hregfee : Q.REGISTRATION_FEE = 210000)
    (hmatR0 : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (Specie.Machines.WitnessSel.segSpecsOf H body)[j]? = some a → a.op = 2 →
      0 ≤ rest0.dINO (j * classH) 1 ∧ rest0.dINO (j * classH) 1 < 65536)
    (sw : Sig → Specie.Protocol.SigVerifyInst.SigWitness)
    (hleaf : ∀ r, 0 ≤ (Specie.Machines.SigLanes.sigAt (Specie.Machines.SigLanes.sigsOf sw body) r).leafIndex ∧ (Specie.Machines.SigLanes.sigAt (Specie.Machines.SigLanes.sigsOf sw body) r).leafIndex < 2 ^ 16)
    (hdom : Q.DOM_DIGEST = 1397773400) (hfork : Q.forkIdAt hdr.height = 0)
    (hlot : Specie.Protocol.lastOutTag Q = Specie.Machines.LockAuth.lastOutW)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ)
    (hring_known : Specie.Machines.MaturedKnown.RingKnown H ringPop ctx.ring)
    (hsw : ∀ owner m sig, SigVerify owner m sig → Specie.Protocol.SigVerifyInst.VerifyReconstructed Specie.Poseidon2.PZ owner m (sw sig))
    (BC : Specie.Machines.SelCanon.CommitRows.BodyCanon H body) (TC : Specie.Machines.SelCanon.BlockRecord.TxCn body) (hSig : Specie.Machines.SelCanon.LayeredRest.SigCn (Specie.Machines.SigLanes.sigsOf sw body))
    (hst : Specie.Machines.SelCanon.RailLanes.SCan st) (R0 : Specie.Machines.SelCanon.BlockRecord.RestCn rest0) :
    ∃ C, classOf (capLoad H body) = some C ∧ ∃ wired : Nat → Nat → Specie.Poseidon2.St,
      (ClassCarried C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (Specie.Machines.SigLanes.withSig Q hdr.height H sw body classH (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0)) wired) wired →
        (ModPremises (tB (classT C) (classSegs C) classH C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (Specie.Machines.SigLanes.withSig Q hdr.height H sw body classH (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0)) wired) wired)
          (classSegs C) classH Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ
          ∧ Specie.Machines.SigPermLiftRaw.SigPermBlocks (tB (classT C) (classSegs C) classH C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel (Specie.Machines.SigLanes.withSig Q hdr.height H sw body classH (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0)) wired) wired))) :=
  let ⟨C, h1, _⟩ := place_valid F hmax V
  let s0 := Specie.Machines.SigLanes.withSig Q hdr.height H sw body classH (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0)
  have hseg0 : (Specie.Machines.WitnessSel.segSpecsOf H body).length ≤ classSegs C := by
    have := (place_at H F body h1).1; unfold classSegs; omega
  let ⟨W, hW0⟩ := Specie.Gen.WiredInst.honest_wired (witOf (selB H body classH pl ld sel s0)) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C)
    (pubB H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0))
  have hoff : ∀ W' r j, j ≠ 5421 → frB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W) W' r j
      = frB H body classH pl ld sel s0 W' r j :=
    fun W' r j hj => Specie.Block.LaneOff.frB_inv_off H body classH pl ld sel s0 _ W' r j hj
  have hW1 := Specie.Gen.WiredInst.fixed_off (witOf (selB H body classH pl ld sel s0))
    (witOf (selB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W)))
    (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0))
    (fun W' r j hj => hoff W' r j (by simpa [Specie.Gen.WiredInst.laneColB] using hj)) W hW0
  have hp := Specie.Block.PermRawCarried.perm_premises_of_windows
    (Specie.Gen.PermWindowsOf.perm_windows (witOf (selB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W)))
      W (classT C) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0)) hW1)
  have hsp := Specie.Block.SigPermWindows.sigPermBlocks_of_windows
    (Specie.Gen.PermWindowsOf.sig_windows (witOf (selB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W)))
      W (classT C) (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0)) hW1)
  have hinv : ∀ r, frB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W) W r 5421
      = Specie.Machines.LaneInv.mwinvOf (Specie.Machines.LaneInv.Sbits
          (frB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W) W)
          (Specie.Machines.LayoutJoint.ppAll (classSegs C) classH C) (pubB H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0)) r) := by
    intro r
    rw [Specie.Machines.LaneInv.sbits_off (frB H body classH pl ld sel s0 W)
      (frB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W) W) _ _ (fun r j hj => hoff W r j hj) r]
    rfl
  have hmat0' : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (Specie.Machines.WitnessSel.segSpecsOf H body)[j]? = some a → a.op = 2 →
      ∃ aw ow sl : Specie.Machines.LockAuth.Word, (∃ amt, aw = Specie.Protocol.amountWord amt) ∧ a.right = H.P (H.P aw ow) sl
        ∧ (∀ l, l < 24 → (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0).dINO (j * classH) l
            = if l < 12 then Specie.Machines.WitnessSel.wlimb aw l else Specie.Machines.WitnessSel.wlimb ow (l - 12))
        ∧ (∀ l, l < 24 → (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0).dINO (j * classH + 1) l
            = if l < 12 then Specie.Machines.WitnessSel.wlimb (H.P aw ow) l else Specie.Machines.WitnessSel.wlimb sl (l - 12)) := by
    intro j a ha hop
    obtain ⟨aw, ow, sl, h1, h2, h3, h4⟩ := hmat0 j a ha hop
    refine ⟨aw, ow, sl, h1, h2, fun l hl => ?_, fun l hl => ?_⟩
    · rw [Specie.Machines.RailRecord.railRest_dINO_low H body st (fun j => Classical.choose (hfree j)) classH rest0 (j * classH) l (by unfold classH; omega)]
      exact h3 l hl
    · rw [Specie.Machines.RailRecord.railRest_dINO_low H body st (fun j => Classical.choose (hfree j)) classH rest0 (j * classH + 1) l (by unfold classH; omega)]
      exact h4 l hl
  have hcbA : ∀ c ∈ body.coinbase, 0 ≤ c.amount ∧ c.amount ≤ 4294967295 := fun c hc =>
    ⟨(V.cb_amounts c hc).1, by have := (V.cb_amounts c hc).2; rw [hamax] at this; exact this⟩
  have htxA : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), body.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295) := by
    intro k tx hk
    obtain ⟨hI, hO⟩ := hB.txs tx (List.mem_of_getElem? hk)
    refine ⟨fun i hi => (hI i hi).1, fun o ho => (hO o ho).1, fun a cid mc hkind => ?_⟩
    have := (V.txs k tx (Option.mem_def.2 hk)).lock_amount a cid mc hkind
    rw [hfloor, hamax] at this
    exact ⟨by omega, by omega⟩
  have relBounds (r : Specie.Protocol.Release) (hr : r ∈ body.releases) :
      21000 ≤ r.net ∧ r.net ≤ 4294967295 := by
    obtain ⟨_,cap,_,net,floor⟩ := V.release_amounts r hr
    have fee : Q.F_FEE ≤ Specie.Protocol.releaseFee Q H hdr.height r.gross := le_max_left ..
    rw [hfloor] at floor; rw [hamax] at cap; rw [hffee] at fee
    omega
  have hrelA (r : Specie.Protocol.Release) (hr : r ∈ body.releases) :
      0 ≤ (Specie.Protocol.releaseCoin H r).amount ∧ (Specie.Protocol.releaseCoin H r).amount ≤ 4294967295 :=
    ⟨le_trans (by decide : (0:Int) ≤ 21000) (relBounds r hr).1, (relBounds r hr).2⟩
  have prices : Specie.Block.ReleasePricingAtBlock.Priced body hdr.height := by
    intro r hr
    obtain ⟨g0,g1,_,net,floor⟩ := V.release_amounts r hr
    have fee : Q.F_FEE ≤ Specie.Protocol.releaseFee Q H hdr.height r.gross := le_max_left ..
    rw [hfloor] at floor; rw [hamax] at g1; rw [hffee] at fee
    have gm : 21002 ≤ r.gross := by omega
    refine ⟨g0,by omega,by omega,?_⟩
    have rates := Specie.Machines.SecFee.rate_cases hdr.height
    have enough : (20000:Int) ≤ 2*Specie.Machines.SecFee.bpsAtHeight hdr.height*r.gross :=
      le_trans (by decide : (20000:Int) ≤ 8*21002) (mul_le_mul (by omega) gm (by omega) (by omega))
    unfold Specie.Protocol.releaseFee at net
    rw [hform.secFee_def _ _ hhpos (by omega),hffee] at net
    unfold Specie.Machines.SecFee.secFeeOf at net
    rw [show 2*r.gross*Specie.Machines.SecFee.bpsAtHeight hdr.height =
       2*Specie.Machines.SecFee.bpsAtHeight hdr.height*r.gross by ring] at net
    omega
  have releaseCount : body.releases.length ≤ 32 := by
    have count := V.bridge_count
    unfold Specie.Protocol.bridgeOpCount Specie.Protocol.bridgeOpLimit at count
    omega
  have hmatR : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (Specie.Machines.WitnessSel.segSpecsOf H body)[j]? = some a → a.op = 2 →
      0 ≤ (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0).dINO (j * classH) 0 ∧ (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0).dINO (j * classH) 0 < 65536 ∧ 0 ≤ (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0).dINO (j * classH) 1 ∧ (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0).dINO (j * classH) 1 < 65536 := by
    intro j a ha h2
    obtain ⟨aw, ow, sl, ⟨amt, hamt⟩, hr, hr0, hr1⟩ := hmat0 j a ha h2
    have e0 : (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0).dINO (j * classH) 0 = rest0.dINO (j * classH) 0 :=
      Specie.Machines.RailRecord.railRest_dINO_low H body st (fun j => Classical.choose (hfree j)) classH rest0 (j * classH) 0 (by unfold classH; omega)
    have e1 : (Specie.Machines.RailRecord.railRest H body st (fun j => Classical.choose (hfree j)) classH rest0).dINO (j * classH) 1 = rest0.dINO (j * classH) 1 :=
      Specie.Machines.RailRecord.railRest_dINO_low H body st (fun j => Classical.choose (hfree j)) classH rest0 (j * classH) 1 (by unfold classH; omega)
    have l0 := hr0 0 (by omega)
    have l1 := hmatR0 j a ha h2
    rw [e0, e1]
    refine ⟨?_, ?_, l1⟩
    · rw [l0]; subst hamt; simp [Specie.Machines.WitnessSel.wlimb, Specie.Protocol.amountWord, Specie.Protocol.w, Specie.Protocol.lo16]; omega
    · rw [l0]; subst hamt; simp [Specie.Machines.WitnessSel.wlimb, Specie.Protocol.amountWord, Specie.Protocol.w, Specie.Protocol.lo16]; omega
  have hbound : ∀ tx ∈ body.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32 := by
    intro tx ht
    obtain ⟨k, hkk⟩ := List.mem_iff_getElem?.1 ht
    have hv := V.txs k tx (Option.mem_def.2 hkk)
    refine ⟨by have := hv.n_in.2; rw [hmaxio.1] at this; exact this, ?_⟩
    have := hv.n_out
    cases hkd : tx.kind with
    | spend => rw [hkd] at this; simp only at this; rw [hmaxio.2] at this; exact this.2
    | lock a x mc => rw [hkd] at this; simp only at this; omega
    | register cid p => rw [hkd] at this; simp only at this; omega
  have RI : Specie.Block.RailGates.RailIn H body (classSegs C) classH C
      (selB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W)) W (pubB H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0)) st
      (fun j => Classical.choose (hfree j)) := by
    have hcons : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), body.txs[k]? = some tx → ∀ i ∈ tx.inputs,
        st i.slot = Specie.Protocol.commit H i.coin ∧ i.slot < 2 ^ 30 :=
      fun k tx hk i hi => ⟨(V.txs k tx (Option.mem_def.2 hk)).inputs_exist i hi,
        lt_of_lt_of_le ((V.txs k tx (Option.mem_def.2 hk)).slots_in_range.1 i hi) hcap⟩
    have houts : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), body.txs[k]? = some tx → ∀ o ∈ tx.outputs,
        st o.slot = Specie.Machines.LockAuth.ZERO ∧ o.slot < 2 ^ 30 :=
      fun k tx hk o ho => ⟨((V.txs k tx (Option.mem_def.2 hk)).outputs_empty o ho).1,
        lt_of_lt_of_le ((V.txs k tx (Option.mem_def.2 hk)).slots_in_range.2 o ho) hcap⟩
    have hmr : ∀ k ∈ body.matured.map (·.2) ++ body.releases.map (·.slot), k < 2 ^ 30 ∧ st k = Specie.Machines.LockAuth.ZERO :=
      fun k hk => ⟨lt_of_lt_of_le (V.inserts_empty k hk).1 hcap, (V.inserts_empty k hk).2.1⟩
    obtain ⟨hnd, hdel, hins, hlt⟩ := Specie.Block.RailPremises.rail_slot_premises H body st (2 ^ 30) hcons houts hmr hnz V.no_reuse V.no_double_write
    have h30 : classH - 2 = 30 := by unfold classH; rfl
    refine ⟨fun r => hW1 287 (by decide) r, ?_, hnd, hdel, hins, fun j _ => (Classical.choose_spec (hfree j)).2, fun j _ => ?_, fun l hl => ?_,
      fun r => hW1 1078 (by decide) r, Specie.Machines.RailRecord.rpRec_of_cells H body st (fun j => Classical.choose (hfree j)) classH rest0 _ (fun r l hr => rfl)⟩
    · exact Specie.Machines.RailRecord.railRec_of_cells H body st (fun j => Classical.choose (hfree j)) classH rest0 _ (fun r l => rfl)
        (fun r l hr => by rw [Specie.Block.RailTerminal.selB_dINO_fold H body classH pl ld sel _ r l hr]; rfl)
        (fun r hn => by rw [Specie.Block.RailTerminal.selB_pBIT_other H body classH pl ld sel _ r hn]; rfl)
    · rw [h30]
      exact Specie.Block.RailTerminal.slotOf_lt H body _ (2 ^ 30) hlt (fun j => (Classical.choose_spec (hfree j)).1) j
    · rw [h30, Specie.Block.RailTerminal.pubB_root H body _ _ _ l hl, Specie.Block.RailTerminal.live_zero, ← htree st, V.parent_state]
  have htx0 : ∀ tx ∈ body.txs, Specie.Machines.SegGrammar.TxShape tx :=
    Specie.Machines.SegGrammar.txShape_of_nth fun k tx hk => Specie.Machines.SegGrammar.txShape_of tx (V.txs k tx hk).n_in.1 (V.txs k tx hk).n_out
  have hsh0 : ∀ tx ∈ body.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length := fun tx ht => ⟨(htx0 tx ht).1, (htx0 tx ht).2.1⟩
  have hC0 : C ∈ sigClasses := List.mem_of_find?_eq_some h1
  have hcl : classSegs C ≤ 8191 := by
    unfold classSegs; simp only [sigClasses, List.mem_cons, List.not_mem_nil, or_false] at hC0; omega
  have hcnt0 := Specie.Block.PubCanonAll.count_bound (H := H) (b := body) hsh0 (classSegs C) hseg0
  have hr0 : Specie.Block.PubCanonProof.CW ctx.parent.stateRoot := by
    rw [← V.parent_state, htree]; exact Specie.Block.PubCanonProof.cw_merkle _
  have hr1 : Specie.Block.PubCanonProof.CW hdr.stateRoot := by
    rw [V.state_root, htree]; exact Specie.Block.PubCanonProof.cw_merkle _
  have hmk : ∀ m ∈ body.matured, ∃ c : Specie.Protocol.Coin, Specie.Protocol.commit H c = m.1 :=
    Specie.Machines.MaturedKnown.matured_known_of_ring hring_known body.matured hdr.height V.matured_from_ring
  have pc : (∀ m ∈ body.matured, ∃ c : Specie.Protocol.Coin, Specie.Protocol.commit H c = m.1) →
      Specie.Gen.PubOfBlock.PubCanon (Specie.Gen.PubOfBlock.pubValsOf H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0)) := fun hmk =>
    Specie.Block.PubCanonProof.pubCanon_of H ctx.parent hdr body _ hHP hr0 hr1 (Specie.Block.PubCanonAll.emission_range hform hdr.height hhpos)
      (fun tx ht => by
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ht
        obtain ⟨a, b', c'⟩ := htxA k tx hk
        refine ⟨a, b', ?_⟩
        cases hkd : tx.kind with
        | spend => simp [Specie.Gen.PubOfBlock.lockAmount]
        | lock a' cid mc => have := c' a' cid mc hkd; simpa [Specie.Gen.PubOfBlock.lockAmount] using this
        | register cid p => simp [Specie.Gen.PubOfBlock.lockAmount])
      (by have := hcnt0.1; omega)
      (fun m hm => by obtain ⟨c, hc⟩ := hmk m hm; rw [← hc]; exact Specie.Block.PubCanonProof.cw_commit H hHP c)
      ⟨hhpos, hhmax⟩ ⟨hbf0, hbf1⟩ ⟨by omega, hpr.parent_bf⟩
      ⟨hform.payloadLen_nonneg _, Specie.Block.PubCanonAll.payload_range hpay (by have := hcnt0.1; omega) (by have := hcnt0.2; omega)⟩ ⟨hform.blockLoad_nonneg _ _ _ _ _ _, hpr.own_ld⟩
      (Specie.Block.PubCanonProof.cw_fold _) hpr.aux_fee (Specie.Block.PubCanonProof.cw_fold _)
      ⟨hform.payloadLen_nonneg _, hpr.parent_pl⟩ ⟨hform.blockLoad_nonneg _ _ _ _ _ _, hpr.parent_ld⟩
      (fun i => by
        show 0 ≤ (if i = 0 then Specie.Protocol.lo16 Q.netId else if i = 1 then Specie.Protocol.hi16 Q.netId else 0) ∧ (if i = 0 then Specie.Protocol.lo16 Q.netId else if i = 1 then Specie.Protocol.hi16 Q.netId else 0) < 2130706433
        split_ifs
        · have := Specie.Block.PubCanonProof.lo16_range Q.netId; exact ⟨this.1, by omega⟩
        · have := Specie.Block.PubCanonProof.hi16_u32 _ hnetid.1 hnetid.2; exact ⟨this.1, by omega⟩
        · exact ⟨le_refl _, by norm_num⟩)
  have S0 : Specie.Machines.CanonFree.SelCanon (selB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W)) :=
    Specie.Machines.SelCanon.OwnRecord.selCanon_of_layers (Q := Q) (height := hdr.height) BC TC hHP same_txMessage sw hSig hst (fun j => Classical.choose (hfree j)) rest0 R0 C ctx.parent hdr
      (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel W V.cb_count.1 htx0 V.bridge_position (le_trans V.cb_count.2 hmaxcb)
  ⟨C, h1, W, fun K => ⟨modPremises_at_class C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel
    (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W) W F h1 ⟨rfl, hHP, hB, fun r => hW1 72 (by decide) r, fun r => hW1 2443 (by decide) r, hmat0', rfl, rfl,
      Specie.Block.Assembly.cbPremises_B H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) _ _ _ pl ld sel _ W hCS
        (fun c hc => V.cb_salt 0 c hc) (fun c hc => V.cb_salt 1 c hc)
        (fun r => hW1 4158 (by decide) r) (fun r => hW1 4609 (by decide) r),
      fun r => hW1 1774 (by decide) r, fun r => hW1 2001 (by decide) r⟩ V.cb_count.1
    (Specie.Machines.SegGrammar.txShape_of_nth fun k tx hk => Specie.Machines.SegGrammar.txShape_of tx (V.txs k tx hk).n_in.1 (V.txs k tx hk).n_out)
    V.bridge_position (le_trans V.cb_count.2 hmaxcb) K S0 BC hinv
    (Specie.Block.LaneRun.txRunData Q hdr.height H body (classSegs C) classH C pl ld sel
      (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W) W (by unfold classH; omega) hseg0
      (opPreds_at_block H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W))
      (placeRec_at_block H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W) V.cb_count.1 (by unfold classH; omega)
        (Specie.Machines.SegGrammar.txShape_of_nth fun k tx hk => Specie.Machines.SegGrammar.txShape_of tx (V.txs k tx hk).n_in.1 (V.txs k tx hk).n_out)
        V.bridge_position (le_trans V.cb_count.2 hmaxcb))
      rfl)
    (Specie.Block.AuthPathIdx.authpath_ogc1 (Specie.Machines.SigLanes.sigsOf sw body)
      (selB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W))
      rfl rfl rfl _ _ _ _ W _)
    (Specie.Block.AuthPathHold.authpath_hold (Specie.Machines.SigLanes.sigsOf sw body)
      (selB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W))
      rfl rfl rfl hleaf (classSegs C) classH C W (pubB H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0)))
    (Specie.Block.AuthPathHold.batchmsg_hold (Specie.Machines.SigLanes.sigsOf sw body)
      (selB H body classH pl ld sel (restInv C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel s0 W))
      rfl (classSegs C) classH C W (pubB H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0)))
    hp st (fun j => Classical.choose (hfree j)) RI hcbA htxA hrelA relBounds prices releaseCount hmatR hbound hhpos hhmax hbf0 hbf1 (fun k tx hk => Specie.Block.FeeSem.fee_lt hform hamax hhpos (V.txs k tx (Option.mem_def.2 hk)))
      (by rw [hform.emission_def _ hhpos])
      (Specie.Block.AcbSem.emission_closed hform hdr.height hhpos body.txs
        (fun tx htx => by
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 htx
          exact Specie.Block.AcbSem.sumIn_nonneg (V.txs k tx (Option.mem_def.2 hk)))
        (body.coinbase.map (fun c => c.amount)) body.releases (fun a mem => (V.release_amounts a mem).2.2.2.1) V.cb_emission)
      (fun k tx hk => Specie.Block.ConsSem.cons_of_valid hform hregfee hhpos (V.txs k tx (Option.mem_def.2 hk)))
      (fun k tx hk h2 o ho => by have := (V.txs k tx (Option.mem_def.2 hk)).floor h2 o ho; rw [hfloor] at this; exact this)
      (fun k tx hk a o mc hkind => ((V.txs k tx (Option.mem_def.2 hk)).lock_amount a o mc hkind).2.2)
      (fun k tx hk => Specie.Block.ConsSem.feemax_of_valid hamax (V.txs k tx (Option.mem_def.2 hk)))
      (fun k tx hk => Specie.Block.ConsSem.ceil_of_valid hform hhpos (V.txs k tx (Option.mem_def.2 hk)))
      (fun k tx hk => ⟨(V.txs k tx (Option.mem_def.2 hk)).expiry.2, hu32 k tx hk⟩)
      hpbf (hform.payloadLen_nonneg _) (hform.blockLoad_nonneg _ _ _ _ _ _)
      (bfv_of hform _ _ _ _ hpbf (hform.payloadLen_nonneg _) (hform.blockLoad_nonneg _ _ _ _ _ _) V.base_fee) hmat2 hpay
      (fun l _ => Specie.Block.WeldsAll.hfin_of H body st st' (classSegs C) classH rfl hseg0
        (fun m hm => (V.inserts_empty m.2 (List.mem_append_left _ (List.mem_map.2 ⟨m, hm, rfl⟩))).2.2) V.no_double_write V.next_state
        hdr.stateRoot V.state_root htree l) (pc hmk) Q hdr.height hdom rfl rfl hfork hlot same_txMessage rfl hmk sw (fun r => hW1 7348 (by decide) r) (fun r => hW1 7575 (by decide) r) rfl rfl rfl
    (fun tx htx i hi => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 htx
      exact hsw _ _ _ ((V.txs k tx (Option.mem_def.2 hk)).authorized i hi))
    (fun r => hW1 6215 (by decide) r) (fun r => hW1 6430 (by decide) r) (fun r => hW1 6645 (by decide) r) (fun r => hW1 6891 (by decide) r) (fun r => hW1 7790 (by decide) r) (fun r => hW1 8061 (by decide) r) (fun r => hW1 8276 (by decide) r) (fun r => hW1 8503 (by decide) r) rfl rfl rfl rfl rfl rfl, hsp⟩⟩

end Specie.Block.ClassComplete
