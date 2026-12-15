import Specie.Block.WotsDerived
import Specie.Machines.DecodeRefinement
import Specie.Block.RingMaterialization
import Mathlib.Tactic

/-!
Integrated block supplier: concrete decoder range gate feeding the block wrapper.

Carries the decode-to-`WireRanges` connection through to the block-level theorem. The
commit-collision assumptions are derived from the decoder's range gate plus field-level exclusions
at their provenance, so only the compression assumption remains on this path. The structural parse
inside `base` stays abstract. The refinement of production's parser by `decodeCheckedBody` (in the
acceptance-preserving direction) and of ring materialization by the premise `Mat` are not
theorems here and remain hypotheses.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.DecodeIntegration

open Specie.Trace Specie.Machines.LockAuth Specie.Protocol Specie.Machines.SigState Specie.Poseidon2
open Specie.Block.BlockComposition Specie.AuthModP

/-- Block result with both commit-collision assumptions derived from the decoder range gate. -/
theorem validBlock_wots_decoder_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim)
    (headerId : Header → Word)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Specie.Protocol.SigVerifyInst.SigWitness) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM Bridge) (st : State) (hdr : Header)
    (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (N : NativeChecks Q H (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (NB : NativeBridge BridgeStep bridgeRoot ReleaseAccepted ctx hdr body bridge')
    (V : ValidParent Q H headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) (RingModel.ringRootM 7 P) bridgeRoot ctx st hdr)
    (F : ProtocolFormulas H) (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) (R : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body) (Rn : RunAssumptions t P H h segs body st)
    (hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824) (hamax : Q.A_MAX = 4294967295)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees t Q hdr.height) (hregfee : Q.REGISTRATION_FEE = 210000)
    (hmaxcb : Q.MAXCB = 2) (coins : RingCoins) (Rm : MatAssumptions t P H h segs (coins (RingModel.slotOf 7 hdr.height))) (inv : RingInv H coins ctx.ring)
    (hPZ : P = PZ)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (signed : Word → Word → Prop)
    (same_hash : H.P = P)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage E P)
    (no_txmessage_collision : ¬ Specie.Machines.DigestLink.TxMessageCollision E P Q hdr.height H body t h segs)
    (no_digest_fold_collision : ¬ Specie.Machines.DigestLink.DigestFoldCollision P Q hdr.height H body t h segs)
    (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle P 30 s)
    (no_path_collision : ¬ Specie.Machines.StateSeq.RpPathCollision t P h st segs)
    (no_op_fold_collision : ¬ Specie.Protocol.ExecLink.OpFoldCollision t P H body)
    (no_leaf_collision : ¬ Specie.Protocol.ExecLink.LeafCollision t P H body)
    (no_commit_field : Specie.Machines.CommitConversion.NoCommitFieldCollision t H h segs body)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs body)
    (no_lock_right_collision : ¬ Specie.Machines.DigestStructural.LockRightCollision t P H h segs body)
    (no_reg_right_collision : ¬ Specie.Machines.DigestStructural.RegRightCollision t P H h segs body)
    (no_zero_commit : ∀ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness), body.txs[k]? = some tx → ∀ inp ∈ tx.inputs, commit H inp.coin ≠ ZERO)
    (no_zero_release : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (no_zero_output : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (no_zero_coinbase : ∀ c ∈ body.coinbase, commit H c ≠ ZERO)
    (no_zero_mint : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a cid mc, tx.kind = .lock a cid mc → mc ≠ ZERO)
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_sig_fold_collision : ¬ SigFoldCollision t P (msgOfGroup t))
    (no_lock_fold_collision : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (no_forgery : ¬ SigForgery t (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) (Specie.Protocol.SigVerifyInst.sigAt t) signed body)
    (hffee : Q.F_FEE = 2)
    :
    ValidBlock Q H (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted
      ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) := by
  have W : Specie.Machines.CommitConversion.WireRanges body := Specie.Machines.DecodeRefinement.wireRanges_of_decodeCheckedBody N.parses
  have hh2 : 2 ≤ h := by have := C.h3; omega
  have hTh : segs * h ≤ t.T := le_of_lt C.block.hpad
  exact Specie.Block.WotsDerived.validBlock_wots_derived (hlast := hlast) (hda := hda) Q H headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid BridgeStep bridgeRoot
    ReleaseAccepted ctx st hdr body bridge' C N NB V F RW R Rn hsegs hsegs2 hcap hamax hmaxio hfloor hdom
    hregfee hmaxcb coins Rm inv hPZ ME MC MP MS MF MK Bk G SL WL hchidx
    signed same_hash same_txMessage no_txmessage_collision no_digest_fold_collision tree_is_merkle
    no_path_collision no_op_fold_collision no_leaf_collision
    (Specie.Machines.CommitConversion.no_commit_collision_of_wire_ranges C.block.canon hPZ same_hash W hh2 hTh no_commit_field)
    (Specie.Machines.CommitConversion.no_out_commit_collision_of_wire_ranges C.block.canon hPZ same_hash W hh2 hTh no_out_commit_field)
    no_lock_right_collision no_reg_right_collision no_zero_commit no_zero_release no_zero_output
    no_zero_coinbase no_zero_mint sig_perm_blocks no_sig_fold_collision no_lock_fold_collision no_forgery hffee

/-- Leaf-root consumer obtained at the decode step, needing only matured-commitment canonicality. -/
theorem op_components_at_decode {t : Trace} {P : Word → Word → Word} {segs h : Nat} {H : Prim}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release)}
    {rv : Nat} {words : List Word} {cb : List (Int × Word)} {body : Body Specie.Protocol.SigVerifyInst.SigWitness}
    (C : Specie.Machines.LiftCore.CanonCells t) (B : Specie.Machines.LiftCore.Bools t) (L : Specie.Layout.Layout segs h t.pp)
    (hPZ : P = PZ) (hP : H.P = P) (hT : 1 ≤ t.T)
    (hparses : Specie.Machines.DecodeRefinement.decodeCheckedBody base rv words
      = some (cb, body.matured.map (·.2), body.txs, body.releases))
    (hmat : ∀ m ∈ body.matured, ∀ i, Specie.Machines.FieldCollision.Canon (m.1 i))
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H body)
    (hno : Specie.Machines.LeafConversion.NoLeafFieldCollision t H body) :
    (Specie.Protocol.ExecLink.opRows t (t.T - 1)).length = (Specie.Protocol.ExecLink.opSpecs H body).length
    ∧ ∀ i (h1 : i < (Specie.Protocol.ExecLink.opRows t (t.T - 1)).length)
        (h2 : i < (Specie.Protocol.ExecLink.opSpecs H body).length),
        Specie.Machines.OpDigest.opWord t (Specie.Protocol.ExecLink.opRows t (t.T - 1))[i]
            = Specie.Protocol.ExecLink.specWord (Specie.Protocol.ExecLink.opSpecs H body)[i]
        ∧ word t (Specie.Protocol.ExecLink.opRows t (t.T - 1))[i] 1018
            = (Specie.Protocol.ExecLink.opSpecs H body)[i].right :=
  Specie.Machines.DecodeRefinement.op_components_of_body_ranges C B L hPZ hP hT
    (Specie.Machines.DecodeRefinement.bodyRanges_of_decode hparses) hmat hlink hno

/-- Block result with the leaf-collision assumption derived too, via ring materialization. -/
theorem validBlock_wots_fully_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim)
    (headerId : Header → Word)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Specie.Protocol.SigVerifyInst.SigWitness) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM Bridge) (st : State) (hdr : Header)
    (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (N : NativeChecks Q H (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (NB : NativeBridge BridgeStep bridgeRoot ReleaseAccepted ctx hdr body bridge')
    (V : ValidParent Q H headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) (RingModel.ringRootM 7 P) bridgeRoot ctx st hdr)
    (F : ProtocolFormulas H) (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) (R : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body) (Rn : RunAssumptions t P H h segs body st)
    (hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824) (hamax : Q.A_MAX = 4294967295)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees t Q hdr.height) (hregfee : Q.REGISTRATION_FEE = 210000)
    (hmaxcb : Q.MAXCB = 2) (coins : RingCoins) (Rm : MatAssumptions t P H h segs (coins (RingModel.slotOf 7 hdr.height))) (inv : RingInv H coins ctx.ring)
    (hPZ : P = PZ)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (signed : Word → Word → Prop)
    (same_hash : H.P = P)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage E P)
    (no_txmessage_collision : ¬ Specie.Machines.DigestLink.TxMessageCollision E P Q hdr.height H body t h segs)
    (no_digest_fold_collision : ¬ Specie.Machines.DigestLink.DigestFoldCollision P Q hdr.height H body t h segs)
    (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle P 30 s)
    (no_path_collision : ¬ Specie.Machines.StateSeq.RpPathCollision t P h st segs)
    (no_op_fold_collision : ¬ Specie.Protocol.ExecLink.OpFoldCollision t P H body)
    (no_leaf_field : Specie.Machines.LeafConversion.NoLeafFieldCollision t H body)
    (Mat : Specie.Block.RingMaterialization.MaturedMaterialized body ctx.ring hdr.height)
    (no_commit_field : Specie.Machines.CommitConversion.NoCommitFieldCollision t H h segs body)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs body)
    (no_lock_right_collision : ¬ Specie.Machines.DigestStructural.LockRightCollision t P H h segs body)
    (no_reg_right_collision : ¬ Specie.Machines.DigestStructural.RegRightCollision t P H h segs body)
    (no_zero_commit : ∀ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness), body.txs[k]? = some tx → ∀ inp ∈ tx.inputs, commit H inp.coin ≠ ZERO)
    (no_zero_release : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (no_zero_output : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (no_zero_coinbase : ∀ c ∈ body.coinbase, commit H c ≠ ZERO)
    (no_zero_mint : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a cid mc, tx.kind = .lock a cid mc → mc ≠ ZERO)
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_sig_fold_collision : ¬ SigFoldCollision t P (msgOfGroup t))
    (no_lock_fold_collision : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (no_forgery : ¬ SigForgery t (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) (Specie.Protocol.SigVerifyInst.sigAt t) signed body)
    (hffee : Q.F_FEE = 2)
    :
    ValidBlock Q H (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted
      ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) := by
  have W : Specie.Machines.CommitConversion.WireRanges body := Specie.Machines.DecodeRefinement.wireRanges_of_decodeCheckedBody N.parses
  have WB : Specie.Machines.DecodeRefinement.BodyRanges body := Specie.Machines.DecodeRefinement.bodyRanges_of_decode N.parses
  have hh2 : 2 ≤ h := by have := C.h3; omega
  have hTh : segs * h ≤ t.T := le_of_lt C.block.hpad
  have hT1 : 1 ≤ t.T := by
    have := C.block.hpad
    have : 0 < segs * h := Nat.mul_pos hsegs (by omega)
    omega
  have hPZH : H.P = PZ := by rw [same_hash, hPZ]
  have hmat : ∀ m ∈ body.matured, ∀ i, Specie.Machines.FieldCollision.Canon (m.1 i) :=
    Specie.Block.RingMaterialization.matured_canon hPZH inv Mat
  have B : Specie.Machines.LiftCore.Bools t :=
    Specie.Machines.LiftCore.bools_of_modp
      (Specie.Machines.LiftCore.canon_of_layout C.block.canon C.block.layout) C.block.bools
  exact validBlock_wots_decoder_derived (hlast := hlast) (hda := hda) Q H headerId base PoWValid BridgeStep bridgeRoot
    ReleaseAccepted ctx st hdr body bridge' C N NB V F RW R Rn hsegs hsegs2 hcap hamax hmaxio hfloor hdom
    hregfee hmaxcb coins Rm inv hPZ ME MC MP MS MF MK Bk G SL WL hchidx
    signed same_hash same_txMessage no_txmessage_collision no_digest_fold_collision tree_is_merkle
    no_path_collision no_op_fold_collision
    (Specie.Machines.LeafConversion.no_leaf_collision_of_no_field_event C.block.canon B C.block.layout hPZ
      same_hash hT1 WB.tx_count (Specie.Machines.DecodeRefinement.opSpecs_slots_lt WB)
        (fun r hr => (WB.release_gross r hr).2) hmat no_leaf_field)
    no_commit_field no_out_commit_field
    no_lock_right_collision no_reg_right_collision no_zero_commit no_zero_release no_zero_output
    no_zero_coinbase no_zero_mint sig_perm_blocks no_sig_fold_collision no_lock_fold_collision no_forgery hffee

end Specie.Block.DecodeIntegration
