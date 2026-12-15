import Specie.Block.BlockComposition
import Specie.Protocol.SigVerifyInst
import Specie.Block.SecFeeBody
import Mathlib.Tactic

/-!
The WOTS signature-component assumption derived from the AIR's constraints.
`cryptoAssumptions_wots_derived` builds a `CryptoAssumptions` for the concrete signature
verifier `SigVerifyInst.VerifyReconstructed`, filling its `wots` field with `wots_derived`
(a theorem over the extracted constraints) and passing every other field through, still assumed.
Still assumed: `no_forgery` (an excluded event, not a probability bound), hash identification,
the AIR's modular constraint satisfaction, and the preprocessed-layout premises.
The five auth-path and message facts are derived from `ModPremises` and the layouts, not taken
as parameters. The message argument is the in-circuit sponge, not the transaction seed.
`validBlock_wots_derived` then states the block theorem with this derivation plugged in.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.WotsDerived

open Specie.Trace Specie.Machines.LockAuth Specie.Protocol Specie.Machines.SigState Specie.Poseidon2 Specie.Block.BlockComposition Specie.AuthModP

variable {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
  {Q : Params} {H : Prim} {body : Body Specie.Protocol.SigVerifyInst.SigWitness} {st : State}

/-- Builds `CryptoAssumptions` with the `wots` field derived from the AIR; other fields stay assumed. -/
def cryptoAssumptions_wots_derived
    (M : Specie.AuthModP.ModPremises t segs h E P)
    (AL : AuthLayout t n) (BL : BatchLayout t n) (hPZ : P = PZ)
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
    (hgt : Int)
    (no_txmessage_collision : ¬ Specie.Machines.DigestLink.TxMessageCollision (hgt := hgt) E P Q H body t h segs)
    (no_digest_fold_collision : ¬ Specie.Machines.DigestLink.DigestFoldCollision (hgt := hgt) P Q H body t h segs)
    (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle P 30 s)
    (no_path_collision : ¬ Specie.Machines.StateSeq.RpPathCollision t P h st segs)
    (no_op_fold_collision : ¬ Specie.Protocol.ExecLink.OpFoldCollision t P H body)
    (no_leaf_collision : ¬ Specie.Protocol.ExecLink.LeafCollision t P H body)
    (no_commit_collision : ¬ Specie.Protocol.ExecLink.CommitCollision t P H h segs body)
    (no_out_commit_collision : ¬ Specie.Protocol.ExecLink.OutCommitCollision t P H h segs body)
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
    (no_forgery : ¬ SigForgery t (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) (Specie.Protocol.SigVerifyInst.sigAt t) signed body) :
    CryptoAssumptions (hgt := hgt) t segs h E P Q H (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) (Specie.Protocol.SigVerifyInst.sigAt t) body st where
  signed := signed
  same_hash := same_hash
  same_txMessage := same_txMessage
  no_txmessage_collision := no_txmessage_collision
  no_digest_fold_collision := no_digest_fold_collision
  tree_is_merkle := tree_is_merkle
  no_path_collision := no_path_collision
  no_op_fold_collision := no_op_fold_collision
  no_leaf_collision := no_leaf_collision
  no_commit_collision := no_commit_collision
  no_out_commit_collision := no_out_commit_collision
  no_lock_right_collision := no_lock_right_collision
  no_reg_right_collision := no_reg_right_collision
  no_zero_commit := no_zero_commit
  no_zero_release := no_zero_release
  no_zero_output := no_zero_output
  no_zero_coinbase := no_zero_coinbase
  no_zero_mint := no_zero_mint
  sig_perm_blocks := sig_perm_blocks
  no_sig_fold_collision := no_sig_fold_collision
  no_lock_fold_collision := no_lock_fold_collision
  no_forgery := no_forgery
  wots :=
    let S := Specie.Machines.SigLift.sigfacts_of_M M BL AL
    Specie.Protocol.SigVerifyInst.wots_derived M.canon.prime (Specie.Machines.SigLift.ap_of_M M S) AL BL (Specie.Machines.SigLift.msd_of_M M S)
      (by rw [hPZ]; exact Specie.Machines.SigPermLiftRaw.ap_perm_of_blocks M.canon sig_perm_blocks) hPZ
      M.canon (AuthModP.laneCanon M) ME MC MP MS MF MK Bk G SL WL hchidx

/-- The block validity theorem with the `wots` assumption discharged; the rest remain obligations. -/
theorem validBlock_wots_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Specie.Protocol.SigVerifyInst.SigWitness) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM Bridge) (st : State) (hdr : Header)
    (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (N : NativeChecks Q H (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (NB : NativeBridge BridgeStep bridgeRoot ReleaseAccepted ctx hdr body bridge')
    (V : ValidParent Q H headerId decode (RingModel.ringRootM 7 P) bridgeRoot ctx st hdr)
    (F : ProtocolFormulas H) (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) (R : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body) (Rn : RunAssumptions t P H h segs body st)
    (hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824) (hamax : Q.A_MAX = 4294967295)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q) (hregfee : Q.REGISTRATION_FEE = 210000)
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
    (no_txmessage_collision : ¬ Specie.Machines.DigestLink.TxMessageCollision (hgt := hdr.height) E P Q H body t h segs)
    (no_digest_fold_collision : ¬ Specie.Machines.DigestLink.DigestFoldCollision (hgt := hdr.height) P Q H body t h segs)
    (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle P 30 s)
    (no_path_collision : ¬ Specie.Machines.StateSeq.RpPathCollision t P h st segs)
    (no_op_fold_collision : ¬ Specie.Protocol.ExecLink.OpFoldCollision t P H body)
    (no_leaf_collision : ¬ Specie.Protocol.ExecLink.LeafCollision t P H body)
    (no_commit_collision : ¬ Specie.Protocol.ExecLink.CommitCollision t P H h segs body)
    (no_out_commit_collision : ¬ Specie.Protocol.ExecLink.OutCommitCollision t P H h segs body)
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
    ValidBlock Q H (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted
      ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) := by
  classical
  have Kc := cryptoAssumptions_wots_derived (hgt := hdr.height) C.block C.authLayout C.batchLayout hPZ ME MC MP MS MF MK Bk G SL WL hchidx
      signed same_hash same_txMessage no_txmessage_collision no_digest_fold_collision tree_is_merkle no_path_collision no_op_fold_collision no_leaf_collision no_commit_collision no_out_commit_collision no_lock_right_collision no_reg_right_collision no_zero_commit no_zero_release no_zero_output no_zero_coinbase no_zero_mint sig_perm_blocks no_sig_fold_collision no_lock_fold_collision no_forgery
  have hmatnz := matured_leaves_derived Q H (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) (Specie.Protocol.SigVerifyInst.sigAt t) headerId decode
    PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C Kc.toStructAssumptions N V RW coins Rm inv hsegs
  have U := slot_facts_derived Q H (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) (Specie.Protocol.SigVerifyInst.sigAt t) headerId decode
    PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot
    ReleaseAccepted ctx st hdr body bridge' C Kc.toStructAssumptions N V Rn hmatnz hsegs
  have hsec := Specie.Block.SecFeeBody.hsecsum_body Q H (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) (Specie.Protocol.SigVerifyInst.sigAt t) headerId decode
    PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot
    ReleaseAccepted ctx st hdr body bridge' C Kc.toStructAssumptions N U hdom hlast hda F hsegs hamax hmaxio hfloor hregfee
  exact validBlock_scaffold (hlast := hlast) (hda := hda) Q H (Specie.Protocol.SigVerifyInst.VerifyReconstructed P) (Specie.Protocol.SigVerifyInst.sigAt t) headerId decode
    PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C Kc.toStructAssumptions
    N NB V F RW R Rn hsegs hsegs2 hcap hamax hmaxio hfloor hdom hregfee hmaxcb coins Rm inv hsec hffee

end Specie.Block.WotsDerived
