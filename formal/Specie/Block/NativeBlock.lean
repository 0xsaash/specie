import Specie.Block.NativeSeed
import Specie.Block.WindowSides
import Specie.Block.WotsDerived
import Specie.Block.DecodeIntegration
import Specie.Block.RingMaterialization
import Specie.Block.SecFeeBody
import Mathlib.Tactic
import Specie.Machines.GetDLemmas

/-!
The block theorem at a seed-indexed native signature verifier.

Instantiates the block theorem with a verifier that carries the signature seed, the last step of
the native-signature integration. `NativeVerifyAtMsg` binds the seed existentially and ties the
message slot to its `txMessage`, so a message cannot be mistaken for a seed.
The signature premise is version-agnostic: each delete row needs some seed whose `txMessage` is
the row's message. The no-forgery assumption gets weaker under the stronger verifier, while the
native wire-signature check gets stronger and is not discharged here. Every batch position's
paired delete must still lie in some transaction window, so results are not fully general.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.NativeBlock

open Specie.Trace Specie.Machines.LockAuth Specie.Protocol Specie.Machines.SigState Specie.Poseidon2
open Specie.Block.BlockComposition Specie.AuthModP

variable {t : Trace} {P : Word → Word → Word} {E : Word → Specie.Machines.MsgLane.Lanes}

/-- Native verification at some seed whose `txMessage` is the given message. -/
def NativeVerifyAtMsg (P : Word → Word → Word) (E : Word → Specie.Machines.MsgLane.Lanes)
    (root msg : Word) (s : Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ∃ seed, msg = Specie.Machines.MsgLane.txMessage E P seed ∧ Specie.Protocol.SigVerifyInst.NativeVerify P E root seed s

/-- A seed-indexed verification exhibits the seed whose expansion is the witness's words. -/
theorem nativeAtMsg_words {root msg : Word} {s : Specie.Protocol.SigVerifyInst.SigWitness}
    (hv : NativeVerifyAtMsg P E root msg s) :
    ∃ seed, msg = Specie.Machines.MsgLane.txMessage E P seed ∧ s.words = Specie.Machines.MsgConnection.txWords E seed := by
  obtain ⟨seed, hm, hnv⟩ := hv
  exact ⟨seed, hm, hnv.2.1⟩

/-- The signature assumption at the seed-indexed verifier, for every batch position. -/
theorem wots_native {segs h n : Nat}
    (hp : Nat.Prime 2130706433)
    (hs : ApSat t) (AL : AuthLayout t n) (BL : BatchLayout t n) (hM : MsdSat t)
    (FA : ApPermFaithful t P) (hPZ : P = PZ)
    (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SLg : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    {bb : Nat} (hB : BlkSat t) (FB : BlkPermFaithful t P) (hS : SigSat t) (SLy : SigLayout t bb)
    (FR : RsdPermFaithful t P) (BM : BatchMsgs t P (msgOfGroup t))
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hTpos : 0 < t.T)
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P)
    (LS : Specie.Block.WindowSides.LaneSel t segs h)
    (no_inner : ∀ i (h2 : i < (groupRows t t.T).length), ¬ Specie.Machines.FoldPair.FoldsCollide P ZERO
      ((Specie.Machines.MsgConnection.batchWords t (Specie.Protocol.SigVerifyInst.baseAt t i)).map Specie.Machines.MsgLane.single)
      ((Specie.Machines.MsgConnection.txWords E (word t (LS.lane i + 2) 2989)).map Specie.Machines.MsgLane.single))
    (hlen : (groupRows t t.T).length ≤ (delRows t (t.T - 1)).length) :
    ∀ i (h2 : i < (groupRows t t.T).length),
      NativeVerifyAtMsg P E (rootAt t (groupRows t t.T)[i]) (msgOfGroup t (groupRows t t.T)[i])
        (Specie.Protocol.SigVerifyInst.sigAt t i) := by
  intro i h2
  have hdi : i < (delRows t (t.T - 1)).length := lt_of_lt_of_le h2 hlen
  have hblock := Specie.Block.WindowSides.sides_of_selection Pm hB LS i h2 hdi
  have hdig := Specie.Protocol.SigVerifyInst.digest_equality_of_pairing hB FB hS SLy FR BM hnc hTpos i h2 hdi hblock
  rcases Specie.Protocol.SigVerifyInst.native_of_digest_equality hp hs AL BL hM FA hPZ Cc C ME MC MP MS MF MK Bk
      G SLg WL hchidx i h2 hdig with ⟨base, hb, hv⟩ | ⟨base, hb, hc⟩
  · refine ⟨word t (LS.lane i + 2) 2989, hdig, ?_⟩
    have hbase : Specie.Protocol.SigVerifyInst.baseAt t i = base := by
      have hg : (groupRows t t.T).getD i 0 = (groupRows t t.T)[i] := Specie.GetD.eq_getElem _ _ h2
      simp only [Specie.Protocol.SigVerifyInst.baseAt, hg, hb, Nat.add_sub_cancel]
    simp only [Specie.Protocol.SigVerifyInst.sigAt, hbase]
    exact hv
  · refine absurd hc ?_
    have hbase : Specie.Protocol.SigVerifyInst.baseAt t i = base := by
      have hg : (groupRows t t.T).getD i 0 = (groupRows t t.T)[i] := Specie.GetD.eq_getElem _ _ h2
      simp only [Specie.Protocol.SigVerifyInst.baseAt, hg, hb, Nat.add_sub_cancel]
    rw [← hbase]
    exact no_inner i h2


def cryptoAssumptions_native_derived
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
    (no_forgery : ¬ SigForgery t (NativeVerifyAtMsg P E) (Specie.Protocol.SigVerifyInst.sigAt t) signed body)
    {bb : Nat} (hB : BlkSat t) (FB : BlkPermFaithful t P) (hS : SigSat t) (SLy : SigLayout t bb)
    (FR : RsdPermFaithful t P) (BM : BatchMsgs t P (msgOfGroup t)) (hTpos : 0 < t.T)
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P)
    (LS : Specie.Block.WindowSides.LaneSel t segs h)
    (no_inner : ∀ i (h2 : i < (groupRows t t.T).length), ¬ Specie.Machines.FoldPair.FoldsCollide P ZERO
      ((Specie.Machines.MsgConnection.batchWords t (Specie.Protocol.SigVerifyInst.baseAt t i)).map Specie.Machines.MsgLane.single)
      ((Specie.Machines.MsgConnection.txWords E (word t (LS.lane i + 2) 2989)).map Specie.Machines.MsgLane.single))
    (hlen : (groupRows t t.T).length ≤ (delRows t (t.T - 1)).length) :
    CryptoAssumptions (hgt := hgt) t segs h E P Q H (NativeVerifyAtMsg P E) (Specie.Protocol.SigVerifyInst.sigAt t) body st where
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
    wots_native M.canon.prime (Specie.Machines.SigLift.ap_of_M M S) AL BL (Specie.Machines.SigLift.msd_of_M M S)
      (by rw [hPZ]; exact Specie.Machines.SigPermLiftRaw.ap_perm_of_blocks M.canon sig_perm_blocks) hPZ
      M.canon (AuthModP.laneCanon M) ME MC MP MS MF MK Bk G SL WL hchidx
      hB FB hS SLy FR BM no_sig_fold_collision hTpos Pm LS no_inner hlen

/-- The block result at the seed-indexed verifier, without the collision hypotheses. -/
theorem validBlock_native_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim)
    (headerId : Header → Word)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Specie.Protocol.SigVerifyInst.SigWitness) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM Bridge) (st : State) (hdr : Header)
    (body : Body Specie.Protocol.SigVerifyInst.SigWitness) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (N : NativeChecks Q H (NativeVerifyAtMsg P E) headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (NB : NativeBridge BridgeStep bridgeRoot ReleaseAccepted ctx hdr body bridge')
    (V : ValidParent Q H headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) (RingModel.ringRootM 7 P) bridgeRoot ctx st hdr)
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
    (no_leaf_field : Specie.Machines.LeafConversion.NoLeafFieldCollision t H body)
    (no_commit_field : Specie.Machines.CommitConversion.NoCommitFieldCollision t H h segs body)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs body)
    (Mat : Specie.Block.RingMaterialization.MaturedMaterialized body ctx.ring hdr.height)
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
    (no_forgery : ¬ SigForgery t (NativeVerifyAtMsg P E) (Specie.Protocol.SigVerifyInst.sigAt t) signed body)
    {bb : Nat} (hS : SigSat t) (SLy : SigLayout t bb)
    (FR : RsdPermFaithful t P) (BM : BatchMsgs t P (msgOfGroup t))
    (LS : Specie.Block.WindowSides.LaneSel t segs h)
    (no_inner : ∀ i (h2 : i < (groupRows t t.T).length), ¬ Specie.Machines.FoldPair.FoldsCollide P ZERO
      ((Specie.Machines.MsgConnection.batchWords t (Specie.Protocol.SigVerifyInst.baseAt t i)).map Specie.Machines.MsgLane.single)
      ((Specie.Machines.MsgConnection.txWords E (word t (LS.lane i + 2) 2989)).map Specie.Machines.MsgLane.single))
    (hlen : (groupRows t t.T).length ≤ (delRows t (t.T - 1)).length)
    (hffee : Q.F_FEE = 2)
    :
    ValidBlock Q H (NativeVerifyAtMsg P E) headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted
      ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) := by
  have Pm : Specie.Machines.LockAuthorization.Premises t segs h E P := AuthModP.premises C.block
  have hB : BlkSat t := Specie.Machines.SigState.blkSat C.block
  have FB : BlkPermFaithful t P := perm_blk C
  have hTpos : 0 < t.T := by have := C.block.hpad; have : 0 < segs * h := Nat.mul_pos hsegs (by have := C.h3; omega); omega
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
  classical
  have Kc := cryptoAssumptions_native_derived (hgt := hdr.height) C.block C.authLayout C.batchLayout hPZ ME MC MP MS MF MK Bk G SL WL hchidx
      signed same_hash same_txMessage no_txmessage_collision no_digest_fold_collision tree_is_merkle no_path_collision no_op_fold_collision
      (Specie.Machines.LeafConversion.no_leaf_collision_of_no_field_event C.block.canon B C.block.layout hPZ
        same_hash hT1 WB.tx_count (Specie.Machines.DecodeRefinement.opSpecs_slots_lt WB) (fun r hr => (WB.release_gross r hr).2) hmat no_leaf_field)
      (Specie.Machines.CommitConversion.no_commit_collision_of_wire_ranges C.block.canon hPZ same_hash W hh2 hTh no_commit_field)
      (Specie.Machines.CommitConversion.no_out_commit_collision_of_wire_ranges C.block.canon hPZ same_hash W hh2 hTh no_out_commit_field)
      no_lock_right_collision no_reg_right_collision no_zero_commit no_zero_release no_zero_output no_zero_coinbase no_zero_mint sig_perm_blocks no_sig_fold_collision no_lock_fold_collision no_forgery hB FB hS SLy FR BM hTpos Pm LS no_inner hlen
  have hmatnz := matured_leaves_derived Q H (NativeVerifyAtMsg P E) (Specie.Protocol.SigVerifyInst.sigAt t) headerId
    (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid BridgeStep bridgeRoot
    ReleaseAccepted ctx st hdr body bridge' C Kc.toStructAssumptions N V RW coins Rm inv hsegs
  have U := slot_facts_derived Q H (NativeVerifyAtMsg P E) (Specie.Protocol.SigVerifyInst.sigAt t) headerId
    (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7)
    (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted
    ctx st hdr body bridge' C Kc.toStructAssumptions N V Rn hmatnz hsegs
  have hsec := Specie.Block.SecFeeBody.hsecsum_body Q H (NativeVerifyAtMsg P E) (Specie.Protocol.SigVerifyInst.sigAt t) headerId
    (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid
    (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot
    ReleaseAccepted ctx st hdr body bridge' C Kc.toStructAssumptions N U hdom hlast hda F hsegs hamax hmaxio hfloor hregfee
  exact validBlock_scaffold (hlast := hlast) (hda := hda) Q H (NativeVerifyAtMsg P E) (Specie.Protocol.SigVerifyInst.sigAt t) headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base)
    PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C Kc.toStructAssumptions
    N NB V F RW R Rn hsegs hsegs2 hcap hamax hmaxio hfloor hdom hregfee hmaxcb coins Rm inv hsec hffee


/-- What the strengthened native wire-signature check asserts, as a statement. -/
def WireSigStrengthened (Q : Params) (hgt : Int) (H : Prim) (P : Word → Word → Word) (E : Word → Specie.Machines.MsgLane.Lanes)
    (body : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ∀ (k : Nat), ∀ tx ∈ body.txs[k]?, ∀ inp ∈ tx.inputs,
    ∃ seed, message (height := hgt) Q H tx = Specie.Machines.MsgLane.txMessage E P seed
      ∧ Specie.Protocol.SigVerifyInst.NativeVerify P E inp.coin.owner seed inp.sig

/-- The strengthened check yields the seed-indexed words identity per input. -/
theorem wireSig_strengthened_gives_words {Q : Params} (hgt : Int) {H : Prim}
    {body : Body Specie.Protocol.SigVerifyInst.SigWitness} (W : WireSigStrengthened (hgt := hgt) Q H P E body) :
    ∀ (k : Nat), ∀ tx ∈ body.txs[k]?, ∀ inp ∈ tx.inputs,
      ∃ seed, message (height := hgt) Q H tx = Specie.Machines.MsgLane.txMessage E P seed
        ∧ inp.sig.words = Specie.Machines.MsgConnection.txWords E seed := by
  intro k tx htx inp hinp
  obtain ⟨seed, hm, hnv⟩ := W k tx htx inp hinp
  exact ⟨seed, hm, hnv.2.1⟩

end Specie.Block.NativeBlock

