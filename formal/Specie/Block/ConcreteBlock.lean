import Specie.Block.BlockFromFieldEvents
import Specie.Block.RingPathWitness
import Specie.Block.PowInstantiated
import Specie.Block.BridgeAccept
import Specie.Block.BodyWireDecode
import Specie.Block.AsertSpec
import Specie.Machines.WorkWeld
import Specie.Block.WorkFieldLift

/-!
Concrete block-validity endpoints: the field-event theorem instantiated with real PoW and bridge
steps. Combines the conclusions of `validBlock_from_ring_and_mat_events` with the concrete
header id, PoW validity, the model bridge transition and its preserved invariant, and
registration envelope conformance. The bridge invariant, bridge evidence and the mint-domain pin
are explicit extra inputs. Boundaries: `NativeChecks` still supplies the PoW fact and wire
checks; that a header is the canonical model of the bytes a node accepted remains open;
`BodyEnvelopeOk` is a separate conjunct beside `ValidBlock`. This is conditional model
composition, not production acceptance refinement.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.ConcreteBlock

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol
open Specie.Block.CollisionIntegration Specie.Machines.SigState Specie.Block.BlockComposition Specie.Block.BlockFromFieldEvents
open Specie.Machines.BridgeModel Specie.Block.BridgeInv Specie.Block.BridgeDispatch
open Specie.Block.RegisterEnvelopeLink Specie.Block.BridgeEnvelope Specie.Block.PowHeaderRel

/-- Field-event block validity with concrete PoW and bridge/envelope integration. -/
theorem validBlock_from_field_events_at_concrete_pow {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM) (st : State) (hdr : Protocol.Header)
    (body : Body Specie.Protocol.SigVerifyInst.SigWitness)
    (C : ComponentProofs t segs h n E PZ bhdr hdr ctx.parent.stateRoot)
    (N : NativeChecks Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf (decodeCheckedWire base)
      powValidOfModel (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ) (BridgeStepM Q H) (bridgeRootM Q H)
      (ReleaseAcceptedM Q H BV) ctx hdr body)
    (I : BridgeInv Q H ctx.bridge)
    (BE : BridgeEvidence Q H BV PZ t hdr body ctx.bridge)
    (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (V : ValidParent Q H headerIdOf (Specie.Machines.DecodeRefinement.decodeCheckedBody base) (RingModel.ringRootM 7 PZ)
      (bridgeRootM Q H) ctx st hdr)
    (F : ProtocolFormulas H)
    (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824)
    (hamax : Q.A_MAX = 4294967295) (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (hregfee : Q.REGISTRATION_FEE = 210000) (hmaxcb : Q.MAXCB = 2)
    (coins : RingCoins)
    (inv : RingInv H coins ctx.ring)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (signed : Word → Word → Prop) (same_hash : H.P = PZ)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage E PZ)
    (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle PZ 30 s)
    (no_leaf_field : Specie.Machines.LeafConversion.NoLeafFieldCollision t H body)
    (no_commit_field : Specie.Machines.CommitConversion.NoCommitFieldCollision t H h segs body)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs body)
    (Mat : Specie.Block.RingMaterialization.MaturedMaterialized body ctx.ring hdr.height)
    (no_zero_commit : ∀ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness), body.txs[k]? = some tx →
      ∀ inp ∈ tx.inputs, commit H inp.coin ≠ ZERO)
    (no_zero_release : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (no_zero_output : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (no_zero_coinbase : ∀ c ∈ body.coinbase, commit H c ≠ ZERO)
    (no_zero_mint : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a cid mc, tx.kind = .lock a cid mc → mc ≠ ZERO)
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_forgery : ¬ SigForgery t (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) (Specie.Protocol.SigVerifyInst.sigAt t) signed body)
    (NI : ¬ InnerFoldEvent C.block)
    (hsalt : ∀ (k : Nat) (c : Coin), body.coinbase[k]? = some c → ∀ i, Canon (c.salt i))
    (hst : Specie.Block.PathConversion.StateCanon st)
    (RA : NoCbFieldEvents t H h segs body)
    (NE : NoCollisionEvents (hgt := hdr.height) t E Q H h segs st body)
    (RE : Specie.Block.RingPathEvents.RingPathEvidence t hdr ctx.parent.ringRoot ctx.ring
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))))
    (NM : ¬ Specie.Block.MatEvents.MatEvent t H h segs (coins (RingModel.slotOf 7 hdr.height)))
    (HC : Specie.Block.RingCoinsCanon.CoinsCanon coins)

    (hffee : Q.F_FEE = 2)
    :
    ∃ bridge' : BridgeM,
    BridgeInv Q H bridge' ∧ BodyEnvelopeOk launchEnvelope body ∧
    ValidBlock Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
      (Specie.Machines.DecodeRefinement.decodeCheckedBody base) powValidOfModel (RingModel.ringPopM 7) (RingModel.ringStepM 7)
      (RingModel.ringRootM 7 PZ) (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx st hdr body
      (Specie.Protocol.ExecLink.nextState H st body)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))
    ∧ Specie.Block.RingCoinsCanon.CoinsCanon (coinsNext 7 coins hdr.height body.coinbase)
    ∧ (∀ i, i < (delRows t (t.T - 1)).length →
        ∃ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (j0 jd jsel : Nat),
          body.txs[k]? = some tx
          ∧ (delRows t (t.T - 1))[i]? = some (jsel * h) ∧ j0 ≤ jsel ∧ jsel ≤ jd
          ∧ ((tx.kind = .spend ∧ V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0)))
            ∨ (∃ a o mc, tx.kind = .lock a o mc
                ∧ Specie.Machines.TxParse.Shape t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead
                      (Specie.Machines.DigestStructural.withCid tx (word t (Specie.Block.LaneSelection.laneFn C.block i + 1) 12))
                      (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)))
            ∨ (∃ cid pr, tx.kind = .register cid pr
                ∧ V3.ShapeV3 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0)))))
    ∧ ∀ i (h2 : i < (groupRows t t.T).length),
        ∃ (k p : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (inp : Input Specie.Protocol.SigVerifyInst.SigWitness)
          (j0 jd jsel : Nat),
          body.txs[k]? = some tx
          ∧ tx.inputs[p]? = some inp ∧ p = jsel - j0 ∧ p < tx.inputs.length
          ∧ (delRows t (t.T - 1))[i]? = some (jsel * h) ∧ j0 ≤ jsel ∧ jsel ≤ jd
          ∧ rootAt t ((groupRows t t.T)[i]) = inp.coin.owner
          ∧ ((tx.kind = Protocol.Kind.spend ∧ V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0))) (Specie.Protocol.SigVerifyInst.sigAt t i))
            ∨ (∃ a o mc, tx.kind = .lock a o mc
                ∧ Specie.Machines.TxParse.Shape t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead
                      (Specie.Machines.DigestStructural.withCid tx (word t (Specie.Block.LaneSelection.laneFn C.block i + 1) 12))
                      (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)))
                    (Specie.Protocol.SigVerifyInst.sigAt t i))
            ∨ (∃ cid pr, tx.kind = .register cid pr
                ∧ V3.ShapeV3 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0))) (Specie.Protocol.SigVerifyInst.sigAt t i))) := by
  have hsegs : 0 < segs := by omega
  have S : Specie.Machines.SigLiftCore.SigFacts t := Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout
  have hS : SigSat t := Specie.Machines.SigLift.sig_of_M C.block S
  have hMsd : MsdSat t := Specie.Machines.SigLift.msd_of_M C.block S
  have FR : RsdPermFaithful t PZ := Specie.Machines.SigPermLiftRaw.rsd_perm_of_blocks C.block.canon sig_perm_blocks
  have FM : MsdPermFaithful t PZ := Specie.Machines.SigPermLiftRaw.msd_perm_of_blocks C.block.canon sig_perm_blocks
  have BM : BatchMsgs t PZ (msgOfGroup t) := batchMsgs_derived FM hMsd C.batchLayout
  have SLy : SigLayout t ((n - 1) * 256 + 148) := sigLayout_derived hMsd C.batchLayout
  have hnc : ¬ SigFoldCollision t PZ (msgOfGroup t) :=
    no_sig_fold_of_no_events C.block.canon NE.owner_fold NE.msg_fold
  have hT : 0 < t.T := Nat.lt_of_le_of_lt (Nat.zero_le _) C.block.hpad
  have hlen : (groupRows t t.T).length ≤ (delRows t (t.T - 1)).length := by
    have hp := Specie.Machines.SigState.position_paired (Specie.Machines.SigState.blkSat C.block) (Specie.Block.BlockComposition.perm_blk C)
      hS SLy FR BM hnc hT
    omega
  have RC : Specie.Block.RegRelConversion.RegChainDerived Q H body := fun k tx hk => N.register_chain k tx hk
  have hb := parses_body_of_wire N.parses
  have SR := seedRanges_of_decode (b := body) N.parses hda.toDomainCanon
  have MR := mintRanges_of_decode (b := body) N.parses
  have RL := relRanges_of_decode (b := body) N.parses
  have T := tailCanon_of_suppliers same_hash hamax hfloor MR RC
    (fun k tx a o mc htx hk => N.lock_amount k tx htx a o mc hk)
    (fun k tx a o mc htx hk => (N.lock_chain k tx htx a o mc hk).2)
  have CF := collisionFields_of_no_events (hgt := hdr.height) (H := H) C.block C.block.canon same_hash C.h3 hdom hamax
    hfloor hst SR T RC RL
    (fun k tx a o mc htx hk => N.lock_amount k tx htx a o mc hk)
    (fun k tx a o mc htx hk => (N.lock_chain k tx htx a o mc hk).2) NE
  have W : Specie.Machines.CommitConversion.WireRanges body := Specie.Machines.DecodeRefinement.wireRanges_of_decodeCheckedBody hb
  have WB : Specie.Machines.DecodeRefinement.BodyRanges body := Specie.Machines.DecodeRefinement.bodyRanges_of_decode hb
  have hh2 : 2 ≤ h := by have := C.h3; omega
  have hTh : segs * h ≤ t.T := le_of_lt C.block.hpad
  have hT1 : 1 ≤ t.T := by omega
  have hmat : ∀ m ∈ body.matured, ∀ i, Canon (m.1 i) :=
    Specie.Block.RingMaterialization.matured_canon same_hash inv Mat
  have B : Specie.Machines.LiftCore.Bools t := Specie.Machines.LiftCore.bools_of_modp
    (Specie.Machines.LiftCore.canon_of_layout C.block.canon C.block.layout) C.block.bools
  have no_inner := no_inner_of_no_event C.block ME MP WL hMsd C.batchLayout NI
  let K : CryptoAssumptions (hgt := hdr.height) t segs h E PZ Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E)
      (Specie.Protocol.SigVerifyInst.sigAt t) body st :=
    Specie.Block.NativeBlock.cryptoAssumptions_native_derived (hgt := hdr.height) C.block C.authLayout C.batchLayout rfl
      ME MC MP MS MF MK Bk G SL WL hchidx signed same_hash same_txMessage
      CF.no_txmessage_collision CF.no_digest_fold_collision tree_is_merkle
      CF.no_path_collision CF.no_op_fold_collision
      (Specie.Machines.LeafConversion.no_leaf_collision_of_no_field_event C.block.canon B C.block.layout rfl
        same_hash hT1 WB.tx_count (Specie.Machines.DecodeRefinement.opSpecs_slots_lt WB)
        (fun r hr => (WB.release_gross r hr).2) hmat no_leaf_field)
      (Specie.Machines.CommitConversion.no_commit_collision_of_wire_ranges C.block.canon rfl same_hash W hh2 hTh
        no_commit_field)
      (Specie.Machines.CommitConversion.no_out_commit_collision_of_wire_ranges C.block.canon rfl same_hash W hh2 hTh
        no_out_commit_field)
      CF.no_lock_right_collision CF.no_reg_right_collision no_zero_commit no_zero_release
      no_zero_output no_zero_coinbase no_zero_mint sig_perm_blocks CF.no_sig_fold_collision
      CF.no_lock_fold_collision no_forgery (Specie.Machines.SigState.blkSat C.block) (perm_blk C)
      hS SLy FR BM hT (AuthModP.premises C.block) (Specie.Block.LaneSelection.laneSelOfAir C.block) no_inner hlen
  obtain ⟨bridge', NB, IB⟩ := bridge_of_evidence Q H BV (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E)
    (Specie.Protocol.SigVerifyInst.sigAt t) headerIdOf (decodeCheckedWire base) powValidOfModel
    (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ)
    ctx st hdr body C K N hmint I BE
  have env := bodyEnvelopeOk_of_evidence Q H BV (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E)
    (Specie.Protocol.SigVerifyInst.sigAt t) headerIdOf (decodeCheckedWire base) powValidOfModel
    (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ)
    ctx st hdr body C K N I BE
  refine ⟨bridge', IB, env, ?_⟩
  exact validBlock_from_ring_and_mat_events (hlast := hlast) (hda := hda) Q H headerIdOf base powValidOfModel
    (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
    ctx st hdr body bridge' C N NB V F hsegs2 hcap hamax hmaxio hfloor hdom hregfee hmaxcb
    coins inv ME MC MP MS MF MK Bk G SL WL hchidx signed same_hash same_txMessage tree_is_merkle
    no_leaf_field no_commit_field no_out_commit_field Mat no_zero_commit no_zero_release
    no_zero_output no_zero_coinbase no_zero_mint sig_perm_blocks no_forgery NI hsalt hst RA NE RE NM HC
    hffee

/-- The concrete-PoW endpoint plus the release gross bound, derived from the native checks. -/
theorem validBlock_at_concrete_pow_with_gross_bound {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM) (st : State) (hdr : Protocol.Header)
    (body : Body Specie.Protocol.SigVerifyInst.SigWitness)
    (C : ComponentProofs t segs h n E PZ bhdr hdr ctx.parent.stateRoot)
    (N : NativeChecks Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf (decodeCheckedWire base)
      powValidOfModel (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ) (BridgeStepM Q H) (bridgeRootM Q H)
      (ReleaseAcceptedM Q H BV) ctx hdr body)
    (I : BridgeInv Q H ctx.bridge)
    (BE : BridgeEvidence Q H BV PZ t hdr body ctx.bridge)
    (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (V : ValidParent Q H headerIdOf (Specie.Machines.DecodeRefinement.decodeCheckedBody base) (RingModel.ringRootM 7 PZ)
      (bridgeRootM Q H) ctx st hdr)
    (F : ProtocolFormulas H)
    (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824)
    (hamax : Q.A_MAX = 4294967295) (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (hregfee : Q.REGISTRATION_FEE = 210000) (hmaxcb : Q.MAXCB = 2)
    (coins : RingCoins)
    (inv : RingInv H coins ctx.ring)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (signed : Word → Word → Prop) (same_hash : H.P = PZ)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage E PZ)
    (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle PZ 30 s)
    (no_leaf_field : Specie.Machines.LeafConversion.NoLeafFieldCollision t H body)
    (no_commit_field : Specie.Machines.CommitConversion.NoCommitFieldCollision t H h segs body)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs body)
    (Mat : Specie.Block.RingMaterialization.MaturedMaterialized body ctx.ring hdr.height)
    (no_zero_commit : ∀ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness), body.txs[k]? = some tx →
      ∀ inp ∈ tx.inputs, commit H inp.coin ≠ ZERO)
    (no_zero_release : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (no_zero_output : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (no_zero_coinbase : ∀ c ∈ body.coinbase, commit H c ≠ ZERO)
    (no_zero_mint : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a cid mc, tx.kind = .lock a cid mc → mc ≠ ZERO)
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_forgery : ¬ SigForgery t (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) (Specie.Protocol.SigVerifyInst.sigAt t) signed body)
    (NI : ¬ InnerFoldEvent C.block)
    (hsalt : ∀ (k : Nat) (c : Coin), body.coinbase[k]? = some c → ∀ i, Canon (c.salt i))
    (hst : Specie.Block.PathConversion.StateCanon st)
    (RA : NoCbFieldEvents t H h segs body)
    (NE : NoCollisionEvents (hgt := hdr.height) t E Q H h segs st body)
    (RE : Specie.Block.RingPathEvents.RingPathEvidence t hdr ctx.parent.ringRoot ctx.ring
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))))
    (NM : ¬ Specie.Block.MatEvents.MatEvent t H h segs (coins (RingModel.slotOf 7 hdr.height)))
    (HC : Specie.Block.RingCoinsCanon.CoinsCanon coins)

    (hffee : Q.F_FEE = 2)
    :
    (∃ bridge' : BridgeM,
    BridgeInv Q H bridge' ∧ BodyEnvelopeOk launchEnvelope body ∧
    ValidBlock Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
      (Specie.Machines.DecodeRefinement.decodeCheckedBody base) powValidOfModel (RingModel.ringPopM 7) (RingModel.ringStepM 7)
      (RingModel.ringRootM 7 PZ) (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx st hdr body
      (Specie.Protocol.ExecLink.nextState H st body)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))
    ∧ Specie.Block.RingCoinsCanon.CoinsCanon (coinsNext 7 coins hdr.height body.coinbase)
    ∧ (∀ i, i < (delRows t (t.T - 1)).length →
        ∃ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (j0 jd jsel : Nat),
          body.txs[k]? = some tx
          ∧ (delRows t (t.T - 1))[i]? = some (jsel * h) ∧ j0 ≤ jsel ∧ jsel ≤ jd
          ∧ ((tx.kind = .spend ∧ V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0)))
            ∨ (∃ a o mc, tx.kind = .lock a o mc
                ∧ Specie.Machines.TxParse.Shape t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead
                      (Specie.Machines.DigestStructural.withCid tx (word t (Specie.Block.LaneSelection.laneFn C.block i + 1) 12))
                      (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)))
            ∨ (∃ cid pr, tx.kind = .register cid pr
                ∧ V3.ShapeV3 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0)))))
    ∧ ∀ i (h2 : i < (groupRows t t.T).length),
        ∃ (k p : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (inp : Input Specie.Protocol.SigVerifyInst.SigWitness)
          (j0 jd jsel : Nat),
          body.txs[k]? = some tx
          ∧ tx.inputs[p]? = some inp ∧ p = jsel - j0 ∧ p < tx.inputs.length
          ∧ (delRows t (t.T - 1))[i]? = some (jsel * h) ∧ j0 ≤ jsel ∧ jsel ≤ jd
          ∧ rootAt t ((groupRows t t.T)[i]) = inp.coin.owner
          ∧ ((tx.kind = Protocol.Kind.spend ∧ V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0))) (Specie.Protocol.SigVerifyInst.sigAt t i))
            ∨ (∃ a o mc, tx.kind = .lock a o mc
                ∧ Specie.Machines.TxParse.Shape t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead
                      (Specie.Machines.DigestStructural.withCid tx (word t (Specie.Block.LaneSelection.laneFn C.block i + 1) 12))
                      (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)))
                    (Specie.Protocol.SigVerifyInst.sigAt t i))
            ∨ (∃ cid pr, tx.kind = .register cid pr
                ∧ V3.ShapeV3 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0))) (Specie.Protocol.SigVerifyInst.sigAt t i))))
    ∧ ∀ r ∈ body.releases, r.gross ≤ Q.A_MAX := by
  have GB : Specie.Block.BridgeAccept.ReleasesGrossBounded Q body :=
    fun r hr => (N.release_amounts r hr).2.1
  refine ⟨?_, GB⟩
  exact validBlock_from_field_events_at_concrete_pow (hlast := hlast) (hda := hda) Q H BV base ctx st hdr body C N I BE hmint V F
    hsegs2 hcap hamax hmaxio hfloor hdom hregfee hmaxcb coins inv ME MC MP MS MF MK Bk G SL WL hchidx
    signed same_hash same_txMessage tree_is_merkle no_leaf_field no_commit_field no_out_commit_field Mat
    no_zero_commit no_zero_release no_zero_output no_zero_coinbase no_zero_mint sig_perm_blocks no_forgery
    NI hsalt hst RA NE RE NM HC hffee

/-- The combined endpoint consuming the payload adapter; both parent and current bodies must decode. -/
theorem validBlock_at_concrete_pow_payload_specialized {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat ×
      List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release))
    (ctx : Context Specie.Protocol.SigVerifyInst.SigWitness RingModel.RingM BridgeM) (st : State) (hdr : Protocol.Header)
    (body : Body Specie.Protocol.SigVerifyInst.SigWitness)
    (C : ComponentProofs t segs h n E PZ bhdr hdr ctx.parent.stateRoot)
    (N : NativeChecks Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf (decodeCheckedWire base)
      powValidOfModel (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ) (BridgeStepM Q H) (bridgeRootM Q H)
      (ReleaseAcceptedM Q H BV) ctx hdr body)
    (I : BridgeInv Q H ctx.bridge)
    (BE : BridgeEvidence Q H BV PZ t hdr body ctx.bridge)
    (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (V : ValidParent Q H headerIdOf (Specie.Machines.DecodeRefinement.decodeCheckedBody base) (RingModel.ringRootM 7 PZ)
      (bridgeRootM Q H) ctx st hdr)
    (F : ProtocolFormulas H)
    (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824)
    (hamax : Q.A_MAX = 4294967295) (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (hregfee : Q.REGISTRATION_FEE = 210000) (hmaxcb : Q.MAXCB = 2)
    (hrules : Q.ACCEPTED_RULES = [1])
    (hasert : H.asertNbits = fun aTime pTime pHeight =>
      Specie.Block.AsertSpec.asertNbitsAdapter Specie.Block.AsertSpec.katHalflife Specie.Block.AsertSpec.katInterval Specie.Block.AsertSpec.katAnchorHeight
        Specie.Block.AsertSpec.katAnchorTarget Specie.Block.AsertSpec.katAnchorTarget aTime pTime pHeight)
    (coins : RingCoins)
    (inv : RingInv H coins ctx.ring)
    (ME : Specie.Machines.WotsEndpoint.EndpointMod t) (MC : Specie.Machines.WotsChecksum.ChecksumMod t)
    (MP : Specie.Machines.WotsPacking.PackingMod t) (MS : Specie.Machines.WotsSponge.SpongeMod t) (MF : Specie.Machines.WotsEndsFold.EndsFoldMod t)
    (MK : Specie.Machines.WotsChainEndpoint.KpwMod t) (Bk : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (G : ∀ g, g < n → Specie.Machines.WotsChecksum.GroupLayout t (g * 256))
    (SL : ∀ g, g < n → Specie.Machines.WotsSponge.SpongeLayout t (g * 256))
    (WL : ∀ g, g < n → ∀ j, j < 16 → Specie.Machines.WotsPacking.WordLayout t (g * 256 + 8 * j))
    (hchidx : ∀ g, g < n → ∀ k, k ≤ 132 → t.pp (g * 256 + k) 43 = (k : Int))
    (signed : Word → Word → Prop) (same_hash : H.P = PZ)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage E PZ)
    (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle PZ 30 s)
    (no_leaf_field : Specie.Machines.LeafConversion.NoLeafFieldCollision t H body)
    (no_commit_field : Specie.Machines.CommitConversion.NoCommitFieldCollision t H h segs body)
    (no_out_commit_field : Specie.Machines.CommitConversion.NoOutCommitFieldCollision t H h segs body)
    (Mat : Specie.Block.RingMaterialization.MaturedMaterialized body ctx.ring hdr.height)
    (no_zero_commit : ∀ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness), body.txs[k]? = some tx →
      ∀ inp ∈ tx.inputs, commit H inp.coin ≠ ZERO)
    (no_zero_release : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (no_zero_output : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (no_zero_coinbase : ∀ c ∈ body.coinbase, commit H c ≠ ZERO)
    (no_zero_mint : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a cid mc, tx.kind = .lock a cid mc → mc ≠ ZERO)
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_forgery : ¬ SigForgery t (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) (Specie.Protocol.SigVerifyInst.sigAt t) signed body)
    (NI : ¬ InnerFoldEvent C.block)
    (hsalt : ∀ (k : Nat) (c : Coin), body.coinbase[k]? = some c → ∀ i, Canon (c.salt i))
    (hst : Specie.Block.PathConversion.StateCanon st)
    (RA : NoCbFieldEvents t H h segs body)
    (NE : NoCollisionEvents (hgt := hdr.height) t E Q H h segs st body)
    (RE : Specie.Block.RingPathEvents.RingPathEvidence t hdr ctx.parent.ringRoot ctx.ring
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))))
    (NM : ¬ Specie.Block.MatEvents.MatEvent t H h segs (coins (RingModel.slotOf 7 hdr.height)))
    (HC : Specie.Block.RingCoinsCanon.CoinsCanon coins)
    {H₀ : Prim} {LE : CV2.LeafEnc Specie.Protocol.SigVerifyInst.SigWitness} {mth : List (List CV2.Byte) → Word}
    {wordOf : CV2.BodyBytes → Word} {aMax : Nat}
    {midDec : CV2.BodyBytes → Option ((List Nat × List (Tx Specie.Protocol.SigVerifyInst.SigWitness)) × CV2.BodyBytes)}
    {relDec : CV2.BodyBytes → Option (List Release × CV2.BodyBytes)}
    {witDec : CV2.BodyBytes → Option (List CV2.WireWitness × CV2.BodyBytes)}
    {fbRoot : Word} {fbBytes fbLen : Int}
    (hH : H = Specie.Block.BodyWireDecode.withPayload H₀ LE mth wordOf aMax midDec relDec witDec fbRoot fbBytes fbLen)
    (hbase : base = Specie.Block.BodyWireDecode.baseOfBytesExact wordOf aMax midDec relDec witDec)
    {bsCur bsPar : CV2.BodyBytes} {dCur dPar : CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness}
    (hcur : Specie.Block.BodyWireDecode.decodeBodyExact wordOf aMax midDec relDec witDec bsCur = some dCur)
    (hcurW : body.words = Specie.Block.BodyWireDecode.encodeBodyBytes bsCur)
    (hpar : Specie.Block.BodyWireDecode.decodeBodyExact wordOf aMax midDec relDec witDec bsPar = some dPar)
    (hparW : ctx.parentBody.words = Specie.Block.BodyWireDecode.encodeBodyBytes bsPar)
    (wt : Trace) (CW : Specie.Block.WorkFieldLift.CanonW wt)
    (WM : Specie.Lift.SatAllModP wt Specie.Extracted.WorkIndex.allGates)
    (hwT : 0 < wt.T) {Tgt : Nat}
    (hnb : 0 ≤ hdr.nBits)
    (WW : Specie.Machines.WorkWeld.TargetWeld wt hdr.nBits.toNat Tgt)

    (hffee : Q.F_FEE = 2)
    :
    ((∃ bridge' : BridgeM,
    BridgeInv Q H bridge' ∧ BodyEnvelopeOk launchEnvelope body ∧
    ValidBlock Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerIdOf
      (Specie.Machines.DecodeRefinement.decodeCheckedBody base) powValidOfModel (RingModel.ringPopM 7) (RingModel.ringStepM 7)
      (RingModel.ringRootM 7 PZ) (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx st hdr body
      (Specie.Protocol.ExecLink.nextState H st body)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase)
      (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))
    ∧ Specie.Block.RingCoinsCanon.CoinsCanon (coinsNext 7 coins hdr.height body.coinbase)
    ∧ (∀ i, i < (delRows t (t.T - 1)).length →
        ∃ (k : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (j0 jd jsel : Nat),
          body.txs[k]? = some tx
          ∧ (delRows t (t.T - 1))[i]? = some (jsel * h) ∧ j0 ≤ jsel ∧ jsel ≤ jd
          ∧ ((tx.kind = .spend ∧ V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0)))
            ∨ (∃ a o mc, tx.kind = .lock a o mc
                ∧ Specie.Machines.TxParse.Shape t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead
                      (Specie.Machines.DigestStructural.withCid tx (word t (Specie.Block.LaneSelection.laneFn C.block i + 1) 12))
                      (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)))
            ∨ (∃ cid pr, tx.kind = .register cid pr
                ∧ V3.ShapeV3 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ word t ((Specie.Block.LaneSelection.laneSelOfAir C.block).lane i + 2) 2989
                  = dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0)))))
    ∧ ∀ i (h2 : i < (groupRows t t.T).length),
        ∃ (k p : Nat) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (inp : Input Specie.Protocol.SigVerifyInst.SigWitness)
          (j0 jd jsel : Nat),
          body.txs[k]? = some tx
          ∧ tx.inputs[p]? = some inp ∧ p = jsel - j0 ∧ p < tx.inputs.length
          ∧ (delRows t (t.T - 1))[i]? = some (jsel * h) ∧ j0 ≤ jsel ∧ jsel ≤ jd
          ∧ rootAt t ((groupRows t t.T)[i]) = inp.coin.owner
          ∧ ((tx.kind = Protocol.Kind.spend ∧ V1.ShapeV1 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0))) (Specie.Protocol.SigVerifyInst.sigAt t i))
            ∨ (∃ a o mc, tx.kind = .lock a o mc
                ∧ Specie.Machines.TxParse.Shape t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead
                      (Specie.Machines.DigestStructural.withCid tx (word t (Specie.Block.LaneSelection.laneFn C.block i + 1) 12))
                      (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)))
                    (Specie.Protocol.SigVerifyInst.sigAt t i))
            ∨ (∃ cid pr, tx.kind = .register cid pr
                ∧ V3.ShapeV3 t h j0 jd (Specie.Block.LaneSelection.laneFn C.block i / h)
                ∧ Specie.Protocol.SigVerifyInst.NativeVerify PZ E inp.coin.owner
                    (dig (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0)
                      (Specie.Machines.DigestStructural.traceExp t h j0))) (Specie.Protocol.SigVerifyInst.sigAt t i))))
    ∧ ∀ r ∈ body.releases, r.gross ≤ Q.A_MAX)
    ∧ H.payloadRoot body.words = mth (CV2.payloadLeaves LE dCur)
    ∧ H.payloadBytes body.words = (bsCur.length : Int)
    ∧ H.payloadLen body.words = Specie.Block.BodyWireDecode.payloadVbytesOf dCur
    ∧ H.payloadRoot ctx.parentBody.words = mth (CV2.payloadLeaves LE dPar)
    ∧ H.payloadBytes ctx.parentBody.words = (bsPar.length : Int)
    ∧ H.payloadLen ctx.parentBody.words = Specie.Block.BodyWireDecode.payloadVbytesOf dPar
    ∧ dCur.projected = (body.coinbase.map (fun c => (c.amount, c.owner)), body.matured.map (·.2),
                        body.txs, body.releases)
    ∧ dPar.projected = (ctx.parentBody.coinbase.map (fun c => (c.amount, c.owner)),
                        ctx.parentBody.matured.map (·.2), ctx.parentBody.txs,
                        ctx.parentBody.releases)
    ∧ hdr.rulesVersion = 1
    -- spec: def:asert, def:nbits
    ∧ (2 ≤ hdr.height → ∀ a ∈ ctx.parent :: ctx.older, a.height = 1 →
        hdr.nBits = Specie.Block.AsertSpec.asertNbitsAdapter Specie.Block.AsertSpec.katHalflife Specie.Block.AsertSpec.katInterval
          Specie.Block.AsertSpec.katAnchorHeight Specie.Block.AsertSpec.katAnchorTarget Specie.Block.AsertSpec.katAnchorTarget
          a.nTime ctx.parent.nTime ctx.parent.height)
    ∧ (0 < Tgt ∧ ((hdr.nBits.toNat : Int) = hdr.nBits)
        ∧ Specie.Machines.PowSpec.targetOfNBits hdr.nBits.toNat = some Tgt
        ∧ (Specie.Machines.WorkUnique.workPiInt wt.pub_).toNat = Specie.Machines.WorkSpec.workFromTarget Tgt)
    ∧ (2 ≤ hdr.height → ∃ a ∈ ctx.parent :: ctx.older,
        a.height = 1 ∧ hdr.nBits = H.asertNbits a.nTime ctx.parent.nTime ctx.parent.height) := by
  subst hH
  have hmain := validBlock_at_concrete_pow_with_gross_bound (hlast := hlast) (hda := hda) Q _ BV base ctx st hdr body C N I BE hmint V F
    hsegs2 hcap hamax hmaxio hfloor hdom hregfee hmaxcb coins inv ME MC MP MS MF MK Bk G SL WL hchidx
    signed same_hash same_txMessage tree_is_merkle no_leaf_field no_commit_field no_out_commit_field Mat
    no_zero_commit no_zero_release no_zero_output no_zero_coinbase no_zero_mint sig_perm_blocks no_forgery
    NI hsalt hst RA NE RE NM HC hffee
  refine ⟨hmain, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcurW]; exact (Specie.Block.BodyWireDecode.withPayload_eqs hcur).1
  · rw [hcurW]; exact (Specie.Block.BodyWireDecode.withPayload_eqs hcur).2.1
  · rw [hcurW]; exact (Specie.Block.BodyWireDecode.withPayload_eqs hcur).2.2
  · rw [hparW]; exact (Specie.Block.BodyWireDecode.withPayload_eqs hpar).1
  · rw [hparW]; exact (Specie.Block.BodyWireDecode.withPayload_eqs hpar).2.1
  · rw [hparW]; exact (Specie.Block.BodyWireDecode.withPayload_eqs hpar).2.2
  ·
    refine Specie.Block.BodyWireDecode.projected_eq_body_of_decodeIdent
      (Specie.Block.BodyWireDecode.decodeIdentOfBytesExact hdr.rulesVersion hcur) ?_
    rw [← hbase, ← hcurW]; exact N.parses
  ·
    refine Specie.Block.BodyWireDecode.projected_eq_body_of_decodeIdent_body
      (Specie.Block.BodyWireDecode.decodeIdentOfBytesExact ctx.parent.rulesVersion hpar) ?_
    rw [← hbase, ← hparW]; exact V.parent_parses
  ·
    have hb := hmain.1.choose_spec
    exact Protocol.rulesVersion_eq_of_singleton hrules hb.2.2.1.version.2
  ·
    have hb := hmain.1.choose_spec
    intro h2 a ha h1
    rw [hb.2.2.1.difficulty.1 h2 a ha h1, hasert]
  ·
    have W7 := Specie.Block.WorkFieldLift.workSatZ_of_field CW WM
    exact ⟨(Specie.Machines.WorkWeld.workPi_is_header_work W7 hwT WW).1, Int.toNat_of_nonneg hnb, WW.decodes,
      (Specie.Machines.WorkWeld.workPi_is_header_work W7 hwT WW).2⟩
  ·
    intro h2
    have hb := hmain.1.choose_spec
    exact Protocol.Chain.difficulty_anchor ctx.parent hdr ctx.older
      hb.2.2.1.chain hb.2.2.1.covered hb.2.2.1.height hb.2.2.1.difficulty.1 h2

/-- Block validity and ring preservation with structural and collision premises as separate hypotheses. -/
theorem validBlock_and_ring_of_unbundled {t : Trace} {segs h n : Nat}
    {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {Sig : Type}
    {bhdr : Specie.Premises.Header}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig)
    (bridge' : Bridge)
    (C : Specie.Block.BlockComposition.ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (same_hash : H.P = P)
    (same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage E P)
    (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle P 30 s)
    (no_zero_commit : ∀ (k : Nat) (tx : Tx Sig), body.txs[k]? = some tx →
      ∀ inp ∈ tx.inputs, commit H inp.coin ≠ ZERO)
    (no_zero_release : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO)
    (no_zero_output : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (no_zero_coinbase : ∀ c ∈ body.coinbase, commit H c ≠ ZERO)
    (no_zero_mint : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a cid mc, tx.kind = .lock a cid mc → mc ≠ ZERO)
    (sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t)
    (no_txmessage_collision : ¬ Specie.Machines.DigestLink.TxMessageCollision
      (hgt := hdr.height) E P Q H body t h segs)
    (no_digest_fold_collision : ¬ Specie.Machines.DigestLink.DigestFoldCollision
      (hgt := hdr.height) P Q H body t h segs)
    (no_path_collision : ¬ Specie.Machines.StateSeq.RpPathCollision t P h st segs)
    (no_op_fold_collision : ¬ Specie.Protocol.ExecLink.OpFoldCollision t P H body)
    (no_leaf_collision : ¬ Specie.Protocol.ExecLink.LeafCollision t P H body)
    (no_commit_collision : ¬ Specie.Protocol.ExecLink.CommitCollision t P H h segs body)
    (no_out_commit_collision : ¬ Specie.Protocol.ExecLink.OutCommitCollision t P H h segs body)
    (no_lock_right_collision : ¬ Specie.Machines.DigestStructural.LockRightCollision t P H h segs body)
    (no_reg_right_collision : ¬ Specie.Machines.DigestStructural.RegRightCollision t P H h segs body)
    (no_sig_fold_collision : ¬ Specie.Machines.SigState.SigFoldCollision t P
      (Specie.Machines.SigState.msgOfGroup t))
    (no_lock_fold_collision : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (N : Specie.Block.BlockComposition.NativeChecks Q H SigVerify headerId decode PoWValid
      (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot
      ReleaseAccepted ctx hdr body)
    (NB : Specie.Block.BlockComposition.NativeBridge BridgeStep bridgeRoot ReleaseAccepted ctx hdr body
      bridge')
    (V : Specie.Block.BlockComposition.ValidParent Q H headerId decode (RingModel.ringRootM 7 P)
      bridgeRoot ctx st hdr)
    (F : Specie.Block.BlockComposition.ProtocolFormulas H)
    (hold : Specie.Machines.CoinbaseLink.leafOld t P
      = RingModel.leafOf P (RingModel.ringPopM 7 ctx.ring hdr.height))
    (hnew : Specie.Machines.CoinbaseLink.leafNew t P
      = RingModel.leafOf P (body.coinbase.map (fun c => commit H c)))
    (no_cb_pair_collision : ¬ Specie.Machines.CoinbaseLink.CbPairCollision t P H body)
    (no_cb_hash_event : ¬ Specie.Machines.CoinbaseLink.CbHashEvent t P H body)
    (no_cb_commit_collision : ¬ Specie.Machines.CoinbaseLink.CbCommitCollision t P H h segs body)
    (no_cb_empty_event : ¬ Specie.Machines.CoinbaseLink.CbEmptyEvent t P H body)
    (no_cb_overflow_event : ¬ Specie.Machines.CoinbaseLink.CbOverflowEvent t P H body)
    (Rn : Specie.Block.BlockComposition.RunAssumptions t P H h segs body st)
    (hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824)
    (hamax : Q.A_MAX = 4294967295) (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32)
    (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400)
    (hlast : Q.DOM_LAST_OUTPUT = 1279349588)
    (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (hregfee : Q.REGISTRATION_FEE = 210000) (hmaxcb : Q.MAXCB = 2)
    (coins : Specie.Block.BlockComposition.RingCoins)
    (Rm : Specie.Block.BlockComposition.MatAssumptions t P H h segs (coins (RingModel.slotOf 7 hdr.height)))
    (inv : Specie.Block.BlockComposition.RingInv H coins ctx.ring)
    (hsecsum : Specie.Machines.SecFeeSum.feeTotal t h segs
      = (body.txs.map (fun tx => H.secFee hdr.height (sumIn tx))).sum)
    (hffee : Q.F_FEE = 2) :
    ValidBlock Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7)
        (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted
        ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body)
        (Specie.Block.BlockComposition.ringNext 7 ctx.ring hdr.height
          (body.coinbase.map (fun c => commit H c))) bridge'
      ∧ Specie.Block.BlockComposition.RingInv H
          (Specie.Block.BlockComposition.coinsNext 7 coins hdr.height body.coinbase)
          (Specie.Block.BlockComposition.ringNext 7 ctx.ring hdr.height
            (body.coinbase.map (fun c => commit H c))) :=
  have hpar : ctx.parent.ringRoot = RingModel.ringRootM 7 P ctx.ring := V.parent_ring.symm
  have hpush : Specie.Block.BlockComposition.ringNext 7 ctx.ring hdr.height
        (body.coinbase.map (fun c => commit H c))
      = Specie.Block.RingPathWitness.pushAt ctx.ring hdr.height
        (body.coinbase.map (fun c => commit H c)) := rfl
  have hring : hdr.ringRoot = RingModel.ringRootM 7 P
      (Specie.Block.BlockComposition.ringNext 7 ctx.ring hdr.height
        (body.coinbase.map (fun c => commit H c))) := by
    obtain ⟨r, hstep, hroot⟩ := N.ring_root
    have hstep' : r = Specie.Block.BlockComposition.ringNext 7 ctx.ring hdr.height
        (body.coinbase.map (fun c => commit H c)) := hstep
    rw [hroot, hstep']
  Specie.Block.BlockComposition.validBlock_scaffold Q H SigVerify sigAt headerId decode PoWValid
    BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C
    { same_hash := same_hash, same_txMessage := same_txMessage,
      no_txmessage_collision := no_txmessage_collision,
      no_digest_fold_collision := no_digest_fold_collision, tree_is_merkle := tree_is_merkle,
      no_path_collision := no_path_collision, no_op_fold_collision := no_op_fold_collision,
      no_leaf_collision := no_leaf_collision, no_commit_collision := no_commit_collision,
      no_out_commit_collision := no_out_commit_collision,
      no_lock_right_collision := no_lock_right_collision,
      no_reg_right_collision := no_reg_right_collision, no_zero_commit := no_zero_commit,
      no_zero_release := no_zero_release, no_zero_output := no_zero_output,
      no_zero_coinbase := no_zero_coinbase, no_zero_mint := no_zero_mint,
      sig_perm_blocks := sig_perm_blocks, no_sig_fold_collision := no_sig_fold_collision,
      no_lock_fold_collision := no_lock_fold_collision }
    N NB V F
    (Specie.Block.RingPathWitness.ringWelds_of_model t P hdr ctx.parent.ringRoot ctx.ring
      (Specie.Block.BlockComposition.ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))
      (body.coinbase.map (fun c => commit H c)) hpar hold hnew hpush hring)
    { no_cb_pair_collision := no_cb_pair_collision, no_cb_hash_event := no_cb_hash_event,
      no_cb_commit_collision := no_cb_commit_collision, no_cb_empty_event := no_cb_empty_event,
      no_cb_overflow_event := no_cb_overflow_event }
    Rn hsegs hsegs2 hcap hamax hmaxio hfloor hdom hlast hda hregfee hmaxcb coins Rm inv
    hsecsum hffee

end Specie.Block.ConcreteBlock
