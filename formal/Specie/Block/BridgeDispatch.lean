import Specie.Block.BridgeLockLink
import Specie.Block.BridgeReleaseLink
import Specie.Block.BridgeRegisterLink
import Specie.Block.RegisterEnvelopeLink
import Specie.Block.BridgeInv
import Specie.Machines.ReleaseBody
import Specie.Block.SecFeeBody
import Mathlib.Tactic

/-!
Bridge dispatch: derives the three bridge conjuncts of `ValidBlock` for the concrete `BridgeModel`.

The conjuncts are the transition `bridge`, the header `bridge_root`, and each release's acceptance
`releases`. They are derived from the fold's evidence for each block shape: no bridge op
(identity slot), a lock, a release, or a registration. `BridgeEvidence` carries the body shape,
the aggregate's welds, the entering state's model invariants, and the exclusion of named
collision events.
`bridge_of_evidence` yields the `NativeBridge` the generic scaffold takes, and
`validBlock_scaffold_bridge` is that scaffold with the bridge conjuncts derived. One native fact
remains in the release shape: the wire release's chain equals the aggregate's (`chain_wire`).
-/

set_option linter.unusedVariables false

namespace Specie.Block.BridgeDispatch
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Protocol Specie.Machines.BridgeModel Specie.Block.BlockComposition
  Specie.Block.BridgeLockLink Specie.Block.BridgeReleaseLink Specie.Block.BridgeRegisterLink Specie.Block.IndexedSplice Specie.Block.BridgeInv
  Specie.Block.RegisterEnvelopeLink Specie.Block.BridgeEnvelope

variable {Sig : Type}

/-- Welds for a block with no bridge op: roots pass through and bind the header. -/
structure IdentityWelds (Q : Params) (H : Prim) (bridge : BridgeM) (hdr : Header) (t : Trace) where
  regIn : Word
  nullIn : Word
  reg_in_carried : regIn = registryRootM Q H bridge.reg
  null_in_carried : nullIn = nullifierRootM H bridge.null
  bridge_root : hdr.bridgeRoot = H.P (H.P (H.P regIn nullIn) (limb0 Q.DOM_BRIDGE_ROOT)) (traceDigest t)

/-- The fold's evidence for the block's bridge shape: none, lock, release or register. -/
inductive BridgeEvidence (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (P : Word → Word → Word) (t : Trace)
    (hdr : Header) (body : Body Sig) (bridge : BridgeM) : Type
  | none (hrel : body.releases = []) (hspend : ∀ (k : Nat) (tx : Tx Sig), body.txs[k]? = some tx → tx.kind = .spend)
      (I : IdentityWelds Q H bridge hdr t)
  | lock (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (a : Int) (o : MintOpening) (mc : Word) (hk : tx.kind = .lock a o mc)
      (hshape : body.releases = [] ∧ ∀ k' tx', body.txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend)
      (A : Specie.Machines.BridgeLockAgg.LockAgg) (m : Trace) (W : Specie.Machines.BridgeLockAgg.LockAggWelds A m P t)
      (R : LockRegWelds Q H P A bridge hdr t)
      -- Each excluded collision names a leaf or entry of this execution; the fold-collision event is
      -- excluded at the trace's unique bridge-gate row.
      (hnc : ¬ MintCollision Q H o (Specie.Machines.BridgeLockAgg.creditedOpening m)
        ∧ (∀ r0, r0 < t.T → Specie.Machines.BridgeOpFold.bdGate t r0 ≠ 0 → ¬ BridgeFoldCollision t H r0 A a mc)
        ∧ ¬ RegLeafZero H (H.P R.lo.entry.chainId (mutableWord Q H R.lo.entry.anchor R.lo.entry.mono R.lo.entry.balance))
            (H.P R.lo.entry.nextValue (limb0 R.lo.entry.nextIndex))
        ∧ ¬ ∃ e, bridge.reg (Specie.Machines.Merkle.idx R.bits 30) = some e ∧ RegLeafCollision Q H R.lo.entry e)
  | release (rl : Release) (hrel : body.releases = [rl]) (hspend : ∀ (k : Nat) (tx : Tx Sig), body.txs[k]? = some tx → tx.kind = .spend)
      (R : ReleaseWelds Q H BV bridge hdr t) (hsalt : ∀ nf, H.releaseSalt nf = H.P nf (limb0 Q.DOM_BRIDGE_SALT))
      (chain_wire : rl.chain = R.chain)
      (hnc : ¬ ReleaseFoldCollision Q H R rl body.txs.length
        ∧ ¬ (chainIdFold Q H R.params = ZERO)
        ∧ ¬ (∃ p0, bridge.params (Specie.Machines.Merkle.idx R.U.bits 30) = some p0 ∧ ChainIdFoldCollision Q H R.params p0)
        ∧ ¬ RegLeafZero H (H.P R.U.lo.entry.chainId (mutableWord Q H R.U.lo.entry.anchor R.U.lo.entry.mono R.U.lo.entry.balance))
            (H.P R.U.lo.entry.nextValue (limb0 R.U.lo.entry.nextIndex))
        ∧ ¬ (∃ e, bridge.reg (Specie.Machines.Merkle.idx R.U.bits 30) = some e ∧ RegLeafCollision Q H R.U.lo.entry e)
        ∧ ¬ (∃ l', bridge.null R.S.low = some l' ∧ nullLeaf H R.S.l = nullLeaf H l' ∧ R.S.l ≠ l')
        ∧ ¬ (bridge.null R.S.low = none ∧ nullLeaf H R.S.l = ZERO)
        ∧ ¬ (nullLeaf H ((nullOps H).repoint R.S.l R.S.j (nfKey Q H R.chain R.nf)) = ZERO)
        ∧ ¬ (∃ l'', bridge.null R.S.j = some l'' ∧ nullLeaf H l'' = ZERO)
        ∧ ¬ (nfKey Q H R.chain R.nf = ZERO))
  | register (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p)
      (hshape : body.releases = [] ∧ ∀ k' tx', body.txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend)
      (R : RegisterWelds Q H bridge hdr t)
      (RE : RegisterEnvelopeWelds R)
      (hnc : ¬ RegisterFoldCollision H R cid (k + 1) ∧ ¬ ChainIdFoldCollision Q H R.params p
        ∧ ¬ (∃ e', bridge.reg R.S.low = some e' ∧ regLeaf Q H R.S.l = regLeaf Q H e' ∧ R.S.l ≠ e')
        ∧ ¬ (bridge.reg R.S.low = none ∧ regLeaf Q H R.S.l = ZERO)
        ∧ ¬ (regLeaf Q H ((regOps Q H R.params.anchorGenesis).repoint R.S.l R.S.j R.cid) = ZERO)
        ∧ ¬ (∃ e'', bridge.reg R.S.j = some e'' ∧ regLeaf Q H e'' = ZERO)
        ∧ ¬ (chainIdFold Q H R.params = ZERO))

/-- Every `BridgeEvidence` case pins the release list, so a block has at most one release. -/
theorem releases_length_le_one {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop}
    {P : Word → Word → Word} {t : Trace} {hdr : Header} {body : Body Sig} {bridge : BridgeM}
    (BE : BridgeEvidence Q H BV P t hdr body bridge) : body.releases.length ≤ 1 := by
  cases BE with
  | none hrel hspend I => rw [hrel]; simp
  | lock k tx htx a o mc hk hshape A m W R hnc => rw [hshape.1]; simp
  | release rl hrel hspend R hsalt chain_wire hnc => rw [hrel]; simp
  | register k tx htx cid p hk hshape R RE hnc => rw [hshape.1]; simp

/-- The bridge digest of an all-spend transaction list with no releases is zero. -/
theorem bridgeDigestM_none (H : Prim) (txs : List (Tx Sig)) (hspend : ∀ (k : Nat) (tx : Tx Sig), txs[k]? = some tx → tx.kind = .spend) :
    bridgeDigestM H txs [] = ZERO := by
  simp only [bridgeDigestM, bridgeLeaves, List.map_nil, List.append_nil]
  rw [flatMap_range_nil _ txs.length (fun k hk => by
    have htx : txs[k]? = some txs[k] := List.getElem?_eq_getElem hk
    simp only [htx, bridgeOps, hspend k _ htx])]
  rfl

/-- From the evidence, a next bridge state satisfying `NativeBridge` and `BridgeInv`. -/
theorem bridge_of_evidence {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {Ring : Type}
    (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig) (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (ringPop : Ring → Int → List Word) (RingStep : Ring → Int → List Word → Ring → Prop)
    (ringRoot : Ring → Word)
    (ctx : Context Sig Ring BridgeM) (st : State) (hdr : Header) (body : Body Sig)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : CryptoAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx hdr body)
    (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (I : BridgeInv Q H ctx.bridge)
    (BE : BridgeEvidence Q H BV P t hdr body ctx.bridge) :
    ∃ bridge' : BridgeM, NativeBridge (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx hdr body bridge' ∧ BridgeInv Q H bridge' := by
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx st hdr body ctx.bridge C K.toStructAssumptions N (Specie.Machines.TxWindows.segs_pos_of_M C.block)
  cases BE with
  | none hrel hspend Iw =>
    have hno := Specie.Machines.BridgeShape.no_bridge_row C.block H K.same_hash body hlink K.no_leaf_collision (Specie.Machines.BridgeShape.no_bridge_body H body hrel hspend)
    have hT : 0 < t.T := by have := C.block.hpad; omega
    have hdig : traceDigest t = ZERO := Specie.Machines.BridgeOpFold.bdacc_none (Specie.Machines.BdLift.bd_of_M C.block) hT hno
    refine ⟨⟨ctx.bridge.reg, ctx.bridge.null, ctx.bridge.params, ZERO⟩, ⟨?_, ?_, ?_⟩, { I with }⟩
    · intro r hr; rw [hrel] at hr; simp at hr
    · rw [hrel]
      refine ⟨ctx.bridge.reg, ctx.bridge.params, TxsStep_spend _ _ body.txs (fun tx htx => by
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp htx; exact hspend k tx hk), fun rl h => by simp at h, ?_⟩
      simp only [ReleasesStep]; rw [bridgeDigestM_none H body.txs hspend]
    · simp only [bridgeRootM, bridgeStateRootM]
      rw [Iw.bridge_root, hdig, Iw.reg_in_carried, Iw.null_in_carried]
  | lock k tx htx a o mc hk hshape A m W R hnc =>
    obtain ⟨js, hjs, hj1, hl, hsh⟩ := Specie.Machines.TxWindows.lock_window C.block (Specie.Machines.RailsLift.txidx_of_M C.block) H K.same_hash body hlink K.no_leaf_collision k tx htx a o mc hk
    obtain ⟨j0, jd, Sh, _⟩ := Specie.Machines.TxToState.lock_delete_to_state C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block) (Specie.Block.BlockComposition.perm_blk C) (Specie.Machines.SigLift.sig_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.ap_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) C.batchLayout C.authLayout (Specie.Block.BlockComposition.perm_rsd C K.toStructAssumptions) (Specie.Block.BlockComposition.perm_msd C K.toStructAssumptions) (Specie.Block.BlockComposition.perm_ap C K.toStructAssumptions) K.no_sig_fold_collision K.no_lock_fold_collision js hjs hj1 hl
    obtain ⟨hx0, _, _⟩ := hsh j0 jd Sh
    rcases lock_block_bridge_derived Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
        ctx st hdr body ctx.bridge C K N hmint k tx htx a o mc hk Sh hjs hx0 hshape A m W ctx.bridge I.wf I.sentinel R with ⟨e, hreg, heq, _, hslot, hbal, hstep, hroot⟩ | hmc | hbf | hz | hcol
    · refine ⟨_, ⟨?_, hstep, hroot⟩, ?_⟩
      · intro r hr; rw [hshape.1] at hr; simp at hr
      · apply bridgeInv_lock Q H ctx.bridge I _ _ hslot
        intro e' he'; rw [hreg] at he'; simp at he'; subst he'
        rw [← hbal]; exact ⟨R.ln_canon.2.2.1, R.ln_canon.2.2.2.1⟩
    · exact absurd hmc hnc.1
    · obtain ⟨hr1, hgate⟩ := lock_gate_row C.block Sh hjs
      exact absurd hbf (hnc.2.1 _ hr1 hgate)
    · exact absurd hz hnc.2.2.1
    · exact absurd hcol hnc.2.2.2
  | release rl hrel hspend R hsalt chain_wire hnc =>
    rcases release_block_bridge_derived Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
        ctx st hdr body ctx.bridge C K N rl hrel hspend BV ctx.bridge I.wf I.nullPrefix I.nullSorted I.anchor I.sentinel R hsalt
        with ⟨hstep, hroot, hacc, ⟨e, hreg, heq, hbal⟩, hlow, hj, hfresh, hcap, habs⟩ | h | h | h | h | h | h | h | h | h
    · have hrl : { rl with chain := R.chain } = rl := by rw [← chain_wire]
      rw [hrl] at hstep hacc
      refine ⟨afterRelease R, ⟨?_, by rw [hrel]; exact hstep, hroot⟩, ?_⟩
      · intro r hr; rw [hrel] at hr; simp at hr; subst hr; exact hacc
      · have hi := slot_ne_zero_of_chain_ne_zero I.sentinel hreg (by
          rw [← heq, R.chain_debited, ← R.cf_chain]
          exact hnc.2.1)
        apply bridgeInv_release Q H ctx.bridge I _ R.gross hi ?_ R.S.j R.S.low R.S.l _ hlow hj hfresh habs R.S.gap hnc.2.2.2.2.2.2.2.2.2
        intro e' he'; rw [hreg] at he'; simp at he'; subst he'
        rw [← hbal]; exact ⟨R.U.ln_canon.2.2.1, R.U.ln_canon.2.2.2.1⟩
    · exact absurd h hnc.1
    · exact absurd h hnc.2.1
    · exact absurd h hnc.2.2.1
    · exact absurd h hnc.2.2.2.1
    · exact absurd h hnc.2.2.2.2.1
    · exact absurd h hnc.2.2.2.2.2.1
    · exact absurd h hnc.2.2.2.2.2.2.1
    · exact absurd h hnc.2.2.2.2.2.2.2.1
    · exact absurd h hnc.2.2.2.2.2.2.2.2.1
  | register k tx htx cid p hk hshape R RE hnc =>
    rcases register_block_bridge_derived Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
        ctx st hdr body ctx.bridge C K N k tx htx cid p hk hshape ctx.bridge I.regPrefix R (sorted_regOps_any Q H ZERO _ _ I.regSorted)
        with ⟨hcid, hpp, hstep, hroot, hlow, hj, hfresh, hcap, habs⟩ | h | h | h | h | h | h
    · refine ⟨_, ⟨?_, hstep, hroot⟩, ?_⟩
      · intro r hr; rw [hshape.1] at hr; simp at hr
      · have hv : ¬ isInf R.cid := by rw [isInf, ← R.cf_chain]; exact hnc.2.2.2.2.2.2
        exact bridgeInv_register Q H ctx.bridge I R.params R.cid R.cf_chain R.S.j R.S.low R.S.l hlow hj hfresh hcap habs R.S.gap hv
          (bridgeDigestM H body.txs body.releases)
    · exact absurd h hnc.1
    · exact absurd h hnc.2.1
    · exact absurd h hnc.2.2.1
    · exact absurd h hnc.2.2.2.1
    · exact absurd h hnc.2.2.2.2.1
    · exact absurd h hnc.2.2.2.2.2.1


/-- Every registration in the body satisfies the envelope eligibility rule. -/
theorem bodyEnvelopeOk_of_evidence {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {Ring : Type}
    (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig) (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (ringPop : Ring → Int → List Word) (RingStep : Ring → Int → List Word → Ring → Prop)
    (ringRoot : Ring → Word)
    (ctx : Context Sig Ring BridgeM) (st : State) (hdr : Header) (body : Body Sig)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : CryptoAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx hdr body)
    (I : BridgeInv Q H ctx.bridge)
    (BE : BridgeEvidence Q H BV P t hdr body ctx.bridge) :
    BodyEnvelopeOk launchEnvelope body := by
  cases BE with
  | none hrel hspend Iw => exact bodyEnvelopeOk_of_all_spend _ body hspend
  | release rl hrel hspend R hsalt chain_wire hnc => exact bodyEnvelopeOk_of_all_spend _ body hspend
  | lock k tx htx a o mc hk hshape A m W R hnc =>
    intro k' tx' cid' p' htx' hk'
    by_cases hkk : k' = k
    · subst hkk
      have htt : tx = tx' := Option.some_injective _ (htx.symm.trans htx')
      subst htt
      rw [hk] at hk'; simp at hk'
    · exact absurd (hshape.2 k' tx' htx' hkk) (by rw [hk']; simp)
  | register k tx htx cid p hk hshape R RE hnc =>
    intro k' tx' cid' p' htx' hk'
    by_cases hkk : k' = k
    · subst hkk
      have htt : tx = tx' := Option.some_injective _ (htx.symm.trans htx')
      subst htt
      rw [hk] at hk'
      simp only [Kind.register.injEq] at hk'
      obtain ⟨-, hpe⟩ := hk'
      subst hpe
      rcases Specie.Block.RegisterEnvelopeLink.wire_params_envelopeOk Q H SigVerify sigAt headerId decode PoWValid
          ringPop RingStep ringRoot (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
          ctx st hdr body ctx.bridge C K N k' tx htx cid p hk hshape ctx.bridge I.regPrefix R
          (sorted_regOps_any Q H ZERO _ _ I.regSorted) RE with
        henv | hc | hc | hc | hc | hc | hc
      · exact henv
      · exact absurd hc hnc.1
      · exact absurd hc hnc.2.1
      · exact absurd hc hnc.2.2.1
      · exact absurd hc hnc.2.2.2.1
      · exact absurd hc hnc.2.2.2.2.1
      · exact absurd hc hnc.2.2.2.2.2.1
    · exact absurd (hshape.2 k' tx' htx' hkk) (by rw [hk']; simp)

/-- The release-fee accumulator sum equals one `F_FEE` per wire release. -/
theorem relsum_of_evidence {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {Ring : Type}
    (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (ringPop : Ring → Int → List Word) (RingStep : Ring → Int → List Word → Ring → Prop)
    (ringRoot : Ring → Word)
    (ctx : Context Sig Ring BridgeM) (st : State) (hdr : Header) (body : Body Sig)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : CryptoAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx hdr body)
    (BE : BridgeEvidence Q H BV P t hdr body ctx.bridge) (hffee : Q.F_FEE = 2) :
    2 * (t.main (segs * h - 1) 5388 + t.main (segs * h - 1) 4375)
      = (body.releases.length : Int) * Q.F_FEE := by
  have h19 := C.block.h19
  have hsegs := Specie.Machines.TxWindows.segs_pos_of_M C.block
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot
    (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx st hdr body ctx.bridge C K.toStructAssumptions N hsegs
  have hcount := Specie.Machines.ReleaseBody.segTotal_of_body C.block H K.same_hash body hlink K.no_leaf_collision
  have htr := Specie.Machines.ReleaseCount.relacc_plus_srel C.block C.block.layout (Nat.mul_pos hsegs (by omega))
  rw [htr, hcount, hffee]; ring

/-- The block scaffold with bridge conjuncts derived, returning the next `BridgeInv`. -/
theorem validBlock_scaffold_bridge {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop)
    (ctx : Context Sig RingModel.RingM BridgeM) (st : State) (hdr : Header) (body : Body Sig)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : CryptoAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx hdr body)
    (I : BridgeInv Q H ctx.bridge)
    (BE : BridgeEvidence Q H BV P t hdr body ctx.bridge)
    (V : ValidParent Q H headerId decode (RingModel.ringRootM 7 P) (bridgeRootM Q H) ctx st hdr)
    (F : ProtocolFormulas H) (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) (Rc : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body) (Rn : RunAssumptions t P H h segs body st)
    (hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824) (hamax : Q.A_MAX = 4294967295)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q) (hregfee : Q.REGISTRATION_FEE = 210000)
    (hmaxcb : Q.MAXCB = 2) (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (coins : RingCoins) (Rm : MatAssumptions t P H h segs (coins (RingModel.slotOf 7 hdr.height))) (inv : RingInv H coins ctx.ring)
    (hffee : Q.F_FEE = 2)
    :
    ∃ bridge' : BridgeM, ValidBlock Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P)
      (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
      ∧ BridgeInv Q H bridge' ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))
      ∧ BodyEnvelopeOk launchEnvelope body := by
  classical
  obtain ⟨bridge', NB, I'⟩ := bridge_of_evidence Q H BV SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P)
    ctx st hdr body C K N hmint I BE
  have hmat := matured_leaves_derived Q H SigVerify sigAt headerId decode PoWValid (BridgeStepM Q H) (bridgeRootM Q H)
    (ReleaseAcceptedM Q H BV) ctx st hdr body bridge' C K.toStructAssumptions N V RW coins Rm inv hsegs
  have U := slot_facts_derived Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7)
    (RingModel.ringRootM 7 P) (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV) ctx st hdr body bridge'
    C K.toStructAssumptions N V Rn hmat hsegs
  have hsec := Specie.Block.SecFeeBody.hsecsum_body Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7)
    (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
    ctx st hdr body bridge' C K.toStructAssumptions N U hdom hlast hda F hsegs hamax hmaxio hfloor hregfee
  obtain ⟨hvb, hinv⟩ := validBlock_scaffold (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid (BridgeStepM Q H) (bridgeRootM Q H) (ReleaseAcceptedM Q H BV)
    ctx st hdr body bridge' C K.toStructAssumptions N NB V F RW Rc Rn hsegs hsegs2 hcap hamax hmaxio hfloor hdom hregfee hmaxcb coins Rm inv hsec
    hffee
  exact ⟨bridge', hvb, I', hinv,
    bodyEnvelopeOk_of_evidence Q H BV SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7)
      (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) ctx st hdr body C K N I BE⟩

end Specie.Block.BridgeDispatch
