import Specie.Block.BridgeReleaseLink
import Mathlib.Tactic

/-!
Register transition: the fold's composed register proves the block's registration step.

The composed register (`wrap_composed_register`) proves an indexed splice of the registry: one fold
repoints the low leaf and another appends the new entry (anchor_genesis, mono 0, balance 0) at the
empty slot. `chain_id_fold24` derives the chain id from the seven registered parameters.
`RegisterWelds` has one field per circuit fact; `register_transition` composes them into the
model's `RegisterStepP` and the header's `bridgeRoot`, or a named encoding event.
The block side: the register tx's op-5 leaf is the block's one-op digest, which identifies the
aggregate's chain id (and so its parameters, up to a fold collision) with the wire's.
-/

set_option linter.unusedVariables false

namespace Specie.Block.BridgeRegisterLink
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Protocol Specie.Machines.BridgeModel Specie.Block.BlockComposition
  Specie.Block.BridgeLockLink Specie.Block.IndexedSplice

variable {Sig : Type}

/-- The op word `bridge_op_fold24` folds for an op-5 leaf: `[5, tx_index, 0^10]`. -/
def regOpWord (txi : Int) : Word := w fun i => if i = 0 then 5 else if i = 1 then txi else 0

theorem opLeaf_reg (H : Prim) (n : Nat) (r : Word) : opLeaf H 5 n 0 r = H.P (regOpWord n) r := by
  simp only [opLeaf, regOpWord]; apply congrArg (fun x => H.P x r); funext i; simp only [w]; split_ifs <;> norm_num

theorem regOpWord_inj (txi txi' : Int) (h : regOpWord txi = regOpWord txi') : txi = txi' := by
  have := congrFun h ⟨1, by decide⟩; simpa [regOpWord, w] using this

/-- Premise: one circuit fact per field of the composed register, over the entering state. -/
structure RegisterWelds (Q : Params) (H : Prim) (bridge : BridgeM) (hdr : Header) (t : Trace) where
  cid : Word
  params : RegParams
  cf_chain : chainIdFold Q H params = cid
  S : SpliceWelds H.P (regOps Q H params.anchorGenesis) bridge.reg cid
  nullIn : Word
  null_in_carried : nullIn = nullifierRootM H bridge.null
  txIndex : Int
  bdIn : Word
  bdOut : Word
  op_fold : bdOut = H.P bdIn (H.P (regOpWord txIndex) (H.P cid cid))
  -- Without this bound the op words could differ only by integer representation
  -- (mod p), making the collision alternative unavoidable.
  txIndex_canon : 0 ≤ txIndex ∧ txIndex < 2130706433
  bd_in_zero : bdIn = ZERO
  bd_out_weld : bdOut = traceDigest t
  bridge_root : hdr.bridgeRoot = H.P (H.P (H.P S.rootOut nullIn) (limb0 Q.DOM_BRIDGE_ROOT)) (traceDigest t)

/-- The registry after the registration splice. -/
def afterRegister {Q : Params} {H : Prim} {bridge : BridgeM} {hdr : Header} {t : Trace} (R : RegisterWelds Q H bridge hdr t) : RegistryM :=
  spliceMap (regOps Q H R.params.anchorGenesis) bridge.reg R.S.j R.S.low R.S.l R.cid
def afterParams {Q : Params} {H : Prim} {bridge : BridgeM} {hdr : Header} {t : Trace} (R : RegisterWelds Q H bridge hdr t) : Nat → Option RegParams :=
  fun k => if k = R.S.j then some R.params else bridge.params k
/-- The registry splice facts a registration attests. -/
def RegFacts {Q : Params} {H : Prim} {bridge : BridgeM} {hdr : Header} {t : Trace} (R : RegisterWelds Q H bridge hdr t) : Prop :=
  bridge.reg R.S.low = some R.S.l ∧ bridge.reg R.S.j = none ∧ (∀ k, k < R.S.j → bridge.reg k ≠ none) ∧ R.S.j < 2 ^ 30
    ∧ (∀ k l', bridge.reg k = some l' → l'.chainId ≠ R.cid)

/-- The registration is the model's register step, or an encoding event. -/
theorem register_transition (Q : Params) (H : Prim) (bridge : BridgeM) (hp : Prefix bridge.reg) (hdr : Header) (t : Trace)
    (R : RegisterWelds Q H bridge hdr t) (hs : Sorted (regOps Q H R.params.anchorGenesis) bridge.reg) :
    (RegisterStepP bridge.reg bridge.params R.cid R.params (afterRegister R) (afterParams R)
        ∧ hdr.bridgeRoot = bridgeRootM Q H ⟨afterRegister R, bridge.null, afterParams R, traceDigest t⟩ ∧ RegFacts R)
    ∨ (∃ e', bridge.reg R.S.low = some e' ∧ regLeaf Q H R.S.l = regLeaf Q H e' ∧ R.S.l ≠ e')
    ∨ (bridge.reg R.S.low = none ∧ regLeaf Q H R.S.l = ZERO)
    ∨ (regLeaf Q H ((regOps Q H R.params.anchorGenesis).repoint R.S.l R.S.j R.cid) = ZERO)
    ∨ (∃ e'', bridge.reg R.S.j = some e'' ∧ regLeaf Q H e'' = ZERO) := by
  rcases registerStep_of_splice Q H bridge.reg hp R.params.anchorGenesis hs R.cid R.S with ⟨⟨habsR, j, low, e, hf, hc, hl, hmap⟩, hroot, hlow, hj, hfresh, hcap, habs⟩ | h | h | h | h
  · left
    refine ⟨⟨habsR, j, low, e, hf, hc, hl, hmap, ?_⟩, ?_, ⟨hlow, hj, hfresh, hcap, habs⟩⟩
    ·
      have hjj : j = R.S.j := by
        by_contra hne
        have h1 := congrFun hmap j
        simp only [spliceMap, eq_self_iff_true, if_true] at h1
        rw [if_neg hne] at h1
        by_cases hjl : j = R.S.low
        · have := hf.1; rw [hjl, hlow] at this; simp at this
        · rw [if_neg hjl, hf.1] at h1; simp at h1
      subst hjj; rfl
    · simp only [bridgeRootM, bridgeStateRootM, afterRegister]
      rw [R.bridge_root, hroot, R.null_in_carried]
  · right; left; exact h
  · right; right; left; exact h
  · right; right; right; left; exact h
  · right; right; right; right; exact h

/-- For a one-register body, the block's op digest is the wire's op-5 leaf folded onto ZERO. -/
theorem register_digest_value {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (M : ModPremises t segs h E P) (Bd : Specie.Machines.BridgeOpFold.BdSat t) (Fb : Specie.Machines.BridgeOpFold.BdPermFaithful t P) (Fo : Specie.Machines.OpDigest.OpPermFaithful t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p)
    (hU : Specie.Machines.BridgeOpFold.BdUnique t) :
    (fun i : Fin 12 => t.pub_ (120 + i)) = H.P ZERO (opLeaf H 5 (k + 1) 0 (H.P cid cid)) := by
  obtain ⟨j, hj, hg, hw, hr⟩ := Specie.Machines.TxWindows.spec_segment M H hP b hlink hncl _ (Specie.Machines.TxWindows.register_spec_mem H b k tx htx cid p hk)
  have S := parseSat M
  have h2 := M.layout.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hpad := M.hpad
  have hr1 : j * h + 1 < t.T := Specie.Machines.TxWindows.row1_lt M j hj
  have hreg0 := (Specie.Machines.TxWindows.seg_class_of_spec M j hj hg _ hw).2.2.2.2.1 rfl
  have hreg1 : t.main (j * h + 1) 4376 = 1 := by
    rw [Specie.Machines.Grammar.reg_const M.layout S.hold_reg j hj (hT M) (j * h + 1) (by omega) (by omega)]; exact hreg0
  obtain ⟨_, hins, _⟩ := Specie.Machines.DigestStructural.bridge_row_facts M (j * h + 1) hr1 (Or.inr hreg1)
  have hlock0 : t.main (j * h + 1) 4374 = 0 := by
    have hpart := Specie.Machines.Grammar.partition S.partition (j * h + 1) hr1
    obtain ⟨ba, bd, bi, bm, bl, _, bg⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h + 1) hr1
    rcases bl with h0 | h1
    · exact h0
    · exfalso; rw [hreg1, h1] at hpart; rcases ba with x | x <;> linarith [Specie.Machines.TxWindows.b01 bd, Specie.Machines.TxWindows.b01 bi, Specie.Machines.TxWindows.b01 bm]
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by
    rw [M.layout.sc1, if_pos ⟨by omega, by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have hgate : Specie.Machines.BridgeOpFold.bdGate t (j * h + 1) ≠ 0 := by
    simp only [Specie.Machines.BridgeOpFold.bdGate]; rw [hsc1, hreg1, hlock0]
    have := (Specie.Machines.Grammar.class_bools S.bools (j * h + 1) hr1).2.2.2.2.2.1
    rcases this with x | x <;> rw [x] <;> norm_num
  rw [Specie.Machines.BridgeOpFold.bdacc_single Bd Fb Fo (j * h + 1) (by omega) hgate (hU.k1 _ hr1 hgate), hw, hr]
  simp [opLeaf, Specie.Protocol.ExecLink.specWord, hP]

/-- The collision events of the register's digest chain (fold, leaf, chain-id pair). -/
def RegisterFoldCollision (H : Prim) {Q : Params} {bridge : BridgeM} {hdr : Header} {t : Trace}
    (R : RegisterWelds Q H bridge hdr t) (cid : Word) (n : Nat) : Prop :=
  PCollision H ZERO (H.P (regOpWord n) (H.P cid cid)) ZERO (H.P (regOpWord R.txIndex) (H.P R.cid R.cid))
  ∨ PCollision H (regOpWord n) (H.P cid cid) (regOpWord R.txIndex) (H.P R.cid R.cid)
  ∨ PCollision H cid cid R.cid R.cid

/-- The wire's tx index and chain id are the aggregate's, or a fold collision occurs. -/
theorem register_wire_identified (Q : Params) (H : Prim) {bridge : BridgeM} {hdr : Header} {t : Trace}
    (R : RegisterWelds Q H bridge hdr t) (cid : Word) (n : Nat)
    (hdig : traceDigest t = H.P ZERO (opLeaf H 5 n 0 (H.P cid cid))) :
    (R.txIndex = n ∧ R.cid = cid) ∨ RegisterFoldCollision H R cid n := by
  have hagg : traceDigest t = H.P ZERO (H.P (regOpWord R.txIndex) (H.P R.cid R.cid)) := by
    rw [← R.bd_out_weld, R.op_fold, R.bd_in_zero]
  rw [opLeaf_reg] at hdig
  have h1 : H.P ZERO (H.P (regOpWord n) (H.P cid cid)) = H.P ZERO (H.P (regOpWord R.txIndex) (H.P R.cid R.cid)) := by
    rw [← hdig, hagg]
  by_cases c1 : H.P (regOpWord n) (H.P cid cid) = H.P (regOpWord R.txIndex) (H.P R.cid R.cid)
  · by_cases c2 : regOpWord n = regOpWord R.txIndex ∧ H.P cid cid = H.P R.cid R.cid
    · by_cases c3 : cid = R.cid
      · left; exact ⟨(regOpWord_inj _ _ c2.1).symm, c3.symm⟩
      · right; right; right; exact ⟨c2.2, Or.inl c3⟩
    · right; right; left; exact ⟨c1, by tauto⟩
  · right; left; exact ⟨h1, Or.inr c1⟩

theorem TxsStep_single_register (cid : Word) (p : RegParams) (r' : RegistryM) (ps' : Nat → Option RegParams) :
    ∀ (txs : List (Tx Sig)) (k : Nat) (r : RegistryM) (ps : Nat → Option RegParams) (tx : Tx Sig), txs[k]? = some tx → tx.kind = .register cid p →
      (∀ k' tx', txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend) → RegisterStepP r ps cid p r' ps' →
      TxsStep r ps txs r' ps'
  | [], k, r, ps, tx, htx, _, _, _ => by simp at htx
  | tx0 :: rest, 0, r, ps, tx, htx, hk, hothers, hst => by
    simp at htx; subst htx
    refine ⟨r', ps', by simp [TxStep, hk]; exact hst, ?_⟩
    apply TxsStep_spend
    intro tx' htx'
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp htx'
    exact hothers (n + 1) tx' (by simpa using hn) (by omega)
  | tx0 :: rest, k + 1, r, ps, tx, htx, hk, hothers, hst => by
    simp at htx
    refine ⟨r, ps, by simp [TxStep, hothers 0 tx0 (by simp) (by omega)], ?_⟩
    exact TxsStep_single_register cid p r' ps' rest k r ps tx htx hk (fun k' tx' h' hne => hothers (k' + 1) tx' (by simpa using h') (by omega)) hst

theorem bridgeLeaves_single_register (H : Prim) (txs : List (Tx Sig)) (k : Nat) (tx : Tx Sig) (htx : txs[k]? = some tx)
    (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p)
    (hothers : ∀ k' tx', txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend) :
    bridgeLeaves H txs [] = [opLeaf H 5 (k + 1) 0 (H.P cid cid)] := by
  simp only [bridgeLeaves, List.map_nil, List.append_nil]
  have hk' : k < txs.length := by
    by_contra hge; push_neg at hge; rw [List.getElem?_eq_none hge] at htx; exact absurd htx (by simp)
  apply flatMap_range_single _ k _ ?_ txs.length hk'
  · intro k' hk'' hne
    have htx' : txs[k']? = some txs[k'] := List.getElem?_eq_getElem hk''
    simp only [htx', bridgeOps, hothers k' txs[k'] htx' hne]
  · simp only [htx, bridgeOps, hk]

/-- For a one-register block, derives the bridge step and root from the components, or a collision. -/
theorem register_block_bridge_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {Ring Bridge : Type}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig) (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (ringPop : Ring → Int → List Word) (RingStep : Ring → Int → List Word → Ring → Prop)
    (ringRoot : Ring → Word) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig Ring Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : CryptoAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p)
    (hshape : body.releases = [] ∧ ∀ k' tx', body.txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend)
    (bridge : BridgeM) (hp : Prefix bridge.reg) (R : RegisterWelds Q H bridge hdr t)
    (hs : Sorted (regOps Q H R.params.anchorGenesis) bridge.reg) :
    (R.cid = cid ∧ R.params = p
        ∧ BridgeStepM Q H bridge body.txs body.releases ⟨afterRegister R, bridge.null, afterParams R, bridgeDigestM H body.txs body.releases⟩
        ∧ hdr.bridgeRoot = bridgeRootM Q H ⟨afterRegister R, bridge.null, afterParams R, bridgeDigestM H body.txs body.releases⟩
        ∧ RegFacts R)
    ∨ RegisterFoldCollision H R cid (k + 1)
    ∨ ChainIdFoldCollision Q H R.params p
    ∨ (∃ e', bridge.reg R.S.low = some e' ∧ regLeaf Q H R.S.l = regLeaf Q H e' ∧ R.S.l ≠ e')
    ∨ (bridge.reg R.S.low = none ∧ regLeaf Q H R.S.l = ZERO)
    ∨ (regLeaf Q H ((regOps Q H R.params.anchorGenesis).repoint R.S.l R.S.j R.cid) = ZERO)
    ∨ (∃ e'', bridge.reg R.S.j = some e'' ∧ regLeaf Q H e'' = ZERO) := by
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K.toStructAssumptions N (Specie.Machines.TxWindows.segs_pos_of_M C.block)
  have hU : Specie.Machines.BridgeOpFold.BdUnique t :=
    Specie.Machines.BridgeShape.bd_unique_of_body C.block H K.same_hash body hlink K.no_leaf_collision (Specie.Machines.BridgeShape.one_bridge_register H body k tx htx cid p hk hshape)
  have hdig : traceDigest t = H.P ZERO (opLeaf H 5 (k + 1) 0 (H.P cid cid)) :=
    register_digest_value C.block (Specie.Machines.BdLift.bd_of_M C.block) (AuthModP.perm_bd C.block) (AuthModP.perm_op C.block) H K.same_hash body hlink K.no_leaf_collision k tx htx cid p hk hU
  rcases register_wire_identified Q H R cid (k + 1) hdig with ⟨_, hcid⟩ | hfc
  · by_cases hpp : R.params = p
    · rcases register_transition Q H bridge hp hdr t R hs with ⟨hstep, hroot, hfacts⟩ | h | h | h | h
      · left
        have hdigM : bridgeDigestM H body.txs [] = traceDigest t := by
          rw [hdig, bridgeDigestM, bridgeLeaves_single_register H body.txs k tx htx cid p hk hshape.2]; rfl
        rw [hshape.1, hdigM]
        refine ⟨hcid, hpp, ?_, hroot, hfacts⟩
        refine ⟨afterRegister R, afterParams R, ?_, fun rl h => by simp at h, by simp only [ReleasesStep]; rw [hdigM]⟩
        rw [hcid, hpp] at hstep
        exact TxsStep_single_register cid p (afterRegister R) (afterParams R) body.txs k bridge.reg bridge.params tx htx hk hshape.2 hstep
      · right; right; right; left; exact h
      · right; right; right; right; left; exact h
      · right; right; right; right; right; left; exact h
      · right; right; right; right; right; right; exact h
    · right; right; left
      exact ⟨by rw [R.cf_chain, hcid, N.register_chain k tx htx cid p hk], hpp⟩
  · right; left; exact hfc

end Specie.Block.BridgeRegisterLink
