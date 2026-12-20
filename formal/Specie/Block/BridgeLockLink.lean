import Specie.Machines.BridgeModel
import Specie.Block.BlockComposition
import Specie.Machines.BridgeShape
import Mathlib.Tactic

/-!
The lock transition: the fold's composed lock proves the registry's in-place credit of one entry,
and the header's `bridgeRoot` is the model's root of that credit.
The composed lock folds the old and new leaf up one Merkle path to the entering and leaving
registry roots, decodes both leaves to entries, welds every non-balance field old to new, and
welds the new balance to old plus the lock amount at full width. The nullifier set is unchanged,
and the header's `bridgeRoot` hashes the leaving roots with a domain tag and the block's bridge
op digest. Each `LockRegWelds` field restates one of those circuit facts; the theorems compose
them with the state tree's path lemmas and entry-encoding injectivity, up to a named hash
collision, to conclude the block's bridge step and root are the model's.
-/

set_option linter.unusedVariables false

namespace Specie.Block.BridgeLockLink
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Protocol Specie.Machines.BridgeModel Specie.Block.BlockComposition

/-- The entry and leaf decoded from a `registry_leaf24` component's public inputs. -/
structure RegDecode where
  entry : Entry
  leaf : Word

/-- Range conditions on an entry's integer fields, as the leaf AIR's limb checks enforce. -/
def canonEntry (e : Entry) : Prop :=
  0 ≤ e.mono ∧ e.mono < 4294967296 ∧ 0 ≤ e.balance ∧ e.balance < 18446744073709551616 ∧ 0 ≤ e.nextIndex ∧ e.nextIndex < 1073741824

/-- The credited amount as the lock pair's two 16-bit limbs reassemble it. -/
def aggAmount (A : Specie.Machines.BridgeLockAgg.LockAgg) : Int := limb A.aWord 0 + 65536 * limb A.aWord 1

/-- A registry-leaf preimage of ZERO, the empty slot's leaf. -/
def RegLeafZero (H : Prim) (x y : Word) : Prop := H.P x y = ZERO

/-- Two distinct entries with one leaf: a compression collision at one of four encoding levels. -/
def RegLeafCollision (Q : Params) (H : Prim) (e e' : Entry) : Prop :=
  PCollision H (H.P e.chainId (mutableWord Q H e.anchor e.mono e.balance)) (H.P e.nextValue (limb0 e.nextIndex))
    (H.P e'.chainId (mutableWord Q H e'.anchor e'.mono e'.balance)) (H.P e'.nextValue (limb0 e'.nextIndex))
  ∨ PCollision H e.chainId (mutableWord Q H e.anchor e.mono e.balance) e'.chainId (mutableWord Q H e'.anchor e'.mono e'.balance)
  ∨ PCollision H e.anchor (auxWord Q e.mono e.balance) e'.anchor (auxWord Q e'.mono e'.balance)
  ∨ PCollision H e.nextValue (limb0 e.nextIndex) e'.nextValue (limb0 e'.nextIndex)

/-- The one-limb word encoding is injective. -/
theorem limb0_inj (x y : Int) (h : limb0 x = limb0 y) : x = y := by
  have := congrFun h ⟨0, by decide⟩; simpa [limb0, w] using this

/-- The aux word determines `mono` and `balance` on in-range values. -/
theorem aux_inj (Q : Params) (m b m' b' : Int) (hm : 0 ≤ m ∧ m < 4294967296) (hm' : 0 ≤ m' ∧ m' < 4294967296)
    (hb : 0 ≤ b ∧ b < 18446744073709551616) (hb' : 0 ≤ b' ∧ b' < 18446744073709551616)
    (h : auxWord Q m b = auxWord Q m' b') : m = m' ∧ b = b' := by
  have h1 := congrFun h ⟨1, by decide⟩; have h2 := congrFun h ⟨2, by decide⟩
  have h3 := congrFun h ⟨3, by decide⟩; have h4 := congrFun h ⟨4, by decide⟩
  have h5 := congrFun h ⟨5, by decide⟩; have h6 := congrFun h ⟨6, by decide⟩
  simp [auxWord, w] at h1 h2 h3 h4 h5 h6
  constructor <;> omega

/-- Two canonical entries with one leaf are equal or collide at a named level. -/
theorem entry_of_leaf (Q : Params) (H : Prim) (e e' : Entry) (hc : canonEntry e) (hc' : canonEntry e')
    (h : regLeaf Q H e = regLeaf Q H e') : e = e' ∨ RegLeafCollision Q H e e' := by
  by_cases h1 : H.P e.chainId (mutableWord Q H e.anchor e.mono e.balance) = H.P e'.chainId (mutableWord Q H e'.anchor e'.mono e'.balance)
    ∧ H.P e.nextValue (limb0 e.nextIndex) = H.P e'.nextValue (limb0 e'.nextIndex)
  · by_cases h2 : e.chainId = e'.chainId ∧ mutableWord Q H e.anchor e.mono e.balance = mutableWord Q H e'.anchor e'.mono e'.balance
    · by_cases h3 : e.anchor = e'.anchor ∧ auxWord Q e.mono e.balance = auxWord Q e'.mono e'.balance
      · by_cases h4 : e.nextValue = e'.nextValue ∧ limb0 e.nextIndex = limb0 e'.nextIndex
        · left
          obtain ⟨hmono, hbal⟩ := aux_inj Q _ _ _ _ ⟨hc.1, hc.2.1⟩ ⟨hc'.1, hc'.2.1⟩ ⟨hc.2.2.1, hc.2.2.2.1⟩ ⟨hc'.2.2.1, hc'.2.2.2.1⟩ h3.2
          exact Entry.ext h2.1 h3.1 hmono hbal (limb0_inj _ _ h4.2) h4.1
        · right; right; right; right; exact ⟨h1.2, by tauto⟩
      · right; right; right; left; exact ⟨h2.2, by tauto⟩
    · right; right; left; exact ⟨h1.1, by tauto⟩
  · right; left; exact ⟨h, by tauto⟩


/-- Circuit facts of the composed lock's registry welds and component AIRs, one per field. -/
structure LockRegWelds (Q : Params) (H : Prim) (P : Word → Word → Word) (A : Specie.Machines.BridgeLockAgg.LockAgg) (bridge : BridgeM)
    (hdr : Header) (t : Trace) where
  lo : RegDecode
  ln : RegDecode
  regIn : Word
  regOut : Word
  nullIn : Word
  nullOut : Word
  lo_leaf : lo.leaf = regLeaf Q H lo.entry
  ln_leaf : ln.leaf = regLeaf Q H ln.entry
  lo_canon : canonEntry lo.entry
  ln_canon : canonEntry ln.entry
  sibs : Nat → Word
  bits : Nat → Int
  hb : ∀ l, l < 30 → bits l = 0 ∨ bits l = 1
  open_old : Specie.Machines.StateRail.pathRoot P lo.leaf sibs bits 30 = regIn
  open_new : Specie.Machines.StateRail.pathRoot P ln.leaf sibs bits 30 = regOut
  nc : ¬ Specie.Machines.Merkle.PathCollision P lo.leaf sibs bits (fun k => regLeafOf Q H (bridge.reg k)) 0 30
  reg_in_carried : regIn = registryRootM Q H bridge.reg
  null_in_carried : nullIn = nullifierRootM H bridge.null
  null_unchanged : nullOut = nullIn
  credited : lo.entry.chainId = A.creditedChain
  /-- The active row in BridgeBlock24Air constrains the chain and inverse column dot product. -/
  chain_inverse : ∃ inv : Word, (∑ i, A.creditedChain i * inv i) % (Specie.Poseidon2.p : Int) = 1
  same_chain : ln.entry.chainId = lo.entry.chainId
  same_anchor : ln.entry.anchor = lo.entry.anchor
  same_mono : ln.entry.mono = lo.entry.mono
  same_next_value : ln.entry.nextValue = lo.entry.nextValue
  same_next_index : ln.entry.nextIndex = lo.entry.nextIndex
  credit : ln.entry.balance = lo.entry.balance + aggAmount A
  aWord_pad : ∀ i : Fin 12, 2 ≤ i.val → A.aWord i = 0
  bridge_root : hdr.bridgeRoot = P (P (P regOut nullOut) (limb0 Q.DOM_BRIDGE_ROOT)) (fun i : Fin 12 => t.pub_ (120 + i))

/-- The bridge op digest a block trace exposes in its public inputs. -/
def traceDigest (t : Trace) : Word := fun i : Fin 12 => t.pub_ (120 + i)

/-- The header's bridge root equals the model's root after crediting the walked entry. -/
theorem lock_bridge_root (Q : Params) (H : Prim) {P : Word → Word → Word} (hP : H.P = P) (A : Specie.Machines.BridgeLockAgg.LockAgg)
    (bridge : BridgeM) (hwf : WF bridge.reg) (hdr : Header) (t : Trace) (R : LockRegWelds Q H P A bridge hdr t) :
    (∃ e, bridge.reg (Specie.Machines.Merkle.idx R.bits 30) = some e ∧ R.lo.entry = e ∧ e.chainId = A.creditedChain
        ∧ hdr.bridgeRoot = bridgeRootM Q H ⟨updateBalance bridge.reg (Specie.Machines.Merkle.idx R.bits 30) (· + aggAmount A), bridge.null, bridge.params, traceDigest t⟩)
    ∨ RegLeafZero H (H.P R.lo.entry.chainId (mutableWord Q H R.lo.entry.anchor R.lo.entry.mono R.lo.entry.balance))
        (H.P R.lo.entry.nextValue (limb0 R.lo.entry.nextIndex))
    ∨ ∃ e, bridge.reg (Specie.Machines.Merkle.idx R.bits 30) = some e ∧ RegLeafCollision Q H R.lo.entry e := by
  have hb := R.hb; have hopen := R.open_old; have hnew := R.open_new; have hnc := R.nc
  have hroot : Specie.Machines.StateRail.pathRoot P R.lo.leaf R.sibs R.bits 30 = Specie.Machines.Merkle.merkle P 30 (fun k => regLeafOf Q H (bridge.reg k)) := by
    rw [hopen, R.reg_in_carried, registryRootM, hP]
  rcases Specie.Machines.Merkle.path_opens (P := P) R.lo.leaf R.sibs R.bits (fun k => regLeafOf Q H (bridge.reg k)) 30 hb hroot with hleaf | hcol
  · rcases Option.eq_none_or_eq_some (bridge.reg (Specie.Machines.Merkle.idx R.bits 30)) with hreg | ⟨e, hreg⟩
    · right; left
      rw [hreg] at hleaf; simp only [regLeafOf] at hleaf
      rw [R.lo_leaf] at hleaf; exact hleaf
    · rw [hreg] at hleaf; simp only [regLeafOf] at hleaf
      rw [R.lo_leaf] at hleaf
      rcases entry_of_leaf Q H R.lo.entry e R.lo_canon (hwf _ e hreg) hleaf with heq | hcol
      · left
        refine ⟨e, hreg, heq, by rw [← heq, R.credited], ?_⟩
        have hupd := Specie.Machines.Merkle.path_update (P := P) R.lo.leaf R.ln.leaf R.sibs R.bits (fun k => regLeafOf Q H (bridge.reg k)) 30 hb hroot hnc
        have hln : R.ln.entry = { e with balance := e.balance + aggAmount A } := by
          apply Entry.ext <;> simp only [R.same_chain, R.same_anchor, R.same_mono, R.same_next_value, R.same_next_index, R.credit, heq]
        have hregOut : R.regOut = registryRootM Q H (updateBalance bridge.reg (Specie.Machines.Merkle.idx R.bits 30) (· + aggAmount A)) := by
          rw [← hnew, hupd, lock_root Q H bridge.reg _ e hreg, hP, R.ln_leaf, hln]
        simp only [bridgeRootM, bridgeStateRootM, traceDigest]
        rw [R.bridge_root, hP, hregOut, R.null_unchanged, R.null_in_carried]; rfl
      · right; right; exact ⟨e, hreg, hcol⟩
  · exact absurd hcol hnc


variable {Sig : Type}

/-- The aggregate's amount equals `a` when its word is the encoding of `a`. -/
theorem aggAmount_of (A : Specie.Machines.BridgeLockAgg.LockAgg) (a : Int) (h : A.aWord = amountWord a) : aggAmount A = a := by
  simp only [aggAmount, limb, h, amountWord, w, lo16, hi16]
  simp
  exact Int.emod_add_mul_ediv a 65536

/-- A body whose only bridge op is one lock has exactly that op's leaf. -/
theorem bridgeLeaves_single (H : Prim) (txs : List (Tx Sig)) (k : Nat) (tx : Tx Sig) (htx : txs[k]? = some tx)
    (a : Int) (o : MintOpening) (mc : Word) (hk : tx.kind = .lock a o mc)
    (hothers : ∀ k' tx', txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend) :
    bridgeLeaves H txs [] = [opLeaf H 3 (k + 1) 0 (H.P (amountWord a) mc)] := by
  simp only [bridgeLeaves, List.map_nil, List.append_nil]
  have hk' : k < txs.length := by
    by_contra hge; push_neg at hge; rw [List.getElem?_eq_none hge] at htx; exact absurd htx (by simp)
  apply flatMap_range_single _ k _ ?_ txs.length hk'
  · intro k' hk'' hne
    have htx' : txs[k']? = some txs[k'] := List.getElem?_eq_getElem hk''
    simp only [htx', bridgeOps, hothers k' txs[k'] htx' hne]
  · simp only [htx, bridgeOps, hk]

theorem TxsStep_spend (r : RegistryM) (ps : Nat → Option RegParams) : ∀ txs : List (Tx Sig), (∀ tx ∈ txs, tx.kind = .spend) → TxsStep r ps txs r ps
  | [], _ => ⟨rfl, rfl⟩
  | tx :: rest, h => ⟨r, ps, by simp [TxStep, h tx (by simp)], TxsStep_spend r ps rest (fun tx' h' => h tx' (by simp [h']))⟩

/-- The registry effect of a one-lock body is the credit of the opening's chain. -/
theorem TxsStep_single_lock (i : Nat) (a : Int) (o : MintOpening) (mc : Word) :
    ∀ (txs : List (Tx Sig)) (k : Nat) (r : RegistryM) (ps : Nat → Option RegParams) (tx : Tx Sig), txs[k]? = some tx → tx.kind = .lock a o mc →
      (∀ k' tx', txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend) → indexOf r o.chainId i →
      TxsStep r ps txs (updateBalance r i (· + a)) ps
  | [], k, r, ps, tx, htx, _, _, _ => by simp at htx
  | tx0 :: rest, 0, r, ps, tx, htx, hk, hothers, hi => by
    simp at htx; subst htx
    refine ⟨updateBalance r i (· + a), ps, by simp [TxStep, hk]; exact ⟨i, hi, rfl⟩, ?_⟩
    apply TxsStep_spend
    intro tx' htx'
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp htx'
    exact hothers (n + 1) tx' (by simpa using hn) (by omega)
  | tx0 :: rest, k + 1, r, ps, tx, htx, hk, hothers, hi => by
    simp at htx
    refine ⟨r, ps, by simp [TxStep, hothers 0 tx0 (by simp) (by omega)], ?_⟩
    exact TxsStep_single_lock i a o mc rest k r ps tx htx hk (fun k' tx' h' hne => hothers (k' + 1) tx' (by simpa using h') (by omega)) hi

/-- The one-lock body's bridge step holds for the credit at the registry index. -/
theorem bridgeStep_single_lock (Q : Params) (H : Prim) (b : BridgeM) (txs : List (Tx Sig)) (k : Nat) (tx : Tx Sig)
    (htx : txs[k]? = some tx) (a : Int) (o : MintOpening) (mc : Word) (hk : tx.kind = .lock a o mc)
    (hothers : ∀ k' tx', txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend) (i : Nat) (hi : indexOf b.reg o.chainId i) :
    BridgeStepM Q H b txs [] ⟨updateBalance b.reg i (· + a), b.null, b.params, bridgeDigestM H txs []⟩ :=
  ⟨updateBalance b.reg i (· + a), b.params, TxsStep_single_lock i a o mc txs k b.reg b.params tx htx hk hothers hi,
    fun rl h => by simp at h, rfl⟩

/-- The block's exposed digest equals the model's digest for a one-lock body. -/
theorem digest_single_lock {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (h3 : 3 ≤ h) (Od : Specie.Machines.OpDigest.OdSat t)
    (Bd : Specie.Machines.BridgeOpFold.BdSat t) (Fb : Specie.Machines.BridgeOpFold.BdPermFaithful t P) (Fo : Specie.Machines.OpDigest.OpPermFaithful t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (hncr : ¬ Specie.Machines.DigestStructural.LockRightCollision t P H h segs b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (a : Int) (o : MintOpening) (mc : Word)
    (hk : tx.kind = .lock a o mc) (hin : tx.inputs ≠ [])
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) (hx0 : t.main (j0 * h) 4373 = k + 1)
    (hU : Specie.Machines.BridgeOpFold.BdUnique t)
    (hshape : b.releases = [] ∧ ∀ k' tx', b.txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend) :
    traceDigest t = bridgeDigestM H b.txs b.releases := by
  have hv := lock_digest_value M Gr h3 Od Bd Fb Fo H hP b hlink hncl hncr k tx htx a o mc hk hin Sh hjs hx0 hU
  rw [hshape.1]; unfold traceDigest; rw [hv]
  simp [bridgeDigestM, bridgeLeaves_single H b.txs k tx htx a o mc hk hshape.2]

/-- For a one-lock block, derives the bridge step and root, or a named collision event. -/
theorem lock_block_bridge_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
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
    (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (a : Int) (o : MintOpening) (mc : Word) (hk : tx.kind = .lock a o mc)
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) (hx0 : t.main (j0 * h) 4373 = k + 1)
    (hshape : body.releases = [] ∧ ∀ k' tx', body.txs[k']? = some tx' → k' ≠ k → tx'.kind = .spend)
    (A : Specie.Machines.BridgeLockAgg.LockAgg) (m : Trace) (W : Specie.Machines.BridgeLockAgg.LockAggWelds A m P t)
    (bridge : BridgeM) (hwf : WF bridge.reg) (hs : SentinelInv bridge.reg) (R : LockRegWelds Q H P A bridge hdr t) :
    (∃ e, bridge.reg (Specie.Machines.Merkle.idx R.bits 30) = some e ∧ R.lo.entry = e ∧ e.chainId = o.chainId ∧ Specie.Machines.Merkle.idx R.bits 30 ≠ 0 ∧ R.ln.entry.balance = e.balance + a
        ∧ BridgeStepM Q H bridge body.txs body.releases ⟨updateBalance bridge.reg (Specie.Machines.Merkle.idx R.bits 30) (· + a), bridge.null, bridge.params, bridgeDigestM H body.txs body.releases⟩
        ∧ hdr.bridgeRoot = bridgeRootM Q H ⟨updateBalance bridge.reg (Specie.Machines.Merkle.idx R.bits 30) (· + a), bridge.null, bridge.params, bridgeDigestM H body.txs body.releases⟩)
    ∨ MintCollision Q H o (Specie.Machines.BridgeLockAgg.creditedOpening m) ∨ BridgeFoldCollision t H (js * h + 1) A a mc
    ∨ RegLeafZero H (H.P R.lo.entry.chainId (mutableWord Q H R.lo.entry.anchor R.lo.entry.mono R.lo.entry.balance))
        (H.P R.lo.entry.nextValue (limb0 R.lo.entry.nextIndex))
    ∨ ∃ e, bridge.reg (Specie.Machines.Merkle.idx R.bits 30) = some e ∧ RegLeafCollision Q H R.lo.entry e := by
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K.toStructAssumptions N (Specie.Machines.TxWindows.segs_pos_of_M C.block)
  have hU : Specie.Machines.BridgeOpFold.BdUnique t :=
    Specie.Machines.BridgeShape.bd_unique_of_body C.block H K.same_hash body hlink K.no_leaf_collision (Specie.Machines.BridgeShape.one_bridge_lock H body k tx htx a o mc hk hshape)
  rcases credited_chain_derived Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted
      ctx st hdr body bridge' C K.toStructAssumptions N hmint k tx htx a o mc hk Sh hjs hx0 hU A m W with ⟨hchain, haw, _⟩ | hmc | hbf
  · rcases lock_bridge_root Q H K.same_hash A bridge hwf hdr t R with ⟨e, hreg, heq, hcid, hroot⟩ | hz | hcol
    · left
      have hdig : traceDigest t = bridgeDigestM H body.txs body.releases :=
        digest_single_lock C.block (Specie.Machines.RailsLift.txidx_of_M C.block) C.h3 (Specie.Machines.OpDigestLift.odsat_of_M C.block) (Specie.Machines.BdLift.bd_of_M C.block) (AuthModP.perm_bd C.block) (AuthModP.perm_op C.block) H K.same_hash body hlink
          K.no_leaf_collision K.no_lock_right_collision k tx htx a o mc hk (N.tx_nonempty k tx htx).1 Sh hjs hx0 hU hshape
      rw [aggAmount_of A a haw, hdig] at hroot
      have hslot := slot_ne_zero_of_chain_ne_zero hs hreg (by
        intro hz
        obtain ⟨inv, hinv⟩ := R.chain_inverse
        rw [← hcid, hz] at hinv
        simp [ZERO] at hinv)
      have hi : indexOf bridge.reg o.chainId (Specie.Machines.Merkle.idx R.bits 30) :=
        ⟨e, hreg, hcid.trans hchain, hslot⟩
      refine ⟨e, hreg, heq, hcid.trans hchain, hslot, by rw [R.credit, aggAmount_of A a haw, heq], ?_, hroot⟩
      rw [hshape.1]
      exact bridgeStep_single_lock Q H bridge body.txs k tx htx a o mc hk hshape.2 _ hi
    · right; right; right; left; exact hz
    · right; right; right; right; exact hcol
  · right; left; exact hmc
  · right; right; left; exact hbf

end Specie.Block.BridgeLockLink
