import Specie.Block.BridgeLockLink
import Specie.Block.IndexedSplice
import Specie.Block.ReleaseOpWord
import Mathlib.Tactic

/-!
Links the fold's composed bridge release to the bridge model. The circuit proves an in-place
debit of the chain's registry entry by the gross amount, the insertion of the chain-separated
nullifier key, net = gross minus the ad-valorem release fee, the net floor, and the header's
`bridgeRoot` weld. Each premise field restates one such circuit fact. The theorems compose them:
the aggregate's release tuple satisfies the model's `ReleaseApply` and `ReleaseAcceptedM`, the
header root is the root of the debited state, and the tuple agrees with the wire release through
the op-4 digest leaf. Each conclusion holds unless a named collision or encoding event occurs.
-/

set_option linter.unusedVariables false

namespace Specie.Block.BridgeReleaseLink
open Specie.Trace Specie.Machines.LockAuth Specie.Protocol Specie.Machines.BridgeModel Specie.Block.BlockComposition Specie.Block.BridgeLockLink
  Specie.Block.IndexedSplice

/-- Circuit welds of an in-place registry update whose new balance is `f` of the old one. -/
structure RegUpdate (Q : Params) (H : Prim) (reg : RegistryM) (f : Int → Int) where
  lo : RegDecode
  ln : RegDecode
  regIn : Word
  regOut : Word
  lo_leaf : lo.leaf = regLeaf Q H lo.entry
  ln_leaf : ln.leaf = regLeaf Q H ln.entry
  lo_canon : canonEntry lo.entry
  ln_canon : canonEntry ln.entry
  sibs : Nat → Word
  bits : Nat → Int
  hb : ∀ l, l < 30 → bits l = 0 ∨ bits l = 1
  open_old : Specie.Machines.StateRail.pathRoot H.P lo.leaf sibs bits 30 = regIn
  open_new : Specie.Machines.StateRail.pathRoot H.P ln.leaf sibs bits 30 = regOut
  nc : ¬ Specie.Machines.Merkle.PathCollision H.P lo.leaf sibs bits (fun k => regLeafOf Q H (reg k)) 0 30
  reg_in_carried : regIn = registryRootM Q H reg
  same_chain : ln.entry.chainId = lo.entry.chainId
  same_anchor : ln.entry.anchor = lo.entry.anchor
  same_mono : ln.entry.mono = lo.entry.mono
  same_next_value : ln.entry.nextValue = lo.entry.nextValue
  same_next_index : ln.entry.nextIndex = lo.entry.nextIndex
  bal : ln.entry.balance = f lo.entry.balance

/-- An in-place update's exit root is the model's root after the balance rewrite, or an event occurs. -/
theorem reg_update_root (Q : Params) (H : Prim) (reg : RegistryM) (hwf : WF reg) (f : Int → Int) (U : RegUpdate Q H reg f) :
    (∃ e, reg (Specie.Machines.Merkle.idx U.bits 30) = some e ∧ U.lo.entry = e ∧ U.regOut = registryRootM Q H (updateBalance reg (Specie.Machines.Merkle.idx U.bits 30) f))
    ∨ RegLeafZero H (H.P U.lo.entry.chainId (mutableWord Q H U.lo.entry.anchor U.lo.entry.mono U.lo.entry.balance))
        (H.P U.lo.entry.nextValue (limb0 U.lo.entry.nextIndex))
    ∨ ∃ e, reg (Specie.Machines.Merkle.idx U.bits 30) = some e ∧ RegLeafCollision Q H U.lo.entry e := by
  have hb := U.hb; have hopen := U.open_old; have hnew := U.open_new; have hnc := U.nc
  have hroot : Specie.Machines.StateRail.pathRoot H.P U.lo.leaf U.sibs U.bits 30 = Specie.Machines.Merkle.merkle H.P 30 (fun k => regLeafOf Q H (reg k)) := by
    rw [hopen, U.reg_in_carried]; rfl
  rcases Specie.Machines.Merkle.path_opens (P := H.P) U.lo.leaf U.sibs U.bits (fun k => regLeafOf Q H (reg k)) 30 hb hroot with hleaf | hcol
  · rcases Option.eq_none_or_eq_some (reg (Specie.Machines.Merkle.idx U.bits 30)) with hreg | ⟨e, hreg⟩
    · right; left
      rw [hreg] at hleaf; simp only [regLeafOf] at hleaf
      rw [U.lo_leaf] at hleaf; exact hleaf
    · rw [hreg] at hleaf; simp only [regLeafOf] at hleaf
      rw [U.lo_leaf] at hleaf
      rcases entry_of_leaf Q H U.lo.entry e U.lo_canon (hwf _ e hreg) hleaf with heq | hcol
      · left
        refine ⟨e, hreg, heq, ?_⟩
        have hupd := Specie.Machines.Merkle.path_update (P := H.P) U.lo.leaf U.ln.leaf U.sibs U.bits (fun k => regLeafOf Q H (reg k)) 30 hb hroot hnc
        have hln : U.ln.entry = { e with balance := f e.balance } := by
          apply Entry.ext <;> simp only [U.same_chain, U.same_anchor, U.same_mono, U.same_next_value, U.same_next_index, U.bal, heq]
        rw [← hnew, hupd, U.ln_leaf, hln]
        unfold registryRootM; apply congrArg (Specie.Machines.Merkle.merkle H.P 30); funext k
        by_cases hk : k = Specie.Machines.Merkle.idx U.bits 30
        · subst hk; rw [updateBalance_at, hreg]; simp [regLeafOf]
        · rw [updateBalance_ne reg _ k _ hk]; simp [hk]
      · right; right; exact ⟨e, hreg, hcol⟩
  · exact absurd hcol hnc

/-- Circuit facts of one composed release against the entering bridge state, one per field. -/
structure ReleaseWelds (Q : Params) (H : Prim) (BurnVerified : Word → BurnPI → Prop) (bridge : BridgeM) (hdr : Header) (t : Trace) where
  chain : Word
  nf : Word
  net : Int
  dest : Word
  slot : Nat
  gross : Int
  -- The fee is ad valorem: the debit is the gross and `net` is derived from it, because the
  -- floor division in the fee cannot be inverted.
  gross_def : net = gross - Specie.Protocol.releaseFee Q H hdr.height gross
  /-- Gross cap, witnessed by an AIR borrow; it keeps the op-4 leaf's amount limbs canonical. -/
  gross_cap : 0 ≤ gross ∧ gross ≤ Q.MAX_RELEASE_AMOUNT
  floor : Q.FLOOR ≤ net
  U : RegUpdate Q H bridge.reg (· - gross)
  chain_debited : U.lo.entry.chainId = chain
  S : SpliceWelds H.P (nullOps H) bridge.null (nfKey Q H chain nf)
  bridge_root : hdr.bridgeRoot = H.P (H.P (H.P U.regOut S.rootOut) (limb0 Q.DOM_BRIDGE_ROOT)) (traceDigest t)
  netWord : Word
  coin : Word
  coin_perm : coin = H.P (H.P netWord dest) (H.P nf (limb0 Q.DOM_BRIDGE_SALT))
  net_limbs : net = limb netWord 0 + 65536 * limb netWord 1
  pair : Word
  pair_perm : pair = H.P coin nf
  txIndex : Int
  bdIn : Word
  bdOut : Word
  op_fold : bdOut = H.P bdIn (H.P (relOpWord txIndex slot gross.toNat) pair)
  /-- Canonical op-fold index; without it distinct op words could encode the same integers. -/
  txIndex_canon : 0 ≤ txIndex ∧ txIndex < 2130706433
  slot_lt : slot < 1073741824
  nf_canon : ∀ i : Fin 12, 0 ≤ nf i ∧ nf i < 2130706433
  dest_canon : ∀ i : Fin 12, 0 ≤ dest i ∧ dest i < 2130706433
  netWord_canon : ∀ i : Fin 12, 0 ≤ netWord i ∧ netWord i < 2130706433
  bd_in_zero : bdIn = ZERO
  bd_out_weld : bdOut = traceDigest t
  params : RegParams
  cf_chain : chainIdFold Q H params = chain
  burnPI : BurnPI
  burn_verified : BurnVerified params.releaseVkCommit burnPI
  b3 : burnPI.chain = chain
  b4 : burnPI.dest = dest
  b5 : burnPI.nf = nf
  b6 : burnPI.amount = amountWord gross
  b7 : burnPI.anchor = params.anchorGenesis
  b8 : burnPI.contract = params.burnContract

/-- The release tuple as the aggregate carries it. -/
def aggRelease {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {bridge : BridgeM} {hdr : Header} {t : Trace} (R : ReleaseWelds Q H BV bridge hdr t) : Release :=
  ⟨R.chain, R.nf, R.net, R.dest, R.slot, R.gross⟩

/-- Bridge state after the release: entry debited by gross, nullifier key inserted, digest set. -/
def afterRelease {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {bridge : BridgeM} {hdr : Header} {t : Trace} (R : ReleaseWelds Q H BV bridge hdr t) : BridgeM :=
  ⟨updateBalance bridge.reg (Specie.Machines.Merkle.idx R.U.bits 30) (· - R.gross), spliceMap (nullOps H) bridge.null R.S.j R.S.low R.S.l (nfKey Q H R.chain R.nf),
    bridge.params, traceDigest t⟩

/-- Nullifier splice facts a release attests: low leaf present, new slot fresh, key absent. -/
def NullFacts {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {bridge : BridgeM} {hdr : Header} {t : Trace} (R : ReleaseWelds Q H BV bridge hdr t) : Prop :=
  bridge.null R.S.low = some R.S.l ∧ bridge.null R.S.j = none ∧ (∀ k, k < R.S.j → bridge.null k ≠ none) ∧ R.S.j < 2 ^ 30
    ∧ (∀ k l', bridge.null k = some l' → l'.v ≠ nfKey Q H R.chain R.nf)

/-- The release's transition is the model's `ReleaseApply` with matching root, or an encoding event. -/
theorem release_transition (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (bridge : BridgeM) (hwf : WF bridge.reg) (hp : Prefix bridge.null)
    (hs : Sorted (nullOps H) bridge.null) (hdr : Header) (t : Trace) (R : ReleaseWelds Q H BV bridge hdr t) :
    (∃ e, bridge.reg (Specie.Machines.Merkle.idx R.U.bits 30) = some e ∧ R.U.lo.entry = e ∧ e.chainId = R.chain ∧ R.gross ≤ e.balance
        ∧ ReleaseApply Q H ⟨bridge.reg, bridge.null, bridge.params, traceDigest t⟩ (aggRelease R) (afterRelease R)
        ∧ hdr.bridgeRoot = bridgeRootM Q H (afterRelease R) ∧ NullFacts R)
    ∨ RegLeafZero H (H.P R.U.lo.entry.chainId (mutableWord Q H R.U.lo.entry.anchor R.U.lo.entry.mono R.U.lo.entry.balance))
        (H.P R.U.lo.entry.nextValue (limb0 R.U.lo.entry.nextIndex))
    ∨ (∃ e, bridge.reg (Specie.Machines.Merkle.idx R.U.bits 30) = some e ∧ RegLeafCollision Q H R.U.lo.entry e)
    ∨ (∃ l', bridge.null R.S.low = some l' ∧ nullLeaf H R.S.l = nullLeaf H l' ∧ R.S.l ≠ l')
    ∨ (bridge.null R.S.low = none ∧ nullLeaf H R.S.l = ZERO)
    ∨ (nullLeaf H ((nullOps H).repoint R.S.l R.S.j (nfKey Q H R.chain R.nf)) = ZERO)
    ∨ (∃ l'', bridge.null R.S.j = some l'' ∧ nullLeaf H l'' = ZERO) := by
  rcases reg_update_root Q H bridge.reg hwf (· - R.gross) R.U with ⟨e, hreg, heq, hregOut⟩ | hz | hcol
  · rcases nullInsert_of_splice H bridge.null hp hs (nfKey Q H R.chain R.nf) R.S with ⟨hins, hnullOut, hlow, hj, hfresh, hcap, habs⟩ | h | h | h | h
    · left
      have hbal : R.gross ≤ e.balance := by
        have := R.U.bal; have := R.U.ln_canon.2.2.1; rw [← heq]; linarith
      refine ⟨e, hreg, heq, by rw [← heq, R.chain_debited], hbal, ?_, ?_, ⟨hlow, hj, hfresh, hcap, habs⟩⟩
      · refine ⟨hins, ⟨_, e, hreg, ?_, ?_, ?_⟩, rfl, rfl⟩
        · simp only [aggRelease]; rw [← heq, R.chain_debited]
        · exact hbal
        · rfl
      · simp only [bridgeRootM, bridgeStateRootM, afterRelease]
        rw [R.bridge_root, hregOut, hnullOut]
    · right; right; right; left; exact h
    · right; right; right; right; left; exact h
    · right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; exact h
  · right; left; exact hz
  · right; right; left; exact hcol

/-- The aggregate's release tuple is `ReleaseAcceptedM` against the entering state, or an event. -/
theorem release_accepted (Q : Params) (H : Prim) (BV : Word → BurnPI → Prop) (bridge : BridgeM) (hwf : WF bridge.reg)
    (hp : Prefix bridge.null) (hs : Sorted (nullOps H) bridge.null) (hinv : AnchorInv Q H bridge.reg bridge.params) (hsent : SentinelInv bridge.reg)
    (hdr : Header) (t : Trace) (R : ReleaseWelds Q H BV bridge hdr t) :
    ReleaseAcceptedM Q H BV ⟨bridge.reg, bridge.null, bridge.params, traceDigest t⟩ (aggRelease R)
    ∨ (chainIdFold Q H R.params = ZERO)
    ∨ (∃ p0, bridge.params (Specie.Machines.Merkle.idx R.U.bits 30) = some p0 ∧ ChainIdFoldCollision Q H R.params p0)
    ∨ RegLeafZero H (H.P R.U.lo.entry.chainId (mutableWord Q H R.U.lo.entry.anchor R.U.lo.entry.mono R.U.lo.entry.balance))
        (H.P R.U.lo.entry.nextValue (limb0 R.U.lo.entry.nextIndex))
    ∨ (∃ e, bridge.reg (Specie.Machines.Merkle.idx R.U.bits 30) = some e ∧ RegLeafCollision Q H R.U.lo.entry e)
    ∨ (∃ l', bridge.null R.S.low = some l' ∧ nullLeaf H R.S.l = nullLeaf H l' ∧ R.S.l ≠ l')
    ∨ (bridge.null R.S.low = none ∧ nullLeaf H R.S.l = ZERO)
    ∨ (nullLeaf H ((nullOps H).repoint R.S.l R.S.j (nfKey Q H R.chain R.nf)) = ZERO)
    ∨ (∃ l'', bridge.null R.S.j = some l'' ∧ nullLeaf H l'' = ZERO) := by
  rcases reg_update_root Q H bridge.reg hwf (· - R.gross) R.U with ⟨e, hreg, heq, _⟩ | hz | hcol
  · rcases nullInsert_of_splice H bridge.null hp hs (nfKey Q H R.chain R.nf) R.S with ⟨⟨habs, _⟩, _⟩ | h | h | h | h
    · have hchain : e.chainId = R.chain := by rw [← heq, R.chain_debited]
      by_cases hi0 : Specie.Machines.Merkle.idx R.U.bits 30 = 0
      ·
        right; left
        obtain ⟨e0, h0, hc, _⟩ := hsent
        rw [hi0, h0] at hreg; simp at hreg; subst hreg
        rw [R.cf_chain, ← hchain, hc]
      · obtain ⟨p0, hp0, hfold, hanch⟩ := hinv _ e hreg hi0
        by_cases hpp : R.params = p0
        · left
          simp only [ReleaseAcceptedM, aggRelease]
          refine ⟨_, e, R.params, R.burnPI, hreg, hi0, by rw [hpp]; exact hp0, hchain, by rw [R.cf_chain, hchain],
            ?_, habs,
            R.burn_verified, R.b3, R.b4, R.b5, R.b6, R.b7, by rw [R.b7, hanch, hpp], R.b8⟩
          have := R.U.bal; have := R.U.ln_canon.2.2.1
          rw [← heq]; linarith
        · right; right; left; exact ⟨p0, hp0, by rw [R.cf_chain, ← hchain, hfold], hpp⟩
    · right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; right; right; exact h
  · right; right; right; left; exact hz
  · right; right; right; right; left; exact hcol

/-- Collision events along the release's digest chain, from coin to op-fold leaf. -/
def ReleaseFoldCollision (Q : Params) (H : Prim) {BV : Word → BurnPI → Prop} {bridge : BridgeM} {hdr : Header} {t : Trace}
    (R : ReleaseWelds Q H BV bridge hdr t) (rl : Release) (n : Nat) : Prop :=
  let Cw := commit H (releaseCoin H rl)
  PCollision H ZERO (H.P (relOpWord n rl.slot rl.gross.toNat) (H.P Cw rl.nf)) ZERO (H.P (relOpWord R.txIndex R.slot R.gross.toNat) R.pair)
  ∨ PCollision H (relOpWord n rl.slot rl.gross.toNat) (H.P Cw rl.nf) (relOpWord R.txIndex R.slot R.gross.toNat) R.pair
  ∨ PCollision H Cw rl.nf R.coin R.nf
  ∨ PCollision H (H.P (amountWord rl.net) rl.dest) (H.releaseSalt rl.nf) (H.P R.netWord R.dest) (H.P R.nf (limb0 Q.DOM_BRIDGE_SALT))
  ∨ PCollision H (amountWord rl.net) rl.dest R.netWord R.dest

theorem net_of_amountWord (a : Int) (nw : Word) (h : nw = amountWord a) : limb nw 0 + 65536 * limb nw 1 = a := by
  subst h; simp [limb, amountWord, w, lo16, hi16]; exact Int.emod_add_mul_ediv a 65536

/-- The aggregate's release tuple equals the wire release on the op-4 leaf fields, or a collision. -/
theorem release_wire_identified (Q : Params) (H : Prim) {BV : Word → BurnPI → Prop} {bridge : BridgeM} {hdr : Header} {t : Trace}
    (R : ReleaseWelds Q H BV bridge hdr t) (rl : Release) (n : Nat)
    (hsalt : ∀ nf, H.releaseSalt nf = H.P nf (limb0 Q.DOM_BRIDGE_SALT))
    (hdig : traceDigest t = H.P ZERO (relLeaf H n rl.slot rl.gross.toNat (H.P (commit H (releaseCoin H rl)) rl.nf))) :
    (R.txIndex = n ∧ R.slot = rl.slot ∧ R.nf = rl.nf ∧ R.dest = rl.dest ∧ R.net = rl.net ∧ R.gross.toNat = rl.gross.toNat) ∨ ReleaseFoldCollision Q H R rl n := by
  have hagg : traceDigest t = H.P ZERO (H.P (relOpWord R.txIndex R.slot R.gross.toNat) R.pair) := by
    rw [← R.bd_out_weld, R.op_fold, R.bd_in_zero]
  rw [relLeaf_word] at hdig
  have h1 : H.P ZERO (H.P (relOpWord n rl.slot rl.gross.toNat) (H.P (commit H (releaseCoin H rl)) rl.nf)) = H.P ZERO (H.P (relOpWord R.txIndex R.slot R.gross.toNat) R.pair) := by
    rw [← hdig, hagg]
  by_cases c1 : H.P (relOpWord n rl.slot rl.gross.toNat) (H.P (commit H (releaseCoin H rl)) rl.nf) = H.P (relOpWord R.txIndex R.slot R.gross.toNat) R.pair
  · by_cases c2 : relOpWord n rl.slot rl.gross.toNat = relOpWord R.txIndex R.slot R.gross.toNat ∧ H.P (commit H (releaseCoin H rl)) rl.nf = R.pair
    · obtain ⟨hti, hsl, hgr⟩ := relOpWord_inj _ _ _ _ _ _ c2.1
      have c3' : H.P (commit H (releaseCoin H rl)) rl.nf = H.P R.coin R.nf := by rw [c2.2, R.pair_perm]
      by_cases c3 : commit H (releaseCoin H rl) = R.coin ∧ rl.nf = R.nf
      · have c4' : H.P (H.P (amountWord rl.net) rl.dest) (H.releaseSalt rl.nf) = H.P (H.P R.netWord R.dest) (H.P R.nf (limb0 Q.DOM_BRIDGE_SALT)) := by
          have := c3.1; simp only [commit, releaseCoin] at this; rw [this, R.coin_perm]
        by_cases c4 : H.P (amountWord rl.net) rl.dest = H.P R.netWord R.dest ∧ H.releaseSalt rl.nf = H.P R.nf (limb0 Q.DOM_BRIDGE_SALT)
        · by_cases c5 : amountWord rl.net = R.netWord ∧ rl.dest = R.dest
          · left
            refine ⟨hti.symm, hsl.symm, c3.2.symm, c5.2.symm, ?_, hgr.symm⟩
            rw [R.net_limbs, net_of_amountWord rl.net R.netWord c5.1.symm]
          · right; right; right; right; right; exact ⟨c4.1, by tauto⟩
        · right; right; right; right; left; exact ⟨c4', by tauto⟩
      · right; right; right; left; exact ⟨c3', by tauto⟩
    · right; right; left; exact ⟨c1, by tauto⟩
  · right; left; exact ⟨h1, Or.inr c1⟩

/-- A body whose only bridge op is the release has exactly one bridge leaf: its op-4 leaf. -/
theorem bridgeLeaves_release (H : Prim) (txs : List (Tx Sig)) (hspend : ∀ (k : Nat) (tx : Tx Sig), txs[k]? = some tx → tx.kind = .spend) (rl : Release) :
    bridgeLeaves H txs [rl] = [relLeaf H txs.length rl.slot rl.gross.toNat (H.P (commit H (releaseCoin H rl)) rl.nf)] := by
  simp only [bridgeLeaves, List.map_cons, List.map_nil]
  rw [flatMap_range_nil _ txs.length (fun k' hk' => by
    have htx' : txs[k']? = some txs[k'] := List.getElem?_eq_getElem hk'
    simp only [htx', bridgeOps, hspend k' txs[k'] htx'])]
  rfl

/-- Derives a release block's bridge conjuncts from component proofs and welds, or a named event. -/
theorem release_block_bridge_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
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
    (rl : Release) (hrel : body.releases = [rl]) (hspend : ∀ (k : Nat) (tx : Tx Sig), body.txs[k]? = some tx → tx.kind = .spend)
    (BV : Word → BurnPI → Prop) (bridge : BridgeM) (hwf : WF bridge.reg) (hp : Prefix bridge.null)
    (hs : Sorted (nullOps H) bridge.null) (hinv : AnchorInv Q H bridge.reg bridge.params) (hsent : SentinelInv bridge.reg)
    (R : ReleaseWelds Q H BV bridge hdr t) (hsalt : ∀ nf, H.releaseSalt nf = H.P nf (limb0 Q.DOM_BRIDGE_SALT)) :
    (BridgeStepM Q H bridge body.txs [{ rl with chain := R.chain }] (afterRelease R)
        ∧ hdr.bridgeRoot = bridgeRootM Q H (afterRelease R)
        ∧ ReleaseAcceptedM Q H BV ⟨bridge.reg, bridge.null, bridge.params, traceDigest t⟩ { rl with chain := R.chain }
        ∧ (∃ e, bridge.reg (Specie.Machines.Merkle.idx R.U.bits 30) = some e ∧ R.U.lo.entry = e ∧ R.U.ln.entry.balance = e.balance - R.gross)
        ∧ NullFacts R)
    ∨ ReleaseFoldCollision Q H R rl body.txs.length
    ∨ (chainIdFold Q H R.params = ZERO)
    ∨ (∃ p0, bridge.params (Specie.Machines.Merkle.idx R.U.bits 30) = some p0 ∧ ChainIdFoldCollision Q H R.params p0)
    ∨ RegLeafZero H (H.P R.U.lo.entry.chainId (mutableWord Q H R.U.lo.entry.anchor R.U.lo.entry.mono R.U.lo.entry.balance))
        (H.P R.U.lo.entry.nextValue (limb0 R.U.lo.entry.nextIndex))
    ∨ (∃ e, bridge.reg (Specie.Machines.Merkle.idx R.U.bits 30) = some e ∧ RegLeafCollision Q H R.U.lo.entry e)
    ∨ (∃ l', bridge.null R.S.low = some l' ∧ nullLeaf H R.S.l = nullLeaf H l' ∧ R.S.l ≠ l')
    ∨ (bridge.null R.S.low = none ∧ nullLeaf H R.S.l = ZERO)
    ∨ (nullLeaf H ((nullOps H).repoint R.S.l R.S.j (nfKey Q H R.chain R.nf)) = ZERO)
    ∨ (∃ l'', bridge.null R.S.j = some l'' ∧ nullLeaf H l'' = ZERO) := by
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K.toStructAssumptions N (Specie.Machines.TxWindows.segs_pos_of_M C.block)
  have hU : Specie.Machines.BridgeOpFold.BdUnique t :=
    Specie.Machines.BridgeShape.bd_unique_of_body C.block H K.same_hash body hlink K.no_leaf_collision (Specie.Machines.BridgeShape.one_bridge_release H body rl hrel hspend)
  have hdig : traceDigest t = H.P ZERO (relLeaf H body.txs.length rl.slot rl.gross.toNat (H.P (commit H (releaseCoin H rl)) rl.nf)) :=
    release_digest_value C.block (Specie.Machines.OpDigestLift.odsat_of_M C.block) (Specie.Machines.BdLift.bd_of_M C.block) (AuthModP.perm_bd C.block) (AuthModP.perm_op C.block) H K.same_hash body hlink K.no_leaf_collision rl hrel hU
  rcases release_wire_identified Q H R rl body.txs.length hsalt hdig with ⟨_, hsl, hnf, hdest, hnet, hgNat⟩ | hfc
  · have hwire := (N.release_amounts rl (by simp [hrel])).1
    have haggNonneg := R.gross_cap.1
    have hgross : R.gross = rl.gross := by omega
    have hagg : aggRelease R = { rl with chain := R.chain } := by
      simp only [aggRelease]; rw [hsl, hnf, hdest, hnet, hgross]
    rcases release_transition Q H BV bridge hwf hp hs hdr t R with ⟨e, hreg, heq, hchain, hbal, happ, hroot, hnull⟩ | hz | hcol | h | h | h | h
    · rcases release_accepted Q H BV bridge hwf hp hs hinv hsent hdr t R with hacc | hf0 | hfold | hz | hcol | h | h | h | h
      · left
        refine ⟨?_, hroot, by rw [← hagg]; exact hacc, ⟨e, hreg, heq, by rw [R.U.bal, heq]⟩, hnull⟩
        have hdigM : bridgeDigestM H body.txs [{ rl with chain := R.chain }] = traceDigest t := by
          rw [hdig, bridgeDigestM, bridgeLeaves_release H body.txs hspend]; rfl
        refine ⟨bridge.reg, bridge.params, TxsStep_spend bridge.reg bridge.params body.txs (fun tx htx => by
            obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp htx; exact hspend k tx hk), ?_, ?_⟩
        · intro rl' hrl'; simp at hrl'; subst hrl'
          refine ⟨_, e, hreg, hchain, ?_⟩
          simpa [hgross] using hbal
        · refine ⟨afterRelease R, ?_, rfl⟩
          rw [hdigM, ← hagg]; exact happ
      · right; right; left; exact hf0
      · right; right; right; left; exact hfold
      · right; right; right; right; left; exact hz
      · right; right; right; right; right; left; exact hcol
      · right; right; right; right; right; right; left; exact h
      · right; right; right; right; right; right; right; left; exact h
      · right; right; right; right; right; right; right; right; left; exact h
      · right; right; right; right; right; right; right; right; right; exact h
    · right; right; right; right; left; exact hz
    · right; right; right; right; right; left; exact hcol
    · right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; right; right; right; exact h
  · right; left; exact hfc

/-- A bound on the unsigned wire gross transfers to the debited gross through its limbs. -/
theorem release_welds_gross_le_amax {Q : Params} {H : Prim} {BV : Word → BurnPI → Prop} {bridge : BridgeM}
    {hdr : Header} {t : Trace} (R : ReleaseWelds Q H BV bridge hdr t) (rl : Release) (n : Nat)
    (hsalt : ∀ nf, H.releaseSalt nf = H.P nf (limb0 Q.DOM_BRIDGE_SALT))
    (hdig : traceDigest t = H.P ZERO (relLeaf H n rl.slot rl.gross.toNat (H.P (commit H (releaseCoin H rl)) rl.nf)))
    (hnc : ¬ ReleaseFoldCollision Q H R rl n)
    (hbound : (rl.gross.toNat : Int) ≤ Q.A_MAX) : R.gross ≤ Q.A_MAX := by
  rcases release_wire_identified Q H R rl n hsalt hdig with ⟨_, _, _, _, _, hg⟩ | hfc
  · have := R.gross_cap.1; omega
  · exact absurd hfc hnc

end Specie.Block.BridgeReleaseLink
