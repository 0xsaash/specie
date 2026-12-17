import Specie.Block.PCollision
import Specie.Gen.AirColumns
import Specie.Machines.TxToState
import Specie.Protocol.ExecLink
import Specie.Machines.Merkle
import Specie.Machines.TxEconomics
import Specie.Machines.DigestLink
import Specie.Machines.CoinbaseLink
import Specie.Machines.StateSeq
import Specie.Machines.TxWindows
import Specie.Machines.BridgeTxPosition
import Specie.Machines.DigestStructural
import Specie.Machines.BlockPremises
import Specie.Machines.BridgeLockAgg
import Specie.Machines.SlotUniqueness
import Specie.Machines.MaturationLink
import Specie.Machines.OpDigestLift
import Specie.Machines.PlacementLift
import Specie.Machines.BdLift
import Specie.Machines.EmissionLift
import Specie.Machines.SecFee
import Specie.Machines.SecFeeSum
import Specie.Machines.EconLift
import Specie.Machines.RailsLift
import Specie.Machines.SigLift
import Specie.Machines.SigPermLift
import Specie.Machines.SigPermLiftRaw
import Specie.Machines.ReleaseFeeSegments
import Specie.Machines.ReleaseFeeBody
import Specie.Gen.AirColumnSymbols
import Specie.Machines.BaseFeeNextRelation

/-!
Block composition: constructs `Protocol.ValidBlock` from component proofs (the verified block
STARK after the field lift, the composed signature batch and the fold's welds), named
cryptographic and collision assumptions, native checks, and the authenticated parent context.
Most transaction, slot, ring, coinbase and fee conjuncts are derived from the constraints here.
`NativeChecks` and `ValidParent` are premises; this module does not prove that the production
node supplies them. The direct supplier of every `ValidBlock` and `ValidTx` field is listed in
formal/docs/VALIDBLOCK-FIELD-MAP.md.
-/

set_option linter.unusedVariables false

namespace Specie.Block.BlockComposition

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Machines.SigState Specie.Protocol

variable {Sig Ring Bridge : Type}

/-- The fold's ring welds: one path opens the entering ring root and the header's new ring root. -/
structure RingWelds (t : Trace) (P : Word → Word → Word) (hdr : Header) (parentRingRoot : Word) (ring ring' : RingModel.RingM) : Prop where
  path : ∃ sibs bits, (∀ l, l < 7 → bits l = 0 ∨ bits l = 1) ∧ (Specie.Machines.Merkle.idx bits 7 : Int) = hdr.height % 128
    ∧ Specie.Machines.StateRail.pathRoot P (Specie.Machines.CoinbaseLink.leafOld t P) sibs bits 7 = parentRingRoot
    ∧ Specie.Machines.StateRail.pathRoot P (Specie.Machines.CoinbaseLink.leafNew t P) sibs bits 7 = hdr.ringRoot
    ∧ ¬ Specie.Machines.Merkle.PathCollision P (Specie.Machines.CoinbaseLink.leafOld t P) sibs bits (fun k => RingModel.leafOf P (ring k)) 0 7
    ∧ ¬ Specie.Machines.Merkle.PathCollision P (Specie.Machines.CoinbaseLink.leafNew t P) sibs bits (fun k => RingModel.leafOf P (ring' k)) 0 7

/-- What a verified block STARK and the composed signature batch establish over the integers. -/
structure ComponentProofs (t : Trace) (segs h n : Nat) (E : Word → Specie.Machines.MsgLane.Lanes) (P : Word → Word → Word)
    (bhdr : Premises.Header) (hdr : Header) (parentRoot : Word) : Prop where
  block : ModPremises t segs h E P
  hh : h = 32
  batchLayout : BatchLayout t n
  authLayout : AuthLayout t n
  foldWelds : Premises.FoldWelds t bhdr segs h
  stateWelds : Specie.Machines.TxToState.StateWelds t hdr parentRoot

/-- The segment height is at least 3, implied by its pinned value 32. -/
theorem ComponentProofs.h3 {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {hdr : Header} {pr : Word}
    (C : ComponentProofs t segs h n E P bhdr hdr pr) : 3 ≤ h := by
  have := C.hh; omega

/-- Faithfulness of the block trace's remaining permutations, derived from the blocks' equations. -/
theorem perm_blk {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {hdr : Header} {pr : Word} (C : ComponentProofs t segs h n E P bhdr hdr pr) : BlkPermFaithful t P := by
  rw [C.block.hPZ]; exact Specie.Machines.SigPermLift.blk_perm_of_blocks C.block.canon C.block.block_perm_blocks2
theorem saltperm {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {hdr : Header} {pr : Word} (C : ComponentProofs t segs h n E P bhdr hdr pr) :
    Specie.Machines.CoinbaseLink.SaltPermFaithful t P := by
  rw [C.block.hPZ]; exact Specie.Machines.SigPermLift.salt_perm_of_blocks C.block.canon C.block.block_perm_blocks2
/-- Faithfulness of the release-pair permutation, derived from the AIR's blocks. -/
theorem relpair {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {hdr : Header} {pr : Word} (C : ComponentProofs t segs h n E P bhdr hdr pr) :
    Specie.Machines.StateSeq.RelPairFaithful t P := by
  rw [C.block.hPZ]; exact Specie.Machines.SigPermLift.relpair_of_blocks C.block.canon C.block.block_perm_blocks2

theorem saltperm1 {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {hdr : Header} {pr : Word} (C : ComponentProofs t segs h n E P bhdr hdr pr) :
    Specie.Machines.CoinbaseLink.SaltPerm1Faithful t P := by
  rw [C.block.hPZ]; exact Specie.Machines.SigPermLift.salt1_perm_of_blocks C.block.canon C.block.block_perm_blocks2

/-- Two mint openings with one commitment exhibit a compression collision at one of three levels. -/
def MintCollision (Q : Params) (H : Prim) (o o' : MintOpening) : Prop :=
  PCollision H (H.P (tokenWord Q H o.chainId o.mintSelector) o.dest) o.nonce (H.P (tokenWord Q H o'.chainId o'.mintSelector) o'.dest) o'.nonce
  ∨ PCollision H (tokenWord Q H o.chainId o.mintSelector) o.dest (tokenWord Q H o'.chainId o'.mintSelector) o'.dest
  ∨ PCollision H (tokenStruct Q o.mintSelector) o.chainId (tokenStruct Q o'.mintSelector) o'.chainId

/-- Two mint openings with the same commitment share their chain id, or a mint collision occurs. -/
theorem chain_of_openings (Q : Params) (H : Prim) (o o' : MintOpening) (h : mintCommit Q H o = mintCommit Q H o') :
    o.chainId = o'.chainId ∨ MintCollision Q H o o' := by
  by_cases h3 : o.chainId = o'.chainId
  · exact Or.inl h3
  right
  by_cases h1 : H.P (tokenWord Q H o.chainId o.mintSelector) o.dest = H.P (tokenWord Q H o'.chainId o'.mintSelector) o'.dest
  · by_cases h2 : tokenWord Q H o.chainId o.mintSelector = tokenWord Q H o'.chainId o'.mintSelector
    · exact Or.inr (Or.inr ⟨h2, Or.inr h3⟩)
    · exact Or.inr (Or.inl ⟨h1, Or.inl h2⟩)
  · exact Or.inl ⟨h, Or.inl h1⟩

/-- Equal one-op bridge digests over differing inputs exhibit a compression collision. -/
def BridgeFoldCollision (t : Trace) (H : Prim) (r0 : Nat) (A : Specie.Machines.BridgeLockAgg.LockAgg) (a : Int) (mc : Word) : Prop :=
  PCollision H ZERO (H.P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018)) ZERO (H.P (Specie.Machines.BridgeLockAgg.aggOpWord A.txIndex) A.pair)
  ∨ PCollision H (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018) (Specie.Machines.BridgeLockAgg.aggOpWord A.txIndex) A.pair
  ∨ PCollision H (amountWord a) mc A.aWord A.mint

/-- A lock's op row is a bridge-gate row of the trace. -/
theorem lock_gate_row {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (M : ModPremises t segs h E P) {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    js * h + 1 < t.T ∧ Specie.Machines.BridgeOpFold.bdGate t (js * h + 1) ≠ 0 := by
  have h2 := M.layout.two_le
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hpad := M.hpad
  have hr1 : js * h + 1 < t.T := Specie.Machines.TxWindows.row1_lt M js hjs
  have hrows := Specie.Machines.TxParse.lock_rows M.layout (AuthModP.parseSat M) Sh hjs (AuthModP.hT M)
  obtain ⟨_, _, hrel⟩ := Specie.Machines.DigestStructural.bridge_row_facts M (js * h + 1) hr1 (Or.inl (hrows 1 (by omega)).1)
  have hmod : (js * h + 1) % h = 1 := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsc1 : t.pp (js * h + 1) 1 = 1 := by rw [M.layout.sc1, if_pos ⟨by omega, hmod⟩]
  refine ⟨hr1, ?_⟩
  simp only [Specie.Machines.BridgeOpFold.bdGate]; rw [hsc1, (hrows 1 (by omega)).1, (hrows 1 (by omega)).2, hrel]; norm_num

/-- The opening the aggregate credits has the wire lock's chain id, or a named collision. -/
theorem credited_chain_of_lock {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (h3 : 3 ≤ h) (Od : Specie.Machines.OpDigest.OdSat t)
    (Bd : Specie.Machines.BridgeOpFold.BdSat t) (Fb : Specie.Machines.BridgeOpFold.BdPermFaithful t P) (Fo : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Q : Params) (H : Prim) (hP : H.P = P) (hmint : Q.DOM_BRIDGE_MINT = 1112362580) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (hncr : ¬ Specie.Machines.DigestStructural.LockRightCollision t P H h segs b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (a : Int) (o : MintOpening) (mc : Word)
    (hk : tx.kind = .lock a o mc) (hin : tx.inputs ≠ []) (hwire : mc = mintCommit Q H o)
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) (hx0 : t.main (j0 * h) c_TXIDX = k + 1)
    (hU : Specie.Machines.BridgeOpFold.BdUnique t)
    (A : Specie.Machines.BridgeLockAgg.LockAgg) (m : Trace) (W : Specie.Machines.BridgeLockAgg.LockAggWelds A m P t) :
    (A.creditedChain = o.chainId ∧ A.aWord = amountWord a ∧ A.mint = mc) ∨ MintCollision Q H o (Specie.Machines.BridgeLockAgg.creditedOpening m)
      ∨ BridgeFoldCollision t H (js * h + 1) A a mc := by
  have h2 := M.layout.two_le
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hpad := M.hpad
  have hr1 : js * h + 1 < t.T := Specie.Machines.TxWindows.row1_lt M js hjs
  have hrows := Specie.Machines.TxParse.lock_rows M.layout (AuthModP.parseSat M) Sh hjs (AuthModP.hT M)
  obtain ⟨_, _, _, _, ha, hmc, _⟩ :=
    Specie.Machines.DigestStructural.lock_positions M Gr h3 Od H hP b hlink hncl hncr k tx htx a o mc hk hin Sh hjs hx0
  have hrb := Specie.Machines.DigestStructural.bridge_rightb M h3 Od js hjs (Or.inl (hrows 1 (by omega)).1)
    (by have := hrows 1 (by omega); linarith [this.1, this.2])
  rw [ha, hmc] at hrb
  obtain ⟨_, _, hrel⟩ := Specie.Machines.DigestStructural.bridge_row_facts M (js * h + 1) hr1 (Or.inl (hrows 1 (by omega)).1)
  have hmod : (js * h + 1) % h = 1 := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsc1 : t.pp (js * h + 1) 1 = 1 := by rw [M.layout.sc1, if_pos ⟨by omega, hmod⟩]
  have hgate : Specie.Machines.BridgeOpFold.bdGate t (js * h + 1) ≠ 0 := by
    simp only [Specie.Machines.BridgeOpFold.bdGate]; rw [hsc1, (hrows 1 (by omega)).1, (hrows 1 (by omega)).2, hrel]; norm_num
  have hdig := Specie.Machines.BridgeOpFold.bdacc_single Bd Fb Fo (js * h + 1) (by omega) hgate (hU.k1 _ hr1 hgate)
  have hagg := Specie.Machines.BridgeLockAgg.agg_digest W
  obtain ⟨hmintc, hcred⟩ := Specie.Machines.BridgeLockAgg.agg_mint W Q H hP hmint
  have h1 : P ZERO (P (Specie.Machines.OpDigest.opWord t (js * h + 1)) (word t (js * h + 1) 1018))
      = P ZERO (P (Specie.Machines.BridgeLockAgg.aggOpWord A.txIndex) A.pair) := by rw [← hdig, hagg]
  by_cases c1 : P (Specie.Machines.OpDigest.opWord t (js * h + 1)) (word t (js * h + 1) 1018) = P (Specie.Machines.BridgeLockAgg.aggOpWord A.txIndex) A.pair
  · by_cases c2 : word t (js * h + 1) 1018 = A.pair
    · rw [hrb, W.pair_perm] at c2
      by_cases c3 : amountWord a = A.aWord ∧ mc = A.mint
      · rcases chain_of_openings Q H o (Specie.Machines.BridgeLockAgg.creditedOpening m) (by rw [← hwire, c3.2, hmintc]) with h | h
        · left; exact ⟨by rw [← hcred, h], c3.1.symm, c3.2.symm⟩
        · right; left; exact h
      · right; right; right; right; exact ⟨by rw [hP]; exact c2, by tauto⟩
    · right; right; right; left; exact ⟨by rw [hP]; exact c1, Or.inr c2⟩
  · right; right; left; exact ⟨by rw [hP]; exact h1, Or.inr (by rw [hP]; exact c1)⟩

/-- For a one-lock block, the bridge-op digest is the fold of the wire's single op-3 leaf. -/
theorem lock_digest_value {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (h3 : 3 ≤ h) (Od : Specie.Machines.OpDigest.OdSat t)
    (Bd : Specie.Machines.BridgeOpFold.BdSat t) (Fb : Specie.Machines.BridgeOpFold.BdPermFaithful t P) (Fo : Specie.Machines.OpDigest.OpPermFaithful t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (hncr : ¬ Specie.Machines.DigestStructural.LockRightCollision t P H h segs b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (a : Int) (o : MintOpening) (mc : Word)
    (hk : tx.kind = .lock a o mc) (hin : tx.inputs ≠ [])
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) (hx0 : t.main (j0 * h) c_TXIDX = k + 1)
    (hU : Specie.Machines.BridgeOpFold.BdUnique t) :
    (fun i : Fin 12 => t.pub_ (120 + i)) = H.P ZERO (opLeaf H 3 (k + 1) 0 (H.P (amountWord a) mc)) := by
  have h2 := M.layout.two_le
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hpad := M.hpad
  have hr1 : js * h + 1 < t.T := Specie.Machines.TxWindows.row1_lt M js hjs
  have hrows := Specie.Machines.TxParse.lock_rows M.layout (AuthModP.parseSat M) Sh hjs (AuthModP.hT M)
  obtain ⟨_, _, _, _, ha, hmc, hw⟩ :=
    Specie.Machines.DigestStructural.lock_positions M Gr h3 Od H hP b hlink hncl hncr k tx htx a o mc hk hin Sh hjs hx0
  have hrb := Specie.Machines.DigestStructural.bridge_rightb M h3 Od js hjs (Or.inl (hrows 1 (by omega)).1)
    (by have := hrows 1 (by omega); linarith [this.1, this.2])
  rw [ha, hmc] at hrb
  obtain ⟨_, _, hrel⟩ := Specie.Machines.DigestStructural.bridge_row_facts M (js * h + 1) hr1 (Or.inl (hrows 1 (by omega)).1)
  have hmod : (js * h + 1) % h = 1 := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsc1 : t.pp (js * h + 1) 1 = 1 := by rw [M.layout.sc1, if_pos ⟨by omega, hmod⟩]
  have hgate : Specie.Machines.BridgeOpFold.bdGate t (js * h + 1) ≠ 0 := by
    simp only [Specie.Machines.BridgeOpFold.bdGate]; rw [hsc1, (hrows 1 (by omega)).1, (hrows 1 (by omega)).2, hrel]; norm_num
  rw [Specie.Machines.BridgeOpFold.bdacc_single Bd Fb Fo (js * h + 1) (by omega) hgate (hU.k1 _ hr1 hgate), hrb, hw]
  simp [opLeaf, Specie.Protocol.ExecLink.specWord, hP]

/-- For a one-release block, the bridge-op digest is the fold of the wire's op-4 leaf. -/
theorem release_digest_value {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (M : ModPremises t segs h E P) (Od : Specie.Machines.OpDigest.OdSat t)
    (Bd : Specie.Machines.BridgeOpFold.BdSat t) (Fb : Specie.Machines.BridgeOpFold.BdPermFaithful t P) (Fo : Specie.Machines.OpDigest.OpPermFaithful t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (rl : Release) (hrel : b.releases = [rl]) (hU : Specie.Machines.BridgeOpFold.BdUnique t) :
    (fun i : Fin 12 => t.pub_ (120 + i)) = H.P ZERO (relLeaf H b.txs.length rl.slot rl.gross.toNat (H.P (commit H (releaseCoin H rl)) rl.nf)) := by
  have hsp : (⟨4, b.txs.length, rl.slot, H.P (commit H (releaseCoin H rl)) rl.nf, commit H (releaseCoin H rl), rl.gross.toNat⟩ : Specie.Protocol.ExecLink.OpSpec)
      ∈ Specie.Protocol.ExecLink.opSpecs H b := by
    simp [Specie.Protocol.ExecLink.opSpecs, hrel]
  obtain ⟨j, hj, hg, hw, hr⟩ := Specie.Machines.TxWindows.spec_segment M H hP b hlink hncl _ hsp
  have S := AuthModP.parseSat M
  have h2 := M.layout.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hpad := M.hpad
  have hr1 : j * h + 1 < t.T := Specie.Machines.TxWindows.row1_lt M j hj
  obtain ⟨ha, hp6, hs2, hj1⟩ := Specie.Machines.StateSeq.op_seg_class M j hj hg
  obtain ⟨hop, _, _⟩ := Specie.Machines.StateSeq.opWord_limbs t (j * h + 1) _ hw
  obtain ⟨_, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h + 1) hr1
  have hoh := Specie.Machines.Grammar.one_hot S.bools S.partition (j * h + 1) hr1
  have hsum := hoh.2.1 ha
  have hrelg := (Specie.Machines.DerivedRanges.ins_impl (AuthModP.canon M) (AuthModP.bools M) M.deriv (j * h + 1) hr1).2
  simp only [Specie.Machines.OpDigest.opType, hp6, hs2] at hop
  have hdec := Specie.Machines.StateSeq.optype_lemma _ _ _ _ _ _ bi bm bl brel bg bd hsum hrelg 4 (by push_cast at hop; linarith)
  rcases hdec with ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨_, _, hrel1, _, _, hl0, hg0⟩ | ⟨o, _⟩
  · norm_num at o
  · norm_num at o
  · norm_num at o
  · norm_num at o
  · have hsc1 : t.pp (j * h + 1) 1 = 1 := by
      rw [M.layout.sc1, if_pos ⟨by omega, by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
    have hgate : Specie.Machines.BridgeOpFold.bdGate t (j * h + 1) ≠ 0 := by
      simp only [Specie.Machines.BridgeOpFold.bdGate]; rw [hsc1, hl0, hrel1, hg0]; norm_num
    rw [Specie.Machines.BridgeOpFold.bdacc_single Bd Fb Fo (j * h + 1) (by omega) hgate (hU.k1 _ hr1 hgate), hw, hr]
    simp [relLeaf, Specie.Protocol.ExecLink.specWord, hP]
  · norm_num at o

/-- Forgery event: the batch verified a signature under an input owner over a message never signed. -/
def SigForgery (t : Trace) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig) (signed : Word → Word → Prop)
    (b : Body Sig) : Prop :=
  ∃ i, ∃ h2 : i < (groupRows t t.T).length, ∃ (k : Nat) (tx : Tx Sig) (inp : Input Sig),
    b.txs[k]? = some tx ∧ inp ∈ tx.inputs ∧ rootAt t (groupRows t t.T)[i] = inp.coin.owner
    ∧ SigVerify inp.coin.owner (msgOfGroup t (groupRows t t.T)[i]) (sigAt i)
    ∧ ¬ signed inp.coin.owner (msgOfGroup t (groupRows t t.T)[i])

/-- Every named assumption except the signing relation, the WOTS verdict and no-forgery. -/
structure StructAssumptions (t : Trace) (segs h : Nat) (E : Word → Specie.Machines.MsgLane.Lanes)
    (P : Word → Word → Word) (Q : Params) (hgt : Int) (H : Prim)
    (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (body : Body Sig) (st : State) where
  same_hash : H.P = P
  same_txMessage : H.txMessage = Specie.Machines.MsgLane.txMessage E P
  no_txmessage_collision : ¬ Specie.Machines.DigestLink.TxMessageCollision (hgt := hgt) E P Q H body t h segs
  no_digest_fold_collision : ¬ Specie.Machines.DigestLink.DigestFoldCollision (hgt := hgt) P Q H body t h segs
  tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle P 30 s
  no_path_collision : ¬ Specie.Machines.StateSeq.RpPathCollision t P h st segs
  no_op_fold_collision : ¬ Specie.Protocol.ExecLink.OpFoldCollision t P H body
  no_leaf_collision : ¬ Specie.Protocol.ExecLink.LeafCollision t P H body
  no_commit_collision : ¬ Specie.Protocol.ExecLink.CommitCollision t P H h segs body
  no_out_commit_collision : ¬ Specie.Protocol.ExecLink.OutCommitCollision t P H h segs body
  no_lock_right_collision : ¬ Specie.Machines.DigestStructural.LockRightCollision t P H h segs body
  no_reg_right_collision : ¬ Specie.Machines.DigestStructural.RegRightCollision t P H h segs body
  no_zero_commit : ∀ (k : Nat) (tx : Tx Sig), body.txs[k]? = some tx → ∀ inp ∈ tx.inputs, commit H inp.coin ≠ ZERO
  no_zero_release : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO
  no_zero_output : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO
  no_zero_coinbase : ∀ c ∈ body.coinbase, commit H c ≠ ZERO
  no_zero_mint : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a cid mc, tx.kind = .lock a cid mc → mc ≠ ZERO
  sig_perm_blocks : Specie.Machines.SigPermLiftRaw.SigPermBlocks t
  no_sig_fold_collision : ¬ SigFoldCollision t P (msgOfGroup t)
  no_lock_fold_collision : ¬ Specie.Machines.LockAuth.FoldCollision t P

/-- Named cryptographic assumptions: hash faithfulness, trace-local collision exclusions, no forgery. -/
structure CryptoAssumptions (t : Trace) (segs h : Nat) (E : Word → Specie.Machines.MsgLane.Lanes)
    (P : Word → Word → Word) (Q : Params) (hgt : Int) (H : Prim)
    (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (body : Body Sig) (st : State)
    extends StructAssumptions t segs h E P Q hgt H SigVerify sigAt body st where
  signed : Word → Word → Prop
  wots : ∀ i (h2 : i < (groupRows t t.T).length),
    SigVerify (rootAt t (groupRows t t.T)[i]) (msgOfGroup t (groupRows t t.T)[i]) (sigAt i)
  no_forgery : ¬ SigForgery t SigVerify sigAt signed body

/-- The numeric fee rules that the `Prim` parameters implement. -/
structure ProtocolFormulas (H : Prim) : Prop where
  realizedFee_def : ∀ b v : Int, H.realizedFee b v = b * v / 7527
  vsize_v1 : ∀ nin nout : Nat, H.vsize 1 nin nout = 19 + (nin : Int) * 7300 + (nout : Int) * 104
  vsize_v2 : ∀ nin nout : Nat, H.vsize 2 nin nout = 19 + 156 + (nin : Int) * 7300 + (nout : Int) * 104
  vsize_v3 : ∀ nin nout : Nat, H.vsize 3 nin nout = 19 + 200 + (nin : Int) * 7300 + (nout : Int) * 104
  emission_def : ∀ ht : Int, 0 ≤ ht → H.emission ht = 50000000 / 2 ^ (ht / 210000).toNat
  coinbaseSalt_def : ∀ (x : Int) (k : Nat), H.coinbaseSalt x k = H.P (fun i : Fin 12 => if i.val = 0 then x else 0) (Specie.Machines.CoinbaseLink.indexWord k)
  secFee_def : ∀ (ht s : Int), 0 ≤ ht → 0 ≤ s → H.secFee ht s = Specie.Machines.SecFee.secFeeOf ht s
  baseFeeNext_def : ∀ (b pl ld : Int), 2 ≤ b → 0 ≤ pl → 0 ≤ ld →
    H.baseFeeNext b pl ld = ((Specie.BaseFeeNext.baseFeeNext ⟨8, 16744448, 256, 2, 4294967295⟩ b.toNat pl.toNat ld.toNat : Nat) : Int)
  payloadLen_nonneg : ∀ w, 0 ≤ H.payloadLen w
  blockLoad_nonneg : ∀ (ncb tin tout nv2 nv3 nrel : Nat), 0 ≤ H.blockLoad ncb tin tout nv2 nv3 nrel

-- spec: rule:cbsalt
/-- Using the spec's truncated height cell in the coinbase salt formula gives the same salt. -/
theorem coinbaseSalt_specHeightCell {H : Prim} (F : ProtocolFormulas H)
    {ht : Int} (h0 : 0 ≤ ht) (h1 : ht < 2130706433) (k : Nat) :
    H.P (fun i : Fin 12 => if i.val = 0 then Specie.CV1.specHeightCell ht else 0)
        (Specie.Machines.CoinbaseLink.indexWord k)
      = H.coinbaseSalt ht k := by
  rw [F.coinbaseSalt_def, Specie.CV1.specHeightCell_eq_of_range h0 h1]

/-- The three bridge conjuncts of `ValidBlock` that the node supplies from its bridge state. -/
structure NativeBridge {Sig Ring Bridge : Type} (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig Ring Bridge) (hdr : Header) (body : Body Sig) (bridge' : Bridge) : Prop where
  releases : ∀ r ∈ body.releases, ReleaseAccepted ctx.bridge r
  bridge : BridgeStep ctx.bridge body.txs body.releases bridge'
  bridge_root : hdr.bridgeRoot = bridgeRoot bridge'

-- spec: rule:headervalid
/-- Assumed native checks: the `ValidBlock` conjuncts the block AIR does not check. -/
structure NativeChecks (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (ringPop : Ring → Int → List Word) (RingStep : Ring → Int → List Word → Ring → Prop)
    (ringRoot : Ring → Word) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig Ring Bridge) (hdr : Header) (body : Body Sig) : Prop where
  height : hdr.height = ctx.parent.height + 1
  prev : hdr.prevId = headerId ctx.parent
  version : hdr.formatVersion = Q.FORMAT_VERSION ∧ hdr.rulesVersion ∈ Q.ACCEPTED_RULES
  pow : PoWValid hdr
  difficulty : (2 ≤ hdr.height → ∀ a ∈ ctx.parent :: ctx.older, a.height = 1 →
      hdr.nBits = H.asertNbits a.nTime ctx.parent.nTime ctx.parent.height)
    ∧ (hdr.height < 2 → hdr.nBits = Q.MAX_TARGET_NBITS)
  time : median (((ctx.parent :: ctx.older).take 11).map Header.nTime) < hdr.nTime
  parses : decode hdr.rulesVersion body.words
    = some (body.coinbase.map (fun c => (c.amount, c.owner)), body.matured.map (·.2), body.txs, body.releases)
  payload : hdr.payloadRoot = H.payloadRoot body.words
  size : H.payloadBytes body.words ≤ Q.MAX_PAYLOAD
  capacity : H.blockCapacityLoad body.coinbase.length (totalInputs body) (totalOutputs body) (countKind body 2)
    (countKind body 3) body.matured.length body.releases.length ≤ Q.MAX_BLOCK_LOAD
  ring_root : ∃ r, RingStep ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)) r ∧ hdr.ringRoot = ringRoot r
  release_height : body.releases ≠ [] → Q.AGG_LAG < hdr.height
  bridge_ops : Specie.Machines.BridgeShape.BridgeOpsWithinLimit H body
  release_amounts : ∀ r ∈ body.releases,
    0 ≤ r.gross ∧ r.gross ≤ Q.A_MAX ∧ r.gross ≤ Q.MAX_RELEASE_AMOUNT
      ∧ r.net = r.gross - releaseFee Q H hdr.height r.gross ∧ Q.FLOOR ≤ r.net
  execution_root : hdr.executionRoot = (opTable H body).foldl H.P ZERO
  tx_nonempty : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, tx.inputs ≠ [] ∧ (tx.kind = .spend → tx.outputs ≠ [])
  wire_sig : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ inp ∈ tx.inputs, SigVerify inp.coin.owner (message (height := hdr.height) Q H tx) inp.sig
  head_rules : ∀ k : Nat, ∀ tx ∈ body.txs[k]?,
    (1 ≤ tx.expiry ∧ hdr.height ≤ tx.expiry)
    ∧ (0 ≤ tx.feeMax ∧ tx.feeMax ≤ Q.A_MAX ∧ tx.expiry ≤ Q.A_MAX)
    ∧ H.realizedFee hdr.baseFee (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
        + H.secFee hdr.height (sumIn tx) ≤ tx.feeMax
  lock_chain : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a o mc, tx.kind = .lock a o mc → o.canonical ∧ mc = mintCommit Q H o
  -- spec: def:bridgelock
  lock_amount : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ a o mc, tx.kind = .lock a o mc → Q.FLOOR ≤ a ∧ a ≤ Q.A_MAX
  register_chain : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, ∀ cid p, tx.kind = .register cid p → cid = chainIdFold Q H p

/-- Assumed parent context: the authenticated chain and the parent's committed body and states. -/
structure ValidParent (Q : Params) (H : Prim) (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (ringRoot : Ring → Word) (bridgeRoot : Bridge → Word)
    (ctx : Context Sig Ring Bridge) (st : State) (hdr : Header) : Prop where
  chain : Chain headerId (ctx.parent :: ctx.older)
  covered : ((ctx.parent :: ctx.older).getLast?).map Header.height = some 0
  parent_body : ctx.parent.payloadRoot = H.payloadRoot ctx.parentBody.words
  parent_parses : decode ctx.parent.rulesVersion ctx.parentBody.words
    = some (ctx.parentBody.coinbase.map (fun c => (c.amount, c.owner)), ctx.parentBody.matured.map (·.2), ctx.parentBody.txs, ctx.parentBody.releases)
  parent_ring : ringRoot ctx.ring = ctx.parent.ringRoot
  parent_bridge : bridgeRoot ctx.bridge = ctx.parent.bridgeRoot
  parent_state : H.treeRoot st = ctx.parent.stateRoot
  -- spec: rule:basefee
  base_fee : hdr.baseFee = H.baseFeeNext ctx.parent.baseFee (H.payloadLen ctx.parentBody.words)
    (H.blockLoad ctx.parentBody.coinbase.length (totalInputs ctx.parentBody) (totalOutputs ctx.parentBody)
      (countKind ctx.parentBody 2) (countKind ctx.parentBody 3) ctx.parentBody.releases.length)

/-- The facts one delete segment carries for one wire input. -/
structure DelFacts (t : Trace) (segs h : Nat) (P : Word → Word → Word) (Q : Params) (hgt : Int) (H : Prim) (sigAt : Nat → Sig)
    (tx : Tx Sig) (inp : Input Sig) (j : Nat) : Prop where
  hj : (j + 1) * h ≤ segs * h
  path : Specie.Machines.StateRail.pathRoot P (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12))
    (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) (h - 2) = fun i : Fin 12 => t.pub_ i
  rpleaf : Specie.Machines.RprevRail.rpLeaf t j h = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
  gate : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0
  row : j * h + 1 < t.T - 1
  opw : ∃ txi : Int, Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Machines.TxToState.opW 0 txi (Specie.Machines.Placement.idxLo t j h (h - 2)) (Specie.Machines.Placement.idxHi t j h (h - 2))
  rb : word t (j * h + 1) 1018 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
  slotLo : Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat)
  slotHi : Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat)
  pos : ∃ i, ∃ h2 : i < (groupRows t t.T).length,
    rootAt t (groupRows t t.T)[i] = word t (j * h) 12
    ∧ ∃ tx' : Tx Sig, Specie.Machines.DigestStructural.Variant tx tx' ∧ msgOfGroup t (groupRows t t.T)[i] = message (height := hgt) Q H tx'

/-- The per-version output-count rule, from the derived spend bounds and the bridge shape rules. -/
theorem n_out_match (Q : Params) (tx : Tx Sig)
    (hs : tx.kind = .spend → 1 ≤ tx.outputs.length ∧ tx.outputs.length ≤ Q.MAX_OUTPUTS)
    (hb : match tx.kind with | .spend => True | .lock _ _ _ => tx.outputs.length = 1 | .register _ _ => tx.outputs.length = 1) :
    match tx.kind with
      | .spend => 1 ≤ tx.outputs.length ∧ tx.outputs.length ≤ Q.MAX_OUTPUTS
      | .lock _ _ _ => tx.outputs.length = 1
      | .register _ _ => tx.outputs.length = 1 := by
  obtain ⟨kind, inputs, outputs, feeMax, expiry⟩ := tx
  cases kind with
  | spend => exact hs rfl
  | lock a cid mc => exact hb
  | register cid => exact hb

/-- A bridge transaction, with at most one output, never meets the floor rule's premise. -/
theorem floor_of_bridge_count (Q : Params) (tx : Tx Sig) (hk : tx.kind ≠ .spend)
    (hb : match tx.kind with | .spend => True | .lock _ _ _ => tx.outputs.length = 1 | .register _ _ => tx.outputs.length = 1) :
    2 ≤ tx.outputs.length → ∀ o ∈ tx.outputs, Q.FLOOR ≤ o.coin.amount := by
  intro h2
  obtain ⟨kind, inputs, outputs, feeMax, expiry⟩ := tx
  cases kind with
  | spend => exact absurd rfl hk
  | lock a cid mc => simp only at hb h2; omega
  | register cid => simp only at hb h2; omega

/-- Block-wide slot facts: no reuse, no double write; derived from constraints, never assumed. -/
structure SlotFacts (body : Body Sig) : Prop where
  no_reuse : (consumedSlots body).Nodup
  no_double_write : (writtenSlots body).Nodup
  written_not_consumed : ∀ s ∈ writtenSlots body, s ∉ consumedSlots body

/-- Count identity: the trace's release count scaled by the fixed fee parameter. -/
abbrev ReleaseSumMatchesCount (t : Trace) (segs h : Nat) (Q : Params) (body : Body Sig) : Prop :=
  2 * (t.main (segs * h - 1) c_BFN_COL_HI + t.main (segs * h - 1) c_SRELW)
    = (body.releases.length : Int) * Q.F_FEE

section derivations
/-- The signature side's permutation-faithfulness statements, derived from the AIR's equations. -/
theorem perm_ap {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {hdr : Header} {pr : Word} {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {sigAt : Nat → Sig} {body : Body Sig} {st : State}
    (C : ComponentProofs t segs h n E P bhdr hdr pr)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st) : ApPermFaithful t P := by
  rw [C.block.hPZ]; exact Specie.Machines.SigPermLiftRaw.ap_perm_of_blocks C.block.canon K.sig_perm_blocks

theorem perm_msd {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {hdr : Header} {pr : Word} {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {sigAt : Nat → Sig} {body : Body Sig} {st : State}
    (C : ComponentProofs t segs h n E P bhdr hdr pr)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st) : MsdPermFaithful t P := by
  rw [C.block.hPZ]; exact Specie.Machines.SigPermLiftRaw.msd_perm_of_blocks C.block.canon K.sig_perm_blocks

theorem perm_rsd {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header} {hdr : Header} {pr : Word} {Q : Params} {H : Prim}
    {SigVerify : Word → Word → Sig → Prop} {sigAt : Nat → Sig} {body : Body Sig} {st : State}
    (C : ComponentProofs t segs h n E P bhdr hdr pr)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st) : RsdPermFaithful t P := by
  rw [C.block.hPZ]; exact Specie.Machines.SigPermLiftRaw.rsd_perm_of_blocks C.block.canon K.sig_perm_blocks

variable {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {bhdr : Premises.Header}
  (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
  (headerId : Header → Word)
  (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
  (PoWValid : Header → Prop) (ringPop : Ring → Int → List Word) (RingStep : Ring → Int → List Word → Ring → Prop)
  (ringRoot : Ring → Word) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
  (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
  (ctx : Context Sig Ring Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
include Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge'


/-- A transaction window's security-fee limbs are `H.secFee` at this height on its gross input. -/
theorem window_sec_is_secFee (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (F : ProtocolFormulas H) {j0 jd je : Nat} (W : Specie.Machines.TxEconomics.Win t h j0 jd je)
    (hje : (je + 1) * h ≤ segs * h) (s : Int) (hs0 : 0 ≤ s)
    (hgross : t.main ((je + 1) * h - 1) 538 + 65536 * t.main ((je + 1) * h - 1) 539 = s) :
    t.main ((je + 1) * h - 1) 5864 + 65536 * t.main ((je + 1) * h - 1) 5865 = H.secFee hdr.height s := by
  have M := C.block
  have hpad := M.hpad
  have h19 := M.h19
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have heT : (je + 1) * h - 1 < t.T := by omega
  have hE : SatAll t Composition.emissionGates :=
    Specie.Machines.EmissionLift.emission_of_M C.block
      (by have := C.stateWelds.height_range.2; rw [C.stateWelds.height_weld] at this; exact this)
      C.stateWelds.limbs_range.1.2 C.stateWelds.limbs_range.2.2
  have hrem : Sat t Specie.Extracted.SecDiv.ogc2 :=
    AuthModP.sat_sec_div C.block _ (by simp [Specie.Gen.LiftSecDiv.gates, Specie.Gen.LiftSecDiv.gates0])
  have hsec := Specie.Machines.SecFee.sec_eq_secFeeOf M hE hrem ((je + 1) * h - 1) heT W.stxe
  have hhgt : hdr.height = Specie.CV1.rawHeight t := by
    have hw := C.stateWelds.height_weld
    simp only [Specie.CV1.rawHeight]
    omega
  have hnn : 0 ≤ hdr.height := by
    rw [hhgt]; exact Specie.CV1.rawHeight_nonneg M.canon
  rw [F.secFee_def hdr.height s hnn hs0]
  simp only [Specie.Machines.SecFee.secOf, Specie.Machines.SecFee.iamtOf] at hsec
  rw [hsec, hgross, hhgt]

/-- The trace's op list is the wire op table, from the execution-root equality alone. -/
theorem exec_eq_of_root (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (hexec : hdr.executionRoot = (opTable H body).foldl H.P ZERO)
    (hsegs : 0 < segs) : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H body := by
  rcases Specie.Protocol.ExecLink.exec_link_of_native C.block C.h3 (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) H K.same_hash hdr ctx.parent.stateRoot
      C.stateWelds hsegs body hexec with hl | hl
  · exact hl
  · exact absurd hl K.no_op_fold_collision

/-- The trace's op list is the wire op table; bundled form of `exec_eq_of_root`. -/
theorem exec_eq (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hsegs : 0 < segs) : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H body :=
  exec_eq_of_root Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep
    bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N.execution_root hsegs

/-- The execution-root binding equates the trace's release count with the wire release count. -/
theorem relsum_of_native
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hsegs : 0 < segs) (hffee : Q.F_FEE = 2) :
    ReleaseSumMatchesCount t segs h Q body := by
  have h19 := C.block.h19
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hsegs
  have hcount := Specie.Machines.ReleaseBody.segTotal_of_body C.block H K.same_hash body hlink K.no_leaf_collision
  have htr := Specie.Machines.ReleaseCount.relacc_plus_srel C.block C.block.layout (Nat.mul_pos hsegs (by omega))
  unfold ReleaseSumMatchesCount
  rw [htr, hcount, hffee]
  ring


/-- The native release check bounds the gross encoded in the operation leaf. -/
theorem releases_gross_bounded_of_native
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body) :
    ∀ r ∈ body.releases, r.gross ≤ Q.A_MAX :=
  fun r hr => (N.release_amounts r hr).2.1

/-- Every transaction after a lock or registration is a bridge transaction. -/
theorem bridge_tx_suffix_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body) :
    Specie.Machines.BridgeTxPosition.BridgeTxSuffix body := by
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N (Specie.Machines.TxWindows.segs_pos_of_M C.block)
  exact Specie.Machines.BridgeTxPosition.bridgeSuffix_of_trace C.block (Specie.Machines.RailsLift.txidx_of_M C.block) H K.same_hash body
    hlink K.no_leaf_collision C.block.bridge_suffix_gates (fun k tx htx => N.tx_nonempty k tx (Option.mem_def.mpr htx))

/-- Each spend's wire inputs and outputs map positionally onto its trace window's segments. -/
theorem input_map_derived_of_native (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (hne : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, tx.inputs ≠ [] ∧ (tx.kind = .spend → tx.outputs ≠ []))
    (hexec : hdr.executionRoot = (opTable H body).foldl H.P ZERO)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (hk : tx.kind = .spend) :
    ∃ j0 jd je, V1.ShapeV1 t h j0 jd je ∧ (je + 1) * h ≤ segs * h
      ∧ message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0))
          = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
      ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat))
      ∧ (∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j ≤ je
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat))
      ∧ jd + 1 - j0 = tx.inputs.length ∧ je - jd = tx.outputs.length
      ∧ t.main (j0 * h) c_TXIDX = (k : Int) + 1 := by
  have hlink := exec_eq_of_root Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K hexec (Specie.Machines.TxWindows.segs_pos_of_M C.block)
  obtain ⟨hin, hout⟩ := hne k tx htx
  obtain ⟨j0, jd, je, Sh, hje, hx0, hmap, hmapo⟩ :=
    Specie.Machines.TxWindows.spend_window C.block (Specie.Machines.RailsLift.txidx_of_M C.block) H K.same_hash body hlink K.no_leaf_collision k tx htx hk hin (hout hk)
  obtain ⟨hcin, hcout, hpin, hpout⟩ :=
    Specie.Machines.DigestStructural.spend_positions C.block (Specie.Machines.RailsLift.txidx_of_M C.block) H K.same_hash body hlink K.no_leaf_collision k tx htx hk hin (hout hk) Sh hje hx0
  have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
  have hrb : ∀ j, j0 ≤ j → j ≤ je → word t (j * h + 1) 1018 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) := by
    intro j h1 h2
    have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hje
    rcases Nat.lt_or_ge jd j with hlt | hge
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hr, _⟩ :=
        Specie.Machines.TxToState.out_to_state_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
          j0 j hj (by omega) (Sh.out j hlt h2).2 (Specie.Machines.TxToState.txidx_const C.block (Specie.Machines.RailsLift.txidx_of_M C.block) Sh hje j h1 h2)
      exact hr
    · obtain ⟨_, _, _, _, _, _, _, _, hr, _⟩ :=
        Specie.Machines.TxToState.v1_delete_to_state C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
          (perm_blk C) (Specie.Machines.SigLift.sig_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.ap_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) C.batchLayout C.authLayout (perm_rsd C K) (perm_msd C K) (perm_ap C K)
          K.no_sig_fold_collision Sh hje j h1 hge
      exact hr
  have hwords := Specie.Machines.DigestStructural.spend_words (hlasttag := hlast) C.block H K.same_hash body K.no_out_commit_collision k tx htx hk Sh hje hcin hcout
    (fun p hp => (hpin p hp).2) (fun q hq => (hpout q hq).2) hrb
  have hhf := AuthModP.v1_head_fields_modp C.block Sh hje (lt_of_le_of_lt hje C.block.hpad)
  obtain ⟨n1, n2⟩ := Specie.Machines.TxEconomics.v1_counts_segments C.block (Specie.Machines.EconLift.econ_of_M C.block) Sh hje
  have h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length := by rw [← hhf.1.1, n1, hcin]
  have h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length := by rw [← hhf.1.2, n2, hcout]
  obtain ⟨c2, _, c4, _⟩ := Specie.Machines.TxEconomics.v1_head_limbs_canonical C.block Sh hje
  have hmsg := Specie.Machines.DigestStructural.spend_message (hda := hda) Q H K.same_hash K.same_txMessage hdom tx hk hwords h0 h1 c2 c4
  refine ⟨j0, jd, je, Sh, hje, hmsg, fun inp hinp => ?_, fun o ho => ?_, hcin, hcout, by exact_mod_cast hx0⟩
  · obtain ⟨j, hj0, hjd, hw, _⟩ := hmap inp hinp
    obtain ⟨_, _, _, _, _, _, _, hopw, _⟩ :=
      Specie.Machines.TxToState.v1_delete_to_state C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
        (perm_blk C) (Specie.Machines.SigLift.sig_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.ap_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) C.batchLayout C.authLayout (perm_rsd C K) (perm_msd C K) (perm_ap C K)
        K.no_sig_fold_collision Sh hje j hj0 hjd
    obtain ⟨hlo, hhi⟩ := Specie.Machines.TxWindows.opW_limbs (hopw.symm.trans hw)
    exact ⟨j, hj0, hjd, hlo, hhi⟩
  · obtain ⟨j, hjd, hje', hw, _⟩ := hmapo o ho
    have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hje
    have hout0 : t.main (j * h) c_OUT = 1 := (Sh.out j hjd hje').2
    have htxi : t.main (j * h + 1) c_TXIDX = t.main (j0 * h) c_TXIDX :=
      Specie.Machines.TxToState.txidx_const C.block (Specie.Machines.RailsLift.txidx_of_M C.block) Sh hje j (by omega) hje'
    obtain ⟨_, _, _, _, _, _, _, _, _, hopw, _⟩ :=
      Specie.Machines.TxToState.out_to_state_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
        j0 j hj (by omega) hout0 htxi
    obtain ⟨hlo, hhi⟩ := Specie.Machines.TxWindows.opW_limbs (hopw.symm.trans hw)
    exact ⟨j, hjd, hje', hlo, hhi⟩


/-- Spend input map; bundled form of `input_map_derived_of_native`. -/
theorem input_map_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (hk : tx.kind = .spend) :
    ∃ j0 jd je, V1.ShapeV1 t h j0 jd je ∧ (je + 1) * h ≤ segs * h
      ∧ message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0))
          = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
      ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat))
      ∧ (∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j ≤ je
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat))
      ∧ jd + 1 - j0 = tx.inputs.length ∧ je - jd = tx.outputs.length
      ∧ t.main (j0 * h) c_TXIDX = (k : Int) + 1 :=
  input_map_derived_of_native Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep
    bridgeRoot ReleaseAccepted ctx st hdr body bridge'
    C K N.tx_nonempty N.execution_root hdom hlast hda k tx htx hk
/-- Lock and register transactions map positionally onto their trace windows. -/
theorem bridge_input_map_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) :
    (∀ a cid mc, tx.kind = .lock a cid mc → ∃ js, (js + 1) * h ≤ segs * h ∧ 1 ≤ js ∧ t.main (js * h) c_SLOCKW = 1
      ∧ ∀ j0 jd, Specie.Machines.TxParse.Shape t h j0 jd js →
          message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead (Specie.Machines.DigestStructural.withCid tx (word t (js * h + 1) 12)) (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)) = Specie.Machines.MsgLane.txMessage E P
            ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12, word t (js * h + 1) 12, word t (js * h) 0]).foldl P
              (LockSeq.seedV2 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
          ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
              ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat))
          ∧ (∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j < js
              ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat))
          ∧ jd + 1 - j0 = tx.inputs.length ∧ js - 1 - jd = tx.outputs.length ∧ word t (js * h) 0 = amountWord a
          ∧ t.main (j0 * h) c_TXIDX = (k : Int) + 1)
    ∧ (∀ cid p, tx.kind = .register cid p → ∃ js, (js + 1) * h ≤ segs * h ∧ 1 ≤ js ∧ t.main (js * h) c_SREGW = 1
      ∧ ∀ j0 jd, V3.ShapeV3 t h j0 jd js →
          message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)) = Specie.Machines.MsgLane.txMessage E P
            ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12]).foldl P (LockSeq.seedV3 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
          ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
              ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat))
          ∧ (∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j < js
              ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat))
          ∧ jd + 1 - j0 = tx.inputs.length ∧ js - 1 - jd = tx.outputs.length
          ∧ t.main (j0 * h) c_TXIDX = (k : Int) + 1) := by
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N (Specie.Machines.TxWindows.segs_pos_of_M C.block)
  have hin := (N.tx_nonempty k tx htx).1
  constructor
  · intro a cid mc hk
    obtain ⟨js, hjs, hj1, hl, hsh⟩ :=
      Specie.Machines.TxWindows.lock_window C.block (Specie.Machines.RailsLift.txidx_of_M C.block) H K.same_hash body hlink K.no_leaf_collision k tx htx a cid mc hk
    refine ⟨js, hjs, hj1, hl, fun j0 jd Sh => ?_⟩
    obtain ⟨hx0, hmap, hmapo⟩ := hsh j0 jd Sh
    have hno := Specie.Machines.TxWindows.no_start_lock C.block Sh hjs
    have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
    have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
    have hjs1 : (js - 1 + 1) * h ≤ segs * h := by rw [show js - 1 + 1 = js by omega]; omega
    obtain ⟨hcin, hce, hrin, hrout, ha, hmc, _⟩ :=
      Specie.Machines.DigestStructural.lock_positions C.block (Specie.Machines.RailsLift.txidx_of_M C.block) C.h3 (Specie.Machines.OpDigestLift.odsat_of_M C.block) H K.same_hash body hlink K.no_leaf_collision
        K.no_lock_right_collision k tx htx a cid mc hk hin Sh hjs hx0
    have hcout : js - 1 - jd = tx.outputs.length := by omega
    have hrb : ∀ j, j0 ≤ j → j ≤ js - 1 → word t (j * h + 1) 1018 = Specie.Machines.BridgeFields.leafC t P h j := by
      intro j h1 h2
      have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hjs
      rcases Nat.lt_or_ge jd j with hlt | hge
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hr, _⟩ :=
          Specie.Machines.TxToState.out_to_state_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
            j0 j hj (by omega) (Sh.out j hlt (by omega)).2
            (Specie.Machines.TxToState.txidx_const_gen C.block (Specie.Machines.RailsLift.txidx_of_M C.block) j0 j hj (by omega) (fun j' h1' h2' => hno j' h1' (by omega)))
        exact hr
      · obtain ⟨_, _, _, _, _, _, _, _, hr, _⟩ :=
          Specie.Machines.TxToState.delete_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
            j0 j hj (by omega) h1 (Sh.del j h1 hge) (fun j' h1' h2' => hno j' h1' (by omega))
        exact hr
    rcases AuthModP.lock_authorized_modp C.block js hjs hj1 hl with ⟨j0', jd', Sh', _, hties', hcells, _, _⟩ | hcol
    swap
    · exact absurd hcol K.no_lock_fold_collision
    obtain ⟨e0, ed⟩ := Specie.Machines.TxWindows.shape_unique Sh Sh'
    subst e0; subst ed
    have hties : ∀ j, j0 ≤ j → j ≤ js - 1 →
        word t (j * h + 1) 3431 = if j = js - 1 ∧ jd < j then Specie.Machines.BridgeFields.changeW t P h j else Specie.Machines.BridgeFields.leafC t P h j := by
      intro j h1 h2
      rw [(hties' j h1 (by omega)).1]
      by_cases hc : j + 1 = js ∧ jd < j
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
    have hwords := Specie.Machines.DigestStructural.window_words (hlasttag := hlast) C.block H K.same_hash body K.no_out_commit_collision k tx htx hjs1 hs1 hs2 (by omega)
      hcin (by omega) hties hrin hrout hrb
    rw [show js - 1 - j0 + 1 = js - j0 by omega] at hwords
    have W := Specie.Machines.TxEconomics.lock_win C.block Sh hjs
    obtain ⟨n1, n2⟩ := Specie.Machines.TxEconomics.win_counts_segments C.block (Specie.Machines.EconLift.econ_of_M C.block) W hjs1
    rw [show js - 1 + 1 = js by omega] at n1 n2
    have h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length := by rw [← hcells.1, n1, hcin]
    have h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length := by rw [← hcells.2, n2, hcout]
    obtain ⟨c2, _, c4, _⟩ := Specie.Machines.TxEconomics.win_head_limbs_canonical C.block W hjs1
    have hmsg := Specie.Machines.DigestStructural.lock_message (hda := hda) Q H K.same_hash K.same_txMessage hdom tx a cid mc hk hwords hmc ha h0 h1 c2 c4
    refine ⟨hmsg, fun inp hinp => ?_, fun o ho => ?_, hcin, hcout, ha, hx0⟩
    · obtain ⟨j, hj0, hjd, hw, _⟩ := hmap inp hinp
      have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hjs
      obtain ⟨_, _, _, _, _, _, _, hopw, _⟩ :=
        Specie.Machines.TxToState.delete_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
          j0 j hj (by omega) hj0 (Sh.del j hj0 hjd) (fun j' h1 h2 => hno j' h1 (by omega))
      obtain ⟨hlo, hhi⟩ := Specie.Machines.TxWindows.opW_limbs (hopw.symm.trans hw)
      exact ⟨j, hj0, hjd, hlo, hhi⟩
    · obtain ⟨j, hjd, hjs', hw, _⟩ := hmapo o ho
      have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hjs
      have hout0 : t.main (j * h) c_OUT = 1 := (Sh.out j hjd hjs').2
      have htxi : t.main (j * h + 1) c_TXIDX = t.main (j0 * h) c_TXIDX :=
        Specie.Machines.TxToState.txidx_const_gen C.block (Specie.Machines.RailsLift.txidx_of_M C.block) j0 j hj (by omega) (fun j' h1 h2 => hno j' h1 (by omega))
      obtain ⟨_, _, _, _, _, _, _, _, _, hopw, _⟩ :=
        Specie.Machines.TxToState.out_to_state_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
          j0 j hj (by omega) hout0 htxi
      obtain ⟨hlo, hhi⟩ := Specie.Machines.TxWindows.opW_limbs (hopw.symm.trans hw)
      exact ⟨j, hjd, hjs', hlo, hhi⟩
  · intro cid p hk
    obtain ⟨js, hjs, hj1, hl, hsh⟩ :=
      Specie.Machines.TxWindows.register_window C.block (Specie.Machines.RailsLift.txidx_of_M C.block) H K.same_hash body hlink K.no_leaf_collision k tx htx cid p hk
    refine ⟨js, hjs, hj1, hl, fun j0 jd Sh => ?_⟩
    obtain ⟨hx0, hmap, hmapo⟩ := hsh j0 jd Sh
    have hno := Specie.Machines.TxWindows.no_start_register C.block Sh hjs
    have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
    have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
    have hjs1 : (js - 1 + 1) * h ≤ segs * h := by rw [show js - 1 + 1 = js by omega]; omega
    obtain ⟨hcin, hce, hrin, hrout, hcid⟩ :=
      Specie.Machines.DigestStructural.register_positions C.block (Specie.Machines.RailsLift.txidx_of_M C.block) C.h3 (Specie.Machines.OpDigestLift.odsat_of_M C.block) H K.same_hash body hlink K.no_leaf_collision
        K.no_reg_right_collision k tx htx cid p hk hin Sh hjs hx0
    have hcout : js - 1 - jd = tx.outputs.length := by omega
    have hrb : ∀ j, j0 ≤ j → j ≤ js - 1 → word t (j * h + 1) 1018 = Specie.Machines.BridgeFields.leafC t P h j := by
      intro j h1 h2
      have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hjs
      rcases Nat.lt_or_ge jd j with hlt | hge
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hr, _⟩ :=
          Specie.Machines.TxToState.out_to_state_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
            j0 j hj (by omega) (Sh.out j hlt (by omega)).2
            (Specie.Machines.TxToState.txidx_const_gen C.block (Specie.Machines.RailsLift.txidx_of_M C.block) j0 j hj (by omega) (fun j' h1' h2' => hno j' h1' (by omega)))
        exact hr
      · obtain ⟨_, _, _, _, _, _, _, _, hr, _⟩ :=
          Specie.Machines.TxToState.delete_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
            j0 j hj (by omega) h1 (Sh.del j h1 hge) (fun j' h1' h2' => hno j' h1' (by omega))
        exact hr
    rcases AuthModP.register_authorized_modp C.block js hjs hj1 hl with ⟨j0', jd', Sh', _, hties', hcells, _, _⟩ | hcol
    swap
    · exact absurd hcol K.no_lock_fold_collision
    obtain ⟨e0, ed⟩ := Specie.Machines.TxWindows.shape_unique_v3 Sh Sh'
    subst e0; subst ed
    have hties : ∀ j, j0 ≤ j → j ≤ js - 1 →
        word t (j * h + 1) 3431 = if j = js - 1 ∧ jd < j then Specie.Machines.BridgeFields.changeW t P h j else Specie.Machines.BridgeFields.leafC t P h j := by
      intro j h1 h2
      rw [(hties' j h1 (by omega)).1]
      by_cases hc : j + 1 = js ∧ jd < j
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
    have hwords := Specie.Machines.DigestStructural.window_words (hlasttag := hlast) C.block H K.same_hash body K.no_out_commit_collision k tx htx hjs1 hs1 hs2 (by omega)
      hcin (by omega) hties hrin hrout hrb
    rw [show js - 1 - j0 + 1 = js - j0 by omega] at hwords
    have W := Specie.Machines.TxEconomics.register_win C.block K.no_lock_fold_collision Sh hjs
    obtain ⟨n1, n2⟩ := Specie.Machines.TxEconomics.win_counts_segments C.block (Specie.Machines.EconLift.econ_of_M C.block) W hjs1
    rw [show js - 1 + 1 = js by omega] at n1 n2
    have h0 : t.main (j0 * h + 1) c_W0F = tx.inputs.length := by rw [← hcells.1, n1, hcin]
    have h1 : t.main (j0 * h + 1) c_W0F_1 = tx.outputs.length := by rw [← hcells.2, n2, hcout]
    obtain ⟨c2, _, c4, _⟩ := Specie.Machines.TxEconomics.win_head_limbs_canonical C.block W hjs1
    have hmsg := Specie.Machines.DigestStructural.register_message (hda := hda) Q H K.same_hash K.same_txMessage hdom tx cid p hk hwords hcid h0 h1 c2 c4
    refine ⟨hmsg, fun inp hinp => ?_, fun o ho => ?_, hcin, hcout, hx0⟩
    · obtain ⟨j, hj0, hjd, hw, _⟩ := hmap inp hinp
      have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hjs
      obtain ⟨_, _, _, _, _, _, _, hopw, _⟩ :=
        Specie.Machines.TxToState.delete_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
          j0 j hj (by omega) hj0 (Sh.del j hj0 hjd) (fun j' h1 h2 => hno j' h1 (by omega))
      obtain ⟨hlo, hhi⟩ := Specie.Machines.TxWindows.opW_limbs (hopw.symm.trans hw)
      exact ⟨j, hj0, hjd, hlo, hhi⟩
    · obtain ⟨j, hjd, hjs', hw, _⟩ := hmapo o ho
      have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hjs
      have hout0 : t.main (j * h) c_OUT = 1 := (Sh.out j hjd hjs').2
      have htxi : t.main (j * h + 1) c_TXIDX = t.main (j0 * h) c_TXIDX :=
        Specie.Machines.TxToState.txidx_const_gen C.block (Specie.Machines.RailsLift.txidx_of_M C.block) j0 j hj (by omega) (fun j' h1 h2 => hno j' h1 (by omega))
      obtain ⟨_, _, _, _, _, _, _, _, _, hopw, _⟩ :=
        Specie.Machines.TxToState.out_to_state_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
          j0 j hj (by omega) hout0 htxi
      obtain ⟨hlo, hhi⟩ := Specie.Machines.TxWindows.opW_limbs (hopw.symm.trans hw)
      exact ⟨j, hjd, hjs', hlo, hhi⟩

/-- Each lock credits the registry entry with the wire opening's chain id, or a collision. -/
theorem credited_chain_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hmint : Q.DOM_BRIDGE_MINT = 1112362580)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (a : Int) (o : MintOpening) (mc : Word) (hk : tx.kind = .lock a o mc)
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) (hx0 : t.main (j0 * h) c_TXIDX = k + 1)
    (hU : Specie.Machines.BridgeOpFold.BdUnique t)
    (A : Specie.Machines.BridgeLockAgg.LockAgg) (m : Trace) (W : Specie.Machines.BridgeLockAgg.LockAggWelds A m P t) :
    (A.creditedChain = o.chainId ∧ A.aWord = amountWord a ∧ A.mint = mc) ∨ MintCollision Q H o (Specie.Machines.BridgeLockAgg.creditedOpening m)
      ∨ BridgeFoldCollision t H (js * h + 1) A a mc :=
  credited_chain_of_lock C.block (Specie.Machines.RailsLift.txidx_of_M C.block) C.h3 (Specie.Machines.OpDigestLift.odsat_of_M C.block) (Specie.Machines.BdLift.bd_of_M C.block) (AuthModP.perm_bd C.block) (AuthModP.perm_op C.block) Q H K.same_hash hmint body
    (exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N (Specie.Machines.TxWindows.segs_pos_of_M C.block))
    K.no_leaf_collision K.no_lock_right_collision k tx htx a o mc hk (N.tx_nonempty k tx htx).1
    (N.lock_chain k tx htx a o mc hk).2 Sh hjs hx0 hU A m W

/-- A delete row's leaf is this wire input's commitment, from the execution-root equality. -/
theorem leaf_is_input_commit_of_root (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (hexec : hdr.executionRoot = (opTable H body).foldl H.P ZERO)
    (U : SlotFacts body)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (inp : Input Sig) (hinp : inp ∈ tx.inputs)
    (j : Nat) (D : DelFacts (hgt := hdr.height) t segs h P Q H sigAt tx inp j) :
    P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H inp.coin := by
  obtain ⟨txi, hopw⟩ := D.opw
  obtain ⟨k', tx', htx', inp', hinp', _, hlo2, hhi2, hC⟩ :=
    Specie.Protocol.ExecLink.delete_is_wire_input H K.same_hash body (exec_eq_of_root Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot
      BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K hexec hsegs) K.no_leaf_collision (j * h + 1) D.row D.gate
      txi _ _ _ hopw D.rb
  have hslot : inp.slot = inp'.slot := by
    have e1 : (inp.slot % 65536 : Nat) = (inp'.slot % 65536 : Nat) := by exact_mod_cast (D.slotLo.symm.trans hlo2)
    have e2 : (inp.slot / 65536 : Nat) = (inp'.slot / 65536 : Nat) := by exact_mod_cast (D.slotHi.symm.trans hhi2)
    omega
  rw [Specie.Protocol.ExecLink.input_unique_by_slot body U.no_reuse k k' tx tx' inp inp' htx hinp htx' hinp' hslot]; exact hC


/-- A delete row's leaf is the input commitment; bundled form. -/
theorem leaf_is_input_commit (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (inp : Input Sig) (hinp : inp ∈ tx.inputs)
    (j : Nat) (D : DelFacts (hgt := hdr.height) t segs h P Q H sigAt tx inp j) :
    P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H inp.coin :=
  leaf_is_input_commit_of_root Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep
    bridgeRoot ReleaseAccepted ctx st hdr body bridge'
    C K N.execution_root U hsegs k tx htx inp hinp j D
/-- From delete facts: a signature under the input's owner over a message it signed. -/
theorem authorized_attested_of_delete_of_root (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : CryptoAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (hexec : hdr.executionRoot = (opTable H body).foldl H.P ZERO)
    (U : SlotFacts body)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (inp : Input Sig) (hinp : inp ∈ tx.inputs)
    (j : Nat) (D : DelFacts (hgt := hdr.height) t segs h P Q H sigAt tx inp j) :
    ∃ (tx' : Tx Sig) (σ : Sig), Specie.Machines.DigestStructural.Variant tx tx'
      ∧ SigVerify inp.coin.owner (message (height := hdr.height) Q H tx') σ ∧ K.signed inp.coin.owner (message (height := hdr.height) Q H tx') := by
  have hC := leaf_is_input_commit_of_root Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot
    ReleaseAccepted ctx st hdr body bridge' C K.toStructAssumptions hexec U hsegs k tx htx inp hinp j D
  have hown : word t (j * h) 12 = inp.coin.owner :=
    Specie.Protocol.ExecLink.owner_of_commit H K.same_hash h segs body K.no_commit_collision j k D.hj tx inp htx hinp hC
  obtain ⟨i, h2, hroot, tx', hv, hm⟩ := D.pos
  have hw := K.wots i h2
  rw [hroot, hown] at hw
  have hsigned : K.signed inp.coin.owner (msgOfGroup t (groupRows t t.T)[i]) := by
    by_contra hns
    exact K.no_forgery ⟨i, h2, k, tx, inp, htx, hinp, hroot.trans hown, hw, hns⟩
  rw [hm] at hw hsigned
  exact ⟨tx', _, hv, hw, hsigned⟩

/-- Owner authorization from a delete; bundled form. -/
theorem authorized_attested_of_delete (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : CryptoAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (inp : Input Sig) (hinp : inp ∈ tx.inputs)
    (j : Nat) (D : DelFacts (hgt := hdr.height) t segs h P Q H sigAt tx inp j) :
    ∃ (tx' : Tx Sig) (σ : Sig), Specie.Machines.DigestStructural.Variant tx tx'
      ∧ SigVerify inp.coin.owner (message (height := hdr.height) Q H tx') σ ∧ K.signed inp.coin.owner (message (height := hdr.height) Q H tx') :=
  authorized_attested_of_delete_of_root Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep
    bridgeRoot ReleaseAccepted ctx st hdr body bridge'
    C K N.execution_root U hsegs k tx htx inp hinp j D

/-- A deleted input exists in the parent state at its recorded slot. -/
theorem input_exists_of_delete (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (V : ValidParent Q H headerId decode ringRoot bridgeRoot ctx st hdr)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (inp : Input Sig) (hinp : inp ∈ tx.inputs)
    (j : Nat) (D : DelFacts (hgt := hdr.height) t segs h P Q H sigAt tx inp j) :
    st inp.slot = commit H inp.coin := by
  have hC := leaf_is_input_commit Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot
    ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx inp hinp j D
  have hh := C.hh
  have hb : ∀ l, l < 30 → Specie.Machines.StateRail.bits t j h l = 0 ∨ Specie.Machines.StateRail.bits t j h l = 1 :=
    fun l hl => Specie.Protocol.ExecLink.bit01 C.block j D.hj l (by omega)
  have hroot : Specie.Machines.StateRail.pathRoot P (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12))
      (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) 30 = Specie.Machines.Merkle.merkle P 30 st := by
    have hp := D.path
    rw [show h - 2 = 30 by omega] at hp
    rw [hp, ← C.stateWelds.r_weld, ← V.parent_state, K.tree_is_merkle]
  rcases Specie.Machines.Merkle.path_opens _ _ _ st 30 hb hroot with heq | hcol
  · have hidx := Specie.Machines.Merkle.idx_of_limbs t j h (h - 2) (fun l hl => Specie.Protocol.ExecLink.bit01 C.block j D.hj l (by omega))
    rw [D.slotLo, D.slotHi, show h - 2 = 30 by omega] at hidx
    have hn : (inp.slot % 65536 + 65536 * (inp.slot / 65536) : Nat) = Specie.Machines.Merkle.idx (Specie.Machines.StateRail.bits t j h) 30 := by exact_mod_cast hidx
    rw [Nat.mod_add_div] at hn
    rw [hn, ← heq, hC]
  · exfalso; apply K.no_path_collision
    refine ⟨j, Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right D.hj (by omega)), ?_⟩
    rw [D.rpleaf, show h - 2 = 30 by omega]; exact hcol

/-- A spend output's slot is empty in the parent state. -/
theorem output_empty_of_insert (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (V : ValidParent Q H headerId decode ringRoot bridgeRoot ctx st hdr)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (o : Output)
    (hpath : Specie.Machines.StateRail.pathRoot P ZERO (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) (h - 2) = fun i : Fin 12 => t.pub_ i)
    (hrp : Specie.Machines.RprevRail.rpLeaf t j h = ZERO)
    (hlo : Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat)) (hhi : Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat)) :
    st o.slot = ZERO := by
  have hh := C.hh
  have hb : ∀ l, l < 30 → Specie.Machines.StateRail.bits t j h l = 0 ∨ Specie.Machines.StateRail.bits t j h l = 1 :=
    fun l hl => Specie.Protocol.ExecLink.bit01 C.block j hj l (by omega)
  have hroot : Specie.Machines.StateRail.pathRoot P ZERO (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) 30 = Specie.Machines.Merkle.merkle P 30 st := by
    have hp := hpath
    rw [show h - 2 = 30 by omega] at hp
    rw [hp, ← C.stateWelds.r_weld, ← V.parent_state, K.tree_is_merkle]
  rcases Specie.Machines.Merkle.path_opens _ _ _ st 30 hb hroot with heq | hcol
  · have hidx := Specie.Machines.Merkle.idx_of_limbs t j h (h - 2) (fun l hl => Specie.Protocol.ExecLink.bit01 C.block j hj l (by omega))
    rw [hlo, hhi, show h - 2 = 30 by omega] at hidx
    have hn : (o.slot % 65536 + 65536 * (o.slot / 65536) : Nat) = Specie.Machines.Merkle.idx (Specie.Machines.StateRail.bits t j h) 30 := by exact_mod_cast hidx
    rw [Nat.mod_add_div] at hn
    rw [hn, ← heq]
  · exfalso; apply K.no_path_collision
    refine ⟨j, Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hj (by omega)), ?_⟩
    rw [hrp, show h - 2 = 30 by omega]; exact hcol

/-- Delete facts for every input of every transaction. -/
theorem delfacts_of_input (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (inp : Input Sig) (hinp : inp ∈ tx.inputs) :
    ∃ j, DelFacts (hgt := hdr.height) t segs h P Q H sigAt tx inp j := by
  cases hk : tx.kind with
  | spend =>
    obtain ⟨j0, jd, je, Sh, hje, hmsg, hmap, _, _, _, _⟩ := input_map_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx hk
    obtain ⟨j, hj0, hjd, hlo', hhi'⟩ := hmap inp hinp
    obtain ⟨hpath, hrp, _, _, _, hgate, hr1, hopw, hrb, _, i, h1, h2, hi, hroot, hm, _⟩ :=
      Specie.Machines.TxToState.v1_delete_to_state C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
        (perm_blk C) (Specie.Machines.SigLift.sig_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.ap_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) C.batchLayout C.authLayout (perm_rsd C K) (perm_msd C K) (perm_ap C K)
        K.no_sig_fold_collision Sh hje j hj0 hjd
    exact ⟨j, ⟨le_trans (Nat.mul_le_mul_right h (by have := Sh.jd_lt; omega : j + 1 ≤ je + 1)) hje, hpath, hrp, hgate, hr1, ⟨_, hopw⟩, hrb,
      hlo', hhi', i, h2, hroot, ⟨_, Specie.Machines.DigestStructural.variant_head _ _ _, hm.trans hmsg.symm⟩⟩⟩
  | lock a cid mc =>
    obtain ⟨js, hjs, hpos, hlock, hsh⟩ := (bridge_input_map_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx).1 a cid mc hk
    obtain ⟨j0, jd, Sh, hall⟩ :=
      Specie.Machines.TxToState.lock_delete_to_state C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
        (perm_blk C) (Specie.Machines.SigLift.sig_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.ap_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) C.batchLayout C.authLayout (perm_rsd C K) (perm_msd C K) (perm_ap C K)
        K.no_sig_fold_collision K.no_lock_fold_collision js hjs hpos hlock
    obtain ⟨hmsg, hmap, _, _⟩ := hsh j0 jd Sh
    obtain ⟨j, hj0, hjd, hlo', hhi'⟩ := hmap inp hinp
    obtain ⟨hpath, hrp, _, _, _, hgate, hr1, hopw, hrb, _, i, h1, h2, hi, hroot, hm, _⟩ := hall j hj0 hjd
    exact ⟨j, ⟨le_trans (Nat.mul_le_mul_right h (by have := Sh.jd_lt; omega : j + 1 ≤ js + 1)) hjs, hpath, hrp, hgate, hr1, ⟨_, hopw⟩, hrb,
      hlo', hhi', i, h2, hroot, ⟨_, Specie.Machines.DigestStructural.variant_lock tx a cid mc hk _ _ _, hm.trans hmsg.symm⟩⟩⟩
  | register cid p =>
    obtain ⟨js, hjs, hpos, hreg, hsh⟩ := (bridge_input_map_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx).2 cid p hk
    obtain ⟨j0, jd, Sh, hall⟩ :=
      Specie.Machines.TxToState.register_delete_to_state C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
        (perm_blk C) (Specie.Machines.SigLift.sig_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.ap_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) C.batchLayout C.authLayout (perm_rsd C K) (perm_msd C K) (perm_ap C K)
        K.no_sig_fold_collision K.no_lock_fold_collision js hjs hpos hreg
    obtain ⟨hmsg, hmap, _, _⟩ := hsh j0 jd Sh
    obtain ⟨j, hj0, hjd, hlo', hhi'⟩ := hmap inp hinp
    obtain ⟨hpath, hrp, _, _, _, hgate, hr1, hopw, hrb, _, i, h1, h2, hi, hroot, hm, _⟩ := hall j hj0 hjd
    exact ⟨j, ⟨le_trans (Nat.mul_le_mul_right h (by have := Sh.jd_lt; omega : j + 1 ≤ js + 1)) hjs, hpath, hrp, hgate, hr1, ⟨_, hopw⟩, hrb,
      hlo', hhi', i, h2, hroot, ⟨_, Specie.Machines.DigestStructural.variant_head _ _ _, hm.trans hmsg.symm⟩⟩⟩


/-- The spend map's per-input clauses give that segment's delete facts, all in one window. -/
theorem delfacts_of_v1_map (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (tx : Tx Sig)
    {F X : Int} (hmsg : message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx F X) = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)))))
    (inp : Input Sig) (j : Nat) (hj0 : j0 ≤ j) (hjd : j ≤ jd)
    (hlo' : Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat)) (hhi' : Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat)) :
    DelFacts (hgt := hdr.height) t segs h P Q H sigAt tx inp j := by
  obtain ⟨hpath, hrp, _, _, _, hgate, hr1, hopw, hrb, _, i, h1, h2, hi, hroot, hm, _⟩ :=
    Specie.Machines.TxToState.v1_delete_to_state C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
      (perm_blk C) (Specie.Machines.SigLift.sig_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.ap_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) C.batchLayout C.authLayout (perm_rsd C K) (perm_msd C K) (perm_ap C K)
      K.no_sig_fold_collision Sh hje j hj0 hjd
  exact ⟨le_trans (Nat.mul_le_mul_right h (by have := Sh.jd_lt; omega : j + 1 ≤ je + 1)) hje, hpath, hrp, hgate, hr1, ⟨_, hopw⟩, hrb,
    hlo', hhi', i, h2, hroot, ⟨_, Specie.Machines.DigestStructural.variant_head _ _ _, hm.trans hmsg.symm⟩⟩

/-- A transaction-end segment yields its transaction, its window, and the window's counts. -/
theorem spend_counts_of_stxe (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1)
    (hlk : t.main (j * h + h - 1) c_SLKTX = 0) (hrg : t.main (j * h + h - 1) c_SRGTX = 0) :
    ∃ (k : Nat) (tx : Tx Sig) (j0 jd : Nat), body.txs[k]? = some tx
      ∧ V1.ShapeV1 t h j0 jd j
      ∧ t.main (j0 * h) c_TXIDX = ((k : Nat) : Int) + 1
      ∧ t.main (j * h + 1) c_TXIDX = ((k : Nat) : Int) + 1
      ∧ (tx.kind = .spend → jd + 1 - j0 = tx.inputs.length ∧ j - jd = tx.outputs.length
          ∧ (Specie.Machines.StateSeq.opSegs t h j0).length = Specie.Machines.DigestStructural.txBase H body k) := by
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N (Specie.Machines.TxWindows.segs_pos_of_M C.block)
  obtain ⟨k, tx, j0, jd, htx, Sh, hx0, hsc1⟩ :=
    Specie.Machines.DigestStructural.hx0_of_stxe C.block (Specie.Machines.RailsLift.txidx_of_M C.block) H K.same_hash body hlink
      K.no_leaf_collision j hj hj1 hstxe hlk hrg
  refine ⟨k, tx, j0, jd, htx, Sh, hx0, hsc1, fun hk => ?_⟩
  obtain ⟨hin, hout⟩ := N.tx_nonempty k tx htx
  obtain ⟨hcin, hcout, _, _⟩ :=
    Specie.Machines.DigestStructural.spend_positions C.block (Specie.Machines.RailsLift.txidx_of_M C.block) H K.same_hash body hlink
      K.no_leaf_collision k tx htx hk hin (hout hk) Sh hj (by exact_mod_cast hx0)
  have hlenb : (Specie.Protocol.ExecLink.txSpecs H (k + 1) tx).length = j - j0 + 1 := by
    rw [Specie.Machines.DigestStructural.txSpecs_length_spend H (k + 1) tx hk]
    have := Sh.j0_le; have := Sh.jd_lt
    omega
  exact ⟨hcin, hcout,
    Specie.Machines.DigestStructural.win_starts_block C.block (Specie.Machines.RailsLift.txidx_of_M C.block) H K.same_hash body hlink
      K.no_leaf_collision Sh hj k tx htx
      hx0 hlenb⟩

/-- A transaction has at most one end segment. -/
theorem stxe_end_unique_of_spend (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (hspend : ∀ (k : Nat) (tx : Tx Sig), body.txs[k]? = some tx → tx.kind = .spend)
    (j j' : Nat)
    (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hstxe : t.main (j * h + h - 1) c_STXEW = 1)
    (hlk : t.main (j * h + h - 1) c_SLKTX = 0) (hrg : t.main (j * h + h - 1) c_SRGTX = 0)
    (hj' : (j' + 1) * h ≤ segs * h) (hj1' : 1 ≤ j')
    (hstxe' : t.main (j' * h + h - 1) c_STXEW = 1)
    (hlk' : t.main (j' * h + h - 1) c_SLKTX = 0) (hrg' : t.main (j' * h + h - 1) c_SRGTX = 0)
    (hsame : t.main (j * h + 1) c_TXIDX = t.main (j' * h + 1) c_TXIDX) :
    j = j' := by
  obtain ⟨k, tx, j0, jd, htx, Sh, hx0, hsc1, hc⟩ :=
    spend_counts_of_stxe Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom hlast hda j hj hj1 hstxe hlk hrg
  obtain ⟨k', tx', j0', jd', htx', Sh', hx0', hsc1', hc'⟩ :=
    spend_counts_of_stxe Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom hlast hda j' hj' hj1' hstxe' hlk' hrg'
  obtain ⟨hcin, hcout, hb0⟩ := hc (hspend k tx htx)
  obtain ⟨hcin', hcout', hb0'⟩ := hc' (hspend k' tx' htx')
  have s1 := Sh.j0_le; have s2 := Sh.jd_lt; have s3 := Sh'.j0_le; have s4 := Sh'.jd_lt
  have hkk : k = k' := by omega
  have hfire0 := Specie.Machines.DigestStructural.win_seg_fires C.block Sh hj j0 le_rfl (by omega)
  have hfire0' := Specie.Machines.DigestStructural.win_seg_fires C.block Sh' hj' j0' le_rfl (by omega)
  have hbj0 : (j0 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hj
  have hbj0' : (j0' + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hj'
  have hj00 : j0 = j0' :=
    Specie.Machines.DigestStructural.pos_inj C.block j0 j0' hbj0 hbj0' hfire0 hfire0' (by rw [hb0, hb0', hkk])
  have htt : tx = tx' := by
    have h1 : body.txs[k']? = some tx := by rw [← hkk]; exact htx
    rw [htx'] at h1; exact (Option.some.inj h1).symm
  rw [htt] at hcin hcout
  omega

/-- The spend map together with its input and output counts. -/
theorem v1_map_with_counts_of_native (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (hne : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, tx.inputs ≠ [] ∧ (tx.kind = .spend → tx.outputs ≠ []))
    (hexec : hdr.executionRoot = (opTable H body).foldl H.P ZERO)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (hk : tx.kind = .spend) :
    ∃ j0 jd je, V1.ShapeV1 t h j0 jd je ∧ (je + 1) * h ≤ segs * h
      ∧ message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0))
          = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
      ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat))
      ∧ (∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j ≤ je
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat))
      ∧ jd + 1 - j0 = tx.inputs.length ∧ je - jd = tx.outputs.length
      ∧ t.main (j0 * h) c_TXIDX = (k : Int) + 1 :=
  input_map_derived_of_native (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K hne hexec hdom k tx htx hk

/-- The spend map with counts; bundled form. -/
theorem v1_map_with_counts (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (hk : tx.kind = .spend) :
    ∃ j0 jd je, V1.ShapeV1 t h j0 jd je ∧ (je + 1) * h ≤ segs * h
      ∧ message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0))
          = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
      ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat))
      ∧ (∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j ≤ je
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat))
      ∧ jd + 1 - j0 = tx.inputs.length ∧ je - jd = tx.outputs.length
      ∧ t.main (j0 * h) c_TXIDX = (k : Int) + 1 :=
  v1_map_with_counts_of_native (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep
    bridgeRoot ReleaseAccepted ctx st hdr body bridge'
    C K N.tx_nonempty N.execution_root hdom k tx htx hk

/-- A spend input's delete segment carries the input's amount word. -/
theorem v1_input_amount_word_of_root (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (hexec : hdr.executionRoot = (opTable H body).foldl H.P ZERO)
    (U : SlotFacts body)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    {F X : Int} (hmsg : message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx F X) = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)))))
    (inp : Input Sig) (hinp : inp ∈ tx.inputs) (j : Nat) (hj0 : j0 ≤ j) (hjd : j ≤ jd)
    (hlo' : Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat)) (hhi' : Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat)) :
    word t (j * h) 0 = amountWord inp.coin.amount := by
  have D := delfacts_of_v1_map Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K Sh hje tx hmsg inp j hj0 hjd hlo' hhi'
  have hC := leaf_is_input_commit_of_root Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K hexec U hsegs k tx htx inp hinp j D
  exact Specie.Protocol.ExecLink.amount_of_commit H K.same_hash h segs body K.no_commit_collision j k D.hj tx inp htx hinp hC

/-- A spend input's delete segment carries its amount word; bundled form. -/
theorem v1_input_amount_word (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    {F X : Int} (hmsg : message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx F X) = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)))))
    (inp : Input Sig) (hinp : inp ∈ tx.inputs) (j : Nat) (hj0 : j0 ≤ j) (hjd : j ≤ jd)
    (hlo' : Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat)) (hhi' : Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat)) :
    word t (j * h) 0 = amountWord inp.coin.amount :=
  v1_input_amount_word_of_root Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep
    bridgeRoot ReleaseAccepted ctx st hdr body bridge'
    C K N.execution_root U hsegs k tx htx Sh hje hmsg inp hinp j hj0 hjd hlo' hhi'

/-- A spend window's gross-input limbs equal the wire transaction's input sum. -/
theorem v1_gross_is_sumIn (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (hexec : hdr.executionRoot = (opTable H body).foldl H.P ZERO)
    (U : SlotFacts body)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    {F X : Int} (hmsg : message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx F X) = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i)))))
    (hamt : ∀ i ∈ tx.inputs, 0 ≤ i.coin.amount)
    (hmap : ∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
        ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat)
        ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat))
    (hcin : jd + 1 - j0 = tx.inputs.length) :
    t.main ((je + 1) * h - 1) 538 + 65536 * t.main ((je + 1) * h - 1) 539 = sumIn tx := by
  classical
  have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
  choose gin hgin using hmap
  let g : Input Sig → Nat := fun inp => if hi : inp ∈ tx.inputs then gin inp hi else 0
  have hg : ∀ inp (hi : inp ∈ tx.inputs), g inp = gin inp hi := fun inp hi => by simp [g, hi]
  have hin_nodup : tx.inputs.Nodup := (Specie.Protocol.ExecLink.inputs_nodup_of_no_reuse body U.no_reuse k tx htx).of_map _
  have hin_sum : (tx.inputs.map (fun i => i.coin.amount)).sum = Specie.Machines.TxSums.sumFrom (Specie.Machines.TxEconomics.amt t h) j0 (jd + 1) := by
    apply Specie.Machines.TxEconomics.list_sum_eq_sumFrom tx.inputs hin_nodup g _ _ j0 jd (by omega)
    · intro inp hi; rw [hg inp hi]; exact ⟨(hgin inp hi).1, (hgin inp hi).2.1⟩
    · intro x hx y hy hxy
      rw [hg x hx, hg y hy] at hxy
      obtain ⟨_, _, hlx, hhx⟩ := hgin x hx
      obtain ⟨_, _, hly, hhy⟩ := hgin y hy
      rw [hxy] at hlx hhx
      have h1 : x.slot % 65536 = y.slot % 65536 := by have := hlx.symm.trans hly; exact_mod_cast this
      have h2 : x.slot / 65536 = y.slot / 65536 := by have := hhx.symm.trans hhy; exact_mod_cast this
      exact Specie.Protocol.ExecLink.input_unique_by_slot body U.no_reuse k k tx tx x y htx hx htx hy (by omega)
    · exact hcin.symm
    · intro inp hi
      rw [hg inp hi]
      obtain ⟨hj0, hjd, hlo', hhi'⟩ := hgin inp hi
      have hw := v1_input_amount_word_of_root Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K hexec U hsegs k tx htx Sh hje hmsg inp hi (gin inp hi) hj0 hjd hlo' hhi'
      exact (Specie.Machines.TxEconomics.amt_of_amountWord t (gin inp hi) h _ (hamt inp hi) hw).symm
  simp only [sumIn]
  rw [hin_sum]
  exact Specie.Machines.TxEconomics.v1_iamt_is_gross C.block (Specie.Machines.EconLift.econ_of_M C.block) Sh hje


/-- The AIR's fee-ceiling and expiry gates hold for the head the signed message carries. -/
theorem v1_head_attested_of_native (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (hne : ∀ k : Nat, ∀ tx ∈ body.txs[k]?, tx.inputs ≠ [] ∧ (tx.kind = .spend → tx.outputs ≠ []))
    (hexec : hdr.executionRoot = (opTable H body).foldl H.P ZERO)
    (F : ProtocolFormulas H) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q) (hamax : Q.A_MAX = 4294967295)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (hk : tx.kind = .spend)
    (U : SlotFacts body) (hamt : ∀ i ∈ tx.inputs, 0 ≤ i.coin.amount) :
    ∃ j0 jd je, V1.ShapeV1 t h j0 jd je ∧ (je + 1) * h ≤ segs * h
      ∧ message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0))
          = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
      ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat))
      ∧ jd + 1 - j0 = tx.inputs.length ∧ je - jd = tx.outputs.length
      ∧ H.realizedFee hdr.baseFee (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
          + H.secFee hdr.height (sumIn tx) ≤ Specie.Machines.DigestStructural.traceFee t h j0
      ∧ hdr.height ≤ Specie.Machines.DigestStructural.traceExp t h j0
      ∧ 0 ≤ Specie.Machines.DigestStructural.traceFee t h j0 ∧ Specie.Machines.DigestStructural.traceFee t h j0 ≤ Q.A_MAX ∧ Specie.Machines.DigestStructural.traceExp t h j0 ≤ Q.A_MAX := by
  obtain ⟨j0, jd, je, Sh, hje, hmsg, hmap, _, hcin, hcout, _⟩ := v1_map_with_counts_of_native (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K hne hexec hdom k tx htx hk
  have hhf := AuthModP.v1_head_fields_modp C.block Sh hje (lt_of_le_of_lt hje C.block.hpad)
  have hsecLo := (AuthModP.canon C.block).main ((je + 1) * h - 1) 5864
  have hsecHi := (AuthModP.canon C.block).main ((je + 1) * h - 1) 5865
  have hle : t.main ((je + 1) * h - 1) 2658 + 65536 * t.main ((je + 1) * h - 1) 2659
      + H.secFee hdr.height (sumIn tx) ≤ t.main (j0 * h + 1) c_W0F_2 + 65536 * t.main (j0 * h + 1) c_W0F_3 := by
    have hs0 : 0 ≤ sumIn tx := by
      simp only [sumIn]
      exact List.sum_nonneg (fun x hx => by
        simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hamt a ha)
    have hsecw := window_sec_is_secFee Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C F (Specie.Machines.TxEconomics.v1_win C.block Sh hje) hje (sumIn tx) hs0
      (v1_gross_is_sumIn Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K hexec U (Specie.Machines.TxWindows.segs_pos_of_M C.block) k tx htx Sh hje hmsg hamt hmap hcin)
    rw [← hsecw]
    exact hhf.2.1
  have hfee := Specie.Machines.TxEconomics.v1_derived_fee C.block (Specie.Machines.EconLift.econ_of_M C.block) Sh hje
  have hver : tx.kind.version = 1 := by rw [hk]; rfl
  have hlx : t.pub_ 118 + 65536 * t.pub_ 119 ≤ t.main (j0 * h + 1) c_W0F_4 + 65536 * t.main (j0 * h + 1) c_W0F_5 := hhf.2.2
  obtain ⟨b2, b3, b4, b5⟩ := Specie.Machines.TxEconomics.v1_head_limbs_canonical C.block Sh hje
  refine ⟨j0, jd, je, Sh, hje, hmsg, hmap, hcin, hcout, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hver, F.vsize_v1, F.realizedFee_def, C.stateWelds.base_fee_weld, ← hcin, ← hcout, ← hfee]
    simp only [Specie.Machines.DigestStructural.traceFee]; exact hle
  · rw [C.stateWelds.height_weld]; simp only [Specie.Machines.DigestStructural.traceExp]; exact hlx
  · simp only [Specie.Machines.DigestStructural.traceFee]; omega
  · rw [hamax]; simp only [Specie.Machines.DigestStructural.traceFee]; omega
  · rw [hamax]; simp only [Specie.Machines.DigestStructural.traceExp]; omega


/-- The spend head, attested; bundled form. -/
theorem v1_head_attested (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (F : ProtocolFormulas H) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q) (hamax : Q.A_MAX = 4294967295)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (hk : tx.kind = .spend)
    (U : SlotFacts body) (hamt : ∀ i ∈ tx.inputs, 0 ≤ i.coin.amount) :
    ∃ j0 jd je, V1.ShapeV1 t h j0 jd je ∧ (je + 1) * h ≤ segs * h
      ∧ message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0))
          = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
      ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (inp.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (inp.slot / 65536 : Nat))
      ∧ jd + 1 - j0 = tx.inputs.length ∧ je - jd = tx.outputs.length
      ∧ H.realizedFee hdr.baseFee (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
          + H.secFee hdr.height (sumIn tx) ≤ Specie.Machines.DigestStructural.traceFee t h j0
      ∧ hdr.height ≤ Specie.Machines.DigestStructural.traceExp t h j0
      ∧ 0 ≤ Specie.Machines.DigestStructural.traceFee t h j0 ∧ Specie.Machines.DigestStructural.traceFee t h j0 ≤ Q.A_MAX ∧ Specie.Machines.DigestStructural.traceExp t h j0 ≤ Q.A_MAX :=
  v1_head_attested_of_native Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep
    bridgeRoot ReleaseAccepted ctx st hdr body bridge'
    C K N.tx_nonempty N.execution_root F hdom hlast hda hamax k tx htx hk U hamt
/-- An output segment of a transaction window carries the wire output's amount word. -/
theorem win_output_amount_word (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx)
    {j0 jd je : Nat} (W : Specie.Machines.TxEconomics.Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (o : Output) (ho : o ∈ tx.outputs) (j : Nat) (hjd : jd < j) (hje' : j ≤ je)
    (hlo' : Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat)) (hhi' : Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat)) :
    word t (j * h) 0 = amountWord o.coin.amount := by
  have hexec := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hsegs
  have _s1 := W.j0_pos; have _s2 := W.j0_le
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  obtain ⟨_, _, _, _, _, _, _, hgate, hr1, hopw, hrb, _⟩ :=
    Specie.Machines.TxToState.out_to_state_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block) j0 j hj (by omega)
      (W.out j hjd hje').2 (Specie.Machines.TxToState.txidx_const_gen C.block (Specie.Machines.RailsLift.txidx_of_M C.block) j0 j hj (by omega) (Specie.Machines.TxEconomics.win_txidx_window C.block W hje j hje'))
  obtain ⟨k', tx', htx', o', ho', _, hlo2, hhi2, hC⟩ :=
    Specie.Protocol.ExecLink.insert_is_wire_output H K.same_hash body hexec K.no_leaf_collision _ hr1 hgate _ _ _ _ hopw hrb
  have h1 : o'.slot % 65536 = o.slot % 65536 := by have := hlo2.symm.trans hlo'; exact_mod_cast this
  have h2 : o'.slot / 65536 = o.slot / 65536 := by have := hhi2.symm.trans hhi'; exact_mod_cast this
  have hoo : o' = o := Specie.Protocol.ExecLink.output_unique_by_slot body U.no_double_write k' k tx' tx o' o htx' ho' htx ho (by omega)
  rw [hoo] at hC
  exact Specie.Protocol.ExecLink.amount_of_output_commit H K.same_hash h segs body K.no_out_commit_collision j k hj tx o htx ho hC

/-- Spend instance of `win_output_amount_word`. -/
theorem v1_output_amount_word (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (o : Output) (ho : o ∈ tx.outputs) (j : Nat) (hjd : jd < j) (hje' : j ≤ je)
    (hlo' : Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat)) (hhi' : Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat)) :
    word t (j * h) 0 = amountWord o.coin.amount :=
  win_output_amount_word Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx (Specie.Machines.TxEconomics.v1_win C.block Sh hje) hje o ho j hjd hje' hlo' hhi'

/-- Every spend input and output amount lies in `[0, A_MAX]`. -/
theorem v1_amounts_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (hsegs : 0 < segs) (hamax : Q.A_MAX = 4294967295)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (hk : tx.kind = .spend) :
    (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ Q.A_MAX) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ Q.A_MAX) := by
  obtain ⟨j0, jd, je, Sh, hje, hmsg, hmap, hmapo, _, _, _⟩ := v1_map_with_counts (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx hk
  have hnoreg := Specie.Machines.TxEconomics.v1_window_noreg C.block Sh hje
  have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  rw [hamax]
  constructor
  · intro inp hinp
    obtain ⟨j, hj0, hjd, hlo', hhi'⟩ := hmap inp hinp
    have hw := v1_input_amount_word Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx Sh hje hmsg inp hinp j hj0 hjd hlo' hhi'
    have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
    exact Specie.Machines.TxEconomics.amount_bounds_of_amountWord t j h _ hw (Specie.Machines.TxEconomics.segment_amount_canonical C.block (Specie.Machines.EconLift.econ_of_M C.block) j hj (hnoreg j hj0 (by omega)))
  · intro o ho
    obtain ⟨j, hjd, hje', hlo', hhi'⟩ := hmapo o ho
    have hw := v1_output_amount_word Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx Sh hje o ho j hjd hje' hlo' hhi'
    have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
    exact Specie.Machines.TxEconomics.amount_bounds_of_amountWord t j h _ hw (Specie.Machines.TxEconomics.segment_amount_canonical C.block (Specie.Machines.EconLift.econ_of_M C.block) j hj (hnoreg j (by omega) hje'))

/-- With two or more outputs, every spend output pays at least `FLOOR`. -/
theorem v1_floor_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (hsegs : 0 < segs) (hfloor : Q.FLOOR = 21000)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (hk : tx.kind = .spend) :
    2 ≤ tx.outputs.length → ∀ o ∈ tx.outputs, Q.FLOOR ≤ o.coin.amount := by
  intro h2 o ho
  obtain ⟨j0, jd, je, Sh, hje, hmsg, hmap, hmapo, _, hcout, _⟩ := v1_map_with_counts (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx hk
  have hnoreg := Specie.Machines.TxEconomics.v1_window_noreg C.block Sh hje
  have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hpad := C.block.hpad
  have h19 := C.block.h19
  obtain ⟨j, hjd, hje', hlo', hhi'⟩ := hmapo o ho
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  have hjh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hw := v1_output_amount_word Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx Sh hje o ho j hjd hje' hlo' hhi'
  have hc := Specie.Machines.TxEconomics.segment_amount_canonical C.block (Specie.Machines.EconLift.econ_of_M C.block) j hj (hnoreg j (by omega) hje')
  have hb := Specie.Machines.TxEconomics.amount_bounds_of_amountWord t j h _ hw hc
  have ha := Specie.Machines.TxEconomics.amt_of_amountWord t j h _ hb.1 hw
  have hg := Specie.Machines.TxEconomics.v1_floor_gate C.block (Specie.Machines.EconLift.econ_of_M C.block) Sh hje (by omega) j hjd hje'
  have hfl := Specie.Machines.TxEconomics.floor_on_row C.block (j * h) (by omega) hg
  rw [hfloor, ← ha]; exact hfl

-- spec: def:mintcommit
/-- Every input of every transaction is signed by its owner over the wire transaction. -/
theorem authorized_attested (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : CryptoAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (F : ProtocolFormulas H) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q) (hamax : Q.A_MAX = 4294967295)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (inp : Input Sig) (hinp : inp ∈ tx.inputs) :
    ∃ (tx' : Tx Sig) (σ : Sig), Specie.Machines.DigestStructural.Variant tx tx'
      ∧ SigVerify inp.coin.owner (message (height := hdr.height) Q H tx') σ ∧ K.signed inp.coin.owner (message (height := hdr.height) Q H tx')
      ∧ (tx.kind = .spend → ∃ Fh Xh : Int, tx' = Specie.Machines.DigestStructural.withHead tx Fh Xh
          ∧ H.realizedFee hdr.baseFee (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
              + H.secFee hdr.height (sumIn tx) ≤ Fh
          ∧ hdr.height ≤ Xh ∧ 0 ≤ Fh ∧ Fh ≤ Q.A_MAX ∧ Xh ≤ Q.A_MAX) := by
  obtain ⟨kd, hk⟩ : ∃ kd, tx.kind = kd := ⟨_, rfl⟩
  cases kd with
  | spend =>
    have hamt := (v1_amounts_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K.toStructAssumptions N U hdom hsegs hamax k tx htx hk).1
    obtain ⟨j0, jd, je, Sh, hje, hmsg, hmap, _, _, hceil, hexp, hb0, hb1, hb2⟩ :=
      v1_head_attested (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K.toStructAssumptions N F hdom hamax k tx htx hk U (fun a ha => (hamt a ha).1)
    obtain ⟨j, hj0, hjd, hlo', hhi'⟩ := hmap inp hinp
    have D := delfacts_of_v1_map Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K.toStructAssumptions Sh hje tx hmsg inp j hj0 hjd hlo' hhi'
    have hC := leaf_is_input_commit Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K.toStructAssumptions N U hsegs k tx htx inp hinp j D
    have hown : word t (j * h) 12 = inp.coin.owner :=
      Specie.Protocol.ExecLink.owner_of_commit H K.same_hash h segs body K.no_commit_collision j k D.hj tx inp htx hinp hC
    obtain ⟨_, _, _, _, _, _, _, _, _, _, i, _, h2, _, hroot, hm, _⟩ :=
      Specie.Machines.TxToState.v1_delete_to_state C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block)
        (perm_blk C) (Specie.Machines.SigLift.sig_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.ap_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) C.batchLayout C.authLayout (perm_rsd C K.toStructAssumptions) (perm_msd C K.toStructAssumptions) (perm_ap C K.toStructAssumptions)
        K.no_sig_fold_collision Sh hje j hj0 hjd
    have hw := K.wots i h2
    rw [hroot, hown] at hw
    have hsigned : K.signed inp.coin.owner (msgOfGroup t (groupRows t t.T)[i]) := by
      by_contra hns
      exact K.no_forgery ⟨i, h2, k, tx, inp, htx, hinp, hroot.trans hown, hw, hns⟩
    have hm' : msgOfGroup t (groupRows t t.T)[i]
        = message (height := hdr.height) Q H (Specie.Machines.DigestStructural.withHead tx (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0)) := hm.trans hmsg.symm
    rw [hm'] at hw hsigned
    exact ⟨_, _, Specie.Machines.DigestStructural.variant_head tx _ _, hw, hsigned, fun _ => ⟨_, _, rfl, hceil, hexp, hb0, hb1, hb2⟩⟩
  | lock a cid mc =>
    obtain ⟨j, D⟩ := delfacts_of_input (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K.toStructAssumptions N hdom k tx htx inp hinp
    obtain ⟨tx', σ, hv, hw, hs⟩ := authorized_attested_of_delete Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx inp hinp j D
    exact ⟨tx', σ, hv, hw, hs, fun hs' => by rw [hk] at hs'; cases hs'⟩
  | register cid p =>
    obtain ⟨j, D⟩ := delfacts_of_input (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K.toStructAssumptions N hdom k tx htx inp hinp
    obtain ⟨tx', σ, hv, hw, hs⟩ := authorized_attested_of_delete Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx inp hinp j D
    exact ⟨tx', σ, hv, hw, hs, fun hs' => by rw [hk] at hs'; cases hs'⟩

/-- A spend has at most 32 inputs and 32 outputs. -/
theorem v1_caps_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (hk : tx.kind = .spend) :
    tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32 := by
  obtain ⟨j0, jd, je, Sh, hje, _, _, _, hcin, hcout, _⟩ := v1_map_with_counts (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx hk
  have := Specie.Machines.TxEconomics.v1_caps C.block (Specie.Machines.EconLift.econ_of_M C.block) Sh hje
  omega

/-- Spend conservation: inputs minus outputs equal the realized fee plus the security fee. -/
theorem v1_conservation_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (F : ProtocolFormulas H) (hsegs : 0 < segs)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (hk : tx.kind = .spend)
    (hamt : (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount)) :
    (sumIn tx - sumOut tx - tail Q tx
      = H.realizedFee hdr.baseFee (H.vsize tx.kind.version tx.inputs.length tx.outputs.length) + H.secFee hdr.height (sumIn tx))
    ∧ (∃ je, (je + 1) * h ≤ segs * h ∧ t.main ((je + 1) * h - 1) 2963 = 1
        ∧ Specie.Machines.SecFee.iamtOf (t.main ((je + 1) * h - 1)) = sumIn tx
        ∧ t.main (je * h + 1) c_TXIDX = (k : Int) + 1) := by
  classical
  obtain ⟨j0, jd, je, Sh, hje, hmsg, hmap, hmapo, hcin, hcout, hx0⟩ := v1_map_with_counts (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx hk
  have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  choose gin hgin using hmap
  let g : Input Sig → Nat := fun inp => if hi : inp ∈ tx.inputs then gin inp hi else 0
  have hg : ∀ inp (hi : inp ∈ tx.inputs), g inp = gin inp hi := fun inp hi => by simp [g, hi]
  have hin_nodup : tx.inputs.Nodup := (Specie.Protocol.ExecLink.inputs_nodup_of_no_reuse body U.no_reuse k tx htx).of_map _
  have hin_sum : (tx.inputs.map (fun i => i.coin.amount)).sum = Specie.Machines.TxSums.sumFrom (Specie.Machines.TxEconomics.amt t h) j0 (jd + 1) := by
    apply Specie.Machines.TxEconomics.list_sum_eq_sumFrom tx.inputs hin_nodup g _ _ j0 jd (by omega)
    · intro inp hi; rw [hg inp hi]; exact ⟨(hgin inp hi).1, (hgin inp hi).2.1⟩
    · intro x hx y hy hxy
      rw [hg x hx, hg y hy] at hxy
      obtain ⟨_, _, hlx, hhx⟩ := hgin x hx
      obtain ⟨_, _, hly, hhy⟩ := hgin y hy
      rw [hxy] at hlx hhx
      have h1 : x.slot % 65536 = y.slot % 65536 := by have := hlx.symm.trans hly; exact_mod_cast this
      have h2 : x.slot / 65536 = y.slot / 65536 := by have := hhx.symm.trans hhy; exact_mod_cast this
      exact Specie.Protocol.ExecLink.input_unique_by_slot body U.no_reuse k k tx tx x y htx hx htx hy (by omega)
    · exact hcin.symm
    · intro inp hi
      rw [hg inp hi]
      obtain ⟨hj0, hjd, hlo', hhi'⟩ := hgin inp hi
      have hw := v1_input_amount_word Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx Sh hje hmsg inp hi (gin inp hi) hj0 hjd hlo' hhi'
      exact (Specie.Machines.TxEconomics.amt_of_amountWord t (gin inp hi) h _ (hamt.1 inp hi) hw).symm
  choose gout hgout using hmapo
  let go : Output → Nat := fun o => if ho : o ∈ tx.outputs then gout o ho else 0
  have hgo : ∀ o (ho : o ∈ tx.outputs), go o = gout o ho := fun o ho => by simp [go, ho]
  have hout_nodup : tx.outputs.Nodup := (Specie.Protocol.ExecLink.outputs_nodup_of_no_double_write body U.no_double_write k tx htx).of_map _
  have hout_sum : (tx.outputs.map (fun o => o.coin.amount)).sum = Specie.Machines.TxSums.sumFrom (Specie.Machines.TxEconomics.amt t h) (jd + 1) (je + 1) := by
    apply Specie.Machines.TxEconomics.list_sum_eq_sumFrom tx.outputs hout_nodup go _ _ (jd + 1) je (by omega)
    · intro o ho; rw [hgo o ho]; exact ⟨by have := (hgout o ho).1; omega, (hgout o ho).2.1⟩
    · intro x hx y hy hxy
      rw [hgo x hx, hgo y hy] at hxy
      obtain ⟨_, _, hlx, hhx⟩ := hgout x hx
      obtain ⟨_, _, hly, hhy⟩ := hgout y hy
      rw [hxy] at hlx hhx
      have h1 : x.slot % 65536 = y.slot % 65536 := by have := hlx.symm.trans hly; exact_mod_cast this
      have h2 : x.slot / 65536 = y.slot / 65536 := by have := hhx.symm.trans hhy; exact_mod_cast this
      exact Specie.Protocol.ExecLink.output_unique_by_slot body U.no_double_write k k tx tx x y htx hx htx hy (by omega)
    · omega
    · intro o ho
      rw [hgo o ho]
      obtain ⟨hjd, hje', hlo', hhi'⟩ := hgout o ho
      have hw := v1_output_amount_word Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx Sh hje o ho (gout o ho) hjd hje' hlo' hhi'
      exact (Specie.Machines.TxEconomics.amt_of_amountWord t (gout o ho) h _ (hamt.2 o ho) hw).symm
  have hseg := Specie.Machines.TxEconomics.v1_conservation_segments C.block (Specie.Machines.EconLift.econ_of_M C.block) Sh hje
  have hver : tx.kind.version = 1 := by rw [hk]; rfl
  have htail : tail Q tx = 0 := by simp [tail, hk]
  have hs0 : 0 ≤ sumIn tx := by
    simp only [sumIn]
    refine List.sum_nonneg ?_
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hamt.1 i hi
  have hgross : t.main ((je + 1) * h - 1) 538 + 65536 * t.main ((je + 1) * h - 1) 539 = sumIn tx := by
    simp only [sumIn]
    rw [hin_sum]
    exact Specie.Machines.TxEconomics.v1_iamt_is_gross C.block (Specie.Machines.EconLift.econ_of_M C.block) Sh hje
  have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
  refine ⟨?_, je, hje, (Specie.Machines.TxEconomics.v1_win C.block Sh hje).stxe,
    by simp only [Specie.Machines.SecFee.iamtOf]; exact hgross,
    by
      rw [Specie.Machines.TxToState.txidx_const C.block (Specie.Machines.RailsLift.txidx_of_M C.block) Sh hje je (by omega) le_rfl]
      exact hx0⟩
  rw [← window_sec_is_secFee Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot
       BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C F
       (Specie.Machines.TxEconomics.v1_win C.block Sh hje) hje (sumIn tx) hs0 hgross,
     hver, F.vsize_v1, F.realizedFee_def, htail, C.stateWelds.base_fee_weld]
  simp only [sumIn, sumOut]
  rw [hin_sum, hout_sum, hseg, ← hcin, ← hcout]
  ring

/-- Lock transaction map with counts, delete facts, head limbs and lock amount. -/
theorem v2_map (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc) :
    ∃ j0 jd js, (js + 1) * h ≤ segs * h ∧ 1 ≤ js ∧ t.main (js * h) c_SLOCKW = 1
      ∧ Specie.Machines.TxEconomics.Win t h j0 jd (js - 1)
      ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd ∧ DelFacts (hgt := hdr.height) t segs h P Q H sigAt tx inp j)
      ∧ (∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j ≤ js - 1
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat))
      ∧ jd + 1 - j0 = tx.inputs.length ∧ js - 1 - jd = tx.outputs.length
      ∧ lo16 (Specie.Machines.DigestStructural.traceFee t h j0) = t.main (j0 * h + 1) c_W0F_2 ∧ hi16 (Specie.Machines.DigestStructural.traceFee t h j0) = t.main (j0 * h + 1) c_W0F_3
      ∧ lo16 (Specie.Machines.DigestStructural.traceExp t h j0) = t.main (j0 * h + 1) c_W0F_4 ∧ hi16 (Specie.Machines.DigestStructural.traceExp t h j0) = t.main (j0 * h + 1) c_W0F_5
      ∧ word t (js * h) 0 = amountWord a ∧ t.main (j0 * h) c_TXIDX = (k : Int) + 1 := by
  obtain ⟨js, hjs, hpos, hlock, hsh⟩ := (bridge_input_map_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx).1 a cid mc hk
  obtain ⟨j0, jd, Sh, hall⟩ := Specie.Machines.TxToState.lock_delete_to_state C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block) (perm_blk C) (Specie.Machines.SigLift.sig_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.ap_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) C.batchLayout C.authLayout (perm_rsd C K) (perm_msd C K) (perm_ap C K) K.no_sig_fold_collision K.no_lock_fold_collision js hjs hpos hlock
  obtain ⟨hmsg, hmap, hmapo, hcin, hcout, hamt, hxi⟩ := hsh j0 jd Sh
  have W := Specie.Machines.TxEconomics.lock_win C.block Sh hjs
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hjs1 : js - 1 + 1 = js := by omega
  have hjs' : (js - 1 + 1) * h ≤ segs * h := by rw [hjs1]; omega
  obtain ⟨b2, b3, b4, b5⟩ := Specie.Machines.TxEconomics.win_head_limbs_canonical C.block W hjs'
  have hf2 : lo16 (Specie.Machines.DigestStructural.traceFee t h j0) = t.main (j0 * h + 1) c_W0F_2 := (Specie.Machines.DigestStructural.lo16_hi16_of_limbs _ _ b2).1
  have hf3 : hi16 (Specie.Machines.DigestStructural.traceFee t h j0) = t.main (j0 * h + 1) c_W0F_3 := (Specie.Machines.DigestStructural.lo16_hi16_of_limbs _ _ b2).2
  have hx4 : lo16 (Specie.Machines.DigestStructural.traceExp t h j0) = t.main (j0 * h + 1) c_W0F_4 := (Specie.Machines.DigestStructural.lo16_hi16_of_limbs _ _ b4).1
  have hx5 : hi16 (Specie.Machines.DigestStructural.traceExp t h j0) = t.main (j0 * h + 1) c_W0F_5 := (Specie.Machines.DigestStructural.lo16_hi16_of_limbs _ _ b4).2
  refine ⟨j0, jd, js, hjs, hpos, hlock, W, ?_, ?_, hcin, hcout, hf2, hf3, hx4, hx5, hamt, hxi⟩
  · intro inp hinp
    obtain ⟨j, hj0, hjd, hlo', hhi'⟩ := hmap inp hinp
    obtain ⟨hpath, hrp, _, _, _, hgate, hr1, hopw, hrb, _, i, h1, h2, hi, hroot, hm, _⟩ := hall j hj0 hjd
    exact ⟨j, hj0, hjd, ⟨le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs, hpath, hrp, hgate, hr1, ⟨_, hopw⟩, hrb,
      hlo', hhi', i, h2, hroot, ⟨_, Specie.Machines.DigestStructural.variant_lock tx a cid mc hk _ _ _, hm.trans hmsg.symm⟩⟩⟩
  · intro o ho; obtain ⟨j, hjd, hjlt, hlo', hhi'⟩ := hmapo o ho; exact ⟨j, hjd, by omega, hlo', hhi'⟩

/-- Register transaction map with counts; the register counterpart of `v2_map`. -/
theorem v3_map (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p) :
    ∃ j0 jd js, (js + 1) * h ≤ segs * h ∧ 1 ≤ js ∧ t.main (js * h) c_SREGW = 1
      ∧ Specie.Machines.TxEconomics.Win t h j0 jd (js - 1)
      ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd ∧ DelFacts (hgt := hdr.height) t segs h P Q H sigAt tx inp j)
      ∧ (∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j ≤ js - 1
          ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat))
      ∧ jd + 1 - j0 = tx.inputs.length ∧ js - 1 - jd = tx.outputs.length
      ∧ lo16 (Specie.Machines.DigestStructural.traceFee t h j0) = t.main (j0 * h + 1) c_W0F_2 ∧ hi16 (Specie.Machines.DigestStructural.traceFee t h j0) = t.main (j0 * h + 1) c_W0F_3
      ∧ lo16 (Specie.Machines.DigestStructural.traceExp t h j0) = t.main (j0 * h + 1) c_W0F_4 ∧ hi16 (Specie.Machines.DigestStructural.traceExp t h j0) = t.main (j0 * h + 1) c_W0F_5
      ∧ V3.ShapeV3 t h j0 jd js ∧ t.main (j0 * h) c_TXIDX = (k : Int) + 1 := by
  obtain ⟨js, hjs, hpos, hreg, hsh⟩ := (bridge_input_map_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx).2 cid p hk
  obtain ⟨j0, jd, Sh, hall⟩ := Specie.Machines.TxToState.register_delete_to_state C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block) (perm_blk C) (Specie.Machines.SigLift.sig_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.msd_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) (Specie.Machines.SigLift.ap_of_M C.block (Specie.Machines.SigLift.sigfacts_of_M C.block C.batchLayout C.authLayout)) C.batchLayout C.authLayout (perm_rsd C K) (perm_msd C K) (perm_ap C K) K.no_sig_fold_collision K.no_lock_fold_collision js hjs hpos hreg
  obtain ⟨hmsg, hmap, hmapo, hcin, hcout, hxi⟩ := hsh j0 jd Sh
  have W := Specie.Machines.TxEconomics.register_win C.block K.no_lock_fold_collision Sh hjs
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hjs1 : js - 1 + 1 = js := by omega
  have hjs' : (js - 1 + 1) * h ≤ segs * h := by rw [hjs1]; omega
  obtain ⟨b2, b3, b4, b5⟩ := Specie.Machines.TxEconomics.win_head_limbs_canonical C.block W hjs'
  have hf2 : lo16 (Specie.Machines.DigestStructural.traceFee t h j0) = t.main (j0 * h + 1) c_W0F_2 := (Specie.Machines.DigestStructural.lo16_hi16_of_limbs _ _ b2).1
  have hf3 : hi16 (Specie.Machines.DigestStructural.traceFee t h j0) = t.main (j0 * h + 1) c_W0F_3 := (Specie.Machines.DigestStructural.lo16_hi16_of_limbs _ _ b2).2
  have hx4 : lo16 (Specie.Machines.DigestStructural.traceExp t h j0) = t.main (j0 * h + 1) c_W0F_4 := (Specie.Machines.DigestStructural.lo16_hi16_of_limbs _ _ b4).1
  have hx5 : hi16 (Specie.Machines.DigestStructural.traceExp t h j0) = t.main (j0 * h + 1) c_W0F_5 := (Specie.Machines.DigestStructural.lo16_hi16_of_limbs _ _ b4).2
  refine ⟨j0, jd, js, hjs, hpos, hreg, W, ?_, ?_, hcin, hcout, hf2, hf3, hx4, hx5, Sh, hxi⟩
  · intro inp hinp
    obtain ⟨j, hj0, hjd, hlo', hhi'⟩ := hmap inp hinp
    obtain ⟨hpath, hrp, _, _, _, hgate, hr1, hopw, hrb, _, i, h1, h2, hi, hroot, hm, _⟩ := hall j hj0 hjd
    exact ⟨j, hj0, hjd, ⟨le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs, hpath, hrp, hgate, hr1, ⟨_, hopw⟩, hrb,
      hlo', hhi', i, h2, hroot, ⟨_, Specie.Machines.DigestStructural.variant_head _ _ _, hm.trans hmsg.symm⟩⟩⟩
  · intro o ho; obtain ⟨j, hjd, hjlt, hlo', hhi'⟩ := hmapo o ho; exact ⟨j, hjd, by omega, hlo', hhi'⟩

/-- The economic rules of any transaction version, from its trace window. -/
theorem win_econ (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx)
    {j0 jd je : Nat} (W : Specie.Machines.TxEconomics.Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (hmapi : ∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd ∧ DelFacts (hgt := hdr.height) t segs h P Q H sigAt tx inp j)
    (hmapo : ∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j ≤ je
        ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat))
    (hcin : jd + 1 - j0 = tx.inputs.length) (hcout : je - jd = tx.outputs.length)
    (F X : Int)
    (hf2 : lo16 F = t.main (j0 * h + 1) c_W0F_2) (hf3 : hi16 F = t.main (j0 * h + 1) c_W0F_3)
    (hx4 : lo16 X = t.main (j0 * h + 1) c_W0F_4) (hx5 : hi16 X = t.main (j0 * h + 1) c_W0F_5) :
    (1 ≤ tx.inputs.length ∧ tx.inputs.length ≤ 32) ∧ tx.outputs.length ≤ 32
    ∧ hdr.height ≤ X
    ∧ ((∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295))
    ∧ (0 ≤ F ∧ F ≤ 4294967295 ∧ X ≤ 4294967295)
    ∧ sumIn tx = Specie.Machines.TxSums.sumFrom (Specie.Machines.TxEconomics.amt t h) j0 (jd + 1)
    ∧ sumOut tx = Specie.Machines.TxSums.sumFrom (Specie.Machines.TxEconomics.amt t h) (jd + 1) (je + 1)
    ∧ t.main ((je + 1) * h - 1) 2658 + 65536 * t.main ((je + 1) * h - 1) 2659
        + (t.main ((je + 1) * h - 1) 5864 + 65536 * t.main ((je + 1) * h - 1) 5865) ≤ F
    ∧ t.main ((je + 1) * h - 1) 2658 + 65536 * t.main ((je + 1) * h - 1) 2659
      = (t.pub_ 90 + 65536 * t.pub_ 91) * (19 + t.main ((je + 1) * h - 1) 4378 * 156 + t.main ((je + 1) * h - 1) 4380 * 200
          + (tx.inputs.length : Int) * 7300 + (tx.outputs.length : Int) * 104) / 7527
    ∧ t.main ((je + 1) * h - 1) 538 + 65536 * t.main ((je + 1) * h - 1) 539 = sumIn tx
    ∧ Specie.Machines.TxSums.sumFrom (Specie.Machines.TxEconomics.amt t h) j0 (jd + 1)
      = Specie.Machines.TxSums.sumFrom (Specie.Machines.TxEconomics.amt t h) (jd + 1) (je + 1)
        + (t.pub_ 90 + 65536 * t.pub_ 91) * (19 + t.main ((je + 1) * h - 1) 4378 * 156 + t.main ((je + 1) * h - 1) 4380 * 200
            + (tx.inputs.length : Int) * 7300 + (tx.outputs.length : Int) * 104) / 7527
        + (t.main ((je + 1) * h - 1) 5864 + 65536 * t.main ((je + 1) * h - 1) 5865)
        + t.main ((je + 1) * h - 1) 4377 * (t.main ((je + 1) * h - 1) 1759 + 65536 * t.main ((je + 1) * h - 1) 1760)
        + t.main ((je + 1) * h - 1) 4380 * 210000 := by
  classical
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  have hpad := C.block.hpad; have h19 := C.block.h19
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hle := Nat.mul_le_mul_right h (show j0 ≤ je by omega)
  have heT : (je + 1) * h - 1 < t.T := by omega
  have hnorst : ∀ q, j0 * h + 1 < q → q ≤ (je + 1) * h - 1 → t.main q c_SDIGRST = 0 := fun q h1 h2 => (W.nostart q h1 (by omega)).2
  have hnoreg := Specie.Machines.TxEconomics.win_noreg C.block W hje
  have hamt_in : ∀ inp ∈ tx.inputs, 0 ≤ inp.coin.amount ∧ inp.coin.amount ≤ 4294967295 := by
    intro inp hinp
    obtain ⟨j, hj0, hjd, D⟩ := hmapi inp hinp
    have hC := leaf_is_input_commit Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx inp hinp j D
    have hw := Specie.Protocol.ExecLink.amount_of_commit H K.same_hash h segs body K.no_commit_collision j k D.hj tx inp htx hinp hC
    exact Specie.Machines.TxEconomics.amount_bounds_of_amountWord t j h _ hw (Specie.Machines.TxEconomics.segment_amount_canonical C.block (Specie.Machines.EconLift.econ_of_M C.block) j D.hj (hnoreg j hj0 (by omega)))
  have hamt_out : ∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295 := by
    intro o ho
    obtain ⟨j, hjd, hje', hlo', hhi'⟩ := hmapo o ho
    have hw := win_output_amount_word Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx W hje o ho j hjd hje' hlo' hhi'
    have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
    exact Specie.Machines.TxEconomics.amount_bounds_of_amountWord t j h _ hw (Specie.Machines.TxEconomics.segment_amount_canonical C.block (Specie.Machines.EconLift.econ_of_M C.block) j hj (hnoreg j (by omega) hje'))
  choose gin hgin using hmapi
  let g : Input Sig → Nat := fun inp => if hi : inp ∈ tx.inputs then gin inp hi else 0
  have hg : ∀ inp (hi : inp ∈ tx.inputs), g inp = gin inp hi := fun inp hi => by simp [g, hi]
  have hin_nodup : tx.inputs.Nodup := (Specie.Protocol.ExecLink.inputs_nodup_of_no_reuse body U.no_reuse k tx htx).of_map _
  have hin_sum : (tx.inputs.map (fun i => i.coin.amount)).sum = Specie.Machines.TxSums.sumFrom (Specie.Machines.TxEconomics.amt t h) j0 (jd + 1) := by
    apply Specie.Machines.TxEconomics.list_sum_eq_sumFrom tx.inputs hin_nodup g _ _ j0 jd (by omega)
    · intro inp hi; rw [hg inp hi]; exact ⟨(hgin inp hi).1, (hgin inp hi).2.1⟩
    · intro x hx y hy hxy
      rw [hg x hx, hg y hy] at hxy
      have hlx := (hgin x hx).2.2.slotLo; have hhx := (hgin x hx).2.2.slotHi
      have hly := (hgin y hy).2.2.slotLo; have hhy := (hgin y hy).2.2.slotHi
      rw [hxy] at hlx hhx
      have h1 : x.slot % 65536 = y.slot % 65536 := by have := hlx.symm.trans hly; exact_mod_cast this
      have h2 : x.slot / 65536 = y.slot / 65536 := by have := hhx.symm.trans hhy; exact_mod_cast this
      exact Specie.Protocol.ExecLink.input_unique_by_slot body U.no_reuse k k tx tx x y htx hx htx hy (by omega)
    · exact hcin.symm
    · intro inp hi
      rw [hg inp hi]
      have D := (hgin inp hi).2.2
      have hC := leaf_is_input_commit Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx inp hi (gin inp hi) D
      have hw := Specie.Protocol.ExecLink.amount_of_commit H K.same_hash h segs body K.no_commit_collision (gin inp hi) k D.hj tx inp htx hi hC
      exact (Specie.Machines.TxEconomics.amt_of_amountWord t (gin inp hi) h _ (hamt_in inp hi).1 hw).symm
  choose gout hgout using hmapo
  let go : Output → Nat := fun o => if ho : o ∈ tx.outputs then gout o ho else 0
  have hgo : ∀ o (ho : o ∈ tx.outputs), go o = gout o ho := fun o ho => by simp [go, ho]
  have hout_nodup : tx.outputs.Nodup := (Specie.Protocol.ExecLink.outputs_nodup_of_no_double_write body U.no_double_write k tx htx).of_map _
  have hout_sum : (tx.outputs.map (fun o => o.coin.amount)).sum = Specie.Machines.TxSums.sumFrom (Specie.Machines.TxEconomics.amt t h) (jd + 1) (je + 1) := by
    apply Specie.Machines.TxEconomics.list_sum_eq_sumFrom tx.outputs hout_nodup go _ _ (jd + 1) je (by omega)
    · intro o ho; rw [hgo o ho]; exact ⟨by have := (hgout o ho).1; omega, (hgout o ho).2.1⟩
    · intro x hx y hy hxy
      rw [hgo x hx, hgo y hy] at hxy
      obtain ⟨_, _, hlx, hhx⟩ := hgout x hx
      obtain ⟨_, _, hly, hhy⟩ := hgout y hy
      rw [hxy] at hlx hhx
      have h1 : x.slot % 65536 = y.slot % 65536 := by have := hlx.symm.trans hly; exact_mod_cast this
      have h2 : x.slot / 65536 = y.slot / 65536 := by have := hhx.symm.trans hhy; exact_mod_cast this
      exact Specie.Protocol.ExecLink.output_unique_by_slot body U.no_double_write k k tx tx x y htx hx htx hy (by omega)
    · omega
    · intro o ho
      rw [hgo o ho]
      obtain ⟨hjd, hje', hlo', hhi'⟩ := hgout o ho
      have hw := win_output_amount_word Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx W hje o ho (gout o ho) hjd hje' hlo' hhi'
      exact (Specie.Machines.TxEconomics.amt_of_amountWord t (gout o ho) h _ (hamt_out o ho).1 hw).symm
  obtain ⟨_, _, hfle⟩ := Head.signed_fee_ceiling (AuthModP.canon C.block) (AuthModP.bools C.block) (AuthModP.dranges C.block) (sat_fc C.block) (AuthModP.satmodp_fc_ceil C.block) (j0 * h + 1) ((je + 1) * h - 1) (by omega) heT W.rst hnorst W.stxe
  have hexp := Head.signed_expiry (sat_ex C.block) (sat_edb C.block) (j0 * h + 1) (by omega) W.rst
  obtain ⟨b2, b3, b4, b5⟩ := Specie.Machines.TxEconomics.win_head_limbs_canonical C.block W hje
  have ef := Specie.Machines.DigestLink.lo16_hi16 F
  have ex := Specie.Machines.DigestLink.lo16_hi16 X
  rw [hf2, hf3] at ef; rw [hx4, hx5] at ex
  have hcaps := Specie.Machines.TxEconomics.win_caps C.block (Specie.Machines.EconLift.econ_of_M C.block) W hje
  have hfee := Specie.Machines.TxEconomics.win_derived_fee C.block (Specie.Machines.EconLift.econ_of_M C.block) W hje
  have hseg := Specie.Machines.TxEconomics.win_conservation_segments C.block (Specie.Machines.EconLift.econ_of_M C.block) W hje
  rw [hcin, hcout] at hfee hseg
  refine ⟨⟨by omega, by omega⟩, by omega, ?_, ⟨hamt_in, hamt_out⟩, by omega, hin_sum, hout_sum, ?_, hfee, ?_, hseg⟩
  · rw [C.stateWelds.height_weld, ← ex]; exact hexp
  · rw [← ef]; exact hfle
  · simp only [sumIn]; rw [hin_sum]; exact Specie.Machines.TxEconomics.win_iamt_is_gross C.block (Specie.Machines.EconLift.econ_of_M C.block) W hje

/-- A lock has at most one output and a register exactly one. -/
theorem bridge_nout_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) :
    match tx.kind with | .spend => True | .lock _ _ _ => tx.outputs.length = 1 | .register _ _ => tx.outputs.length = 1 := by
  have hpad := C.block.hpad; have h19 := C.block.h19
  rcases hk : tx.kind with _ | ⟨a, cid, mc⟩ | ⟨cid, p⟩
  · trivial
  · obtain ⟨j0, jd, js, hjs, hpos, hlock, W, _, _, _, hcout, _⟩ := v2_map (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx a cid mc hk
    have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
    have hjs1 : js - 1 + 1 = js := by omega
    have hjs' : (js - 1 + 1) * h ≤ segs * h := by rw [hjs1]; omega
    obtain ⟨hlk, _⟩ := Specie.Machines.TxEconomics.lock_end_flags C.block K.no_lock_fold_collision js hjs hpos hlock
    have hcap := Specie.Machines.TxEconomics.lock_win_nout C.block (Specie.Machines.EconLift.econ_of_M C.block) W hjs' (by rw [hjs1]; exact hlk)
    show tx.outputs.length = 1
    omega
  · obtain ⟨j0, jd, js, hjs, hpos, hreg, W, _, _, _, hcout, _, _, _, _, Sh, _⟩ := v3_map (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx cid p hk
    have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
    have hjs1 : js - 1 + 1 = js := by omega
    have hjs' : (js - 1 + 1) * h ≤ segs * h := by rw [hjs1]; omega
    obtain ⟨_, hrg, _⟩ := Specie.Machines.TxEconomics.register_end_flags C.block K.no_lock_fold_collision Sh hjs
    have hcap := Specie.Machines.TxEconomics.register_win_nout C.block (Specie.Machines.EconLift.econ_of_M C.block) W hjs' (by rw [hjs1]; exact hrg)
    show tx.outputs.length = 1
    omega

/-- The economic rules of every transaction, all versions. -/
theorem tx_econ_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (F : ProtocolFormulas H) (hsegs : 0 < segs) (hamax : Q.A_MAX = 4294967295)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) (hfloor : Q.FLOOR = 21000) (hregfee : Q.REGISTRATION_FEE = 210000)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx)
 :
    (1 ≤ tx.inputs.length ∧ tx.inputs.length ≤ Q.MAX_INPUTS)
    ∧ (tx.kind = .spend → 1 ≤ tx.outputs.length ∧ tx.outputs.length ≤ Q.MAX_OUTPUTS)
    ∧ hdr.height ≤ tx.expiry
    ∧ ((∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ Q.A_MAX) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ Q.A_MAX)
        ∧ 0 ≤ tx.feeMax ∧ tx.feeMax ≤ Q.A_MAX ∧ tx.expiry ≤ Q.A_MAX)
    ∧ (2 ≤ tx.outputs.length ∨ tx.kind.version = 2 → ∀ o ∈ tx.outputs, Q.FLOOR ≤ o.coin.amount)
    ∧ (sumIn tx - sumOut tx - tail Q tx
        = H.realizedFee hdr.baseFee (H.vsize tx.kind.version tx.inputs.length tx.outputs.length) + H.secFee hdr.height (sumIn tx))
    ∧ (H.realizedFee hdr.baseFee (H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
        + H.secFee hdr.height (sumIn tx) ≤ tx.feeMax)
    ∧ (∀ a cid mc, tx.kind = .lock a cid mc → Q.FLOOR ≤ a ∧ a ≤ Q.A_MAX ∧ Specie.Protocol.MIN_LOCK_AMOUNT ≤ a)
    ∧ (∃ je, (je + 1) * h ≤ segs * h ∧ t.main ((je + 1) * h - 1) 2963 = 1
        ∧ Specie.Machines.SecFee.iamtOf (t.main ((je + 1) * h - 1)) = sumIn tx
        ∧ t.main (je * h + 1) c_TXIDX = (k : Int) + 1) := by
  have hnout_b := bridge_nout_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx
  rw [hmaxio.1, hmaxio.2, hamax, hfloor]
  obtain ⟨kd, hk⟩ : ∃ kd, tx.kind = kd := ⟨_, rfl⟩
  cases kd with
  | spend =>
    obtain ⟨j0, jd, je, Sh, _, _, _, _, hcin, hcout, _⟩ := v1_map_with_counts (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx hk
    have := Sh.j0_le; have := Sh.jd_lt
    have hcaps := v1_caps_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx hk
    have hamts := v1_amounts_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hdom hsegs hamax k tx htx hk
    rw [hamax] at hamts
    have hhead := (N.head_rules k tx htx).2.1
    rw [hamax] at hhead
    have hfl := v1_floor_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hdom hsegs hfloor k tx htx hk
    rw [hfloor] at hfl
    have hcons := v1_conservation_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hdom F hsegs k tx htx hk ⟨fun i hi => (hamts.1 i hi).1, fun o ho => (hamts.2 o ho).1⟩
    refine ⟨⟨by omega, hcaps.1⟩, fun _ => ⟨by omega, hcaps.2⟩, (N.head_rules k tx htx).1.2, ⟨hamts.1, hamts.2, hhead⟩, (by simpa [hk, Kind.version] using hfl),
      hcons.1,
      (N.head_rules k tx htx).2.2,
      (fun a cid mc hl => by rw [hk] at hl; cases hl), hcons.2⟩
  | lock a cid mc =>
    obtain ⟨j0, jd, js, hjs, hpos, hlock, W, hmapi, hmapo, hcin, hcout, hf2, hf3, hx4, hx5, hamtw, hxi⟩ := v2_map (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx a cid mc hk
    have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
    have hpad := C.block.hpad; have h19 := C.block.h19
    have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
    have hjs1 : js - 1 + 1 = js := by omega
    have hjs' : (js - 1 + 1) * h ≤ segs * h := by rw [hjs1]; omega
    obtain ⟨hnin, hnout32, hexp, hamts, hhead, hin_sum, hout_sum, hfle, hfee, hgross, hseg⟩ :=
      win_econ Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx W hjs' hmapi hmapo hcin hcout (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0) hf2 hf3 hx4 hx5
    simp only [hjs1] at hfle hfee hseg hout_sum
    obtain ⟨hlk, hrg, hmk, hl1, hl2⟩ := Specie.Machines.TxEconomics.lock_end_flags C.block K.no_lock_fold_collision js hjs hpos hlock
    rw [hlk, hrg] at hfee; rw [hlk, hrg, hmk, hl1, hl2] at hseg
    simp only [one_mul, zero_mul, add_zero, mul_zero] at hfee hseg
    have hrow := Specie.Machines.TxEconomics.lock_segment_row0 C.block (Specie.Machines.EconLift.econ_of_M C.block) js hjs hlock
    have hcan := Specie.Machines.TxEconomics.segment_amount_canonical C.block (Specie.Machines.EconLift.econ_of_M C.block) js hjs hrow.1
    have hb := Specie.Machines.TxEconomics.amount_bounds_of_amountWord t js h a hamtw hcan
    have ha := Specie.Machines.TxEconomics.amt_of_amountWord t js h a hb.1 hamtw
    simp only [Specie.Machines.TxEconomics.amt] at ha
    have hfl : 21084 ≤ t.main (js * h) c_INO + 65536 * t.main (js * h) c_INO_1 := by
      have hsc : t.pp (js * h) 0 = 1 := by have h2 := hrow.2; rw [hlock, one_mul] at h2; exact h2
      exact Specie.Machines.TxEconomics.lock_floor_on_row C.block (js * h) (by omega) hlock hsc
    have hver : tx.kind.version = 2 := by rw [hk]; rfl
    have htail : tail Q tx = a := by simp [tail, hk]
    refine ⟨hnin, (fun hs => by rw [hk] at hs; cases hs), (N.head_rules k tx htx).1.2,
      ⟨hamts.1, hamts.2, by have := (N.head_rules k tx htx).2.1; rw [hamax] at this; exact this⟩,
      (by
        intro _ o ho
        obtain ⟨j,hjd,hje,lo,hi⟩ := hmapo o ho
        have one : tx.outputs.length = 1 := by simpa [hk] using hnout_b
        have last : j+1 = js := by omega
        have wordEq := win_output_amount_word Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge'
          C K N U hsegs k tx htx W hjs' o ho j hjd hje lo hi
        have amount := Specie.Machines.TxEconomics.amt_of_amountWord t j h _ (hamts.2 o ho).1 wordEq
        rw [← amount]
        exact Specie.Machines.TxEconomics.lock_change_on_row C.block (Specie.Machines.EconLift.econ_of_M C.block) j
          (by rw [last]; omega) (W.out j hjd hje).2 (by rw [last]; exact hlk)), ?_,
      (N.head_rules k tx htx).2.2,
      (fun a' cid' mc' hl => by rw [hk] at hl; cases hl; exact ⟨by linarith, hb.2, by unfold Specie.Protocol.MIN_LOCK_AMOUNT; linarith⟩),
      ⟨js - 1, hjs', W.stxe, by simp only [Specie.Machines.SecFee.iamtOf]; exact hgross,
        by rw [Specie.Machines.TxEconomics.txidx_const_win C.block (Specie.Machines.RailsLift.txidx_of_M C.block) W hjs' (js - 1)
             (by have := W.j0_le; have := W.jd_le; omega) le_rfl]
           exact hxi⟩⟩
    have hs0 : 0 ≤ sumIn tx := by
      simp only [sumIn]
      refine List.sum_nonneg ?_
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact (hamts.1 i hi).1
    have hsecw := window_sec_is_secFee Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep
      ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C F W hjs' (sumIn tx) hs0 hgross
    simp only [hjs1] at hsecw
    · rw [← hsecw, hver, F.vsize_v2, F.realizedFee_def, htail, C.stateWelds.base_fee_weld, hin_sum, hout_sum, hseg]; linarith
  | register cid p =>
    obtain ⟨j0, jd, js, hjs, hpos, hreg, W, hmapi, hmapo, hcin, hcout, hf2, hf3, hx4, hx5, Sh, hxi⟩ := v3_map (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx cid p hk
    have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
    have hpad := C.block.hpad; have h19 := C.block.h19
    have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
    have hjs1 : js - 1 + 1 = js := by omega
    have hjs' : (js - 1 + 1) * h ≤ segs * h := by rw [hjs1]; omega
    obtain ⟨hnin, hnout32, hexp, hamts, hhead, hin_sum, hout_sum, hfle, hfee, hgross, hseg⟩ :=
      win_econ Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hsegs k tx htx W hjs' hmapi hmapo hcin hcout (Specie.Machines.DigestStructural.traceFee t h j0) (Specie.Machines.DigestStructural.traceExp t h j0) hf2 hf3 hx4 hx5
    simp only [hjs1] at hfle hfee hseg hout_sum
    obtain ⟨hlk, hrg, hmk⟩ := Specie.Machines.TxEconomics.register_end_flags C.block K.no_lock_fold_collision Sh hjs
    rw [hlk, hrg] at hfee; rw [hlk, hrg, hmk] at hseg
    simp only [one_mul, zero_mul, add_zero, mul_zero, zero_add] at hfee hseg
    have hver : tx.kind.version = 3 := by rw [hk]; rfl
    have htail : tail Q tx = 210000 := by simp [tail, hk, hregfee]
    refine ⟨hnin, (fun hs => by rw [hk] at hs; cases hs), (N.head_rules k tx htx).1.2,
      ⟨hamts.1, hamts.2, by have := (N.head_rules k tx htx).2.1; rw [hamax] at this; exact this⟩,
      (by have fl := floor_of_bridge_count Q tx (by rw [hk]; simp) hnout_b
          rw [hfloor] at fl; simpa [hk,Kind.version] using fl), ?_,
      (N.head_rules k tx htx).2.2,
      (fun a' cid' mc' hl => by rw [hk] at hl; cases hl),
      ⟨js - 1, hjs', W.stxe, by simp only [Specie.Machines.SecFee.iamtOf]; exact hgross,
        by rw [Specie.Machines.TxEconomics.txidx_const_win C.block (Specie.Machines.RailsLift.txidx_of_M C.block) W hjs' (js - 1)
             (by have := W.j0_le; have := W.jd_le; omega) le_rfl]
           exact hxi⟩⟩
    have hs0 : 0 ≤ sumIn tx := by
      simp only [sumIn]
      refine List.sum_nonneg ?_
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact (hamts.1 i hi).1
    have hsecw := window_sec_is_secFee Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep
      ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C F W hjs' (sumIn tx) hs0 hgross
    simp only [hjs1] at hsecw
    · rw [← hsecw, hver, F.vsize_v3, F.realizedFee_def, htail, C.stateWelds.base_fee_weld, hin_sum, hout_sum, hseg]; linarith

/-- Every version's output slot is empty in the parent root and its recorded limbs match. -/
theorem output_facts (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (o : Output) (ho : o ∈ tx.outputs) :
    ∃ j, (j + 1) * h ≤ segs * h
      ∧ Specie.Machines.StateRail.pathRoot P ZERO (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) (h - 2) = (fun i : Fin 12 => t.pub_ i)
      ∧ Specie.Machines.RprevRail.rpLeaf t j h = ZERO
      ∧ Specie.Machines.Placement.idxLo t j h (h - 2) = (o.slot % 65536 : Nat) ∧ Specie.Machines.Placement.idxHi t j h (h - 2) = (o.slot / 65536 : Nat) := by
  obtain ⟨kd, hk⟩ : ∃ kd, tx.kind = kd := ⟨_, rfl⟩
  cases kd with
  | spend =>
    obtain ⟨j0, jd, je, Sh, hje, _, _, hmapo, _, _, _⟩ := input_map_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx hk
    obtain ⟨j, hjd, hje', hlo', hhi'⟩ := hmapo o ho
    have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
    obtain ⟨hpath, hrp, _⟩ := Specie.Machines.TxToState.v1_output_to_state C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block) Sh hje j hjd hje'
    exact ⟨j, hj, hpath, hrp, hlo', hhi'⟩
  | lock a cid mc =>
    obtain ⟨j0, jd, js, hjs, hpos, hlock, W, _, hmapo, _, _, _, _, _, _, _, _⟩ := v2_map (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx a cid mc hk
    obtain ⟨j, hjd, hje', hlo', hhi'⟩ := hmapo o ho
    have _s1 := W.j0_pos; have _s2 := W.j0_le
    have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
    have hjs1 : js - 1 + 1 = js := by omega
    have hjs' : (js - 1 + 1) * h ≤ segs * h := by rw [hjs1]; omega
    have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js - 1 + 1)) hjs'
    obtain ⟨hpath, hrp, _⟩ := Specie.Machines.TxToState.out_to_state_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block) j0 j hj (by omega)
      (W.out j hjd hje').2 (Specie.Machines.TxToState.txidx_const_gen C.block (Specie.Machines.RailsLift.txidx_of_M C.block) j0 j hj (by omega) (Specie.Machines.TxEconomics.win_txidx_window C.block W hjs' j hje'))
    exact ⟨j, hj, hpath, hrp, hlo', hhi'⟩
  | register cid p =>
    obtain ⟨j0, jd, js, hjs, hpos, hreg, W, _, hmapo, _, _, _, _, _, _, _, _⟩ := v3_map (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx cid p hk
    obtain ⟨j, hjd, hje', hlo', hhi'⟩ := hmapo o ho
    have _s1 := W.j0_pos; have _s2 := W.j0_le
    have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
    have hjs1 : js - 1 + 1 = js := by omega
    have hjs' : (js - 1 + 1) * h ≤ segs * h := by rw [hjs1]; omega
    have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js - 1 + 1)) hjs'
    obtain ⟨hpath, hrp, _⟩ := Specie.Machines.TxToState.out_to_state_core C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) (Specie.Machines.RailsLift.txidx_of_M C.block) j0 j hj (by omega)
      (W.out j hjd hje').2 (Specie.Machines.TxToState.txidx_const_gen C.block (Specie.Machines.RailsLift.txidx_of_M C.block) j0 j hj (by omega) (Specie.Machines.TxEconomics.win_txidx_window C.block W hjs' j hje'))
    exact ⟨j, hj, hpath, hrp, hlo', hhi'⟩

/-- An output slot is empty in the running state before its transaction. -/
theorem output_running_empty (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (V : ValidParent Q H headerId decode ringRoot bridgeRoot ctx st hdr)
    (hsegs : 0 < segs) (k : Nat) (tx : Tx Sig) (htx : body.txs[k]? = some tx) (o : Output) (ho : o ∈ tx.outputs)
    (hparent : st o.slot = ZERO) : runState H st body.txs k o.slot = ZERO := by
  rw [Specie.Protocol.ExecLink.runState_untouched H st body.txs k o.slot]
  · exact hparent
  · intro i hi tx' htx' inp hinp heq
    obtain ⟨j, D⟩ := delfacts_of_input (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom i tx' htx' inp hinp
    have hex := input_exists_of_delete Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U V hsegs i tx' htx' inp hinp j D
    rw [heq, hparent] at hex
    exact K.no_zero_commit i tx' htx' inp hinp hex.symm
  · intro i hi tx' htx' o' ho' heq
    exact Specie.Protocol.ExecLink.outputs_disjoint_across body U.no_double_write i k hi tx' tx htx' htx o' ho' o ho heq

end derivations


/-- Running-map assumptions: no release-pair collision and no rail-path Merkle collision. -/
structure RunAssumptions (t : Trace) (P : Word → Word → Word) (H : Prim) (h segs : Nat) (body : Body Sig) (st : State) : Prop where
  no_relpair_collision : ¬ Specie.Machines.StateSeq.RelPairCollision t P H h segs body
  no_run_path_collision : ¬ Specie.Machines.StateSeq.RunPathCollision t P h st segs

section nextstate
variable {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {bhdr : Premises.Header}
  (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
  (headerId : Header → Word)
  (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
  (PoWValid : Header → Prop) (ringPop : Ring → Int → List Word) (RingStep : Ring → Int → List Word → Ring → Prop)
  (ringRoot : Ring → Word) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
  (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
  (ctx : Context Sig Ring Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
include Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge'

/-- The parent root is the Merkle root of the parent map at the rail's depth. -/
theorem parent_merkle (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (V : ValidParent Q H headerId decode ringRoot bridgeRoot ctx st hdr) :
    (fun i : Fin 12 => t.pub_ i) = Specie.Machines.Merkle.merkle P (h - 2) st := by
  have hh := C.hh
  rw [← C.stateWelds.r_weld, ← V.parent_state, K.tree_is_merkle, show h - 2 = 30 by omega]

/-- No slot is consumed twice, written twice, or written after being consumed in the block. -/
theorem slot_facts_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (V : ValidParent Q H headerId decode ringRoot bridgeRoot ctx st hdr)
    (Rn : RunAssumptions t P H h segs body st) (hmat : ∀ m ∈ body.matured, m.1 ≠ ZERO) (hsegs : 0 < segs) : SlotFacts body := by
  have hR := parent_merkle Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K V
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hsegs
  have hnz := Specie.Machines.SlotUniqueness.segC_nonzero C.block C.h3 (Specie.Machines.OpDigestLift.odsat_of_M C.block) (relpair C) H K.same_hash body hlink K.no_leaf_collision
    Rn.no_relpair_collision K.no_zero_commit (fun k tx htx o ho => K.no_zero_output k tx (Option.mem_def.2 htx) o ho)
    hmat K.no_zero_release
  exact
    { no_reuse := Specie.Machines.SlotUniqueness.consumed_nodup C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) H K.same_hash body hlink
        K.no_leaf_collision st hR Rn.no_run_path_collision K.no_path_collision hnz
      no_double_write := Specie.Machines.SlotUniqueness.written_nodup C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) H K.same_hash body hlink
        K.no_leaf_collision st hR Rn.no_run_path_collision K.no_path_collision hnz
      written_not_consumed := Specie.Machines.SlotUniqueness.written_not_consumed C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) H K.same_hash body hlink
        K.no_leaf_collision st hR Rn.no_run_path_collision K.no_path_collision hnz }

/-- The running root after the last segment is the Merkle root of the protocol's next state. -/
theorem next_root_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (V : ValidParent Q H headerId decode ringRoot bridgeRoot ctx st hdr)
    (Rn : RunAssumptions t P H h segs body st) (hsegs : 0 < segs) :
    Specie.Machines.StateRail.roots t P h segs = Specie.Machines.Merkle.merkle P 30 (Specie.Protocol.ExecLink.nextState H st body) := by
  have hh := C.hh
  have hR := parent_merkle Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K V
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hsegs
  have h1 := (Specie.Machines.StateSeq.roots_are_stSeq C.block C.h3 st hR Rn.no_run_path_collision segs le_rfl).1
  have h2 := Specie.Machines.StateSeq.stSeq_is_wire C.block C.h3 (Specie.Machines.OpDigestLift.odsat_of_M C.block) (relpair C) (Specie.Machines.PlacementLift.placement_of_M C.block) H K.same_hash body hlink K.no_leaf_collision
    Rn.no_relpair_collision st hR Rn.no_run_path_collision
  rw [h1, h2, Specie.Protocol.ExecLink.opSpecs_fold, Specie.Protocol.ExecLink.nextStateTraceOrder_eq_nextState H st body (fun m hm => U.written_not_consumed m.2 (by
      simp only [writtenSlots, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨m, hm, rfl⟩))) U.no_double_write, show h - 2 = 30 by omega]

/-- Matured and release slots are in range and empty in the parent state. -/
theorem inserts_empty_derived (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (V : ValidParent Q H headerId decode ringRoot bridgeRoot ctx st hdr) (hsegs : 0 < segs) :
    ∀ k ∈ body.matured.map (·.2) ++ body.releases.map (·.slot), k < 1073741824 ∧ st k = ZERO := by
  intro k hk
  have hh := C.hh
  have hR := parent_merkle Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K V
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hsegs
  have hsp : ∃ sp ∈ Specie.Protocol.ExecLink.opSpecs H body, (sp.op = 2 ∨ sp.op = 4) ∧ sp.slot = k := by
    simp only [List.mem_append, List.mem_map] at hk
    rcases hk with ⟨m, hm, hmk⟩ | ⟨r, hr, hrk⟩
    · exact ⟨⟨2, 0, m.2, m.1, m.1, 0⟩, by simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨m, hm, rfl⟩), Or.inl rfl, hmk⟩
    · exact ⟨⟨4, body.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩,
        by simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append, List.mem_map]; exact Or.inr ⟨r, hr, rfl⟩, Or.inr rfl, hrk⟩
  obtain ⟨sp, hsp, hop, hslot⟩ := hsp
  obtain ⟨j, hj, hsj, hz, hpath⟩ := Specie.Machines.StateSeq.op_specs_rprev_empty C.block C.h3 (Specie.Machines.RailsLift.rp_of_M C.block) (AuthModP.perm_rprev C.block) (Specie.Machines.PlacementLift.placement_of_M C.block) H K.same_hash body hlink K.no_leaf_collision sp hsp hop
  have hb : ∀ l, l < 30 → Specie.Machines.StateRail.bits t j h l = 0 ∨ Specie.Machines.StateRail.bits t j h l = 1 := fun l hl => Specie.Protocol.ExecLink.bit01 C.block j hj l (by omega)
  rw [show h - 2 = 30 by omega] at hpath
  simp only [Specie.Machines.StateSeq.slotJ] at hsj
  rw [show h - 2 = 30 by omega] at hsj
  refine ⟨by rw [← hslot, ← hsj]; exact Specie.Machines.Merkle.idx_lt _ 30 hb, ?_⟩
  rcases Specie.Machines.Merkle.path_opens ZERO (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) st 30 hb (by rw [hpath, hR, show h - 2 = 30 by omega]) with he | hc
  · rw [← hslot, ← hsj]; exact he.symm
  · exfalso; apply K.no_path_collision
    refine ⟨j, Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hj (by omega)), ?_⟩
    rw [hz, show h - 2 = 30 by omega]; exact hc

end nextstate

/-- Ghost ring history: per slot, the coins the block that filled it pushed. -/
abbrev RingCoins := Nat → List Coin

/-- Ring invariant: every slot holds exactly the commitments of its history's coins. -/
structure RingInv (H : Prim) (coins : RingCoins) (ring : RingModel.RingM) : Prop where
  shape : ∀ k, ring k = (coins k).map (commit H) ∧ (coins k).length ≤ 2 ∧ ∀ c ∈ coins k, commit H c ≠ ZERO

theorem RingInv.len {H : Prim} {coins : RingCoins} {ring : RingModel.RingM} (inv : RingInv H coins ring) (k : Nat) : (ring k).length ≤ 2 := by
  obtain ⟨e, hl, _⟩ := inv.shape k; rw [e, List.length_map]; exact hl
theorem RingInv.nz {H : Prim} {coins : RingCoins} {ring : RingModel.RingM} (inv : RingInv H coins ring) (k : Nat) : ∀ c ∈ ring k, c ≠ ZERO := by
  obtain ⟨e, _, hnz⟩ := inv.shape k; intro c hc; rw [e, List.mem_map] at hc; obtain ⟨c0, hc0, rfl⟩ := hc; exact hnz c0 hc0

/-- The genesis ring: every slot empty. -/
def genesisRing : RingModel.RingM := fun _ => []
def genesisCoins : RingCoins := fun _ => []

theorem ringInv_genesis (H : Prim) : RingInv H genesisCoins genesisRing := ⟨fun _ => ⟨rfl, by simp [genesisCoins], by simp [genesisCoins]⟩⟩

/-- The ring after a block: the block's slot replaced by the pushed list. -/
def ringNext (d : Nat) (ring : RingModel.RingM) (ht : Int) (L : List Word) : RingModel.RingM :=
  fun k => if k = RingModel.slotOf d ht then L else ring k
def coinsNext (d : Nat) (coins : RingCoins) (ht : Int) (cbs : List Coin) : RingCoins :=
  fun k => if k = RingModel.slotOf d ht then cbs else coins k

theorem ringStepM_next (d : Nat) (ring : RingModel.RingM) (ht : Int) (L : List Word) : RingModel.ringStepM d ring ht L (ringNext d ring ht L) := rfl

/-- The ring invariant is preserved by a push of at most two non-empty commitments. -/
theorem ringInv_next {H : Prim} {coins : RingCoins} {ring : RingModel.RingM} (inv : RingInv H coins ring) (d : Nat) (ht : Int) (cbs : List Coin)
    (hlen : cbs.length ≤ 2) (hnz : ∀ c ∈ cbs, commit H c ≠ ZERO) :
    RingInv H (coinsNext d coins ht cbs) (ringNext d ring ht (cbs.map (commit H))) :=
  ⟨fun k => by
    unfold ringNext coinsNext; split_ifs
    · exact ⟨rfl, hlen, hnz⟩
    · exact inv.shape k⟩

/-- Ring-leaf arity event over the popped coins and this block's matured segments. -/
def MatHashEvent (t : Trace) (P : Word → Word → Word) (H : Prim) (h segs : Nat) (cbs : List Coin) : Prop :=
  Specie.Machines.CoinbaseLink.HashCollision P
    (RingModel.lane0 (cbs.map (commit H))) (RingModel.lane1 (cbs.map (commit H)))
    (RingModel.lane0 ((Specie.Machines.MaturationLink.matSegs t h segs).map (Specie.Machines.SlotUniqueness.segC P t h)))
    (RingModel.lane1 ((Specie.Machines.MaturationLink.matSegs t h segs).map (Specie.Machines.SlotUniqueness.segC P t h)))
  ∨ (∃ j ∈ Specie.Machines.MaturationLink.matSegs t h segs, Specie.Machines.SlotUniqueness.segC P t h j = ZERO)

/-- Maturation assumption: no `MatHashEvent` for the popped slot's historical coins. -/
structure MatAssumptions (t : Trace) (P : Word → Word → Word) (H : Prim) (h segs : Nat) (cbs : List Coin) : Prop where
  no_mat_hash_event : ¬ MatHashEvent t P H h segs cbs

/-- The slot the protocol pops holds, as a leaf, exactly what the block matures. -/
theorem ring_pop_attested {t : Trace} {P : Word → Word → Word}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (V : ValidParent Q H headerId decode (RingModel.ringRootM 7 P) bridgeRoot ctx st hdr)
    (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) :
    RingModel.leafOf P (RingModel.ringPopM 7 ctx.ring hdr.height) = Specie.Machines.CoinbaseLink.leafOld t P := by
  obtain ⟨sibs, bits, hb, hidx, hold, _, hncpo, _⟩ := RW.path
  have hpr : RingModel.ringRootM 7 P ctx.ring = ctx.parent.ringRoot := V.parent_ring
  rcases Specie.Machines.Merkle.path_opens (Specie.Machines.CoinbaseLink.leafOld t P) sibs bits (fun k => RingModel.leafOf P (ctx.ring k)) 7 hb
      (by rw [hold, ← hpr]; rfl) with hleaf | hcol
  swap
  · exact absurd hcol hncpo
  have hslot : Specie.Machines.Merkle.idx bits 7 = RingModel.slotOf 7 hdr.height := by simp only [RingModel.slotOf, RingModel.ringSlots]; omega
  rw [hslot] at hleaf
  exact hleaf.symm

/-- The header's ring root is the parent ring with the block's slot set to the trace coinbase. -/
theorem ring_transition_attested {t : Trace} {P : Word → Word → Word}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (V : ValidParent Q H headerId decode (RingModel.ringRootM 7 P) bridgeRoot ctx st hdr)
    (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) :
    hdr.ringRoot = RingModel.ringRootM 7 P (fun k => if k = RingModel.slotOf 7 hdr.height then Specie.Machines.CoinbaseLink.traceCb t else ctx.ring k) := by
  obtain ⟨sibs, bits, hb, hidx, hold, hnew, hncpo, _⟩ := RW.path
  have hpr : RingModel.ringRootM 7 P ctx.ring = ctx.parent.ringRoot := V.parent_ring
  have hup := Specie.Machines.Merkle.path_update (Specie.Machines.CoinbaseLink.leafOld t P) (Specie.Machines.CoinbaseLink.leafNew t P) sibs bits
    (fun k => RingModel.leafOf P (ctx.ring k)) 7 hb (by rw [hold, ← hpr]; rfl) hncpo
  have hslot : Specie.Machines.Merkle.idx bits 7 = RingModel.slotOf 7 hdr.height := by simp only [RingModel.slotOf, RingModel.ringSlots]; omega
  rw [← hnew, hup, hslot]
  unfold RingModel.ringRootM
  apply congrArg (Specie.Machines.Merkle.merkle P 7)
  funext k
  by_cases hk : k = RingModel.slotOf 7 hdr.height
  · simp only [if_pos hk]; exact (Specie.Machines.CoinbaseLink.leafOf_traceCb' t P).symm
  · simp only [if_neg hk]

/-- The header's ring root is the parent ring's root with the wire coinbase pushed. -/
theorem ring_root_next {P : Word → Word → Word}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (hdr : Header) (body : Body Sig)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body) :
    hdr.ringRoot = RingModel.ringRootM 7 P (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) := by
  obtain ⟨r, hr, hroot⟩ := N.ring_root
  have e : r = (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) := hr
  rw [← e]; exact hroot

/-- The matured list is the ring's pop: count, order and multiplicity. -/
theorem matured_from_ring_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (V : ValidParent Q H headerId decode (RingModel.ringRootM 7 P) bridgeRoot ctx st hdr)
    (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))))
    (coins : RingCoins) (Rm : MatAssumptions t P H h segs (coins (RingModel.slotOf 7 hdr.height))) (inv : RingInv H coins ctx.ring) (hsegs : 0 < segs) :
    body.matured.map (·.1) = RingModel.ringPopM 7 ctx.ring hdr.height := by
  have M := C.block
  have hpop := ring_pop_attested Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' V RW
  have hleaf := Specie.Machines.MaturationLink.leafOld_eq (P := P) M
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hsegs
  have hlist := Specie.Machines.MaturationLink.matured_list M (Specie.Machines.OpDigestLift.odsat_of_M C.block) H K.same_hash body hlink K.no_leaf_collision
  have hfold : RingModel.leafOf P (RingModel.ringPopM 7 ctx.ring hdr.height) = RingModel.leafOf P ((Specie.Machines.MaturationLink.matSegs t h segs).map (Specie.Machines.SlotUniqueness.segC P t h)) := hpop.trans hleaf
  have hno := Rm.no_mat_hash_event
  set X := (coins (RingModel.slotOf 7 hdr.height)).map (commit H) with hXdef
  set Y := (Specie.Machines.MaturationLink.matSegs t h segs).map (Specie.Machines.SlotUniqueness.segC P t h) with hYdef
  have hL : RingModel.ringPopM 7 ctx.ring hdr.height = X := (inv.shape (RingModel.slotOf 7 hdr.height)).1
  rw [hL] at hfold
  rw [RingModel.leafOf_lanes, RingModel.leafOf_lanes] at hfold
  have hXlen : X.length ≤ RingModel.ringLanes := by
    rw [hXdef, List.length_map]; exact (inv.shape (RingModel.slotOf 7 hdr.height)).2.1
  have hXnz : ∀ x ∈ X, x ≠ ZERO := by
    intro x hx; rw [hXdef, List.mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx; exact (inv.shape (RingModel.slotOf 7 hdr.height)).2.2 c hc
  have hYlen : Y.length ≤ RingModel.ringLanes := by
    rw [hYdef, List.length_map]; exact Specie.Machines.MaturationLink.matSegs_len M
  have hYnz : ∀ y ∈ Y, y ≠ ZERO := by
    intro y hy; rw [hYdef, List.mem_map] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    intro h0; exact hno (Or.inr ⟨j, hj, h0⟩)
  have hlanes : RingModel.lane0 X = RingModel.lane0 Y ∧ RingModel.lane1 X = RingModel.lane1 Y := by
    by_contra hc
    exact hno (Or.inl ⟨by tauto, hfold⟩)
  rw [hlist, hL]
  exact (RingModel.list_of_lanes hYlen hXlen hYnz hXnz hlanes.1.symm hlanes.2.symm)

/-- Every matured leaf is non-empty, from the ring invariant. -/
theorem matured_leaves_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (V : ValidParent Q H headerId decode (RingModel.ringRootM 7 P) bridgeRoot ctx st hdr)
    (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))))
    (coins : RingCoins) (Rm : MatAssumptions t P H h segs (coins (RingModel.slotOf 7 hdr.height))) (inv : RingInv H coins ctx.ring) (hsegs : 0 < segs) :
    ∀ m ∈ body.matured, m.1 ≠ ZERO := by
  intro m hm
  have e := matured_from_ring_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N V RW coins Rm inv hsegs
  have : m.1 ∈ body.matured.map (·.1) := List.mem_map_of_mem hm
  rw [e] at this
  exact inv.nz _ _ this

/-- The wire coinbase list equals the trace's coinbase leaves, positionally. -/
theorem cb_list_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) (R : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body)
    (hsegs2 : 2 ≤ segs) :
    (∃ c0 : Coin, body.coinbase = [c0] ∧ t.main h c_SCB2 = 0 ∧ commit H c0 = (fun i : Fin 12 => t.pub_ (26 + i)))
    ∨ (∃ c0 c1 : Coin, body.coinbase = [c0, c1] ∧ t.main h c_SCB2 = 1
        ∧ commit H c0 = (fun i : Fin 12 => t.pub_ (26 + i)) ∧ commit H c1 = (fun i : Fin 12 => t.pub_ (132 + i))) := by
  have M := C.block
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have hpos := M.hpos
  have h3 := C.h3
  have h2h : 2 * h ≤ segs * h := Nat.mul_le_mul_right h hsegs2
  obtain ⟨sibs, bits, hb, hidx, _, hnew, _, hncp⟩ := RW.path
  have hroot : hdr.ringRoot = RingModel.ringRootM 7 P (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) :=
    ring_root_next Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx hdr body N
  have hstep : (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) = fun k => if k = RingModel.slotOf 7 hdr.height then body.coinbase.map (commit H) else ctx.ring k := rfl
  rw [← Specie.Machines.CoinbaseLink.leafOf_traceCb' t P] at hnew hncp
  rcases Specie.Machines.Merkle.path_opens (RingModel.leafOf P (Specie.Machines.CoinbaseLink.traceCb t)) sibs bits (fun k => RingModel.leafOf P ((ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) k)) 7 hb
      (by rw [hnew, hroot]; rfl) with hleaf | hcol
  swap
  · exact absurd hcol hncp
  have hslot : Specie.Machines.Merkle.idx bits 7 = RingModel.slotOf 7 hdr.height := by simp only [RingModel.slotOf, RingModel.ringSlots]; omega
  rw [hslot, hstep] at hleaf
  simp only [if_pos rfl] at hleaf
  have lc0 := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 0 (by omega) hT
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at lc0
  have hw26 : (fun i : Fin 12 => t.pub_ (26 + i)) = P (P (word t 0 0) (word t 0 12)) (word t 1 12) := by
    rw [← lc0.2.2.1]; funext i; simp only [word]; exact (Specie.Machines.CoinbaseLink.cb_leaf0 M i i.isLt).symm
  have h2 := Specie.Machines.CoinbaseLink.has2_is_scb2 M hsegs2
  have hsalt0 := Specie.Machines.CoinbaseLink.cb_salt0 M (Specie.Machines.CoinbaseLink.salt_of_M M) (saltperm C)
  have h2 := Specie.Machines.CoinbaseLink.has2_is_scb2 M hsegs2
  have hno := R.no_cb_hash_event
  rw [RingModel.leafOf_lanes, RingModel.leafOf_lanes] at hleaf
  have hlanes : RingModel.lane0 (body.coinbase.map (commit H)) = RingModel.lane0 (Specie.Machines.CoinbaseLink.traceCb t)
              ∧ RingModel.lane1 (body.coinbase.map (commit H)) = RingModel.lane1 (Specie.Machines.CoinbaseLink.traceCb t) := by
    by_contra hc
    exact hno (Or.inl ⟨by tauto, hleaf.symm⟩)
  have hXnz : ∀ x ∈ body.coinbase.map (commit H), x ≠ ZERO := by
    intro x hx; rw [List.mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    intro h0; exact hno (Or.inr (Or.inl ⟨c, hc, h0⟩))
  have hYnz : ∀ y ∈ Specie.Machines.CoinbaseLink.traceCb t, y ≠ ZERO := by
    intro y hy h0; exact hno (Or.inr (Or.inr ⟨y, hy, h0⟩))
  have hXlen : (body.coinbase.map (commit H)).length ≤ RingModel.ringLanes := by
    by_contra hgt; push_neg at hgt
    rw [List.length_map] at hgt
    exact R.no_cb_overflow_event hgt
  have hYlen : (Specie.Machines.CoinbaseLink.traceCb t).length ≤ RingModel.ringLanes := by
    unfold Specie.Machines.CoinbaseLink.traceCb; split_ifs <;> simp [RingModel.ringLanes]
  have hXY : body.coinbase.map (commit H) = Specie.Machines.CoinbaseLink.traceCb t :=
    RingModel.list_of_lanes hXlen hYlen hXnz hYnz hlanes.1 hlanes.2
  rcases Specie.Machines.CoinbaseLink.scb2_bool M h (by omega) with h0 | h1
  · left
    have hY : Specie.Machines.CoinbaseLink.traceCb t = [(fun i : Fin 12 => t.pub_ (26 + i))] := by
      unfold Specie.Machines.CoinbaseLink.traceCb; rw [if_neg (by rw [h2, h0]; norm_num)]
    have hXY := hXY.trans hY
    rcases hcb : body.coinbase with _ | ⟨c0, rest⟩
    · rw [hcb] at hXY; simp at hXY
    · rw [hcb] at hXY; simp only [List.map_cons, List.cons.injEq] at hXY
      obtain ⟨hc0, hrest⟩ := hXY
      have : rest = [] := by cases rest with
        | nil => rfl
        | cons a l => simp at hrest
      exact ⟨c0, by simp [hcb, this], h0, hc0⟩
  · right
    have hY : Specie.Machines.CoinbaseLink.traceCb t = [(fun i : Fin 12 => t.pub_ (26 + i)), (fun i : Fin 12 => t.pub_ (132 + i))] := by
      unfold Specie.Machines.CoinbaseLink.traceCb; rw [if_pos (by rw [h2, h1])]
    have hXY := hXY.trans hY
    rcases hcb : body.coinbase with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
    · rw [hcb] at hXY; simp at hXY
    · rw [hcb] at hXY; simp at hXY
    · rw [hcb] at hXY; simp only [List.map_cons, List.cons.injEq] at hXY
      obtain ⟨hc0, hc1, hrest⟩ := hXY
      have : rest = [] := by cases rest with
        | nil => rfl
        | cons a l => simp at hrest
      exact ⟨c0, c1, by simp [hcb, this], h1, hc0, hc1⟩

/-- The coinbase segments are not register segments. -/
theorem cb_seg_noreg {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) (R : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body)
    (hsegs2 : 2 ≤ segs) :
    t.main (0 * h) c_SREGW = 0 ∧ (t.main h c_SCB2 = 1 → t.main (1 * h) c_SREGW = 0) := by
  have M := C.block
  have L := M.layout; have Cn := canon M; have B := bools M
  have hT := hT M; have h19 := M.h19
  have h2h : 2 * h ≤ segs * h := Nat.mul_le_mul_right h hsegs2
  constructor
  · simp only [Nat.zero_mul]
    have h6 : t.pp 0 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
    have hg := M.deriv.pin4 0 (by omega)
    simp only [Specie.Machines.DerivedRanges.g_pin4, Specie.Extracted.OpStructure.ogc479, h6] at hg
    have b1 := Specie.Machines.LiftCore.b01_range (B.b 4374 (by decide) 0 (by omega)); have b2 := Specie.Machines.LiftCore.b01_range (B.b 4376 (by decide) 0 (by omega))
    have b3 := Specie.Machines.LiftCore.b01_range (B.b 4375 (by decide) 0 (by omega)); have b4 := Specie.Machines.LiftCore.b01_range (B.b 2969 (by decide) 0 (by omega))
    have z := Specie.Machines.LiftCore.lift1 Cn.prime hg (by omega)
    omega
  · intro h1
    simp only [Nat.one_mul]
    have hs := (sat_op_structure M) Specie.Extracted.OpStructure.ogc313 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])
    have hc := Specie.Machines.Grammar.reg_const L hs 1 (by omega) hT (1 * h + 1) (by omega) (by omega)
    simp only [Nat.one_mul] at hc
    have g := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc473 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (h + 1) (by omega)
    simp only [Specie.Extracted.OpStructure.ogc473] at g
    rw [Specie.Machines.CoinbaseLink.scb2_hold M hsegs2, h1] at g
    have hr : h + 1 < t.T := by omega
    have b1 := Specie.Machines.LiftCore.b01_range (B.b 4375 (by decide) (h + 1) hr); have b2 := Specie.Machines.LiftCore.b01_range (B.b 2969 (by decide) (h + 1) hr)
    have b3 := Specie.Machines.LiftCore.b01_range (B.b 2954 (by decide) (h + 1) hr); have b4 := Specie.Machines.LiftCore.b01_range (B.b 4374 (by decide) (h + 1) hr)
    have b5 := Specie.Machines.LiftCore.b01_range (B.b 4376 (by decide) (h + 1) hr)
    rw [← hc]; linarith

/-- A block has one or two coinbase coins. -/
theorem cb_count_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) (R : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body)
    (hsegs2 : 2 ≤ segs) (hmaxcb : Q.MAXCB = 2) :
    1 ≤ body.coinbase.length ∧ body.coinbase.length ≤ Q.MAXCB := by
  rw [hmaxcb]
  rcases cb_list_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N RW R hsegs2 with ⟨c0, hcb, _⟩ | ⟨c0, c1, hcb, _⟩ <;> rw [hcb] <;> simp

/-- `amountWord` is injective. -/
theorem amountWord_inj (a b : Int) (h : amountWord a = amountWord b) : a = b := by
  have h0 := congrFun h ⟨0, by omega⟩; have h1 := congrFun h ⟨1, by omega⟩
  simp [amountWord, w, lo16, hi16] at h0 h1
  have ea := Int.mul_ediv_add_emod a 65536; have eb := Int.mul_ediv_add_emod b 65536
  omega

/-- Each coinbase amount is its segment's amount and lies in `[0, A_MAX]`. -/
theorem cb_amounts_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) (R : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body)
    (hsegs2 : 2 ≤ segs) (hamax : Q.A_MAX = 4294967295) :
    ∀ c ∈ body.coinbase, 0 ≤ c.amount ∧ c.amount ≤ Q.A_MAX := by
  have M := C.block
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have h3 := C.h3
  have h2h : 2 * h ≤ segs * h := Nat.mul_le_mul_right h hsegs2
  have h0h : (0 + 1) * h ≤ segs * h := by omega
  have h1h : (1 + 1) * h ≤ segs * h := by omega
  obtain ⟨hnr0, hnr1⟩ := cb_seg_noreg Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N RW R hsegs2
  rw [hamax]
  have per : ∀ (j k : Nat) (hj : (j + 1) * h ≤ segs * h) (hnr : t.main (j * h) c_SREGW = 0) (c : Coin), body.coinbase[k]? = some c →
      commit H c = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) → 0 ≤ c.amount ∧ c.amount ≤ 4294967295 := by
    intro j k hj hnr c hc hC
    have hw := Specie.Machines.CoinbaseLink.cb_amount_of_commit H h segs body R.no_cb_commit_collision j k hj c hc hC.symm
    have hw' := Specie.Machines.MaturationLink.word0_eq_amountWord_of_noreg M (Specie.Machines.EconLift.econ_of_M C.block) j hj hnr
    have heq : c.amount = Specie.Machines.TxEconomics.amt t h j := amountWord_inj _ _ (hw.symm.trans hw')
    obtain ⟨⟨l0, l1⟩, ⟨h0, h1⟩⟩ := Specie.Machines.TxEconomics.segment_amount_canonical M (Specie.Machines.EconLift.econ_of_M C.block) j hj hnr
    rw [heq]; unfold Specie.Machines.TxEconomics.amt; omega
  have lc0 := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 0 h0h hT
  have lc1 := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 1 h1h hT
  have hw26 : (fun i : Fin 12 => t.pub_ (26 + i)) = P (P (word t (0 * h) 0) (word t (0 * h) 12)) (word t (0 * h + 1) 12) := by
    simp only [Nat.zero_mul, Nat.zero_add]; rw [← (by simpa using lc0.2.2.1 : word t 1 263 = P (P (word t 0 0) (word t 0 12)) (word t 1 12))]
    funext i; simp only [word]; exact (Specie.Machines.CoinbaseLink.cb_leaf0 M i i.isLt).symm
  intro c hc
  rcases cb_list_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N RW R hsegs2 with ⟨c0, hcb, _, hc0⟩ | ⟨c0, c1, hcb, h1, hc0, hc1⟩
  · rw [hcb] at hc; simp only [List.mem_singleton] at hc; subst hc
    exact per 0 0 h0h hnr0 c (by rw [hcb]; rfl) (hc0.trans hw26)
  · have lc1' := lc1.2.2.1
    simp only [Nat.one_mul] at lc1'
    have hw132h : (fun i : Fin 12 => t.pub_ (132 + i)) = P (P (word t h 0) (word t h 12)) (word t (h + 1) 12) := by
      rw [← lc1']; funext i; simp only [word]
      have := Specie.Machines.CoinbaseLink.cb_leaf1 M hsegs2 i i.isLt
      rw [h1, one_mul] at this; linarith
    have hw132 : (fun i : Fin 12 => t.pub_ (132 + i)) = P (P (word t (1 * h) 0) (word t (1 * h) 12)) (word t (1 * h + 1) 12) := by
      simpa only [Nat.one_mul] using hw132h
    rw [hcb] at hc; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact per 0 0 h0h hnr0 c (by rw [hcb]; rfl) (hc0.trans hw26)
    · exact per 1 1 h1h (hnr1 h1) c (by rw [hcb]; rfl) (hc1.trans hw132)

/-- Each coinbase salt is `H.coinbaseSalt height k`. -/
theorem cb_salt_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) (R : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body)
    (hsegs2 : 2 ≤ segs) (F : ProtocolFormulas H) :
    ∀ k, ∀ c ∈ body.coinbase[k]?, c.salt = H.coinbaseSalt hdr.height k := by
  have M := C.block
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have h3 := C.h3
  have h2h : 2 * h ≤ segs * h := Nat.mul_le_mul_right h hsegs2
  have h0h : (0 + 1) * h ≤ segs * h := by omega
  have h1h : (1 + 1) * h ≤ segs * h := by omega
  have hhgt : hdr.height = t.pub_ 118 + t.pub_ 119 * 65536 := by rw [C.stateWelds.height_weld]; ring
  have hHW : (fun i : Fin 12 => if i.val = 0 then hdr.height else 0) = Specie.Machines.CoinbaseLink.heightWord t := by
    funext i; simp only [Specie.Machines.CoinbaseLink.heightWord, hhgt]
  have hsalt0 := Specie.Machines.CoinbaseLink.cb_salt0 M (Specie.Machines.CoinbaseLink.salt_of_M M) (saltperm C)
  have lc0 := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 0 h0h hT
  have lc1 := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 1 h1h hT
  have hw26 : (fun i : Fin 12 => t.pub_ (26 + i)) = P (P (word t (0 * h) 0) (word t (0 * h) 12)) (word t (0 * h + 1) 12) := by
    simp only [Nat.zero_mul, Nat.zero_add]; rw [← (by simpa using lc0.2.2.1 : word t 1 263 = P (P (word t 0 0) (word t 0 12)) (word t 1 12))]
    funext i; simp only [word]; exact (Specie.Machines.CoinbaseLink.cb_leaf0 M i i.isLt).symm
  have hI0 : Specie.Machines.CoinbaseLink.indexWord 0 = ZERO := by funext i; simp [Specie.Machines.CoinbaseLink.indexWord, ZERO]
  intro k c hc
  have hc' : body.coinbase[k]? = some c := Option.mem_def.1 hc
  rcases cb_list_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N RW R hsegs2 with ⟨c0, hcb, _, hc0⟩ | ⟨c0, c1, hcb, h1, hc0, hc1⟩
  · rw [hcb] at hc'
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'; subst c0
      have hs := Specie.Machines.CoinbaseLink.cb_salt_of_commit H h segs body R.no_cb_commit_collision 0 0 h0h c (by rw [hcb]; rfl) (hc0.trans hw26).symm
      simp only [Nat.zero_mul, Nat.zero_add] at hs
      rw [← hs, hsalt0, F.coinbaseSalt_def, hHW, hI0, K.same_hash]
    · simp at hc'
  · have lc1' := lc1.2.2.1
    simp only [Nat.one_mul] at lc1'
    have hw132h : (fun i : Fin 12 => t.pub_ (132 + i)) = P (P (word t h 0) (word t h 12)) (word t (h + 1) 12) := by
      rw [← lc1']; funext i; simp only [word]
      have := Specie.Machines.CoinbaseLink.cb_leaf1 M hsegs2 i i.isLt
      rw [h1, one_mul] at this; linarith
    have hw132 : (fun i : Fin 12 => t.pub_ (132 + i)) = P (P (word t (1 * h) 0) (word t (1 * h) 12)) (word t (1 * h + 1) 12) := by
      simpa only [Nat.one_mul] using hw132h
    have hsalt1 := Specie.Machines.CoinbaseLink.cb_salt1 M (saltperm1 C) hsegs2 h1
    rw [hcb] at hc'
    rcases k with _ | _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'; subst c0
      have hs := Specie.Machines.CoinbaseLink.cb_salt_of_commit H h segs body R.no_cb_commit_collision 0 0 h0h c (by rw [hcb]; rfl) (hc0.trans hw26).symm
      simp only [Nat.zero_mul, Nat.zero_add] at hs
      rw [← hs, hsalt0, F.coinbaseSalt_def, hHW, hI0, K.same_hash]
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc'; subst c1
      have hs := Specie.Machines.CoinbaseLink.cb_salt_of_commit H h segs body R.no_cb_commit_collision 1 1 h1h c (by rw [hcb]; rfl) (hc1.trans hw132).symm
      simp only [Nat.one_mul] at hs
      rw [← hs, hsalt1, F.coinbaseSalt_def, hHW, K.same_hash]
    · simp at hc'

/-- The accumulated release-fee limbs account for the fee on every authenticated withdrawal. -/
abbrev ReleaseFeeMatchesBody (t : Trace) (segs h : Nat) (Q : Params) (H : Prim)
    (height : Int) (body : Body Sig) : Prop :=
  let r := segs * h - 1
  (t.main r c_AREL + t.main r c_RELF_LO) + 65536 * (t.main r c_AREL_1 + t.main r c_RELF_HI) =
    (body.releases.map (fun x => releaseFee Q H height x.gross)).sum

theorem release_fee_total_derived {Sig : Type} {t : Trace} {segs h : Nat}
    {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (Q : Params) (H : Prim) (height : Int) (body : Body Sig) (M : ModPremises t segs h E P)
    (sameHash : H.P = P) (link : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H body)
    (noCollision : ¬ ExecLink.LeafCollision t P H body) (F : ProtocolFormulas H)
    (hEg : SatAll t Composition.emissionGates) (hrh : Specie.CV1.rawHeight t = height)
    (hnn : 0 ≤ height) (amounts : ∀ r ∈ body.releases, 0 ≤ r.gross ∧ r.gross ≤ Q.A_MAX ∧
      r.gross ≤ Q.MAX_RELEASE_AMOUNT ∧ r.net = r.gross - releaseFee Q H height r.gross ∧ Q.FLOOR ≤ r.net)
    (hffee : Q.F_FEE = 2) (hfloor : Q.FLOOR = 21000) :
    ReleaseFeeMatchesBody t segs h Q H height body := by
  let charge := fun (gross : Nat) => Specie.Machines.SecFee.bpsAtHeight height * 2 * (gross : Int) / 10000
  have hrelsum := Specie.Machines.ReleaseFeeBody.fee_total_of_body M H sameHash body link noCollision
    charge (fun j hj => by
      simpa only [charge, ← hrh] using
        Specie.Machines.ReleaseFeeSegments.local_fee M M.release_pricing_gates hEg j hj)
  have prices : body.releases.map (fun r => charge r.gross.toNat) =
      body.releases.map (fun r => releaseFee Q H height r.gross) := by
    apply List.map_congr_left
    intro r mem
    obtain ⟨hg, _, _, net, floorNet⟩ := amounts r mem
    have ff : Q.F_FEE ≤ releaseFee Q H height r.gross := le_max_left ..
    have grossMin : 21002 ≤ r.gross := by omega
    unfold charge releaseFee
    rw [F.secFee_def _ _ hnn (by omega), hffee]
    unfold Specie.Machines.SecFee.secFeeOf
    rw [Int.toNat_of_nonneg hg, mul_comm (2 * r.gross), ← mul_assoc, max_eq_right]
    have rates := Specie.Machines.SecFee.rate_cases height
    have enough : (20000 : Int) ≤ Specie.Machines.SecFee.bpsAtHeight height * 2 * r.gross :=
      le_trans (by decide : (20000:Int) ≤ 8*21002) (mul_le_mul (by omega) grossMin (by omega) (by omega))
    omega
  rw [prices] at hrelsum
  exact hrelsum

/-- Coinbase emission, derived through the coinbase-to-ring link. -/
theorem cb_emission_derived {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (F : ProtocolFormulas H) (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) (R : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body)
    (hsegs2 : 2 ≤ segs) (hmaxcb : Q.MAXCB = 2) (hamax : Q.A_MAX = 4294967295)
    (hsecsum : Specie.Machines.SecFeeSum.feeTotal t h segs
      = (body.txs.map (fun tx => H.secFee hdr.height (sumIn tx))).sum)
    (hffee : Q.F_FEE = 2) (hfloor : Q.FLOOR = 21000) :
    (body.coinbase.map (fun c => c.amount)).sum
      = H.emission hdr.height + (body.txs.map (fun tx => H.secFee hdr.height (sumIn tx))).sum
        + (body.releases.map (fun r => releaseFee Q H hdr.height r.gross)).sum := by
  have M := C.block
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have hpos := M.hpos
  have h3 := C.h3
  have h2h : 2 * h ≤ segs * h := Nat.mul_le_mul_right h hsegs2
  obtain ⟨sibs, bits, hb, hidx, _, hnew, _, hncp⟩ := RW.path
  have hroot : hdr.ringRoot = RingModel.ringRootM 7 P (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) :=
    ring_root_next Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx hdr body N
  have hstep : (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) = fun k => if k = RingModel.slotOf 7 hdr.height then body.coinbase.map (commit H) else ctx.ring k := rfl
  rw [← Specie.Machines.CoinbaseLink.leafOf_traceCb' t P] at hnew hncp
  rcases Specie.Machines.Merkle.path_opens (RingModel.leafOf P (Specie.Machines.CoinbaseLink.traceCb t)) sibs bits (fun k => RingModel.leafOf P ((ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) k)) 7 hb
      (by rw [hnew, hroot]; rfl) with hleaf | hcol
  swap
  · exact absurd hcol hncp
  have hslot : Specie.Machines.Merkle.idx bits 7 = RingModel.slotOf 7 hdr.height := by simp only [RingModel.slotOf, RingModel.ringSlots]; omega
  rw [hslot, hstep] at hleaf
  simp only [if_pos rfl] at hleaf
  have lc0 := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 0 (by omega) hT
  have lc1 := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 1 (by omega) hT
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at lc0 lc1
  have hw26 : (fun i : Fin 12 => t.pub_ (26 + i)) = P (P (word t 0 0) (word t 0 12)) (word t 1 12) := by
    rw [← lc0.2.2.1]; funext i; simp only [word]; exact (Specie.Machines.CoinbaseLink.cb_leaf0 M i i.isLt).symm
  have h2 := Specie.Machines.CoinbaseLink.has2_is_scb2 M hsegs2
  have hsum := Specie.Machines.CoinbaseLink.coinbaseSum_segments M hsegs2
  have hEg : SatAll t Composition.emissionGates :=
    Specie.Machines.EmissionLift.emission_of_M C.block
      (by have := C.stateWelds.height_range.2; rw [C.stateWelds.height_weld] at this; exact this)
      C.stateWelds.limbs_range.1.2 C.stateWelds.limbs_range.2.2
  obtain ⟨hcs, hsched⟩ := Composition.emission_from_trace t segs h L hpos hT
    (Specie.Machines.EmissionLift.acb_of_M C.block (AuthModP.secacc_lo_rng C.block)
      (AuthModP.secacc_hi_rng C.block) (AuthModP.segs_le_class C.block))
    hEg
  have hhgt : hdr.height = t.pub_ 118 + t.pub_ 119 * 65536 := by rw [C.stateWelds.height_weld]; ring
  have hnn : 0 ≤ hdr.height := by rw [hhgt]; have := (canon M).pub 118; have := (canon M).pub 119; omega
  have hrh : Specie.CV1.rawHeight t = hdr.height := by
    simp only [Specie.CV1.rawHeight]; omega
  have hs := Specie.Machines.SecFee.sched_eq_schedule_at_height C.block hEg (segs * h - 1) (by omega)
  rw [hrh] at hs
  simp only [Specie.Machines.SecFee.schedOf, Specie.CV1.HALVING_INTERVAL] at hs
  have hrem : Sat t Specie.Extracted.SecDiv.ogc2 :=
    AuthModP.sat_sec_div C.block _ (by simp [Specie.Gen.LiftSecDiv.gates, Specie.Gen.LiftSecDiv.gates0])
  have hsecsum' : t.main (segs * h - 1) c_ASEC + 65536 * t.main (segs * h - 1) c_ASEC_1
      + (t.main (segs * h - 1) c_STXEW * t.main (segs * h - 1) c_SEC_LO
         + 65536 * (t.main (segs * h - 1) c_STXEW * t.main (segs * h - 1) c_SEC_HI))
      = (body.txs.map (fun tx => H.secFee hdr.height (sumIn tx))).sum := by
    rw [Specie.Machines.SecFeeSum.asec_is_fee_total C.block L hEg hrem hpos]; exact hsecsum
  have link := exec_eq Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7)
    (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted
    ctx st hdr body bridge' C K N (by omega)
  have hrelsum := release_fee_total_derived Q H hdr.height body M K.same_hash link K.no_leaf_collision
    F hEg hrh hnn N.release_amounts hffee hfloor
  dsimp only [ReleaseFeeMatchesBody] at hrelsum
  have hE : Composition.coinbaseSum t (segs * h)
      = H.emission hdr.height + (body.txs.map (fun tx => H.secFee hdr.height (sumIn tx))).sum
        + (body.releases.map (fun r => releaseFee Q H hdr.height r.gross)).sum := by
    rw [F.emission_def hdr.height hnn]
    linarith [hcs, hs, hsecsum', hrelsum]
  rw [← hE, hsum]
  have hcnt := cb_count_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N RW R hsegs2 hmaxcb
  have hamts := cb_amounts_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N RW R hsegs2 hamax
  rw [hmaxcb] at hcnt
  have h0h : (0 + 1) * h ≤ segs * h := by omega
  have h1h : (1 + 1) * h ≤ segs * h := by omega
  have hamt0 : ∀ c, body.coinbase[0]? = some c → commit H c = (fun i : Fin 12 => t.pub_ (26 + i)) → Specie.Machines.TxEconomics.amt t h 0 = c.amount := by
    intro c hc hcc
    have hC : P (P (word t (0 * h) 0) (word t (0 * h) 12)) (word t (0 * h + 1) 12) = commit H c := by
      simp only [Nat.zero_mul, Nat.zero_add]; rw [← hw26, hcc]
    have hw := Specie.Machines.CoinbaseLink.cb_amount_of_commit H h segs body R.no_cb_commit_collision 0 0 h0h c hc hC
    exact Specie.Machines.TxEconomics.amt_of_amountWord t 0 h _ (hamts c (List.mem_of_getElem? hc)).1 hw
  have hamt1 : t.main h c_SCB2 = 1 → ∀ c, body.coinbase[1]? = some c → commit H c = (fun i : Fin 12 => t.pub_ (132 + i)) → Specie.Machines.TxEconomics.amt t h 1 = c.amount := by
    intro h1 c hc hcc
    have hw132 : (fun i : Fin 12 => t.pub_ (132 + i)) = P (P (word t h 0) (word t h 12)) (word t (h + 1) 12) := by
      rw [← lc1.2.2.1]; funext i; simp only [word]
      have := Specie.Machines.CoinbaseLink.cb_leaf1 M hsegs2 i i.isLt
      rw [h1, one_mul] at this; linarith
    have hC : P (P (word t (1 * h) 0) (word t (1 * h) 12)) (word t (1 * h + 1) 12) = commit H c := by
      simp only [Nat.one_mul]; rw [← hw132, hcc]
    have hw := Specie.Machines.CoinbaseLink.cb_amount_of_commit H h segs body R.no_cb_commit_collision 1 1 h1h c hc hC
    exact Specie.Machines.TxEconomics.amt_of_amountWord t 1 h _ (hamts c (List.mem_of_getElem? hc)).1 hw
  obtain ⟨cbs, hcbs⟩ : ∃ l, body.coinbase = l := ⟨_, rfl⟩
  rw [hcbs] at hcnt hleaf ⊢
  rcases Specie.Machines.CoinbaseLink.scb2_bool M h (by omega) with h0 | h1
  ·
    have hcb : Specie.Machines.CoinbaseLink.traceCb t = [fun i : Fin 12 => t.pub_ (26 + i)] := by
      unfold Specie.Machines.CoinbaseLink.traceCb; rw [if_neg (by rw [h2, h0]; norm_num)]
    rw [hcb, RingModel.leafOf_one] at hleaf
    rcases cbs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩
    · simp at hcnt
    ·
      simp only [List.map_cons, List.map_nil, RingModel.leafOf_one] at hleaf
      have hc0 : commit H c0 = (fun i : Fin 12 => t.pub_ (26 + i)) := by
        by_contra hne
        refine R.no_cb_hash_event (Or.inl ⟨Or.inl ?_, ?_⟩)
        · simpa [hcbs, hcb, RingModel.lane0] using hne
        · simpa [hcbs, hcb, RingModel.lane0, RingModel.lane1, RingModel.leafOf_one] using hleaf.symm
      rw [hamt0 c0 (by rw [hcbs]; rfl) hc0, h0]
      simp
    ·
      exfalso; apply R.no_cb_hash_event
      apply Specie.Machines.CoinbaseLink.arity_reduces H body
      right; refine ⟨c0, c1, hcbs, by rw [h2, h0]; norm_num, ?_⟩
      simp only [List.map_cons, List.map_nil, RingModel.leafOf_two] at hleaf; exact hleaf.symm
    · simp at hcnt
  ·
    have hcb : Specie.Machines.CoinbaseLink.traceCb t = [fun i : Fin 12 => t.pub_ (26 + i), fun i : Fin 12 => t.pub_ (132 + i)] := by
      unfold Specie.Machines.CoinbaseLink.traceCb; rw [if_pos (by rw [h2, h1])]
    rw [hcb, RingModel.leafOf_two] at hleaf
    rcases cbs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩
    · simp at hcnt
    ·
      exfalso; apply R.no_cb_hash_event
      apply Specie.Machines.CoinbaseLink.arity_reduces H body
      left; refine ⟨c0, hcbs, by rw [h2, h1], ?_⟩
      simp only [List.map_cons, List.map_nil, RingModel.leafOf_one] at hleaf; exact hleaf.symm
    ·
      simp only [List.map_cons, List.map_nil, RingModel.leafOf_two] at hleaf
      have hpair : commit H c0 = (fun i : Fin 12 => t.pub_ (26 + i)) ∧ commit H c1 = (fun i : Fin 12 => t.pub_ (132 + i)) := by
        by_contra hne
        apply R.no_cb_pair_collision
        refine ⟨c0, c1, hcbs, by rw [h2, h1], hleaf.symm, ?_⟩
        by_contra h'; push_neg at h'; exact hne ⟨h'.1, h'.2⟩
      rw [hamt0 c0 (by rw [hcbs]; rfl) hpair.1, hamt1 h1 c1 (by rw [hcbs]; rfl) hpair.2, h1]
      simp
    · simp at hcnt

/-- `ValidBlock` from component proofs, named assumptions, native checks and parent context. -/
theorem validBlock_scaffold {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    {bhdr : Premises.Header}
    (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
    (headerId : Header → Word)
    (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (PoWValid : Header → Prop) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
    (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
    (ctx : Context Sig RingModel.RingM Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
    (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (NB : NativeBridge BridgeStep bridgeRoot ReleaseAccepted ctx hdr body bridge')
    (V : ValidParent Q H headerId decode (RingModel.ringRootM 7 P) bridgeRoot ctx st hdr)
    (F : ProtocolFormulas H) (RW : RingWelds t P hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) (R : Specie.Machines.CoinbaseLink.RingAssumptions t P H h segs body) (Rn : RunAssumptions t P H h segs body st)
    (hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824) (hamax : Q.A_MAX = 4294967295)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q) (hregfee : Q.REGISTRATION_FEE = 210000)
    (hmaxcb : Q.MAXCB = 2) (coins : RingCoins) (Rm : MatAssumptions t P H h segs (coins (RingModel.slotOf 7 hdr.height))) (inv : RingInv H coins ctx.ring)
    (hsecsum : Specie.Machines.SecFeeSum.feeTotal t h segs
      = (body.txs.map (fun tx => H.secFee hdr.height (sumIn tx))).sum)
    (hffee : Q.F_FEE = 2) :
    ValidBlock Q H SigVerify headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted
      ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge'
    ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) := by
  have roots := Specie.Machines.TxToState.block_roots_to_header C.block C.h3 (Specie.Machines.OpDigestLift.odsat_of_M C.block) (AuthModP.perm_op C.block) hdr ctx.parent.stateRoot C.stateWelds hsegs
  have hmat := matured_leaves_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N V RW coins Rm inv hsegs
  have hinv : RingInv H (coinsNext 7 coins hdr.height body.coinbase) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) := by
    have := ringInv_next inv 7 hdr.height body.coinbase (by have := (cb_count_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N RW R hsegs2 hmaxcb).2; rw [hmaxcb] at this; exact this) K.no_zero_coinbase
    exact this
  refine ⟨?_, hinv⟩
  have U := slot_facts_derived Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N V Rn hmat hsegs
  have hnext := next_root_derived Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U V Rn hsegs
  have h32 : h ≤ 32 := by have := C.hh; omega
  refine
    { chain := V.chain, covered := V.covered, parent_body := V.parent_body, parent_parses := V.parent_parses
      parent_state := V.parent_state
      parent_ring := V.parent_ring, parent_bridge := V.parent_bridge
      height := N.height, prev := N.prev, version := N.version, pow := N.pow, difficulty := N.difficulty, time := N.time
      base_fee := V.base_fee, parses := N.parses, payload := N.payload, size := N.size, capacity := N.capacity
      cb_count := cb_count_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N RW R hsegs2 hmaxcb
      cb_amounts := cb_amounts_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N RW R hsegs2 hamax
      cb_emission := cb_emission_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N F RW R hsegs2 hmaxcb hamax hsecsum hffee hfloor
      cb_salt := cb_salt_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N RW R hsegs2 F
      cb_leaves := K.no_zero_coinbase
      matured_from_ring := matured_from_ring_derived Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N V RW coins Rm inv hsegs
      ring := rfl
      ring_root := ring_root_next Q H SigVerify sigAt headerId decode PoWValid BridgeStep bridgeRoot ReleaseAccepted ctx hdr body N
      txs := ?_
      no_reuse := U.no_reuse, no_double_write := U.no_double_write
      inserts_empty := fun k hk =>
        let ie := inserts_empty_derived Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N V hsegs k hk
        ⟨by rw [hcap]; exact ie.1, ie.2,
          U.written_not_consumed k (by simp only [writtenSlots, List.append_assoc, List.mem_append] at hk ⊢; exact Or.inr hk)⟩
      releases := NB.releases, release_height := N.release_height, release_amounts := N.release_amounts
      bridge := NB.bridge, bridge_root := NB.bridge_root
      next_state := rfl
      state_root := by rw [roots.1, hnext, K.tree_is_merkle]
      execution_root := N.execution_root
      bridge_count := by rw [← Specie.Machines.BridgeShape.wire_bridge_count H body]; exact N.bridge_ops
      bridge_position :=
        bridge_tx_suffix_derived Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N }
  intro k tx htx
  have hnz := K.no_zero_output k tx htx
  have hmc := K.no_zero_mint k tx htx
  have hnout_b := bridge_nout_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx
  have hexp1 := (N.head_rules k tx htx).1.1
  obtain ⟨hnin, hnout_s, hexp, hamt, hfloor', hcons, hceil, hlock, _hend⟩ :=
    tx_econ_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hdom F hsegs hamax hmaxio hfloor hregfee k tx htx
  have hdist := Specie.Protocol.ExecLink.inputs_nodup_of_no_reuse body U.no_reuse k tx htx
  have hodist := Specie.Protocol.ExecLink.outputs_nodup_of_no_double_write body U.no_double_write k tx htx
  have facts : ∀ inp ∈ tx.inputs, ∃ j, DelFacts (hgt := hdr.height) t segs h P Q H sigAt tx inp j :=
    fun inp hinp => delfacts_of_input (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx inp hinp
  have ofacts := fun o ho => output_facts (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N hdom k tx htx o ho
  exact
    { n_in := hnin, n_out := n_out_match Q tx hnout_s hnout_b, expiry := ⟨hexp1, hexp⟩, amounts := hamt, floor := hfloor'
      slots_in_range := ⟨fun inp hinp => by
          obtain ⟨j, D⟩ := facts inp hinp
          rw [hcap]; exact Specie.Protocol.ExecLink.slot_in_range C.block h32 j D.hj inp.slot D.slotLo D.slotHi,
        fun o ho => by
          obtain ⟨j, hj, _, _, hlo', hhi'⟩ := ofacts o ho
          rw [hcap]; exact Specie.Protocol.ExecLink.slot_in_range C.block h32 j hj o.slot hlo' hhi'⟩
      inputs_exist := fun inp hinp => by
        obtain ⟨j, D⟩ := facts inp hinp
        exact input_exists_of_delete Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot
          ReleaseAccepted ctx st hdr body bridge' C K N U V hsegs k tx htx inp hinp j D
      inputs_distinct := hdist
      authorized := fun inp hinp => N.wire_sig k tx htx inp hinp
      outputs_empty := fun o ho => by
        obtain ⟨j, hj, hpath, hrp, hlo', hhi'⟩ := ofacts o ho
        have hp := output_empty_of_insert Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K V j hj o hpath hrp hlo' hhi'
        exact ⟨hp, output_running_empty (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 P) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hdom V hsegs k tx htx o ho hp⟩
      outputs_nonzero := hnz, outputs_distinct := hodist
      conservation := hcons, fee_ceiling := hceil, lock_amount := hlock, lock_commitment := hmc, lock_chain := N.lock_chain k tx htx, register_chain := N.register_chain k tx htx }

end Specie.Block.BlockComposition
