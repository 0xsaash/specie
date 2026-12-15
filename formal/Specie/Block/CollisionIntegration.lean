import Specie.Machines.DecodeRefinement
import Specie.Block.CbConversion
import Specie.Block.RegRelConversion
import Specie.Block.PCollisionConversion
import Specie.Block.ChainIdConversion
import Specie.Block.DigestFoldConversion
import Specie.Block.BridgeRegConversion
import Specie.Block.PathConversion
import Specie.Block.TxMessageConversion
import Specie.Block.FoldEvents
import Specie.Block.LockRightConversion
import Mathlib.Tactic

/-!
Wires the wire-decoder gate and the hash-collision events into the block composition's premises.
Each earlier conversion ended in an obligation bundle stating what the wire side must supply
(coinbase, release, mint and register-parameter ranges, seed bounds). This file extends the
decode gate with those range checks and reads each bundle off a successful decode whose tuple
names the body's own lists. Transactions and releases are the body's own, so their bundles are
theorems. The coinbase is not: the wire carries (amount, owner) pairs and no salt, so
`CbDecoded` states the construction explicitly. It then reduces the ring and collision premises
to named field-level collision events whose negation is all that remains assumed.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.CollisionIntegration

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol
open Classical

variable {t : Trace} {H : Prim} {Sig : Type}


/-- Wire bounds on every tx: lock opening words, register param words and the seed's bounds. -/
def TxWireGate (txs : List (Tx Sig)) : Prop :=
  ∀ tx ∈ txs,
    (0 ≤ tx.feeMax ∧ tx.feeMax ≤ 4294967295)
    ∧ (0 ≤ tx.expiry ∧ tx.expiry ≤ 4294967295)
    ∧ tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32
    ∧ (∀ a o mc, tx.kind = .lock a o mc →
        (∀ i, Canon (o.chainId i)) ∧ (∀ i, Canon (o.dest i)) ∧ (∀ i, Canon (o.nonce i)))
    ∧ (∀ cid p, tx.kind = .register cid p → Specie.Block.ChainIdConversion.RegParamsCanon p)

/-- Every release's `nf` and `dest` words are canonical field elements. -/
def RelWireGate (rel : List Release) : Prop :=
  ∀ r ∈ rel, (∀ i, Canon (r.nf i)) ∧ (∀ i, Canon (r.dest i))

/-- Each decoded coinbase pair has a bounded amount and a canonical owner word. -/
def CbWireGate (cb : List (Int × Word)) : Prop :=
  ∀ p ∈ cb, (0 ≤ p.1 ∧ p.1 ≤ 4294967295) ∧ (∀ i, Canon (p.2 i))

/-- The body decode extended with the tx, release and coinbase wire gates. -/
noncomputable def decodeCheckedWire {Sig : Type}
    (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (rv : Nat) (words : List Word) :
    Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release) :=
  match base rv words with
  | some (cb, mat, txs, rel) =>
      if Specie.Machines.DecodeRefinement.BodyGate mat txs rel ∧ TxWireGate txs ∧ RelWireGate rel ∧ CbWireGate cb
      then some (cb, mat, txs, rel) else none
  | none => none

theorem gate_of_decodeCheckedWire {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat}
    {txs : List (Tx Sig)} {rel : List Release}
    (h : decodeCheckedWire base rv words = some (cb, mat, txs, rel)) :
    Specie.Machines.DecodeRefinement.BodyGate mat txs rel ∧ TxWireGate txs ∧ RelWireGate rel ∧ CbWireGate cb := by
  unfold decodeCheckedWire at h
  split at h
  · split at h
    · rename_i hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      subst h1; subst h2; subst h3; subst h4
      exact hr
    · simp at h
  · simp at h

/-- A successful wire-gated decode still satisfies the original body gate. -/
theorem bodyGate_of_decodeCheckedWire {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat}
    {txs : List (Tx Sig)} {rel : List Release}
    (h : decodeCheckedWire base rv words = some (cb, mat, txs, rel)) :
    Specie.Machines.DecodeRefinement.BodyGate mat txs rel := (gate_of_decodeCheckedWire h).1


variable {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}

/-- A successful decode yields the seed range bounds (fee, expiry, counts). -/
theorem seedRanges_of_decode {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat}
    {rel : List Release} {b : Body Sig}
    (h : decodeCheckedWire base rv words = some (cb, mat, b.txs, rel))
    (hc : Protocol.DomainCanon Q) :
    Specie.Block.DigestFoldConversion.SeedRanges Q b := by
  have hg := (gate_of_decodeCheckedWire h).2.1
  exact ⟨hc.netId, hc.forkId,
         fun k tx htx => (hg tx (List.mem_of_getElem? htx)).1,
         fun k tx htx => (hg tx (List.mem_of_getElem? htx)).2.1,
         fun k tx htx => (hg tx (List.mem_of_getElem? htx)).2.2.1,
         fun k tx htx => (hg tx (List.mem_of_getElem? htx)).2.2.2.1⟩

/-- A successful decode yields the lock opening's chain id, dest and nonce ranges. -/
theorem mintRanges_of_decode {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat}
    {rel : List Release} {b : Body Sig}
    (h : decodeCheckedWire base rv words = some (cb, mat, b.txs, rel)) :
    Specie.Block.PCollisionConversion.MintRanges b := by
  have hg := (gate_of_decodeCheckedWire h).2.1
  exact ⟨fun k tx htx a o mc hk =>
           ((hg tx (List.mem_of_getElem? htx)).2.2.2.2.1 a o mc hk).1,
         fun k tx htx a o mc hk =>
           ((hg tx (List.mem_of_getElem? htx)).2.2.2.2.1 a o mc hk).2.1,
         fun k tx htx a o mc hk =>
           ((hg tx (List.mem_of_getElem? htx)).2.2.2.2.1 a o mc hk).2.2⟩

/-- A successful decode makes every register tx's seven param words canonical. -/
theorem regParamsCanon_of_decode {rv : Nat} {words : List Word} {cb : List (Int × Word)}
    {mat : List Nat} {rel : List Release} {b : Body Sig}
    (h : decodeCheckedWire base rv words = some (cb, mat, b.txs, rel)) :
    ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ cid p, tx.kind = .register cid p →
      Specie.Block.ChainIdConversion.RegParamsCanon p := by
  intro k tx htx cid p hk
  exact ((gate_of_decodeCheckedWire h).2.1 tx (List.mem_of_getElem? htx)).2.2.2.2.2 cid p hk

/-- A successful decode yields range facts for the body's own releases. -/
theorem relRanges_of_decode {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat}
    {b : Body Sig}
    (h : decodeCheckedWire base rv words = some (cb, mat, b.txs, b.releases)) :
    Specie.Block.RegRelConversion.RelRanges b := by
  intro r hr
  exact ((gate_of_decodeCheckedWire h).2.2.1 r hr).1

/-- A successful decode makes every release's `dest` words canonical. -/
theorem relDest_of_decode {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat}
    {b : Body Sig}
    (h : decodeCheckedWire base rv words = some (cb, mat, b.txs, b.releases)) :
    ∀ r ∈ b.releases, ∀ i, Canon (r.dest i) := by
  intro r hr
  exact ((gate_of_decodeCheckedWire h).2.2.1 r hr).2


/-- States how the decoded coinbase pairs correspond to the body's coinbase coins. -/
structure CbDecoded (cb : List (Int × Word)) (b : Body Sig) : Prop where
  amount : ∀ (k : Nat) (c : Coin), b.coinbase[k]? = some c → ∃ ow, cb[k]? = some (c.amount, ow)
  owner : ∀ (k : Nat) (c : Coin), b.coinbase[k]? = some c → ∃ a, cb[k]? = some (a, c.owner)
  salt : ∀ (k : Nat) (c : Coin), b.coinbase[k]? = some c → ∀ i, Canon (c.salt i)

/-- A successful decode plus `CbDecoded` yields the coinbase range facts. -/
theorem cbRanges_of_decode {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat}
    {rel : List Release} {b : Body Sig}
    (h : decodeCheckedWire base rv words = some (cb, mat, b.txs, rel)) (D : CbDecoded cb b) :
    Specie.Block.CbConversion.CbRanges b := by
  have hg := (gate_of_decodeCheckedWire h).2.2.2
  refine ⟨?_, ?_, D.salt⟩
  · intro k c hc
    obtain ⟨ow, hk⟩ := D.amount k c hc
    exact (hg (c.amount, ow) (List.mem_of_getElem? hk)).1
  · intro k c hc
    obtain ⟨a, hk⟩ := D.owner k c hc
    exact (hg (a, c.owner) (List.mem_of_getElem? hk)).2


/-- The entering state and registry are the parent block's exiting ones. -/
structure ChainLink (stIn stOut : Nat → Word) (regIn regOut : Specie.Machines.BridgeModel.RegistryM) : Prop where
  state : stIn = stOut
  registry : regIn = regOut

/-- State canonicality carries along the chain by induction from genesis. -/
theorem stateCanon_of_chain {h segs : Nat} (C : Specie.Machines.LiftCore.CanonCells t)
    {stPrev stIn : Nat → Word} (hprev : Specie.Block.PathConversion.StateCanon stPrev)
    (hlink : stIn = Specie.Machines.StateSeq.stSeq t h stPrev segs) :
    Specie.Block.PathConversion.StateCanon stIn := by
  rw [hlink]
  exact Specie.Block.PathConversion.stateCanon_exiting C hprev

/-- The genesis (all-zero) state map is canonical. -/
theorem stateCanon_at_genesis : Specie.Block.PathConversion.StateCanon (fun _ => ZERO) :=
  Specie.Block.PathConversion.stateCanon_genesis

theorem registryCanon_at_genesis :
    Specie.Block.BridgeRegConversion.RegistryCanon Specie.Machines.BridgeModel.genesisReg :=
  Specie.Block.BridgeRegConversion.registryCanon_genesis


/-- No coinbase-related field-level collision event occurs. -/
structure NoCbFieldEvents (t : Trace) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop where
  pair : ¬ ∃ c0 c1 : Coin, b.coinbase = [c0, c1] ∧ t.pub_ 144 = 1
    ∧ CompressionCollisionAt (commit H c0) (commit H c1)
        (fun i : Fin 12 => t.pub_ (26 + i)) (fun i : Fin 12 => t.pub_ (132 + i))
  commit : Specie.Block.CbConversion.NoCbCommitFieldCollision t H h segs b
  hash : ¬ Specie.Block.CbConversion.CbFieldEvent t H b
  overflow : ¬ Specie.Block.CbConversion.CbOverflowFieldEvent t H b
  empty : ¬ (b.coinbase = [])

/-- The composition's ring assumptions follow from the decode gate and field-event exclusions. -/
theorem ringAssumptions_of_field_exclusions {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = PZ)
    (R : Specie.Block.CbConversion.CbRanges b) (hh : 2 ≤ h) (hTh : segs * h ≤ t.T)
    (hw26 : (fun i : Fin 12 => t.pub_ (26 + i))
      = PZ (PZ (word t 0 0) (word t 0 12)) (word t 1 12))
    (N : NoCbFieldEvents t H h segs b) :
    Specie.Machines.CoinbaseLink.RingAssumptions t PZ H h segs b where
  no_cb_pair_collision := by
    intro hc
    obtain ⟨c0, c1, hcb, h144, hcol⟩ := Specie.Block.CbConversion.cbPairCollision_field_events C rfl hP hc
    exact N.pair ⟨c0, c1, hcb, h144, hcol⟩
  no_cb_hash_event := fun hc => N.hash (Specie.Block.CbConversion.cbHashEvent_field_events C rfl hP R hc)
  no_cb_commit_collision :=
    Specie.Block.CbConversion.no_cb_commit_collision_of_cb_ranges C rfl hP R hh hTh N.commit
  no_cb_empty_event := fun hc => N.empty (Specie.Block.CbConversion.cbEmptyEvent_field_events rfl hw26 hc)
  no_cb_overflow_event := fun hc =>
    N.overflow (Specie.Block.CbConversion.cbOverflowEvent_field_events C rfl hP hc)

/-- The same ring assumptions, with coinbase ranges taken from a successful decode. -/
theorem ringAssumptions_of_decode {h segs : Nat} {b : Body Sig}
    {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat} {rel : List Release}
    (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = PZ)
    (hdec : decodeCheckedWire base rv words = some (cb, mat, b.txs, rel)) (D : CbDecoded cb b)
    (hh : 2 ≤ h) (hTh : segs * h ≤ t.T)
    (hw26 : (fun i : Fin 12 => t.pub_ (26 + i))
      = PZ (PZ (word t 0 0) (word t 0 12)) (word t 1 12))
    (N : NoCbFieldEvents t H h segs b) :
    Specie.Machines.CoinbaseLink.RingAssumptions t PZ H h segs b :=
  ringAssumptions_of_field_exclusions C hP (cbRanges_of_decode hdec D) hh hTh hw26 N


theorem contrapose {A B : Prop} (f : A → B) (hb : ¬ B) : ¬ A := fun ha => hb (f ha)

/-- A compression collision at a register segment's inner pair against the chain id. -/
def RegRightEvent (t : Trace) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ∃ (js k : Nat) (tx : Tx Sig) (cid : Word) (p : RegParams),
    (js + 1) * h ≤ segs * h ∧ b.txs[k]? = some tx ∧ tx.kind = .register cid p
    ∧ CompressionCollisionAt (word t (js * h) 0) (word t (js * h) 12) cid cid

theorem no_reg_right_of_no_event {Q : Params} {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = PZ)
    (R : Specie.Block.RegRelConversion.RegChainDerived Q H b) (N : ¬ RegRightEvent t H h segs b) :
    ¬ Specie.Machines.DigestStructural.RegRightCollision t PZ H h segs b :=
  contrapose (Specie.Block.RegRelConversion.regRightCollision_field_events C rfl hP R) N

/-- A release pair colliding with the trace's outer compression. -/
def RelPairEvent (t : Trace) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ∃ j : Nat, ∃ r ∈ b.releases, (j + 1) * h ≤ segs * h
    ∧ CompressionCollisionAt
        (PZ (PZ (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12))
        (word t (j * h + 1) 2216) (commit H (releaseCoin H r)) r.nf

theorem no_relpair_of_no_event {h segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = PZ)
    (R : Specie.Block.RegRelConversion.RelRanges b) (N : ¬ RelPairEvent t H h segs b) :
    ¬ Specie.Machines.StateSeq.RelPairCollision t PZ H h segs b :=
  contrapose (Specie.Block.RegRelConversion.relPairCollision_field_events C rfl hP R) N

/-- A Merkle path collision at a named level against the parent state map. -/
def RpPathEvent (t : Trace) (h segs : Nat) (st : Nat → Word) : Prop :=
  ∃ j, j < segs ∧ ∃ l, l < h - 2 ∧ CompressionCollisionAt
    (Specie.Machines.StateRail.orderL (Specie.Machines.StateRail.bits t j h l)
      (Specie.Machines.StateRail.pathRoot PZ (Specie.Machines.RprevRail.rpLeaf t j h) (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) l)
      (Specie.Machines.RprevRail.rpSibs t j h l))
    (Specie.Machines.StateRail.orderR (Specie.Machines.StateRail.bits t j h l)
      (Specie.Machines.StateRail.pathRoot PZ (Specie.Machines.RprevRail.rpLeaf t j h) (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) l)
      (Specie.Machines.RprevRail.rpSibs t j h l))
    (Specie.Machines.Merkle.sub PZ st l (0 + Specie.Machines.Merkle.hiIdx (Specie.Machines.StateRail.bits t j h) l (h - 2)))
    (Specie.Machines.Merkle.sub PZ st l (0 + Specie.Machines.Merkle.hiIdx (Specie.Machines.StateRail.bits t j h) l (h - 2) + 2 ^ l))

theorem no_path_collision_of_no_event {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    (M : AuthModP.ModPremises t segs h E PZ) (C : Specie.Machines.LiftCore.CanonCells t) (h3 : 3 ≤ h)
    {st : Nat → Word} (hst : Specie.Block.PathConversion.StateCanon st) (N : ¬ RpPathEvent t h segs st) :
    ¬ Specie.Machines.StateSeq.RpPathCollision t PZ h st segs :=
  contrapose (Specie.Block.PathConversion.rpPathCollision_field_events M C rfl h3 hst) N

/-- A collision in the tx message fold or in the expansion's low-16 projection. -/
def TxMessageEvent (t : Trace) (E : Word → Specie.Machines.MsgLane.Lanes) (Q : Params) (hgt : Int) (H : Prim)
    (h segs : Nat) (b : Body Sig) : Prop :=
  ∃ (k : Nat) (tx : Tx Sig) (sd : Word) (L : List Word), b.txs[k]? = some tx
    ∧ Specie.Machines.DigestLink.IsTraceDig t h segs sd L
    ∧ (Specie.Block.TxMessageConversion.LaneProjectionCollision E (dig Q hgt H tx) (L.foldl PZ sd)
       ∨ ∃ j x y, j < 16
           ∧ ((Specie.Machines.MsgConnection.txWords E (dig Q hgt H tx)).map Specie.Machines.MsgLane.single)[j]? = some x
           ∧ ((Specie.Machines.MsgConnection.txWords E (L.foldl PZ sd)).map Specie.Machines.MsgLane.single)[j]? = some y
           ∧ CompressionCollisionAt
               ((((Specie.Machines.MsgConnection.txWords E (dig Q hgt H tx)).map Specie.Machines.MsgLane.single).take j).foldl PZ ZERO) x
               ((((Specie.Machines.MsgConnection.txWords E (L.foldl PZ sd)).map Specie.Machines.MsgLane.single).take j).foldl PZ ZERO) y)

theorem no_txmessage_of_no_event {Q : Params} {E : Word → Specie.Machines.MsgLane.Lanes} {h segs : Nat} {b : Body Sig}
    (hgt : Int) (N : ¬ TxMessageEvent (hgt := hgt) t E Q H h segs b) :
    ¬ Specie.Machines.DigestLink.TxMessageCollision (hgt := hgt) E PZ Q H b t h segs :=
  contrapose (Specie.Block.TxMessageConversion.txMessageCollision_events hgt) N


/-- A compression collision between positions of two folded lists, or a prefix folding to the seed. -/
def FoldEvent (xs ys : List Word) : Prop :=
  (∃ kx ky x y, kx < xs.length ∧ ky < ys.length ∧ xs[kx]? = some x ∧ ys[ky]? = some y
      ∧ CompressionCollisionAt ((xs.take kx).foldl PZ ZERO) x ((ys.take ky).foldl PZ ZERO) y)
    ∨ (∃ k w, k < xs.length ∧ xs[k]? = some w ∧ ZeroPreimageAt ((xs.take k).foldl PZ ZERO) w)
    ∨ (∃ k w, k < ys.length ∧ ys[k]? = some w ∧ ZeroPreimageAt ((ys.take k).foldl PZ ZERO) w)

theorem no_lock_fold_of_no_event (C : Specie.Machines.LiftCore.CanonCells t)
    (N : ¬ FoldEvent (Specie.Machines.LockAuth.txList t (t.T - 1)) (Specie.Machines.LockAuth.lockList t (t.T - 1))) :
    ¬ Specie.Machines.LockAuth.FoldCollision t PZ :=
  contrapose (Specie.Block.FoldEvents.lockFold_field_events C rfl) N

theorem no_owner_fold_of_no_event (C : Specie.Machines.LiftCore.CanonCells t)
    (N : ¬ FoldEvent ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.ownerAt t))
            ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.rootAt t))) :
    ¬ Specie.Machines.SigState.OwnerFoldCollision t PZ :=
  contrapose (Specie.Block.FoldEvents.ownerFold_field_events C rfl) N

theorem no_msg_fold_of_no_event (C : Specie.Machines.LiftCore.CanonCells t)
    (N : ¬ FoldEvent ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.msgAt t))
            ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.msgOfGroup t))) :
    ¬ Specie.Machines.SigState.MsgFoldCollision t PZ (Specie.Machines.SigState.msgOfGroup t) :=
  contrapose (Specie.Block.FoldEvents.msgFold_field_events C rfl) N

/-- The signature fold is collision-free given no owner-fold and no message-fold event. -/
theorem no_sig_fold_of_no_events (C : Specie.Machines.LiftCore.CanonCells t)
    (N3 : ¬ FoldEvent ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.ownerAt t))
            ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.rootAt t)))
    (N4 : ¬ FoldEvent ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.msgAt t))
            ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.msgOfGroup t))) :
    ¬ Specie.Machines.SigState.SigFoldCollision t PZ (Specie.Machines.SigState.msgOfGroup t) := by
  intro hc
  rcases Specie.Block.ChainIdConversion.sigFoldCollision_covered hc with h | h
  · exact no_owner_fold_of_no_event C N3 h
  · exact no_msg_fold_of_no_event C N4 h

/-- A lock segment's inner pair colliding with the wire op's right operand, for a tx of this body. -/
def LockRightEvent (t : Trace) (hh segs : Nat) (b : Body Sig) : Prop :=
  ∃ (js k : Nat) (tx : Tx Sig) (a : Int) (o : MintOpening) (mc : Word),
    (js + 1) * hh ≤ segs * hh ∧ b.txs[k]? = some tx ∧ tx.kind = .lock a o mc
    ∧ CompressionCollisionAt (word t (js * hh) 0) (word t (js * hh) 12) (amountWord a) mc

theorem no_lock_right_of_no_event {Q : Params} {hh segs : Nat} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = PZ)
    (hamax : Q.A_MAX = 4294967295) (hfloor : Q.FLOOR = 21000)
    (hamt : ∀ (k : Nat) (tx : Tx Sig) (a : Int) (o : MintOpening) (mc : Word),
      b.txs[k]? = some tx → tx.kind = .lock a o mc → Q.FLOOR ≤ a ∧ a ≤ Q.A_MAX)
    (hmc : ∀ (k : Nat) (tx : Tx Sig) (a : Int) (o : MintOpening) (mc : Word),
      b.txs[k]? = some tx → tx.kind = .lock a o mc → mc = mintCommit Q H o)
    (N : ¬ LockRightEvent t hh segs b) :
    ¬ Specie.Machines.DigestStructural.LockRightCollision t PZ H hh segs b :=
  contrapose (Specie.Block.LockRightConversion.lockRight_compression_collision C hP rfl hamax hfloor hamt hmc) N


/-- A field-level collision in the digest fold, or one of two cross-seed landings. -/
def DigestFoldEvent (t : Trace) (Q : Params) (hgt : Int) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ∃ (k : Nat) (tx : Tx Sig) (sd : Word) (L : List Word), b.txs[k]? = some tx
    ∧ Specie.Machines.DigestLink.IsTraceDig t h segs sd L
    ∧ ((∃ kx ky x y, kx < (signedWords Q H tx).length ∧ ky < L.length
          ∧ (signedWords Q H tx)[kx]? = some x ∧ L[ky]? = some y
          ∧ CompressionCollisionAt (((signedWords Q H tx).take kx).foldl PZ (seed Q hgt tx)) x
              ((L.take ky).foldl PZ sd) y)
       ∨ Specie.Block.FoldPairTwo.ReachesSeed PZ (seed Q hgt tx) sd (signedWords Q H tx)
       ∨ Specie.Block.FoldPairTwo.ReachesSeed PZ sd (seed Q hgt tx) L)

theorem no_digest_fold_of_no_event {Q : Params} {h segs : Nat} {b : Body Sig}
    (hgt : Int) (C : Specie.Machines.LiftCore.CanonCells t) (hP : H.P = PZ) (hdom : Q.DOM_DIGEST = 1397773400)
    (R : Specie.Block.DigestFoldConversion.SeedRanges Q b)
    (T : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → Specie.Block.DigestFoldConversion.TailCanon Q H tx)
    (N : ¬ DigestFoldEvent (hgt := hgt) t Q H h segs b) :
    ¬ Specie.Machines.DigestLink.DigestFoldCollision (hgt := hgt) PZ Q H b t h segs :=
  contrapose (Specie.Block.DigestFoldConversion.digestFoldCollision_field_events_full C hP hdom R T hgt) N

/-- No op-list fold collision, given no fold event between the executed ops and the op table. -/
theorem no_op_fold_of_no_event {b : Body Sig} (hP : H.P = PZ)
    (N : ¬ FoldEvent (Specie.Machines.OpDigest.opList t PZ (t.T - 1)) (opTable H b)) :
    ¬ Specie.Protocol.ExecLink.OpFoldCollision t PZ H b :=
  contrapose (Specie.Block.FoldEvents.opFold_field_events rfl hP) N

/-- A Merkle path collision at a named level against the running state map. -/
def RunPathEvent (t : Trace) (h segs : Nat) (st : Nat → Word) : Prop :=
  ∃ j, j < segs ∧ ∃ l, l < h - 2 ∧ CompressionCollisionAt
    (Specie.Machines.StateRail.orderL (Specie.Machines.StateRail.bits t j h l)
      (Specie.Machines.StateRail.pathRoot PZ (Specie.Machines.StateRail.leafOld t j h) (Specie.Machines.StateRail.sibs t j h) (Specie.Machines.StateRail.bits t j h) l)
      (Specie.Machines.StateRail.sibs t j h l))
    (Specie.Machines.StateRail.orderR (Specie.Machines.StateRail.bits t j h l)
      (Specie.Machines.StateRail.pathRoot PZ (Specie.Machines.StateRail.leafOld t j h) (Specie.Machines.StateRail.sibs t j h) (Specie.Machines.StateRail.bits t j h) l)
      (Specie.Machines.StateRail.sibs t j h l))
    (Specie.Machines.Merkle.sub PZ (Specie.Machines.StateSeq.stSeq t h st j) l (0 + Specie.Machines.Merkle.hiIdx (Specie.Machines.StateRail.bits t j h) l (h - 2)))
    (Specie.Machines.Merkle.sub PZ (Specie.Machines.StateSeq.stSeq t h st j) l
      (0 + Specie.Machines.Merkle.hiIdx (Specie.Machines.StateRail.bits t j h) l (h - 2) + 2 ^ l))

theorem no_run_path_of_no_event {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    (M : AuthModP.ModPremises t segs h E PZ) (C : Specie.Machines.LiftCore.CanonCells t) (h3 : 3 ≤ h)
    {st : Nat → Word} (hst : Specie.Block.PathConversion.StateCanon st) (N : ¬ RunPathEvent t h segs st) :
    ¬ Specie.Machines.StateSeq.RunPathCollision t PZ h st segs :=
  contrapose (Specie.Block.PathConversion.runPathCollision_field_events M C rfl h3 hst) N


/-- The eleven collision-shaped premises of the composition, gathered in one place. -/
structure CollisionFields (t : Trace) (E : Word → Specie.Machines.MsgLane.Lanes) (Q : Params) (hgt : Int) (H : Prim)
    (h segs : Nat) (st : Nat → Word) (b : Body Sig) : Prop where
  no_txmessage_collision : ¬ Specie.Machines.DigestLink.TxMessageCollision (hgt := hgt) E PZ Q H b t h segs
  no_digest_fold_collision : ¬ Specie.Machines.DigestLink.DigestFoldCollision (hgt := hgt) PZ Q H b t h segs
  no_path_collision : ¬ Specie.Machines.StateSeq.RpPathCollision t PZ h st segs
  no_run_path_collision : ¬ Specie.Machines.StateSeq.RunPathCollision t PZ h st segs
  no_op_fold_collision : ¬ Specie.Protocol.ExecLink.OpFoldCollision t PZ H b
  no_lock_right_collision : ¬ Specie.Machines.DigestStructural.LockRightCollision t PZ H h segs b
  no_reg_right_collision : ¬ Specie.Machines.DigestStructural.RegRightCollision t PZ H h segs b
  no_relpair_collision : ¬ Specie.Machines.StateSeq.RelPairCollision t PZ H h segs b
  no_sig_fold_collision : ¬ Specie.Machines.SigState.SigFoldCollision t PZ (Specie.Machines.SigState.msgOfGroup t)
  no_lock_fold_collision : ¬ Specie.Machines.LockAuth.FoldCollision t PZ

/-- The field-event exclusions the eleven collision premises reduce to. -/
structure NoCollisionEvents (t : Trace) (E : Word → Specie.Machines.MsgLane.Lanes) (Q : Params) (hgt : Int) (H : Prim)
    (h segs : Nat) (st : Nat → Word) (b : Body Sig) : Prop where
  txmessage : ¬ TxMessageEvent (hgt := hgt) t E Q H h segs b
  digest_fold : ¬ DigestFoldEvent (hgt := hgt) t Q H h segs b
  rp_path : ¬ RpPathEvent t h segs st
  run_path : ¬ RunPathEvent t h segs st
  op_fold : ¬ FoldEvent (Specie.Machines.OpDigest.opList t PZ (t.T - 1)) (opTable H b)
  lock_right : ¬ LockRightEvent t h segs b
  reg_right : ¬ RegRightEvent t H h segs b
  relpair : ¬ RelPairEvent t H h segs b
  owner_fold : ¬ FoldEvent ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.ownerAt t))
    ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.rootAt t))
  msg_fold : ¬ FoldEvent ((Specie.Machines.SigState.delRows t (t.T - 1)).map (Specie.Machines.SigState.msgAt t))
    ((Specie.Machines.SigState.groupRows t t.T).map (Specie.Machines.SigState.msgOfGroup t))
  lock_fold : ¬ FoldEvent (Specie.Machines.LockAuth.txList t (t.T - 1)) (Specie.Machines.LockAuth.lockList t (t.T - 1))

/-- Every collision-shaped premise follows from the field-event negations and the suppliers above. -/
theorem collisionFields_of_no_events {Q : Params} {E : Word → Specie.Machines.MsgLane.Lanes} {h segs : Nat}
    {st : Nat → Word} {b : Body Sig}
    (hgt : Int) (M : AuthModP.ModPremises t segs h E PZ) (C : Specie.Machines.LiftCore.CanonCells t)
    (hP : H.P = PZ) (h3 : 3 ≤ h)
    (hdom : Q.DOM_DIGEST = 1397773400)
    (hamax : Q.A_MAX = 4294967295) (hfloor : Q.FLOOR = 21000)
    (hst : Specie.Block.PathConversion.StateCanon st)
    (SR : Specie.Block.DigestFoldConversion.SeedRanges Q b)
    (T : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → Specie.Block.DigestFoldConversion.TailCanon Q H tx)
    (RC : Specie.Block.RegRelConversion.RegChainDerived Q H b)
    (RL : Specie.Block.RegRelConversion.RelRanges b)
    (hamt : ∀ (k : Nat) (tx : Tx Sig) (a : Int) (o : MintOpening) (mc : Word),
      b.txs[k]? = some tx → tx.kind = .lock a o mc → Q.FLOOR ≤ a ∧ a ≤ Q.A_MAX)
    (hmc : ∀ (k : Nat) (tx : Tx Sig) (a : Int) (o : MintOpening) (mc : Word),
      b.txs[k]? = some tx → tx.kind = .lock a o mc → mc = mintCommit Q H o)
    (N : NoCollisionEvents (hgt := hgt) t E Q H h segs st b) :
    CollisionFields (hgt := hgt) t E Q H h segs st b where
  no_txmessage_collision := no_txmessage_of_no_event hgt N.txmessage
  no_digest_fold_collision := no_digest_fold_of_no_event hgt C hP hdom SR T N.digest_fold
  no_path_collision := no_path_collision_of_no_event M C h3 hst N.rp_path
  no_run_path_collision := no_run_path_of_no_event M C h3 hst N.run_path
  no_op_fold_collision := no_op_fold_of_no_event hP N.op_fold
  no_lock_right_collision := no_lock_right_of_no_event C hP hamax hfloor hamt hmc N.lock_right
  no_reg_right_collision := no_reg_right_of_no_event C hP RC N.reg_right
  no_relpair_collision := no_relpair_of_no_event C hP RL N.relpair
  no_sig_fold_collision := no_sig_fold_of_no_events C N.owner_fold N.msg_fold
  no_lock_fold_collision := no_lock_fold_of_no_event C N.lock_fold

end Specie.Block.CollisionIntegration
