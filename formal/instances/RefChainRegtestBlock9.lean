
import Specie.Machines.PowSpec
import Specie.Block.PowHeaderRel
import Specie.Protocol.ValidBlock
import Specie.Machines.CoinbaseLink
import Specie.Machines.Merkle
import Specie.Machines.FieldCollision
import Specie.Block.BodyWireDecode
import Specie.Block.CV2PayloadInst
import Specie.RefChainRegtestChain
import Mathlib.Tactic

/-!
Regtest fixture: the block at height 9, so the tip's entering state is derived, not asserted.

The tip fixture (RefChainRegtestTip) builds the state entering height 10 as one coin written
into an empty state. This file proves a second ValidBlock, at height 9, whose next_state is
exactly that state: the state entering 9 is empty, the block matures one coin out of the ring,
and the resulting state is that single write. Composed, the tip's inputs_exist rests on a
block transition, and matured_from_ring ties the coin to the ring's own pop.
The state is empty before height 9 because a coinbase enters the ring and reaches the state
only when its slot is popped, eight heights later; height 8 pops a never-filled slot.
Limits: the ring entering 9 is still compared with header 8 by an executed check, and genesis
is an anchor rather than a validated block. Names keep their 129/128 spelling as labels.
-/

set_option maxHeartbeats 2000000

namespace Specie.RefChainRegtestBlock9

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel
open Specie.PermEval Specie.DigEval Specie.BridgeEval Specie.PowEval
open Specie.RingModel (RingM leafOf ringRootM ringStepM ringPopM slotOf)


def h9 : Int := 9

abbrev hdr129 : Header := Specie.RefChainRegtestHistory.hdrOf 9
abbrev hdr128 : Header := Specie.RefChainRegtestHistory.hdrOf 8
abbrev raw129 : Specie.Machines.PowSpec.RawHeader := Specie.RefChainRegtestHistory.rawAt 9
abbrev raw128 : Specie.Machines.PowSpec.RawHeader := Specie.RefChainRegtestHistory.rawAt 8

def anc129 : List Header := Specie.RefChainRegtestHistory.descFrom Specie.RefChainRegtestHistory.hdrOf 8

/-- The model header at index 9 has height 9. -/
theorem height_129 : hdr129.height = h9 := rfl


/-- The hash chain from header 8 down to genesis is linked (ValidBlock.chain at height 9). -/
def chainProp129 : Prop := Chain Specie.Block.PowHeaderRel.headerIdOf anc129

theorem chain129_of_chainOkB (h : Specie.RefChainRegtestHistory.chainOkB = true) : chainProp129 := by
  refine Specie.RefChainRegtestHistory.chain_descFrom Specie.Block.PowHeaderRel.headerIdOf Specie.RefChainRegtestHistory.hdrOf 8
    (fun i hi => Specie.RefChainRegtestHistory.linked_of_linkOkB i ?_)
  unfold Specie.RefChainRegtestHistory.chainOkB at h
  have hlen : Specie.RefChainRegtestChain.chainLen = 11 := rfl
  exact (List.all_eq_true.mp h) i (List.mem_range.mpr (by omega))

/-- The supplied history is complete: its oldest header has height 0. -/
def coveredProp129 : Prop := (anc129.getLast?).map Header.height = some 0

theorem covered129_holds : coveredProp129 := rfl


def st129 : State := fun _ => ZERO

def st129LeafA : Nat → Array Specie.Poseidon2.K := fun k => toA12 (st129 k)

theorem st129LeafA_holds (k : Nat) : Holds (st129LeafA k) (st129 k) := holds_toA12 _

theorem st129_empty_off (k : Nat) (h : k ∉ ([] : List Nat)) : st129 k = ZERO := rfl

def st129RootA : Array Specie.Poseidon2.K := subS st129LeafA [] 30 0

theorem st129_root_holds :
    Holds st129RootA (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 st129) :=
  subS_holds st129LeafA_holds st129_empty_off 30 0

/-- ValidBlock.parent_state at height 9: the empty state's root matches header 8's field. -/
theorem p129_parent_state
    (hexec : powDigestBytesA st129RootA = raw128.stateRoot) :
    Specie.RefChainPrim.H.treeRoot st129 = hdr128.stateRoot := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 st129) = raw128.stateRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq st129_root_holds (Specie.RefChainRegtestTip.stateRoot_canon st129), hexec]
  show Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 st129
      = Specie.Block.PowHeaderRel.wordOfRoot raw128.stateRoot
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48
    (Specie.RefChainRegtestTip.stateRoot_canonical st129)]


theorem slotOf_129 : slotOf 3 h9 = 1 := by
  unfold slotOf h9
  decide

/-- The ring entering height 9, derived from the tip's ring with slot 1 restored. -/
def ring129 : RingM := fun k =>
  if k = 1 then [Specie.RefChainRegtestTip.tipInCommit] else Specie.RefChainRegtestTip.tipRing k

/-- Popping the ring at height 9 yields the commitment that the state receives. -/
theorem ring129_pop : ringPopM 3 ring129 h9 = [Specie.RefChainRegtestTip.tipInCommit] := by
  unfold ringPopM
  rw [slotOf_129]
  rfl

def ring129LeafA : Nat → Array Specie.Poseidon2.K := fun k =>
  Specie.RefChainRingTwin.leafArrOf (ring129 k)

theorem ring129LeafA_holds (k : Nat) :
    Holds (ring129LeafA k) (leafOf Specie.Poseidon2.PZ (ring129 k)) :=
  Specie.RefChainRingTwin.leafArrOf_holds _

theorem ring129_leaf_empty (k : Nat) (hk : k ∉ Specie.RefChainRegtestTip.tipOcc) :
    leafOf Specie.Poseidon2.PZ (ring129 k) = zlW 1 := by
  have hk128 : ¬ k < 8 := fun hlt => hk (List.mem_range.mpr hlt)
  have hne : k ≠ 1 := by omega
  simp only [ring129, hne, if_false]
  exact Specie.RefChainRegtestTip.tip_leaf_empty k hk

def ring129RootA : Array Specie.Poseidon2.K := Specie.RefChainRingTwin.subR ring129LeafA Specie.RefChainRegtestTip.tipOcc 3 0

theorem ring129_root_holds :
    Holds ring129RootA (ringRootM 3 Specie.Poseidon2.PZ ring129) :=
  Specie.RefChainRingTwin.subR_holds ring129LeafA_holds ring129_leaf_empty 3 0

/-- ValidBlock.parent_ring at height 9, against header 8's ring root. -/
theorem p129_parent_ring
    (hexec : powDigestBytesA ring129RootA = raw128.ringRoot) :
    ringRootM 3 Specie.Poseidon2.PZ ring129 = hdr128.ringRoot := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (ringRootM 3 Specie.Poseidon2.PZ ring129) = raw128.ringRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq ring129_root_holds
            (Specie.RefChainRegtestTip.ringRoot_canon_at 2 ring129), hexec]
  show _ = Specie.Block.PowHeaderRel.wordOfRoot raw128.ringRoot
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48
    (Specie.RefChainRegtestTip.ringRoot_canonical_at 2 ring129)]


def gpWords : List Word :=
  Specie.Block.BodyWireDecode.encodeBodyBytes
    (Specie.RefChainFields.bytesOf Specie.RefChainRegtestChain.grandparentBodyBytes)

def gpDecoded : Option (Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :=
  Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H gpWords

def gpBodyOf (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Body Specie.Protocol.SigVerifyInst.SigWitness :=
  Specie.RefChainRegtestTip.bodyOfDecodedMatured (h9 - 1) d [] gpWords

def body129 (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Body Specie.Protocol.SigVerifyInst.SigWitness :=
  Specie.RefChainRegtestTip.parentBodyOf d (ringPopM 3 ring129 h9)


def versionPropAt (hdr : Header) : Prop :=
  hdr.formatVersion = Specie.RefChainPrim.Qprod.FORMAT_VERSION
    ∧ hdr.rulesVersion ∈ Specie.RefChainPrim.Qprod.ACCEPTED_RULES

instance (hdr : Header) : Decidable (versionPropAt hdr) := by
  unfold versionPropAt; infer_instance

def difficultyPropAt (hdr par : Header) (older : List Header) : Prop :=
  (2 ≤ hdr.height → ∀ a ∈ older, a.height = 1 →
      hdr.nBits = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).asertNbits a.nTime
        par.nTime par.height)
    ∧ (hdr.height < 2 → hdr.nBits = Specie.RefChainPrim.Qprod.MAX_TARGET_NBITS)

instance (hdr par : Header) (older : List Header) : Decidable (difficultyPropAt hdr par older) := by
  unfold difficultyPropAt; infer_instance

def timePropAt (hdr : Header) (older : List Header) : Prop :=
  Specie.Protocol.median ((older.take 11).map Header.nTime) < hdr.nTime

instance (hdr : Header) (older : List Header) : Decidable (timePropAt hdr older) := by
  unfold timePropAt; infer_instance

def baseFeePropAt (hdr par : Header) (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  hdr.baseFee = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).baseFeeNext par.baseFee
    ((Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadLen pb.words)
    ((Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).blockLoad pb.coinbase.length
      (totalInputs pb) (totalOutputs pb) (countKind pb 2) (countKind pb 3) pb.releases.length)

instance (hdr par : Header) (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (baseFeePropAt hdr par pb) := by unfold baseFeePropAt; infer_instance

def cbAmountsPropAt (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ∀ c ∈ b.coinbase, 0 ≤ c.amount ∧ c.amount ≤ Specie.RefChainPrim.Qprod.A_MAX

def cbEmissionPropAt (hdr : Header) (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (b.coinbase.map (fun c => c.amount)).sum
    = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).emission hdr.height
      + (b.txs.map (fun tx =>
          (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).secFee hdr.height (sumIn tx))).sum
      + (b.releases.map (fun r => releaseFee Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) hdr.height r.gross)).sum

def sizePropAt (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadBytes b.words
    ≤ Specie.RefChainPrim.Qprod.MAX_PAYLOAD

def capacityPropAt (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ((Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).blockCapacityLoad b.coinbase.length
      (totalInputs b) (totalOutputs b) (countKind b 2) (countKind b 3)
      b.matured.length b.releases.length : Int)
    ≤ Specie.RefChainPrim.Qprod.MAX_BLOCK_LOAD

def noReusePropAt (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop := (consumedSlots b).Nodup
def noDoubleWritePropAt (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop := (writtenSlots b).Nodup

def insertsEmptyPropAt (st : State) (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ∀ k ∈ b.matured.map (·.2) ++ b.releases.map (·.slot),
    k < Specie.RefChainPrim.Qprod.CAPACITY ∧ st k = ZERO ∧ k ∉ consumedSlots b

instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (cbAmountsPropAt b) := by
  unfold cbAmountsPropAt; infer_instance
instance (hdr : Header) (b : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (cbEmissionPropAt hdr b) := by unfold cbEmissionPropAt; infer_instance
instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (sizePropAt b) := by
  unfold sizePropAt; infer_instance
instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (capacityPropAt b) := by
  unfold capacityPropAt; infer_instance
instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (noReusePropAt b) := by
  unfold noReusePropAt; infer_instance
instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (noDoubleWritePropAt b) := by
  unfold noDoubleWritePropAt; infer_instance
instance (st : State) (b : Body Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (insertsEmptyPropAt st b) := by unfold insertsEmptyPropAt; infer_instance


/-- Executable check that header i's proof of work meets its own target. -/
def powOkBAt (i : Nat) : Bool :=
  Specie.Machines.PowSpec.headerWFB (Specie.RefChainRegtestHistory.rawAt i)
  && Specie.Machines.PowSpec.rootsCanonicalB (Specie.RefChainRegtestHistory.rawAt i)
  && (match Specie.PowEval.powDigestA (Specie.RefChainRegtestHistory.rawAt i),
            Specie.Machines.PowSpec.targetOfNBits (Specie.RefChainRegtestHistory.rawAt i).nBits with
      | some a, some T =>
          decide (Specie.Machines.PowSpec.meetsTarget (Specie.Machines.PowSpec.leToNat
            (Specie.Machines.Blake3.blake3Chunk
              (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
                ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
                ++ Specie.Machines.PowSpec.serializePrefix (Specie.RefChainRegtestHistory.rawAt i)
                ++ Specie.PowEval.powDigestBytesA a))) T)
      | _, _ => false)

/-- ValidBlock.pow at any index, from the single executed Boolean. -/
theorem pow_of_powOkBAt (i : Nat) (h : powOkBAt i = true) :
    Specie.Block.PowHeaderRel.powValidOfModel (Specie.RefChainRegtestHistory.hdrOf i) := by
  unfold powOkBAt at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hw, hc⟩, hrest⟩ := h
  cases hA : Specie.PowEval.powDigestA (Specie.RefChainRegtestHistory.rawAt i) with
  | none => rw [hA] at hrest; exact absurd hrest (by simp)
  | some a =>
    cases hT : Specie.Machines.PowSpec.targetOfNBits (Specie.RefChainRegtestHistory.rawAt i).nBits with
    | none => rw [hA, hT] at hrest; exact absurd hrest (by simp)
    | some T =>
      rw [hA, hT] at hrest
      have hmeet := of_decide_eq_true hrest
      have W := Specie.Machines.PowSpec.headerWFB_iff.mp hw
      have C := Specie.Machines.PowSpec.rootsCanonicalB_iff.mp hc
      obtain ⟨d, hd⟩ := Specie.Machines.PowSpec.powDigest_isSome C
      show Specie.Block.PowHeaderRel.powValidOfModel
        (Specie.Block.PowHeaderRel.modelOfRaw (Specie.RefChainRegtestHistory.rawAt i) ((i : Nat) : Int))
      refine (Specie.Block.PowHeaderRel.powValidOfModel_modelOfRaw
          (Specie.RefChainRegtestHistory.rawAt i) W ((i : Nat) : Int)).mpr
        ⟨W, Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
            ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
            ++ Specie.Machines.PowSpec.serializePrefix (Specie.RefChainRegtestHistory.rawAt i)
            ++ Specie.Machines.PowSpec.powDigestBytes d, T, ?_, hT, ?_⟩
      · unfold Specie.Machines.PowSpec.powPreimage; rw [hd]; rfl
      · rw [Specie.PowEval.powDigestBytesA_eq_model _ hA hd] at hmeet
        show Specie.Machines.PowSpec.meetsTarget (Specie.Machines.PowSpec.leToNat (Specie.Machines.Blake3.blake3Chunk
          (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
            ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
            ++ Specie.Machines.PowSpec.serializePrefix (Specie.RefChainRegtestHistory.rawAt i)
            ++ Specie.Machines.PowSpec.powDigestBytes d))) T
        exact hmeet

def powTargetDiscriminatesAt (i : Nat) : Bool :=
  match Specie.Machines.PowSpec.targetOfNBits (Specie.RefChainRegtestHistory.rawAt i).nBits with
  | some T => !decide (Specie.Machines.PowSpec.meetsTarget
      (Specie.Machines.PowSpec.leToNat (Specie.Machines.Blake3.blake3Chunk (List.replicate 348 0))) T)
  | none => false


/-- The single coinbase coin of the height-9 block. -/
def cb129 (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Coin :=
  { amount := (d.coinbase.getD 0 (0, ZERO)).1,
    owner := (d.coinbase.getD 0 (0, ZERO)).2,
    salt := Specie.RefChainPrim.H.coinbaseSalt h9 0 }

theorem cbCommitA_holds_at (amount : Int) (owner : Word) (hgt : Int) :
    Holds (Specie.RefChainRegtestTip.cbCommitA amount owner hgt)
      (commit Specie.RefChainPrim.H ⟨amount, owner, Specie.RefChainPrim.H.coinbaseSalt hgt 0⟩) :=
  pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _))
    (Specie.RefChainRingTwin.saltA_holds hgt)

theorem cb129CommitA_holds (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Holds (Specie.RefChainRegtestTip.cbCommitA (cb129 d).amount (cb129 d).owner h9)
      (commit Specie.RefChainPrim.H (cb129 d)) :=
  cbCommitA_holds_at _ _ h9

theorem body129_coinbase_single (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1) : (body129 d).coinbase = [cb129 d] := by
  show (List.range d.coinbase.length).map _ = _
  rw [hone]
  rfl

def cbLeavesProp129 (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  powDigestBytesA (Specie.RefChainRegtestTip.cbCommitA (cb129 d).amount (cb129 d).owner h9)
    ≠ List.replicate 48 0

instance (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (cbLeavesProp129 d) := by unfold cbLeavesProp129; infer_instance

theorem p129_cb_leaves (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1) (h : cbLeavesProp129 d) :
    ∀ c ∈ (body129 d).coinbase, commit Specie.RefChainPrim.H c ≠ ZERO := by
  rw [body129_coinbase_single d hone]
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  intro hz
  apply h
  rw [powDigestBytesA_eq (cb129CommitA_holds d)
        (fun i => Specie.Machines.FieldCollision.pz_canon _ _ i), hz]
  decide

def ringPushMatchesProp (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ∀ j : Fin 12,
    ((Specie.RefChainRegtestTip.cbCommitA (cb129 d).amount (cb129 d).owner h9).getD j.val 0).val
      = ((Specie.RefChainRegtestTip.tipRing 1).getD 0 ZERO) j

instance (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (ringPushMatchesProp d) := by unfold ringPushMatchesProp; infer_instance

theorem cb129_commit_is_ring_slot (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (h : ringPushMatchesProp d) :
    commit Specie.RefChainPrim.H (cb129 d) = (Specie.RefChainRegtestTip.tipRing 1).getD 0 ZERO := by
  funext j
  rw [← h j]
  have hH := cb129CommitA_holds d j.val j.isLt
  rw [hH]
  simpa only [Specie.Poseidon2.ofWord, dif_pos j.isLt, Specie.Protocol.commit, Specie.RefChainPrim.same_hash]
    using (Specie.Poseidon2.val_of_canon (Specie.Machines.FieldCollision.pz_canon _ _ j)).symm

def ringSlotSingletonProp : Prop := (Specie.RefChainRegtestTip.tipRing 1).length = 1

instance : Decidable ringSlotSingletonProp := by unfold ringSlotSingletonProp; infer_instance

theorem singleton_of_length_one {α : Type} (l : List α) (dflt : α) (h : l.length = 1) :
    l = [l.getD 0 dflt] := by
  cases l with
  | nil => simp at h
  | cons x t =>
    cases t with
    | nil => rfl
    | cons y u => simp at h

theorem p129_ring (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1) (hm : ringPushMatchesProp d) (hs : ringSlotSingletonProp) :
    ringStepM 3 ring129 h9
      ((body129 d).coinbase.map (fun c => commit Specie.RefChainPrim.H c)) Specie.RefChainRegtestTip.tipRing := by
  have hsing : Specie.RefChainRegtestTip.tipRing 1 = [(Specie.RefChainRegtestTip.tipRing 1).getD 0 ZERO] :=
    singleton_of_length_one _ ZERO hs
  have hpush : (body129 d).coinbase.map (fun c => commit Specie.RefChainPrim.H c)
      = Specie.RefChainRegtestTip.tipRing 1 := by
    rw [body129_coinbase_single d hone, List.map_cons, List.map_nil,
        cb129_commit_is_ring_slot d hm, ← hsing]
  rw [hpush]
  show Specie.RefChainRegtestTip.tipRing
      = fun k => if k = slotOf 3 h9 then Specie.RefChainRegtestTip.tipRing 1 else ring129 k
  funext k
  rw [slotOf_129]
  by_cases hk : k = 1
  · subst hk; simp
  · simp [ring129, hk]

theorem p129_ring_root
    (hexec : powDigestBytesA Specie.RefChainRegtestTip.tipRingRootA = Specie.RefChainRegtestTip.parentRaw.ringRoot) :
    hdr129.ringRoot = ringRootM 3 Specie.Poseidon2.PZ Specie.RefChainRegtestTip.tipRing :=
  Specie.RefChainRegtestTip.tip_parent_ring hexec


theorem p129_matured_from_ring (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hlen : d.maturedSlots.length = (ringPopM 3 ring129 h9).length) :
    (body129 d).matured.map (·.1) = ringPopM 3 ring129 h9 := by
  simp only [body129, Specie.RefChainRegtestTip.parentBodyOf, Specie.RefChainRegtestTip.bodyOfDecodedMatured, List.map_map]
  rw [hlen]
  exact Specie.RefChainRegtestTip.map_range_getD _ ZERO


def maturedIsTipProp (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (body129 d).matured = [(Specie.RefChainRegtestTip.tipInCommit, Specie.RefChainRegtestTip.tipInSlot)]

instance (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (maturedIsTipProp d) := by unfold maturedIsTipProp; infer_instance

theorem p129_next_state (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (htx : d.txs = []) (hrel : d.releases = []) (hmat : maturedIsTipProp d) :
    Specie.RefChainRegtestTip.tipState
      = ((body129 d).releases.foldl
          (fun s r => State.write s r.slot
            (commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
              (releaseCoin (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) r)))
          ((body129 d).matured.foldl (fun s m => State.write s m.2 m.1)
            (runState (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) st129
              (body129 d).txs (body129 d).txs.length))) := by
  have htx' : (body129 d).txs = [] := by show d.txs = []; exact htx
  have hrel' : (body129 d).releases = [] := by show d.releases = []; exact hrel
  unfold maturedIsTipProp at hmat
  rw [htx', hrel', hmat]
  rfl

theorem p129_state_root
    (hexec : powDigestBytesA Specie.RefChainRegtestTip.tipStateRootA = Specie.RefChainRegtestTip.parentRaw.stateRoot) :
    hdr129.stateRoot = Specie.RefChainPrim.H.treeRoot Specie.RefChainRegtestTip.tipState :=
  (Specie.RefChainRegtestTip.tip_parent_state hexec).symm


def exec129A (slot : Nat) (mcA : Array Specie.Poseidon2.K) : Array Specie.Poseidon2.K :=
  pzA (toA12 ZERO) (Specie.RefChainRegtestTip.opLeafA 2 0 slot mcA)

def exec129Of (slot : Nat) (mc : Word) : Word :=
  Specie.RefChainPrim.H.P ZERO (opLeaf Specie.RefChainPrim.H 2 0 slot mc)

theorem exec129A_holds (slot : Nat) {mcA : Array Specie.Poseidon2.K} {mc : Word}
    (hm : Holds mcA mc) : Holds (exec129A slot mcA) (exec129Of slot mc) :=
  pzA_holds (holds_toA12 _) (Specie.RefChainRegtestTip.opLeafA_holds 2 0 slot hm)

theorem p129_opTable_fold (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (htx : d.txs = []) (hrel : d.releases = []) (hmat : maturedIsTipProp d) :
    (opTable Specie.RefChainPrim.H (body129 d)).foldl Specie.RefChainPrim.H.P ZERO
      = exec129Of Specie.RefChainRegtestTip.tipInSlot Specie.RefChainRegtestTip.tipInCommit := by
  have htx' : (body129 d).txs = [] := by show d.txs = []; exact htx
  have hrel' : (body129 d).releases = [] := by show d.releases = []; exact hrel
  unfold maturedIsTipProp at hmat
  have hops : opTable Specie.RefChainPrim.H (body129 d)
      = [opLeaf Specie.RefChainPrim.H 2 0 Specie.RefChainRegtestTip.tipInSlot Specie.RefChainRegtestTip.tipInCommit] := by
    unfold opTable
    rw [htx', hrel', hmat]
    rfl
  rw [hops]
  rfl

theorem exec129Of_canonical (slot : Nat) (mc : Word) :
    Specie.Block.PowHeaderRel.RootCanonical (exec129Of slot mc) := by
  refine Specie.Block.PowHeaderRel.rootCanonical_of_lt_order (fun i => ?_)
  obtain ⟨h0, h1⟩ := Specie.Machines.FieldCollision.pz_canon _ _ i
  refine ⟨h0, ?_⟩
  have hord : ((Specie.Machines.PowSpec.ORDER : Nat) : Int) = 2130706433 := by
    unfold Specie.Machines.PowSpec.ORDER; norm_num
  rw [hord]; exact h1

theorem p129_execution_root (slot : Nat) {mcA : Array Specie.Poseidon2.K} {mc : Word}
    (hm : Holds mcA mc)
    (hexec : powDigestBytesA (exec129A slot mcA) = raw129.executionRoot) :
    hdr129.executionRoot = exec129Of slot mc := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48 (exec129Of slot mc) = raw129.executionRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq (exec129A_holds slot hm)
            (fun i => Specie.Machines.FieldCollision.pz_canon _ _ i), hexec]
  show Specie.Block.PowHeaderRel.wordOfRoot raw129.executionRoot = _
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48 (exec129Of_canonical slot mc)]


theorem p129_bridge (Q : Params) :
    Specie.Machines.BridgeModel.BridgeStepM Q Specie.RefChainPrim.H Specie.Machines.BridgeModel.genesisBridge
      ([] : List (Tx Specie.RefChainPrim.Sg)) ([] : List Release) Specie.Machines.BridgeModel.genesisBridge :=
  Specie.RefChainRingTwin.genesis_bridgeStep_is_the_identity Q

theorem bridgeRoot_at (Q : Params) (i : Nat)
    (hexec : powDigestBytesA (bridgeRootA Q
               (registryRootS Q [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
               (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
             = (Specie.RefChainRegtestHistory.rawAt i).bridgeRoot) :
    (Specie.RefChainRegtestHistory.hdrOf i).bridgeRoot
      = Specie.Machines.BridgeModel.bridgeRootM Q Specie.RefChainPrim.H Specie.Machines.BridgeModel.genesisBridge := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (Specie.Machines.BridgeModel.bridgeRootM Q Specie.RefChainPrim.H Specie.Machines.BridgeModel.genesisBridge)
      = (Specie.RefChainRegtestHistory.rawAt i).bridgeRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq (Specie.RefChainRingTwin.genesisBridgeA_holds Q)
            (Specie.RefChainRingTwin.bridgeRoot_canon Q _), hexec]
  show Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainRegtestHistory.rawAt i).bridgeRoot = _
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48
    (Specie.RefChainRingTwin.bridgeRoot_canonical Q _)]

theorem p129_parent_bridge (Q : Params)
    (hsame : raw128.bridgeRoot = raw129.bridgeRoot)
    (hexec : powDigestBytesA (bridgeRootA Q
               (registryRootS Q [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
               (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
             = raw129.bridgeRoot) :
    Specie.Machines.BridgeModel.bridgeRootM Q Specie.RefChainPrim.H Specie.Machines.BridgeModel.genesisBridge
      = hdr128.bridgeRoot := by
  show _ = Specie.Block.PowHeaderRel.wordOfRoot raw128.bridgeRoot
  rw [hsame, ← bridgeRoot_at Q 9 hexec]
  rfl


theorem p129_tx_fields_vacuous (Q : Params)
    (SigVerify : Word → Word → Specie.Protocol.SigVerifyInst.SigWitness → Prop)
    (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (htx : d.txs = []) :
    (∀ k : Nat, ∀ t ∈ (body129 d).txs[k]?,
      ValidTx Q (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) SigVerify hdr129.height hdr129.baseFee st129
        (runState (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) st129
          (body129 d).txs k) t) := by
  have htx' : (body129 d).txs = [] := by show d.txs = []; exact htx
  intro k t ht
  rw [htx'] at ht
  simp at ht

theorem p129_release_fields_vacuous (Q : Params) (B : Specie.Machines.BridgeModel.BridgeM)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (hrel : d.releases = []) :
    (∀ r ∈ (body129 d).releases, ReleaseAccepted B r)
    ∧ ((body129 d).releases ≠ [] → Q.AGG_LAG < hdr129.height)
    ∧ (∀ r ∈ (body129 d).releases, 0 ≤ r.gross ∧ r.gross ≤ Q.A_MAX ∧ r.gross ≤ Q.MAX_RELEASE_AMOUNT ∧ r.net = r.gross - releaseFee Q (Specie.RefChainTxParse.Htx Q) hdr129.height r.gross ∧ Q.FLOOR ≤ r.net) := by
  have hrel' : (body129 d).releases = [] := by show d.releases = []; exact hrel
  refine ⟨?_, ?_, ?_⟩
  · intro r hr; rw [hrel'] at hr; simp at hr
  · intro h; rw [hrel'] at h; exact absurd rfl h
  · intro r hr; rw [hrel'] at hr; simp at hr


theorem p129_payload (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hexec : Specie.Block.PowHeaderRel.digestWord Specie.RefChainRegtestTip.parentRaw.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot Specie.RefChainRegtestTip.parentWords) :
    hdr129.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (body129 d).words :=
  Specie.RefChainRegtestTip.tip_parent_body d (ringPopM 3 ring129 h9) hexec

theorem p129_parses (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : Specie.RefChainRegtestTip.parentDecoded = some d) :
    Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H hdr129.rulesVersion
        (body129 d).words
      = some ((body129 d).coinbase.map (fun c => (c.amount, c.owner)),
              (body129 d).matured.map (·.2), (body129 d).txs, (body129 d).releases) :=
  Specie.RefChainRegtestTip.tip_parent_parses d (ringPopM 3 ring129 h9) hd


theorem p129_parent_body (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hexec : Specie.Block.PowHeaderRel.digestWord raw128.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot gpWords) :
    hdr128.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (gpBodyOf d).words := by
  show Specie.Block.PowHeaderRel.digestWord raw128.payloadRoot = _
  simpa [gpBodyOf, Specie.RefChainRegtestTip.bodyOfDecodedMatured] using hexec

theorem p129_parent_parses (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : gpDecoded = some d) :
    Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H hdr128.rulesVersion
        (gpBodyOf d).words
      = some ((gpBodyOf d).coinbase.map (fun c => (c.amount, c.owner)),
              (gpBodyOf d).matured.map (·.2), (gpBodyOf d).txs, (gpBodyOf d).releases) := by
  have hw : (gpBodyOf d).words = gpWords := rfl
  rw [hw]
  unfold Specie.RefChainTxParse.decodeCTx
  rw [show Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H gpWords
        = some d from hd]
  simp only [Option.map_some, Specie.CV2.Decoded.projected, gpBodyOf,
             Specie.RefChainRegtestTip.bodyOfDecodedMatured, List.map_map]
  refine congrArg some (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))
  · exact (Specie.RefChainRegtestTip.map_range_getD d.coinbase (0, ZERO)).symm
  · exact (Specie.RefChainRegtestTip.map_range_getD d.maturedSlots 0).symm


theorem tip_entering_state_is_derived (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (htx : d.txs = []) (hrel : d.releases = []) (hmat : maturedIsTipProp d)
    (hlen : d.maturedSlots.length = (ringPopM 3 ring129 h9).length) :
    Specie.RefChainRegtestTip.tipState
      = ((body129 d).releases.foldl
          (fun s r => State.write s r.slot
            (commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
              (releaseCoin (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) r)))
          ((body129 d).matured.foldl (fun s m => State.write s m.2 m.1)
            (runState (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) st129
              (body129 d).txs (body129 d).txs.length)))
    ∧ (body129 d).matured.map (·.1) = ringPopM 3 ring129 h9
    ∧ ringPopM 3 ring129 h9 = [Specie.RefChainRegtestTip.tipInCommit] :=
  ⟨p129_next_state d htx hrel hmat, p129_matured_from_ring d hlen, ring129_pop⟩


theorem p129_prev (h : Specie.RefChainRegtestHistory.linkOkB 8 = true) :
    hdr129.prevId = Specie.Block.PowHeaderRel.headerIdOf hdr128 :=
  (Specie.RefChainRegtestHistory.linked_of_linkOkB 8 h).1

theorem p129_cb_count (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (h1 : 1 ≤ d.coinbase.length) (h2 : d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB) :
    1 ≤ (body129 d).coinbase.length
      ∧ (body129 d).coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB := by
  simpa [body129, Specie.RefChainRegtestTip.parentBodyOf, Specie.RefChainRegtestTip.bodyOfDecodedMatured]
    using And.intro h1 h2

theorem height129_eq : hdr129.height = Specie.RefChainRegtestTip.tipHeightI - 1 := by decide

theorem p129_cb_salt (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    ∀ k, ∀ c ∈ (body129 d).coinbase[k]?,
      c.salt = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).coinbaseSalt hdr129.height k := by
  intro k c hc
  have hk : k < d.coinbase.length := by
    by_contra hno
    have hnone : (List.range d.coinbase.length)[k]? = none := by
      rw [List.getElem?_eq_none_iff, List.length_range]
      exact Nat.not_lt.mp hno
    simp [body129, Specie.RefChainRegtestTip.parentBodyOf, Specie.RefChainRegtestTip.bodyOfDecodedMatured,
          List.getElem?_map, hnone] at hc
  have hval : (body129 d).coinbase[k]? = some
      { amount := (d.coinbase.getD k (0, ZERO)).1,
        owner := (d.coinbase.getD k (0, ZERO)).2,
        salt := Specie.RefChainPrim.H.coinbaseSalt (Specie.RefChainRegtestTip.tipHeightI - 1) k } := by
    simp [body129, Specie.RefChainRegtestTip.parentBodyOf, Specie.RefChainRegtestTip.bodyOfDecodedMatured,
          List.getElem?_map, List.getElem?_range, hk]
  rw [hval, Option.mem_def, Option.some.injEq] at hc
  subst hc
  show Specie.RefChainPrim.H.coinbaseSalt (Specie.RefChainRegtestTip.tipHeightI - 1) k = _
  rw [Specie.RefChainTxParse.Htx_salt, height129_eq]

end Specie.RefChainRegtestBlock9
