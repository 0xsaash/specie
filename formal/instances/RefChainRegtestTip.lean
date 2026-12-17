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
Regtest fixture: the ring and state entering the tip (height 10), and the tip's block fields.

Discharges ValidBlock.parent_ring and parent_state at the tip, plus the header-only and
body-level fields of the tip block. The ring is fully occupied (a whole ring cycle has completed)
and the state holds the one coin matured at height 9. The existing Merkle evaluators are
general in occupancy and depth, so no new evaluator is needed. A single-commitment slot's leaf
is the commitment itself. Byte comparisons against header fields are executed; the inversions
to model words and the field-canonicality facts are proved. Names keep their mainnet-era
height spelling (129/130) as labels for the regtest heights 9 and 10.
-/

set_option maxRecDepth 4000000
set_option linter.unusedVariables false

namespace Specie.RefChainRegtestTip

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel
open Specie.PermEval Specie.DigEval Specie.BridgeEval Specie.PowEval
open Specie.RingModel (RingM leafOf ringRootM ringStepM slotOf)

/-! ### the ring entering the tip, from the fixture -/

def wOf (l : List Nat) : Word := fun i => (l.getD i.val 0 : Int)

/-- Slot k's commitment list at the tip: one coinbase commitment per ring slot. -/
def tipRing : RingM := fun k =>
  (Specie.RefChainRegtestChain.ringSlots.getD k []).map wOf

/-- Occupied ring slots at the tip: every slot after a full cycle. -/
def tipOcc : List Nat := List.range 8

theorem tip_leaf_empty (k : Nat) (h : k ∉ tipOcc) :
    leafOf Specie.Poseidon2.PZ (tipRing k) = zlW 1 := by
  have hk : ¬ k < 8 := by
    intro hlt; exact h (List.mem_range.mpr hlt)
  have hlen : Specie.RefChainRegtestChain.ringSlots.length = 8 := by rfl
  have hnone : Specie.RefChainRegtestChain.ringSlots[k]? = none :=
    List.getElem?_eq_none (by omega)
  simp [tipRing, hnone, leafOf, zlW]


def tipLeafA : Nat → Array Specie.Poseidon2.K := fun k =>
  Specie.RefChainRingTwin.leafArrOf (tipRing k)

theorem tipLeafA_holds (k : Nat) :
    Holds (tipLeafA k)
      (leafOf Specie.Poseidon2.PZ (tipRing k)) :=
  Specie.RefChainRingTwin.leafArrOf_holds _

def tipRingRootA : Array Specie.Poseidon2.K :=
  Specie.RefChainRingTwin.subR tipLeafA tipOcc 3 0


/-- The slot the allocator gave the maturing coin, taken from exported data. -/
def tipInSlot : Nat := Specie.RefChainRegtestChain.inSlot

/-- The commitment the state holds at the matured slot. -/
def tipInCommit : Word :=
  wOf ((Specie.RefChainRegtestChain.stateEntering.getD 0 (0, [])).2)

/-- The state entering the tip: ZERO everywhere except the one matured slot. -/
def tipState : State := State.write (fun _ => ZERO) tipInSlot tipInCommit

def tipStateLeafA : Nat → Array Specie.Poseidon2.K := fun k =>
  toA12 (tipState k)

theorem tipStateLeafA_holds (k : Nat) :
    Holds (tipStateLeafA k) (tipState k) :=
  holds_toA12 _

def tipStateRootA : Array Specie.Poseidon2.K :=
  subS tipStateLeafA [tipInSlot] 30 0

theorem tip_state_empty_off_slot (k : Nat) (h : k ∉ [tipInSlot]) : tipState k = ZERO := by
  have : k ≠ tipInSlot := by simpa using h
  simp [tipState, State.write, this]

/-! ### THE TWO BODIES THAT ARE READ

`ValidBlock` reads the PARENT's body (through `parent_body` and `parent_parses`) and the block's own
(`parses`, `payload`). No other ancestor's body is read by anything, so the fixture carries only these two.

Only BYTES are exported: `Specie.Block.BodyWireDecode.encodeBodyBytes` is the corpus's own bytes-to-words function, so
the words are derived here rather than transcribed, and `H.payloadRoot` re-decodes them.

**`bodyOfDecoded` CANNOT BUILD THE TIP'S BODY, and the reason is the point of the whole fixture.** It sets
`matured := []`, which was right for every body in the two-block chain because none of them matured
anything. The wire carries matured SLOTS only; the COMMITMENTS are materialized from the parent ring, which
is exactly what `Specie.Protocol.ValidBlock.matured_from_ring` says. So the tip's body pairs the ring's popped list with
the decoded slots, and that pairing is the first time this fixture's ring and body have to agree. -/

def tipWords : List Word :=
  Specie.Block.BodyWireDecode.encodeBodyBytes
    (Specie.RefChainFields.bytesOf Specie.RefChainRegtestChain.tipBodyBytes)

def parentWords : List Word :=
  Specie.Block.BodyWireDecode.encodeBodyBytes
    (Specie.RefChainFields.bytesOf Specie.RefChainRegtestChain.parentBodyBytes)

def tipHeightI : Int := Specie.RefChainRegtestChain.tipHeight

def bodyOfDecodedMatured (height : Int) (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (popped : List Word) (ws : List Word) : Body Specie.Protocol.SigVerifyInst.SigWitness :=
  { coinbase := (List.range d.coinbase.length).map (fun k =>
      { amount := (d.coinbase.getD k (0, ZERO)).1,
        owner := (d.coinbase.getD k (0, ZERO)).2,
        salt := Specie.RefChainPrim.H.coinbaseSalt height k }),
    txs := d.txs, releases := d.releases,
    matured := (List.range d.maturedSlots.length).map
      (fun k => (popped.getD k ZERO, d.maturedSlots.getD k 0)),
    words := ws }

/-! ### `parent_ring` AND `parent_state` AT THE TIP

Both are transcriptions of `RefChainRingTwin`'s block-2 route, which is possible because every lemma it uses is
general in the ring: `ringRoot_canon`, `ringRoot_canonical` and `wordOfRoot_rootBytes48` all quantify over
`r : RingM` or over an arbitrary canonical `Word`. What changes at the tip is only the ARGUMENT — a ring
with all 128 slots occupied instead of one, and a state with a leaf in it instead of none. -/

/-- The dense ring's array-side root holds the model's ring root. -/
theorem tipRing_root_holds :
    Holds tipRingRootA
      (ringRootM 3 Specie.Poseidon2.PZ tipRing) :=
  Specie.RefChainRingTwin.subR_holds tipLeafA_holds tip_leaf_empty 3 0

/-- The occupied state's array-side root holds the model's state root. -/
theorem tipState_root_holds :
    Holds tipStateRootA (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 tipState) :=
  subS_holds tipStateLeafA_holds tip_state_empty_off_slot 30 0


theorem root_is_a_compression_at (st : Nat → Word) (D base : Nat) :
    ∃ a b, Specie.Machines.Merkle.sub Specie.Poseidon2.PZ st (D + 1) base = Specie.Poseidon2.PZ a b :=
  ⟨_, _, rfl⟩

/-- Every limb of a ring root at any positive depth is field-canonical. -/
theorem ringRoot_canon_at (d : Nat) (r : RingM) (i : Fin 12) :
    Specie.Machines.FieldCollision.Canon (ringRootM (d + 1) Specie.Poseidon2.PZ r i) := by
  obtain ⟨a, b, hab⟩ := root_is_a_compression_at (fun k => leafOf Specie.Poseidon2.PZ (r k)) d 0
  have hr : ringRootM (d + 1) Specie.Poseidon2.PZ r i = Specie.Poseidon2.PZ a b i := by
    show Specie.Machines.Merkle.sub Specie.Poseidon2.PZ (fun k => leafOf Specie.Poseidon2.PZ (r k)) (d + 1) 0 i = _
    rw [hab]
  rw [hr]
  exact Specie.Machines.FieldCollision.pz_canon a b i

theorem ringRoot_canonical_at (d : Nat) (r : RingM) :
    Specie.Block.PowHeaderRel.RootCanonical (ringRootM (d + 1) Specie.Poseidon2.PZ r) := by
  refine Specie.Block.PowHeaderRel.rootCanonical_of_lt_order (fun i => ?_)
  obtain ⟨h0, h1⟩ := ringRoot_canon_at d r i
  refine ⟨h0, ?_⟩
  have hord : ((Specie.Machines.PowSpec.ORDER : Nat) : Int) = 2130706433 := by
    unfold Specie.Machines.PowSpec.ORDER; norm_num
  rw [hord]
  exact h1

abbrev parentRaw : Specie.Machines.PowSpec.RawHeader := Specie.RefChainRegtestHistory.rawAt 9

/-- ValidBlock.parent_ring at the tip, given the executed comparison with header 9. -/
theorem tip_parent_ring
    (hexec : powDigestBytesA tipRingRootA = parentRaw.ringRoot) :
    (Specie.RefChainRegtestHistory.hdrOf 9).ringRoot
      = ringRootM 3 Specie.Poseidon2.PZ tipRing := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (ringRootM 3 Specie.Poseidon2.PZ tipRing) = parentRaw.ringRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq tipRing_root_holds (ringRoot_canon_at 2 tipRing), hexec]
  show Specie.Block.PowHeaderRel.wordOfRoot parentRaw.ringRoot = _
  rw [← hb]
  exact Specie.RefChainRingTwin.wordOfRoot_rootBytes48 (ringRoot_canonical_at 2 tipRing)


/-- Every limb of a depth-30 state root is field-canonical. -/
theorem stateRoot_canon (st : State) (i : Fin 12) :
    Specie.Machines.FieldCollision.Canon (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 st i) := by
  obtain ⟨a, b, hab⟩ := root_is_a_compression_at st 29 0
  have hr : Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 st i = Specie.Poseidon2.PZ a b i := by
    simp only [Specie.Machines.Merkle.merkle, hab]
  rw [hr]
  exact Specie.Machines.FieldCollision.pz_canon a b i

theorem stateRoot_canonical (st : State) :
    Specie.Block.PowHeaderRel.RootCanonical (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 st) := by
  refine Specie.Block.PowHeaderRel.rootCanonical_of_lt_order (fun i => ?_)
  obtain ⟨h0, h1⟩ := stateRoot_canon st i
  refine ⟨h0, ?_⟩
  have hord : ((Specie.Machines.PowSpec.ORDER : Nat) : Int) = 2130706433 := by
    unfold Specie.Machines.PowSpec.ORDER; norm_num
  rw [hord]
  exact h1

/-- ValidBlock.parent_state at the tip, given the executed comparison with header 9. -/
theorem tip_parent_state
    (hexec : powDigestBytesA tipStateRootA = parentRaw.stateRoot) :
    Specie.RefChainPrim.H.treeRoot tipState = (Specie.RefChainRegtestHistory.hdrOf 9).stateRoot := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 tipState) = parentRaw.stateRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq tipState_root_holds (stateRoot_canon tipState), hexec]
  show Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 tipState
      = Specie.Block.PowHeaderRel.wordOfRoot parentRaw.stateRoot
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48 (stateRoot_canonical tipState)]

/-! ### THE FIELDS THAT DO NOT READ THE TIP'S BODY

Ten of the thirty-eight read only the ancestors, the parent's body, or the tip's HEADER. They are
available now; the other twenty-three read the tip's decoded body and wait on a transaction wire parser,
which the model does not have — `RefChainPrim.midDecNoTx` returns `none` unless the transaction count is zero.

Stated against the fixture's own headers, so each is a computation rather than an assumption. -/

abbrev tipHdr : Header := Specie.RefChainRegtestHistory.hdrOf 10
abbrev parentHdr : Header := Specie.RefChainRegtestHistory.hdrOf 9

/-- ValidBlock.height at the tip: the index is the height, so this is a cast identity. -/
theorem tip_height : tipHdr.height = parentHdr.height + 1 := by
  show ((10 : Nat) : Int) = ((9 : Nat) : Int) + 1
  norm_num

def timeProp : Prop :=
  Specie.Protocol.median (((parentHdr :: Specie.RefChainRegtestHistory.ancestors.tail).take 11).map Header.nTime)
    < tipHdr.nTime

instance : Decidable timeProp := by unfold timeProp; infer_instance

def bridgeRootSameProp : Prop := tipHdr.bridgeRoot = parentHdr.bridgeRoot

instance : Decidable bridgeRootSameProp := by unfold bridgeRootSameProp; infer_instance


theorem map_range_getD {α : Type} (l : List α) (dflt : α) :
    (List.range l.length).map (fun k => l.getD k dflt) = l := by
  refine List.ext_getElem (by simp) (fun n h1 h2 => ?_)
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

def tipDecoded : Option (Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :=
  Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H tipWords

def tipBodyOf (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Body Specie.Protocol.SigVerifyInst.SigWitness :=
  bodyOfDecodedMatured tipHeightI d
    (Specie.RingModel.ringPopM 3 tipRing tipHeightI) tipWords

theorem tip_payload (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hexec : Specie.Block.PowHeaderRel.digestWord (Specie.RefChainRegtestHistory.rawAt 10).payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot tipWords) :
    tipHdr.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (tipBodyOf d).words := by
  show Specie.Block.PowHeaderRel.digestWord (Specie.RefChainRegtestHistory.rawAt 10).payloadRoot = _
  simpa [tipBodyOf, bodyOfDecodedMatured] using hexec

theorem tip_parses (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hd : tipDecoded = some d) :
    Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H tipHdr.rulesVersion
        (tipBodyOf d).words
      = some ((tipBodyOf d).coinbase.map (fun c => (c.amount, c.owner)),
              (tipBodyOf d).matured.map (·.2), (tipBodyOf d).txs, (tipBodyOf d).releases) := by
  have hw : (tipBodyOf d).words = tipWords := rfl
  rw [hw]
  unfold Specie.RefChainTxParse.decodeCTx
  rw [show Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H tipWords
        = some d from hd]
  simp only [Option.map_some, Specie.CV2.Decoded.projected, tipBodyOf, bodyOfDecodedMatured,
             List.map_map]
  refine congrArg some (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))
  ·
    exact (map_range_getD d.coinbase (0, ZERO)).symm
  ·
    exact (map_range_getD d.maturedSlots 0).symm


theorem tip_matured_from_ring (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hlen : d.maturedSlots.length = (Specie.RingModel.ringPopM 3 tipRing tipHeightI).length) :
    (tipBodyOf d).matured.map (·.1) = Specie.RingModel.ringPopM 3 tipRing tipHeightI := by
  simp only [tipBodyOf, bodyOfDecodedMatured, List.map_map]
  rw [hlen]
  exact map_range_getD _ ZERO

theorem tip_cb_salt (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    ∀ k, ∀ c ∈ (tipBodyOf d).coinbase[k]?,
      c.salt = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).coinbaseSalt tipHdr.height k := by
  intro k c hc
  have hk : k < d.coinbase.length := by
    by_contra hno
    have hnone : (List.range d.coinbase.length)[k]? = none := by
      rw [List.getElem?_eq_none_iff, List.length_range]
      exact Nat.not_lt.mp hno
    simp [tipBodyOf, bodyOfDecodedMatured, List.getElem?_map, hnone] at hc
  have hval : (tipBodyOf d).coinbase[k]? = some
      { amount := (d.coinbase.getD k (0, ZERO)).1,
        owner := (d.coinbase.getD k (0, ZERO)).2,
        salt := Specie.RefChainPrim.H.coinbaseSalt tipHeightI k } := by
    simp [tipBodyOf, bodyOfDecodedMatured, List.getElem?_map, List.getElem?_range, hk]
  rw [hval, Option.mem_def, Option.some.injEq] at hc
  subst hc
  rfl

/-- ValidBlock.cb_count: one coinbase output, within the per-block maximum of 2. -/
theorem tip_cb_count (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (h1 : 1 ≤ d.coinbase.length) (h2 : d.coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB) :
    1 ≤ (tipBodyOf d).coinbase.length ∧
      (tipBodyOf d).coinbase.length ≤ Specie.RefChainPrim.Qprod.MAXCB := by
  simpa [tipBodyOf, bodyOfDecodedMatured] using And.intro h1 h2

/-- **the three RELEASE fields, VACUOUS** — this block carries no releases, so each quantifier is empty.
    Counted as vacuous, not as discharged. -/
theorem tip_release_fields_vacuous {B : Type} (ReleaseAccepted : B → Release → Prop) (bridge : B)
    (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (hrel : d.releases = []) :
    (∀ r ∈ (tipBodyOf d).releases, ReleaseAccepted bridge r)
    ∧ ((tipBodyOf d).releases ≠ [] → Specie.RefChainPrim.Qprod.AGG_LAG < tipHdr.height)
    ∧ (∀ r ∈ (tipBodyOf d).releases,
        0 ≤ r.gross ∧ r.gross ≤ Specie.RefChainPrim.Qprod.A_MAX ∧ r.gross ≤ Specie.RefChainPrim.Qprod.MAX_RELEASE_AMOUNT ∧ r.net = r.gross - releaseFee Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) tipHdr.height r.gross ∧ Specie.RefChainPrim.Qprod.FLOOR ≤ r.net) := by
  have he : (tipBodyOf d).releases = [] := by simp [tipBodyOf, bodyOfDecodedMatured, hrel]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr; rw [he] at hr; simp at hr
  · intro hne; exact absurd he hne
  · intro r hr; rw [he] at hr; simp at hr

/-! ### THE HEADER-ONLY AND PARENT-ONLY FIELDS

Each is stated as a `Prop` with its own `Decidable` instance and discharged by EXECUTION. That is not
timidity: `decide` has stalled in the kernel twice today on statements that were perfectly decidable —
`median` over a `descFrom` list, and anything reaching `H.P` — so the instance makes the statement
available both ways and the caller picks. The lane records which route it used.

`difficulty`'s second conjunct is vacuous at height 130 (`130 < 2` is false) and its first quantifies over
the authenticated ancestors, of which exactly one has height 1 — `chain` and `covered` are what make that
quantifier non-vacuous, which is why they had to come first. -/

/-- ValidBlock.version at the tip. -/
def versionProp : Prop :=
  tipHdr.formatVersion = Specie.RefChainPrim.Qprod.FORMAT_VERSION
    ∧ tipHdr.rulesVersion ∈ Specie.RefChainPrim.Qprod.ACCEPTED_RULES

instance : Decidable versionProp := by unfold versionProp; infer_instance

/-- ValidBlock.difficulty at the tip, both conjuncts. -/
def difficultyProp : Prop :=
  (2 ≤ tipHdr.height → ∀ a ∈ parentHdr :: Specie.RefChainRegtestHistory.ancestors.tail, a.height = 1 →
      tipHdr.nBits = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).asertNbits a.nTime
        parentHdr.nTime parentHdr.height)
    ∧ (tipHdr.height < 2 → tipHdr.nBits = Specie.RefChainPrim.Qprod.MAX_TARGET_NBITS)

instance : Decidable difficultyProp := by unfold difficultyProp; infer_instance

def baseFeeProp (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  tipHdr.baseFee = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).baseFeeNext parentHdr.baseFee
    ((Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadLen pb.words)
    ((Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).blockLoad pb.coinbase.length
      (totalInputs pb) (totalOutputs pb) (countKind pb 2) (countKind pb 3) pb.releases.length)

instance (pb : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (baseFeeProp pb) := by
  unfold baseFeeProp; infer_instance


def parentDecoded : Option (Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :=
  Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H parentWords

def parentBodyOf (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (popped : List Word) : Body Specie.Protocol.SigVerifyInst.SigWitness :=
  bodyOfDecodedMatured (tipHeightI - 1) d popped parentWords

theorem tip_parent_body (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (popped : List Word)
    (hexec : Specie.Block.PowHeaderRel.digestWord parentRaw.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot parentWords) :
    parentHdr.payloadRoot
      = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadRoot (parentBodyOf d popped).words := by
  show Specie.Block.PowHeaderRel.digestWord parentRaw.payloadRoot = _
  simpa [parentBodyOf, bodyOfDecodedMatured] using hexec

theorem tip_parent_parses (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (popped : List Word) (hd : parentDecoded = some d) :
    Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H parentHdr.rulesVersion
        (parentBodyOf d popped).words
      = some ((parentBodyOf d popped).coinbase.map (fun c => (c.amount, c.owner)),
              (parentBodyOf d popped).matured.map (·.2), (parentBodyOf d popped).txs,
              (parentBodyOf d popped).releases) := by
  have hw : (parentBodyOf d popped).words = parentWords := rfl
  rw [hw]
  unfold Specie.RefChainTxParse.decodeCTx
  rw [show Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H parentWords
        = some d from hd]
  simp only [Option.map_some, Specie.CV2.Decoded.projected, parentBodyOf, bodyOfDecodedMatured,
             List.map_map]
  refine congrArg some (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))
  · exact (map_range_getD d.coinbase (0, ZERO)).symm
  · exact (map_range_getD d.maturedSlots 0).symm


def cbAmountsProp (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ∀ c ∈ b.coinbase, 0 ≤ c.amount ∧ c.amount ≤ Specie.RefChainPrim.Qprod.A_MAX

instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (cbAmountsProp b) := by
  unfold cbAmountsProp; infer_instance

def cbEmissionProp (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (b.coinbase.map (fun c => c.amount)).sum
    = (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).emission tipHdr.height
      + (b.txs.map (fun tx =>
          (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).secFee tipHdr.height (sumIn tx))).sum
      + (b.releases.map (fun r => releaseFee Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) tipHdr.height r.gross)).sum

instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (cbEmissionProp b) := by
  unfold cbEmissionProp; infer_instance

def sizeProp (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadBytes b.words
    ≤ Specie.RefChainPrim.Qprod.MAX_PAYLOAD

instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (sizeProp b) := by
  unfold sizeProp; infer_instance

def capacityProp (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ((Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).blockCapacityLoad b.coinbase.length
      (totalInputs b) (totalOutputs b) (countKind b 2) (countKind b 3)
      b.matured.length b.releases.length : Int)
    ≤ Specie.RefChainPrim.Qprod.MAX_BLOCK_LOAD

instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (capacityProp b) := by
  unfold capacityProp; infer_instance

def noReuseProp (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop := (consumedSlots b).Nodup
def noDoubleWriteProp (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop := (writtenSlots b).Nodup

instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (noReuseProp b) := by
  unfold noReuseProp; infer_instance
instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (noDoubleWriteProp b) := by
  unfold noDoubleWriteProp; infer_instance

def insertsEmptyProp (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ∀ k ∈ b.matured.map (·.2) ++ b.releases.map (·.slot),
    k < Specie.RefChainPrim.Qprod.CAPACITY ∧ tipState k = ZERO ∧ k ∉ consumedSlots b

instance (b : Body Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (insertsEmptyProp b) := by
  unfold insertsEmptyProp; infer_instance


/-- the tip's single coinbase coin. `RefChainRingTwin.saltA_holds` is specialised to INDEX 0, so naming the one
    coin keeps the index out of every proof below. -/
def tipCbCoin (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Coin :=
  { amount := (d.coinbase.getD 0 (0, ZERO)).1,
    owner := (d.coinbase.getD 0 (0, ZERO)).2,
    salt := Specie.RefChainPrim.H.coinbaseSalt tipHeightI 0 }

theorem tip_commit_canon (c : Coin) (i : Fin 12) :
    Specie.Machines.FieldCollision.Canon (commit Specie.RefChainPrim.H c i) :=
  Specie.Machines.FieldCollision.pz_canon _ _ i

def cbCommitA (amount : Int) (owner : Word) (h : Int) : Array Specie.Poseidon2.K :=
  pzA (pzA (toA12 (amountWord amount)) (toA12 owner)) (Specie.RefChainRingTwin.saltA h)

theorem cbCommitA_holds (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Holds (cbCommitA (tipCbCoin d).amount (tipCbCoin d).owner tipHeightI)
      (commit Specie.RefChainPrim.H (tipCbCoin d)) :=
  pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _))
    (Specie.RefChainRingTwin.saltA_holds tipHeightI)

theorem tipBody_coinbase_single (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1) : (tipBodyOf d).coinbase = [tipCbCoin d] := by
  show (List.range d.coinbase.length).map _ = _
  rw [hone]
  rfl

/-- ValidBlock.cb_leaves: the single coinbase, from one executed byte comparison. -/
theorem tip_cb_leaves (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1)
    (h : powDigestBytesA (cbCommitA (tipCbCoin d).amount (tipCbCoin d).owner tipHeightI)
      ≠ List.replicate 48 0) :
    ∀ c ∈ (tipBodyOf d).coinbase, commit Specie.RefChainPrim.H c ≠ ZERO := by
  rw [tipBody_coinbase_single d hone]
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  intro hz
  apply h
  rw [powDigestBytesA_eq (cbCommitA_holds d) (tip_commit_canon (tipCbCoin d)), hz]
  decide

def cbLeavesProp (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  powDigestBytesA (cbCommitA (tipCbCoin d).amount (tipCbCoin d).owner tipHeightI)
    ≠ List.replicate 48 0

instance (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (cbLeavesProp d) := by unfold cbLeavesProp; infer_instance

def tipCbCommit (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : Word :=
  Specie.DigEval.wordOfK (cbCommitA (tipCbCoin d).amount (tipCbCoin d).owner tipHeightI)

theorem tipCbCommit_eq (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    tipCbCommit d = commit Specie.RefChainPrim.H (tipCbCoin d) := by
  funext i
  show ((cbCommitA (tipCbCoin d).amount (tipCbCoin d).owner tipHeightI).getD i.val 0).val
      = commit Specie.RefChainPrim.H (tipCbCoin d) i
  rw [cbCommitA_holds d i.val i.isLt]
  simpa only [Specie.Poseidon2.ofWord, dif_pos i.isLt]
    using Specie.Poseidon2.val_of_canon (tip_commit_canon (tipCbCoin d) i)

def tipRingNext (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) : RingM :=
  Specie.Block.BlockComposition.ringNext 3 tipRing tipHeightI [tipCbCommit d]

theorem tip_ring_step (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.coinbase.length = 1) :
    Specie.RingModel.ringStepM 3 tipRing tipHeightI
      ((tipBodyOf d).coinbase.map (fun c => commit Specie.RefChainPrim.H c)) (tipRingNext d) := by
  have hpush : (tipBodyOf d).coinbase.map (fun c => commit Specie.RefChainPrim.H c)
      = [tipCbCommit d] := by
    rw [tipBody_coinbase_single d hone, List.map_cons, List.map_nil, tipCbCommit_eq]
  rw [hpush]
  exact Specie.Block.BlockComposition.ringStepM_next 3 tipRing tipHeightI _

def tipLeafNextA (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Nat → Array Specie.Poseidon2.K :=
  fun k => Specie.RefChainRingTwin.leafArrOf (tipRingNext d k)

theorem tipLeafNextA_holds (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (k : Nat) :
    Holds (tipLeafNextA d k) (leafOf Specie.Poseidon2.PZ (tipRingNext d k)) :=
  Specie.RefChainRingTwin.leafArrOf_holds _

def tipRingNextRootA (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Array Specie.Poseidon2.K :=
  Specie.RefChainRingTwin.subR (tipLeafNextA d) tipOcc 3 0

theorem tipRingNext_leaf_empty (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) (k : Nat)
    (hk : k ∉ tipOcc) : leafOf Specie.Poseidon2.PZ (tipRingNext d k) = zlW 1 := by
  have hk128 : ¬ k < 8 := fun hlt => hk (List.mem_range.mpr hlt)
  have hslot : Specie.RingModel.slotOf 3 tipHeightI < 8 := by
    simp only [Specie.RingModel.slotOf, tipHeightI, Specie.RefChainRegtestChain.tipHeight]
    decide
  have hne : k ≠ Specie.RingModel.slotOf 3 tipHeightI := by omega
  have heq : tipRingNext d k = tipRing k := by
    simp [tipRingNext, Specie.Block.BlockComposition.ringNext, hne]
  rw [heq]
  exact tip_leaf_empty k hk

theorem tipRingNext_root_holds (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness) :
    Holds (tipRingNextRootA d)
      (Specie.RingModel.ringRootM 3 Specie.Poseidon2.PZ (tipRingNext d)) :=
  Specie.RefChainRingTwin.subR_holds (tipLeafNextA_holds d) (tipRingNext_leaf_empty d) 3 0

theorem tip_ring_root (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (hexec : powDigestBytesA (tipRingNextRootA d) = (Specie.RefChainRegtestHistory.rawAt 10).ringRoot) :
    tipHdr.ringRoot = Specie.RingModel.ringRootM 3 Specie.Poseidon2.PZ (tipRingNext d) := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (Specie.RingModel.ringRootM 3 Specie.Poseidon2.PZ (tipRingNext d))
      = (Specie.RefChainRegtestHistory.rawAt 10).ringRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq (tipRingNext_root_holds d) (ringRoot_canon_at 2 (tipRingNext d)), hexec]
  show Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainRegtestHistory.rawAt 10).ringRoot = _
  rw [← hb]
  exact Specie.RefChainRingTwin.wordOfRoot_rootBytes48
    (ringRoot_canonical_at 2 (tipRingNext d))

/-! ### the bridge — the identity, and why that is CHECKED

`RefChainRingTwin.genesis_bridgeStep_is_the_identity` is stated for an EMPTY transaction list; the tip has one.
Three definitions make the step the identity anyway: `TxStep` on a `.spend` is `r' = r ∧ ps' = ps`;
`bridgeOps` on a `.spend` is `[]`, so the leaf list is empty and the digest folds to `ZERO`; and
`genesisBridge.digest` IS `ZERO`. Had `bridgeOps` folded every transaction rather than only bridge
operations, the header's unchanged bridge root would have been WRONG and the fixture defective a second
time — which is why all three were read rather than assumed. -/

theorem tip_bridgeStep_is_the_identity (Q : Params)
    (tx : Tx Specie.RefChainPrim.Sg) (hk : tx.kind = Kind.spend)
    (hdig : Specie.Machines.BridgeModel.bridgeDigestM Specie.RefChainPrim.H [tx] ([] : List Release) = ZERO) :
    Specie.Machines.BridgeModel.BridgeStepM Q Specie.RefChainPrim.H Specie.Machines.BridgeModel.genesisBridge
      [tx] ([] : List Release) Specie.Machines.BridgeModel.genesisBridge := by
  refine ⟨Specie.Machines.BridgeModel.genesisBridge.reg, Specie.Machines.BridgeModel.genesisBridge.params, ?_, ?_, ?_⟩
  · refine ⟨Specie.Machines.BridgeModel.genesisBridge.reg, Specie.Machines.BridgeModel.genesisBridge.params, ?_, ?_⟩
    · simp [Specie.Machines.BridgeModel.TxStep, hk]
    · simp [Specie.Machines.BridgeModel.TxsStep]
  · intro rl hrl; simp at hrl
  · show Specie.Machines.BridgeModel.genesisBridge = _
    rw [hdig]
    rfl

/-! ### the tip transaction's authorization hypotheses, as named `Prop`s

`authorized_of_witness_at_H` is general over the witness and the transaction, and its hypotheses are what
these name. The bounded quantifier needs `Nat.decidableBallLT` NAMED — instance search does not find it
inline, which is the third time that has cost a cycle tonight.

These are stronger than `RefChainTx`'s versions in one respect: there the witness came from the exporter, here it is
recovered by the PARSER from 7192 bytes mid-body, so a single misread limb would give a different XMSS
root and the comparison against the exported owner would fail. -/

def tipDigitsProp (s : Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ∀ n, n < 133 → s.digits n = (Specie.SigEval.digitsA s.words).getD n 0

instance (s : Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (tipDigitsProp s) := by
  unfold tipDigitsProp; exact Nat.decidableBallLT _ _

def tipRootIsOwnerProp (s : Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  ∀ j : Fin 12, (Specie.SigEval.rootArr s).getD j.val 0
    = ((Specie.RefChainRegtestChain.wOwnerRoot.getD j.val 0 : Nat) : Specie.Poseidon2.K)

instance (s : Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (tipRootIsOwnerProp s) := by
  unfold tipRootIsOwnerProp; infer_instance

def tipOwnerIsRootProp (c : Coin) : Prop :=
  ∀ j : Fin 12, c.owner j = ((Specie.RefChainRegtestChain.wOwnerRoot.getD j.val 0 : Nat) : Int)

instance (c : Coin) : Decidable (tipOwnerIsRootProp c) := by
  unfold tipOwnerIsRootProp; infer_instance


def txArithProp (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (1 ≤ tx.inputs.length ∧ tx.inputs.length ≤ Specie.RefChainPrim.Qprod.MAX_INPUTS)
  ∧ (1 ≤ tx.outputs.length ∧ tx.outputs.length ≤ Specie.RefChainPrim.Qprod.MAX_OUTPUTS)
  ∧ (1 ≤ tx.expiry ∧ tipHdr.height ≤ tx.expiry)
  ∧ ((∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ Specie.RefChainPrim.Qprod.A_MAX)
      ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ Specie.RefChainPrim.Qprod.A_MAX)
      ∧ 0 ≤ tx.feeMax ∧ tx.feeMax ≤ Specie.RefChainPrim.Qprod.A_MAX
      ∧ tx.expiry ≤ Specie.RefChainPrim.Qprod.A_MAX)
  ∧ ((2 ≤ tx.outputs.length ∨ tx.kind.version = 2) → ∀ o ∈ tx.outputs, Specie.RefChainPrim.Qprod.FLOOR ≤ o.coin.amount)
  ∧ ((∀ i ∈ tx.inputs, i.slot < Specie.RefChainPrim.Qprod.CAPACITY)
      ∧ (∀ o ∈ tx.outputs, o.slot < Specie.RefChainPrim.Qprod.CAPACITY))
  ∧ (tx.inputs.map (·.slot)).Nodup
  ∧ (tx.outputs.map (·.slot)).Nodup
  ∧ (∀ o ∈ tx.outputs, tipState o.slot = ZERO ∧ tipState o.slot = ZERO)
  -- 20 000 and the congestion half is 2: vsize for v1/1-in/2-out is 19+7300+208 = 7527, so
  -- `realizedFee 2 7527 = 2*7527/7527` is exactly the base fee. The surplus is 20 002, and conservation
  ∧ (sumIn tx - sumOut tx - tail Specie.RefChainPrim.Qprod tx
      = Specie.RefChainPrim.H.realizedFee tipHdr.baseFee
          (Specie.RefChainPrim.H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
        + Specie.RefChainPrim.H.secFee tipHdr.height (sumIn tx))
  ∧ (Specie.RefChainPrim.H.realizedFee tipHdr.baseFee
      (Specie.RefChainPrim.H.vsize tx.kind.version tx.inputs.length tx.outputs.length)
      + Specie.RefChainPrim.H.secFee tipHdr.height (sumIn tx) ≤ tx.feeMax)

instance (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (txArithProp tx) := by
  unfold txArithProp; infer_instance

/-- the commitment comparisons: the spent coin IS what the state holds at its slot, and neither output's
    commitment is the sentinel. Both are limb comparisons against Array-computed commitments. -/
def txCommitProp (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (∀ i ∈ tx.inputs, ∀ j : Fin 12,
      ((Specie.DigEval.commitA i.coin).getD j.val 0).val = tipState i.slot j)
  ∧ (∀ o ∈ tx.outputs,
      powDigestBytesA (Specie.DigEval.commitA o.coin) ≠ List.replicate 48 0)

instance (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (txCommitProp tx) := by
  unfold txCommitProp; infer_instance

/-- one limb of an Array commitment IS the model's, mirroring `RefChainTx.digLimbs_eq`: a `Nat` index with its
    bound rather than a `Fin`, and `val_of_canon` in its own direction. Getting either wrong is a type
    mismatch on the `Fin` coercion. -/
theorem commitA_limb (c : Coin) (n : Nat) (hn : n < 12) :
    (((Specie.DigEval.commitA c).getD n 0).val : Int) = commit Specie.RefChainPrim.H c ⟨n, hn⟩ := by
  rw [Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl c n hn]
  simpa only [Specie.Poseidon2.ofWord, dif_pos hn]
    using Specie.Poseidon2.val_of_canon (tip_commit_canon c ⟨n, hn⟩)

/-- **`inputs_exist`** — the state holds the spent coin's commitment at its slot. The comparison runs on
    the Array side and `DigEval.commitA_holds` carries it to the model's `commit`. -/
theorem tip_inputs_exist (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (h : txCommitProp tx) :
    ∀ i ∈ tx.inputs, tipState i.slot = commit Specie.RefChainPrim.H i.coin := by
  intro i hi
  funext j
  rw [← h.1 i hi j, commitA_limb i.coin j.val j.isLt]

theorem tip_outputs_nonzero (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (h : txCommitProp tx) :
    ∀ o ∈ tx.outputs, commit Specie.RefChainPrim.H o.coin ≠ ZERO := by
  intro o ho hz
  apply h.2 o ho
  rw [powDigestBytesA_eq (Specie.DigEval.commitA_holds (H := Specie.RefChainPrim.H) rfl o.coin)
        (tip_commit_canon o.coin), hz]
  decide

/-! ### ASSEMBLING `authorized`

`RefChainTx.authorized_of_witness_at_H` is general over the witness and the transaction. Its hypotheses are the
four facts measured above plus canonicality of the witness's components — and
`hwords : s.words = SigEval.wordsA (dig Q H tx)`, which needs two steps the measurements do not give:

  * **the digest as a `Word`, from the Array side.** `txOf` sets `words := wordsA (wordOfK (digA Q txHole))`,
    so the claim reduces to `wordOfK (digA Q txHole) = dig Q H txHole`. That is `digA_holds` plus
    canonicality of `dig`'s limbs.
  * **canonicality of `dig`'s limbs is NOT decidable** — deciding it would compute `dig`, which reaches the
    spec permutation. It is PROVABLE from the signed-word list's SHAPE: a non-empty fold ends in an `H.P`
    application, so `pz_canon` applies. The shape follows from the input and output COUNTS, not from any
    value, which is what keeps the permutation out of it.
  * **and `dig` does not read the signature**, so `dig Q H (txOf …) = dig Q H (txHole …)`. That is
    `dig_ignores_sig`'s content, which `RefChainTx` proves for its own transaction and which holds here for the
    same reason: `signedWords` maps inputs to their COINS. -/

theorem tip_dig_canon (Q : Params) (hgt : Int) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    {a b c : Word} (hsw : signedWords Q Specie.RefChainPrim.H tx = [a, b, c]) (i : Fin 12) :
    Specie.Machines.FieldCollision.Canon (dig (height := hgt) Q Specie.RefChainPrim.H tx i) := by
  unfold dig
  rw [hsw]
  simp only [List.foldl_cons, List.foldl_nil]
  exact Specie.Machines.FieldCollision.pz_canon _ _ i

theorem wordOfK_digA (Q : Params) (hgt : Int) (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    {a b c : Word} (hsw : signedWords Q Specie.RefChainPrim.H tx = [a, b, c]) :
    Specie.DigEval.wordOfK (Specie.DigEval.digA (hgt := hgt) Q tx) = dig (height := hgt) Q Specie.RefChainPrim.H tx := by
  funext i
  show ((Specie.DigEval.digA (hgt := hgt) Q tx).getD i.val 0).val = dig (height := hgt) Q Specie.RefChainPrim.H tx i
  rw [Specie.DigEval.digA_holds (H := Specie.RefChainPrim.H) rfl Q hgt tx i.val i.isLt]
  simpa only [Specie.Poseidon2.ofWord, dif_pos i.isLt]
    using Specie.Poseidon2.val_of_canon (tip_dig_canon Q hgt tx hsw i)

instance : DecidablePred Specie.Machines.FieldCollision.Canon := fun x => by
  unfold Specie.Machines.FieldCollision.Canon; infer_instance

def witCanonProp (s : Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  (∀ n, n < 133 → ∀ j : Fin 12, Specie.Machines.FieldCollision.Canon (s.sigma n j))
  ∧ (∀ k : Fin 16, ∀ j : Fin 12, Specie.Machines.FieldCollision.Canon (s.sibs k j))
  ∧ (∀ j : Fin 5, Specie.Machines.FieldCollision.Canon (s.kp j))
  ∧ (∀ j : Fin 4, Specie.Machines.FieldCollision.Canon (s.kpx j))

instance (s : Specie.Protocol.SigVerifyInst.SigWitness) : Decidable (witCanonProp s) := by
  unfold witCanonProp
  refine @instDecidableAnd _ _ (Nat.decidableBallLT _ _) ?_
  infer_instance


theorem dig_hole_eq (Q : Params) (hgt : Int) (t : Specie.RefChainTxParse.RawTx) :
    dig (height := hgt) Q Specie.RefChainPrim.H (Specie.RefChainTxParse.txOf Q Specie.RefChainPrim.H t)
      = dig (height := hgt) Q Specie.RefChainPrim.H (Specie.RefChainTxParse.txHole Q Specie.RefChainPrim.H t) := by
  unfold dig
  congr 1 <;>
    simp [seed, signedWords, Specie.RefChainTxParse.txOf, Specie.RefChainTxParse.txHole, List.map_map]

theorem tip_authorized (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (s : Specie.Protocol.SigVerifyInst.SigWitness)
    (hcanon : witCanonProp s)
    (hwexec : s.words = Specie.RefChainTx.wordsAA
      (Specie.DigEval.digA Specie.RefChainPrim.Qprod tipHdr.height tx))
    (hdig : tipDigitsProp s)
    (hidx : 0 ≤ s.leafIndex ∧ s.leafIndex < 2 ^ 16) :
    Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ
      (Specie.SigEval.rootOf s)
      (message Specie.RefChainPrim.Qprod tipHdr.height Specie.RefChainPrim.H tx) s := by
  refine Specie.RefChainTx.authorized_of_witness_at_H Specie.RefChainPrim.Qprod s tx
    (fun n hn j => hcanon.1 n hn j) (fun k j => hcanon.2.1 k j)
    (fun j => hcanon.2.2.1 j) (fun j => hcanon.2.2.2 j) ?_ hdig hidx
  rw [hwexec, Specie.RefChainTx.wordsAA_eq_wordsA
    (Specie.DigEval.digA_holds (H := Specie.RefChainPrim.H) rfl Specie.RefChainPrim.Qprod
      tipHdr.height tx)]

def txWordsProp (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (s : Specie.Protocol.SigVerifyInst.SigWitness) : Prop :=
  s.words = Specie.RefChainTx.wordsAA
    (Specie.DigEval.digA Specie.RefChainPrim.Qprod tipHdr.height tx)

instance (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (s : Specie.Protocol.SigVerifyInst.SigWitness) :
    Decidable (txWordsProp tx s) := by unfold txWordsProp; infer_instance

def ownerRootCanonProp : Prop :=
  ∀ j : Fin 12, Specie.RefChainRegtestChain.wOwnerRoot.getD j.val 0 < 2130706433

instance : Decidable ownerRootCanonProp := by unfold ownerRootCanonProp; infer_instance

theorem tip_rootOf_eq_owner (s : Specie.Protocol.SigVerifyInst.SigWitness) (c : Coin)
    (hr : tipRootIsOwnerProp s) (ho : tipOwnerIsRootProp c) (hcan : ownerRootCanonProp) :
    Specie.SigEval.rootOf s = c.owner := by
  funext j
  rw [ho j]
  show (((Specie.SigEval.rootArr s).getD j.val 0).val : Int) = _
  rw [hr j, ZMod.val_natCast_of_lt (by exact_mod_cast hcan j)]

/-- **`ValidTx` AT THE TIP.** Eleven fields from the arithmetic bundle, two from the commitment
    comparisons, four VACUOUS because the kind is `.spend`, and `authorized` from the measured facts.

    This is what the 131-block chain was built for: at height 2 the four transaction fields are discharged
    by `b2_tx_fields_vacuous` over an EMPTY `txs` list, and here they hold over a coin the chain itself
    produced — mined at height 1, matured at 129, spent at 130 with a signature parsed back out of the
    body and verified at the owner it was paid to. -/
theorem tip_validTx (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (hspend : tx.kind = Kind.spend)
    (harith : txArithProp tx) (hcommit : txCommitProp tx)
    (hauth : ∀ i ∈ tx.inputs,
      Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ
        i.coin.owner (message Specie.RefChainPrim.Qprod tipHdr.height Specie.RefChainPrim.H tx) i.sig) :
    ValidTx Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
      (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
      tipHdr.height tipHdr.baseFee tipState tipState tx := by
  obtain ⟨hnin, hnout, hexp, hamt, hfl, hsl, hind, houtd, houte, hcons, hfee⟩ := harith
  refine { n_in := hnin, n_out := ?_, expiry := hexp, amounts := hamt, floor := hfl,
           slots_in_range := hsl, inputs_exist := tip_inputs_exist tx hcommit,
           inputs_distinct := hind, authorized := hauth,
           outputs_empty := houte, outputs_nonzero := tip_outputs_nonzero tx hcommit,
           outputs_distinct := houtd, conservation := hcons, fee_ceiling := hfee,
           lock_amount := ?_, lock_chain := ?_, lock_commitment := ?_, register_chain := ?_ }
  ·
    rw [hspend]; exact hnout
  · intro a cid mc h; rw [hspend] at h; exact absurd h (by simp)
  · intro a o mc h; rw [hspend] at h; exact absurd h (by simp)
  · intro a cid mc h; rw [hspend] at h; exact absurd h (by simp)
  · intro cid pp h; rw [hspend] at h; exact absurd h (by simp)

theorem tip_txs (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (hone : (tipBodyOf d).txs = [tx])
    (hspend : tx.kind = Kind.spend)
    (harith : txArithProp tx) (hcommit : txCommitProp tx)
    (hauth : ∀ i ∈ tx.inputs,
      Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ
        i.coin.owner (message Specie.RefChainPrim.Qprod tipHdr.height Specie.RefChainPrim.H tx) i.sig) :
    ∀ k, ∀ t ∈ (tipBodyOf d).txs[k]?,
      ValidTx Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
        tipHdr.height tipHdr.baseFee tipState
        (runState (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) tipState
          (tipBodyOf d).txs k) t := by
  intro k t ht
  rw [hone] at ht
  cases k with
  | zero =>
    rw [Option.mem_def, List.getElem?_cons_zero, Option.some.injEq] at ht
    subst ht
    exact tip_validTx _ hspend harith hcommit hauth
  | succ n =>
    rw [Option.mem_def] at ht
    simp at ht

theorem tip_txs_of_facts (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness) (i0 : Input Specie.Protocol.SigVerifyInst.SigWitness)
    (hone : d.txs = [tx]) (hin : tx.inputs = [i0]) (hspend : tx.kind = Kind.spend)
    (harith : txArithProp tx) (hcommit : txCommitProp tx)
    (hcanon : witCanonProp i0.sig) (hw : txWordsProp tx i0.sig)
    (hdg : tipDigitsProp i0.sig)
    (hix : 0 ≤ i0.sig.leafIndex ∧ i0.sig.leafIndex < 2 ^ 16)
    (hr : tipRootIsOwnerProp i0.sig) (ho : tipOwnerIsRootProp i0.coin)
    (hcan : ownerRootCanonProp) :
    ∀ k, ∀ t ∈ (tipBodyOf d).txs[k]?,
      ValidTx Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
        (Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ)
        tipHdr.height tipHdr.baseFee tipState
        (runState (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) tipState
          (tipBodyOf d).txs k) t := by
  refine tip_txs d tx ?_ hspend harith hcommit ?_
  · show d.txs = [tx]
    exact hone
  · rw [hin]
    intro i hi
    rw [List.mem_singleton] at hi
    subst hi
    rw [← tip_rootOf_eq_owner i.sig i.coin hr ho hcan]
    exact tip_authorized tx i.sig hcanon hw hdg hix

/-! ### THE STATE TRANSITION — `next_state` AND `state_root`

`next_state` is the only field whose SUBJECT this fixture chooses: `st'` is a parameter of `ValidBlock`, so
the field is satisfied by DEFINING `st'` as the expression it names. What that leaves to prove is
`state_root`, over a state the transaction actually moved.

**THE CLEARED BASE IS IDENTICALLY ZERO, AND THAT IS WHY THIS IS SHORT.** The state entering the tip holds
exactly one coin — the height-1 coinbase, matured at 129 — and the transaction spends THAT coin, so
`tipState.clear i.slot` is the empty state. The post state is therefore three writes over nothing: the two
outputs, and the coinbase of height 2 maturing here. Four occupied slots would need no more than three;
the shape comes from the fixture, not from an assumption, and each of `hin`, `hout`, `hmat`, `hrel` and
`hislot` is a decided fact about the decoded body.

**AND EVERY COMMITMENT IS ARRAY-ROUTED.** `commit H o.coin` is a `PZ` composition, so a leaf map written as
`toA12 (st' k)` would evaluate the permutation at the two output slots — the fourth hang of the night in a
new place. `writeA` is the Array-side analogue of `State.write`, and `writeA_holds` carries the
correspondence one write at a time, so no commitment is ever evaluated on the spec side. -/

def writeA (f : Nat → Array Specie.Poseidon2.K) (k : Nat) (v : Array Specie.Poseidon2.K) :
    Nat → Array Specie.Poseidon2.K :=
  fun j => if j = k then v else f j

theorem writeA_holds {f : Nat → Array Specie.Poseidon2.K} {s : State}
    (hf : ∀ j, Holds (f j) (s j)) {k : Nat} {v : Array Specie.Poseidon2.K} {x : Word}
    (hv : Holds v x) : ∀ j, Holds (writeA f k v j) (State.write s k x j) := by
  intro j
  unfold writeA State.write
  by_cases h : j = k
  · simpa [h] using hv
  · simpa [h] using hf j

/-- **the spent coin's slot IS the only occupied one, so clearing it empties the state.** -/
theorem tipState_clear : State.clear tipState tipInSlot = (fun _ => ZERO) := by
  funext k
  by_cases h : k = tipInSlot <;> simp [tipState, State.clear, State.write, h]

/-- the post state: the two outputs and the matured coin, written over nothing -/
def tipStateNextOf (o1 o2 ms : Nat) (c1 c2 mc : Word) : State :=
  State.write (State.write (State.write (fun _ => ZERO) o1 c1) o2 c2) ms mc

def tipStateNextA (o1 o2 ms : Nat) (c1A c2A : Array Specie.Poseidon2.K) (mc : Word) :
    Nat → Array Specie.Poseidon2.K :=
  writeA (writeA (writeA (fun _ => toA12 ZERO) o1 c1A) o2 c2A) ms (toA12 mc)

theorem tipStateNextA_holds (o1 o2 ms : Nat) {c1A c2A : Array Specie.Poseidon2.K} {c1 c2 : Word}
    (h1 : Holds c1A c1) (h2 : Holds c2A c2) (mc : Word) :
    ∀ j, Holds (tipStateNextA o1 o2 ms c1A c2A mc j) (tipStateNextOf o1 o2 ms c1 c2 mc j) :=
  writeA_holds (writeA_holds (writeA_holds (fun _ => holds_toA12 _) h1) h2) (holds_toA12 _)

theorem tipStateNext_empty_off (o1 o2 ms : Nat) (c1 c2 mc : Word) (k : Nat)
    (h : k ∉ [o1, o2, ms]) : tipStateNextOf o1 o2 ms c1 c2 mc k = ZERO := by
  simp only [List.mem_cons, List.mem_singleton, not_or] at h
  simp [tipStateNextOf, State.write, h.1, h.2.1, h.2.2]

def tipStateNextRootA (o1 o2 ms : Nat) (c1A c2A : Array Specie.Poseidon2.K) (mc : Word) :
    Array Specie.Poseidon2.K :=
  subS (tipStateNextA o1 o2 ms c1A c2A mc) [o1, o2, ms] 30 0

theorem tipStateNextRoot_holds (o1 o2 ms : Nat) {c1A c2A : Array Specie.Poseidon2.K} {c1 c2 : Word}
    (h1 : Holds c1A c1) (h2 : Holds c2A c2) (mc : Word) :
    Holds (tipStateNextRootA o1 o2 ms c1A c2A mc)
      (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 (tipStateNextOf o1 o2 ms c1 c2 mc)) :=
  subS_holds (tipStateNextA_holds o1 o2 ms h1 h2 mc)
    (tipStateNext_empty_off o1 o2 ms c1 c2 mc) 30 0

theorem tip_state_root (o1 o2 ms : Nat) {c1A c2A : Array Specie.Poseidon2.K} {c1 c2 : Word}
    (h1 : Holds c1A c1) (h2 : Holds c2A c2) (mc : Word)
    (hexec : powDigestBytesA (tipStateNextRootA o1 o2 ms c1A c2A mc)
      = (Specie.RefChainRegtestHistory.rawAt 10).stateRoot) :
    tipHdr.stateRoot = Specie.RefChainPrim.H.treeRoot (tipStateNextOf o1 o2 ms c1 c2 mc) := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 (tipStateNextOf o1 o2 ms c1 c2 mc))
      = (Specie.RefChainRegtestHistory.rawAt 10).stateRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq (tipStateNextRoot_holds o1 o2 ms h1 h2 mc)
            (stateRoot_canon _), hexec]
  show Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainRegtestHistory.rawAt 10).stateRoot
      = Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 (tipStateNextOf o1 o2 ms c1 c2 mc)
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48 (stateRoot_canonical _)]

theorem tip_next_state (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i : Specie.Protocol.Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hone : d.txs = [tx]) (hrel : d.releases = [])
    (hmat : (tipBodyOf d).matured = [(mc, ms)])
    (hin : tx.inputs = [i]) (hislot : i.slot = tipInSlot) (hout : tx.outputs = [o1, o2]) :
    tipStateNextOf o1.slot o2.slot ms (commit Specie.RefChainPrim.H o1.coin)
        (commit Specie.RefChainPrim.H o2.coin) mc
      = ((tipBodyOf d).releases.foldl
          (fun s r => State.write s r.slot
            (commit (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)
              (releaseCoin (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) r)))
          ((tipBodyOf d).matured.foldl (fun s m => State.write s m.2 m.1)
            (runState (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) tipState
              (tipBodyOf d).txs (tipBodyOf d).txs.length))) := by
  have hone' : (tipBodyOf d).txs = [tx] := by show d.txs = [tx]; exact hone
  have hrel' : (tipBodyOf d).releases = [] := by show d.releases = []; exact hrel
  rw [hone', hrel', hmat]
  show _ = State.write (runState Specie.RefChainPrim.H tipState [tx] 1) ms mc
  rw [show runState Specie.RefChainPrim.H tipState [tx] 1 = applyTx Specie.RefChainPrim.H tipState tx from rfl]
  unfold applyTx
  rw [hin, hout]
  simp only [List.foldl_cons, List.foldl_nil, hislot, tipState_clear]
  rfl

/-! ### THE BRIDGE AT THE TIP

`RefChainRingTwin.genesis_bridgeStep_is_the_identity` is stated for an EMPTY transaction list; the tip has one.
Three definitions make the step the identity anyway — `TxStep` on a `.spend` fixes the registry and the
parameters, `bridgeOps` on a `.spend` is `[]` so the digest is the empty fold, and `genesisBridge.digest`
IS that fold's value. Had `bridgeLeaves` folded every transaction rather than only its bridge operations,
the header's unchanged `bridgeRoot` would have been WRONG and this fixture defective a fourth time — which
is why all three were read rather than assumed. -/

theorem tip_bridge_digest_zero (tx : Tx Specie.RefChainPrim.Sg) (hk : tx.kind = Kind.spend) :
    Specie.Machines.BridgeModel.bridgeDigestM Specie.RefChainPrim.H [tx] ([] : List Release) = ZERO := by
  have hops : Specie.Machines.BridgeModel.bridgeOps Specie.RefChainPrim.H 1 tx = [] := by
    unfold Specie.Machines.BridgeModel.bridgeOps
    rw [hk]
  have hl : Specie.Machines.BridgeModel.bridgeLeaves Specie.RefChainPrim.H [tx] ([] : List Release)
      = (Specie.Machines.BridgeModel.bridgeOps Specie.RefChainPrim.H 1 tx ++ []) ++ [] := rfl
  unfold Specie.Machines.BridgeModel.bridgeDigestM
  rw [hl, hops]
  rfl

theorem tip_bridge (Q : Params) (tx : Tx Specie.RefChainPrim.Sg) (hk : tx.kind = Kind.spend) :
    Specie.Machines.BridgeModel.BridgeStepM Q Specie.RefChainPrim.H Specie.Machines.BridgeModel.genesisBridge
      [tx] ([] : List Release) Specie.Machines.BridgeModel.genesisBridge :=
  tip_bridgeStep_is_the_identity Q tx hk (tip_bridge_digest_zero tx hk)

theorem tip_bridge_root (Q : Params)
    (hexec : powDigestBytesA (bridgeRootA Q
               (registryRootS Q [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
               (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
             = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot) :
    tipHdr.bridgeRoot
      = Specie.Machines.BridgeModel.bridgeRootM Q Specie.RefChainPrim.H Specie.Machines.BridgeModel.genesisBridge := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (Specie.Machines.BridgeModel.bridgeRootM Q Specie.RefChainPrim.H Specie.Machines.BridgeModel.genesisBridge)
      = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq (Specie.RefChainRingTwin.genesisBridgeA_holds Q)
            (Specie.RefChainRingTwin.bridgeRoot_canon Q _), hexec]
  show Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot = _
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48
    (Specie.RefChainRingTwin.bridgeRoot_canonical Q _)]

theorem tip_parent_bridge (Q : Params)
    (hsame : (Specie.RefChainRegtestHistory.rawAt 9).bridgeRoot = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot)
    (hexec : powDigestBytesA (bridgeRootA Q
               (registryRootS Q [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
               (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
             = (Specie.RefChainRegtestHistory.rawAt 10).bridgeRoot) :
    Specie.Machines.BridgeModel.bridgeRootM Q Specie.RefChainPrim.H Specie.Machines.BridgeModel.genesisBridge
      = (Specie.RefChainRegtestHistory.hdrOf 9).bridgeRoot := by
  show _ = Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainRegtestHistory.rawAt 9).bridgeRoot
  rw [hsame, ← tip_bridge_root Q hexec]
  rfl

/-! ### `execution_root` — AND THE THIRD FIXTURE DEFECT

`(opTable H body).foldl H.P ZERO` is the MD fold over the block's executed operations: the matured inserts
at tx index 0, then each transaction's input-deletes and output-inserts numbered from 1. An EMPTY table
folds to `ZERO`.

**THE PRODUCER WROTE `ZERO` AT EVERY HEIGHT.** That is right for all 131 blocks below 129 and wrong for the
only two that matter: height 129 inserts the matured coinbase, and the tip inserts one and runs a spend, so
each has a non-empty table. The header would have contradicted its own body, and `execution_root` would
have been the one field of the thirty-eight that could not hold. Found by reading the field's statement
against the producer rather than by a failing proof — the chain was re-mined with
`exec_root_w24::exec_digest_12_txbound`, which is this fold.

Both commitments in the transaction's operations are `PZ` compositions, so the table is Array-routed like
everything else that touches the permutation. -/

/-- the op leaf, Array-side. The structure word is DATA — op type, tx index and the slot's two 16-bit
    limbs — so only the right-hand commitment needs carrying. -/
def opLeafA (op txIdx slot : Nat) (rightA : Array Specie.Poseidon2.K) : Array Specie.Poseidon2.K :=
  pzA (toA12 (w fun i => if i = 0 then (op : Int) else if i = 1 then (txIdx : Int)
        else if i = 2 then ((slot % 65536 : Nat) : Int)
        else if i = 3 then ((slot / 65536 : Nat) : Int) else 0)) rightA

theorem opLeafA_holds (op txIdx slot : Nat) {rightA : Array Specie.Poseidon2.K} {right : Word}
    (h : Holds rightA right) :
    Holds (opLeafA op txIdx slot rightA) (opLeaf Specie.RefChainPrim.H op txIdx slot right) :=
  pzA_holds (holds_toA12 _) h

/-- the tip's op table, folded — four operations, in the order `opTable` puts them -/
def tipExecOf (ms islot o1slot o2slot : Nat) (mc ic o1c o2c : Word) : Word :=
  Specie.RefChainPrim.H.P (Specie.RefChainPrim.H.P (Specie.RefChainPrim.H.P
    (Specie.RefChainPrim.H.P ZERO (opLeaf Specie.RefChainPrim.H 2 0 ms mc))
    (opLeaf Specie.RefChainPrim.H 0 1 islot ic))
    (opLeaf Specie.RefChainPrim.H 1 1 o1slot o1c))
    (opLeaf Specie.RefChainPrim.H 1 1 o2slot o2c)

def tipExecA (ms islot o1slot o2slot : Nat)
    (mcA icA o1cA o2cA : Array Specie.Poseidon2.K) : Array Specie.Poseidon2.K :=
  pzA (pzA (pzA (pzA (toA12 ZERO) (opLeafA 2 0 ms mcA)) (opLeafA 0 1 islot icA))
    (opLeafA 1 1 o1slot o1cA)) (opLeafA 1 1 o2slot o2cA)

theorem tipExecA_holds (ms islot o1slot o2slot : Nat)
    {mcA icA o1cA o2cA : Array Specie.Poseidon2.K} {mc ic o1c o2c : Word}
    (hm : Holds mcA mc) (hi : Holds icA ic) (h1 : Holds o1cA o1c) (h2 : Holds o2cA o2c) :
    Holds (tipExecA ms islot o1slot o2slot mcA icA o1cA o2cA)
      (tipExecOf ms islot o1slot o2slot mc ic o1c o2c) :=
  pzA_holds (pzA_holds (pzA_holds (pzA_holds (holds_toA12 _) (opLeafA_holds 2 0 ms hm))
    (opLeafA_holds 0 1 islot hi)) (opLeafA_holds 1 1 o1slot h1)) (opLeafA_holds 1 1 o2slot h2)

theorem tip_opTable_fold (d : Specie.CV2.Decoded Specie.Protocol.SigVerifyInst.SigWitness)
    (tx : Tx Specie.Protocol.SigVerifyInst.SigWitness)
    (i : Specie.Protocol.Input Specie.Protocol.SigVerifyInst.SigWitness)
    (o1 o2 : Specie.Protocol.Output) (mc : Word) (ms : Nat)
    (hone : d.txs = [tx]) (hrel : d.releases = [])
    (hmat : (tipBodyOf d).matured = [(mc, ms)])
    (hin : tx.inputs = [i]) (hout : tx.outputs = [o1, o2]) (hk : tx.kind = Kind.spend) :
    (opTable Specie.RefChainPrim.H (tipBodyOf d)).foldl Specie.RefChainPrim.H.P ZERO
      = tipExecOf ms i.slot o1.slot o2.slot mc (commit Specie.RefChainPrim.H i.coin)
          (commit Specie.RefChainPrim.H o1.coin) (commit Specie.RefChainPrim.H o2.coin) := by
  have hops : opTable Specie.RefChainPrim.H (tipBodyOf d)
      = [opLeaf Specie.RefChainPrim.H 2 0 ms mc,
         opLeaf Specie.RefChainPrim.H 0 1 i.slot (commit Specie.RefChainPrim.H i.coin),
         opLeaf Specie.RefChainPrim.H 1 1 o1.slot (commit Specie.RefChainPrim.H o1.coin),
         opLeaf Specie.RefChainPrim.H 1 1 o2.slot (commit Specie.RefChainPrim.H o2.coin)] := by
    have hone' : (tipBodyOf d).txs = [tx] := by show d.txs = [tx]; exact hone
    have hrel' : (tipBodyOf d).releases = [] := by show d.releases = []; exact hrel
    have htx : txOps Specie.RefChainPrim.H 1 tx
        = [opLeaf Specie.RefChainPrim.H 0 1 i.slot (commit Specie.RefChainPrim.H i.coin),
           opLeaf Specie.RefChainPrim.H 1 1 o1.slot (commit Specie.RefChainPrim.H o1.coin),
           opLeaf Specie.RefChainPrim.H 1 1 o2.slot (commit Specie.RefChainPrim.H o2.coin)] := by
      unfold txOps
      rw [hin, hout, hk]
      rfl
    unfold opTable
    rw [hone', hrel', hmat]
    show ([opLeaf Specie.RefChainPrim.H 2 0 ms mc] ++ (txOps Specie.RefChainPrim.H 1 tx ++ [])) ++ []
        = [opLeaf Specie.RefChainPrim.H 2 0 ms mc,
           opLeaf Specie.RefChainPrim.H 0 1 i.slot (commit Specie.RefChainPrim.H i.coin),
           opLeaf Specie.RefChainPrim.H 1 1 o1.slot (commit Specie.RefChainPrim.H o1.coin),
           opLeaf Specie.RefChainPrim.H 1 1 o2.slot (commit Specie.RefChainPrim.H o2.coin)]
    simp [htx]
  rw [hops]
  rfl

theorem tipExecOf_canonical (ms islot o1slot o2slot : Nat) (mc ic o1c o2c : Word) :
    Specie.Block.PowHeaderRel.RootCanonical (tipExecOf ms islot o1slot o2slot mc ic o1c o2c) := by
  refine Specie.Block.PowHeaderRel.rootCanonical_of_lt_order (fun i => ?_)
  obtain ⟨h0, h1⟩ := Specie.Machines.FieldCollision.pz_canon _ _ i
  refine ⟨h0, ?_⟩
  have hord : ((Specie.Machines.PowSpec.ORDER : Nat) : Int) = 2130706433 := by
    unfold Specie.Machines.PowSpec.ORDER; norm_num
  rw [hord]; exact h1

theorem tip_execution_root (ms islot o1slot o2slot : Nat)
    {mcA icA o1cA o2cA : Array Specie.Poseidon2.K} {mc ic o1c o2c : Word}
    (hm : Holds mcA mc) (hi : Holds icA ic) (h1 : Holds o1cA o1c) (h2 : Holds o2cA o2c)
    (hexec : powDigestBytesA (tipExecA ms islot o1slot o2slot mcA icA o1cA o2cA)
      = (Specie.RefChainRegtestHistory.rawAt 10).executionRoot) :
    tipHdr.executionRoot = tipExecOf ms islot o1slot o2slot mc ic o1c o2c := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48 (tipExecOf ms islot o1slot o2slot mc ic o1c o2c)
      = (Specie.RefChainRegtestHistory.rawAt 10).executionRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes,
        ← powDigestBytesA_eq (tipExecA_holds ms islot o1slot o2slot hm hi h1 h2)
            (fun i => Specie.Machines.FieldCollision.pz_canon _ _ i), hexec]
  show Specie.Block.PowHeaderRel.wordOfRoot (Specie.RefChainRegtestHistory.rawAt 10).executionRoot = _
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48
    (tipExecOf_canonical ms islot o1slot o2slot mc ic o1c o2c)]

/-! ### `pow` — GENERAL IN THE TARGET, which the corpus's version is not

`RefChainPowStage.powValid_of_precommit_bytes` pins `targetOfNBits r.nBits = some (2 ^ 232)`: the two-block
fixture mines at `MAX_TARGET`. This chain mines at the ANCHOR's `nBits`, read from `difficulty_kats.json`,
whose target is nothing like `2 ^ 232` — so the corpus lemma does not apply and a target-general one is
required rather than merely convenient. Everything else is that lemma's argument, unchanged: the preimage
is `powPreimage`'s construction over the precommit, the precommit EXISTS because the roots are canonical,
and its bytes come from the Array twin because the spec fold does not finish.

Blake3 is not a hypothesis here but a 32-byte comparison the probe runs — 3 ms compiled, against ~29 s in
the kernel, which is why `pow` costs nothing once the precommit is Array-routed. -/

theorem tip_pow {a : Array Specie.Poseidon2.K} {T : Nat}
    (W : Specie.Machines.PowSpec.HeaderWF (Specie.RefChainRegtestHistory.rawAt 10))
    (C : Specie.Machines.PowSpec.RootsCanonical (Specie.RefChainRegtestHistory.rawAt 10))
    (ha : Specie.PowEval.powDigestA (Specie.RefChainRegtestHistory.rawAt 10) = some a)
    (ht : Specie.Machines.PowSpec.targetOfNBits (Specie.RefChainRegtestHistory.rawAt 10).nBits = some T)
    (hmeet : Specie.Machines.PowSpec.meetsTarget (Specie.Machines.PowSpec.leToNat
      (Specie.Machines.Blake3.blake3Chunk
        (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
          ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
          ++ Specie.Machines.PowSpec.serializePrefix (Specie.RefChainRegtestHistory.rawAt 10)
          ++ Specie.PowEval.powDigestBytesA a))) T) :
    Specie.Block.PowHeaderRel.powValidOfModel (Specie.RefChainRegtestHistory.hdrOf 10) := by
  obtain ⟨d, hd⟩ := Specie.Machines.PowSpec.powDigest_isSome C
  show Specie.Block.PowHeaderRel.powValidOfModel
    (Specie.Block.PowHeaderRel.modelOfRaw (Specie.RefChainRegtestHistory.rawAt 10) ((130 : Nat) : Int))
  refine (Specie.Block.PowHeaderRel.powValidOfModel_modelOfRaw
      (Specie.RefChainRegtestHistory.rawAt 10) W ((130 : Nat) : Int)).mpr
    ⟨W, Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
        ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
        ++ Specie.Machines.PowSpec.serializePrefix (Specie.RefChainRegtestHistory.rawAt 10)
        ++ Specie.Machines.PowSpec.powDigestBytes d, T, ?_, ht, ?_⟩
  · unfold Specie.Machines.PowSpec.powPreimage; rw [hd]; rfl
  · rw [Specie.PowEval.powDigestBytesA_eq_model _ ha hd] at hmeet
    show Specie.Machines.PowSpec.meetsTarget (Specie.Machines.PowSpec.leToNat (Specie.Machines.Blake3.blake3Chunk
      (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
        ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
        ++ Specie.Machines.PowSpec.serializePrefix (Specie.RefChainRegtestHistory.rawAt 10)
        ++ Specie.Machines.PowSpec.powDigestBytes d))) T
    exact hmeet


def powOkB : Bool :=
  Specie.Machines.PowSpec.headerWFB (Specie.RefChainRegtestHistory.rawAt 10)
  && Specie.Machines.PowSpec.rootsCanonicalB (Specie.RefChainRegtestHistory.rawAt 10)
  && (match Specie.PowEval.powDigestA (Specie.RefChainRegtestHistory.rawAt 10),
            Specie.Machines.PowSpec.targetOfNBits (Specie.RefChainRegtestHistory.rawAt 10).nBits with
      | some a, some T =>
          decide (Specie.Machines.PowSpec.meetsTarget (Specie.Machines.PowSpec.leToNat
            (Specie.Machines.Blake3.blake3Chunk
              (Specie.Machines.PowSpec.beBytes4 Specie.Machines.PowSpec.DOM_POW_OUTER
                ++ Specie.Machines.PowSpec.leBytes4 Specie.Machines.PowSpec.PREFIX_LEN
                ++ Specie.Machines.PowSpec.serializePrefix (Specie.RefChainRegtestHistory.rawAt 10)
                ++ Specie.PowEval.powDigestBytesA a))) T)
      | _, _ => false)

theorem tip_pow_of_powOkB (h : powOkB = true) :
    Specie.Block.PowHeaderRel.powValidOfModel (Specie.RefChainRegtestHistory.hdrOf 10) := by
  unfold powOkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hw, hc⟩, hrest⟩ := h
  cases hA : Specie.PowEval.powDigestA (Specie.RefChainRegtestHistory.rawAt 10) with
  | none => rw [hA] at hrest; exact absurd hrest (by simp)
  | some a =>
    cases hT : Specie.Machines.PowSpec.targetOfNBits (Specie.RefChainRegtestHistory.rawAt 10).nBits with
    | none => rw [hA, hT] at hrest; exact absurd hrest (by simp)
    | some T =>
      rw [hA, hT] at hrest
      exact tip_pow (Specie.Machines.PowSpec.headerWFB_iff.mp hw)
        (Specie.Machines.PowSpec.rootsCanonicalB_iff.mp hc) hA hT (of_decide_eq_true hrest)

def powTargetDiscriminates : Bool :=
  match Specie.Machines.PowSpec.targetOfNBits (Specie.RefChainRegtestHistory.rawAt 10).nBits with
  | some T => !decide (Specie.Machines.PowSpec.meetsTarget
      (Specie.Machines.PowSpec.leToNat (Specie.Machines.Blake3.blake3Chunk (List.replicate 348 0))) T)
  | none => false

end Specie.RefChainRegtestTip
