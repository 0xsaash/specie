/-!
Discharges block 2's parent-context fields over a real parent, block 1.
RefChainFields treats block 1 with genesis as parent, where most context fields are degenerate. Here
block 2's context has a two-entry ancestor list, a decoded non-empty parent body, the ASERT
branch of difficulty, and a concrete ring, so each field has content.
The parent_bridge field is not discharged: the bridge stays an opaque parameter.
The bundle at the end is conditional on seven named premises: the Q pin, two PoW preimage
identifications, two Blake3 identifier values, and two Poseidon2 root comparisons.
Nothing here executes those; they are where executed evidence enters.
-/

namespace Specie.RefChainParent

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel
open Specie.PermEval Specie.DigEval Specie.PowEval Specie.BridgeEval
open Specie.RingModel (RingM ringRootM ringStepM slotOf)
open Specie.RefChainChainFixture Specie.RefChainPrim Specie.RefChainNative


/-- The median of a nonempty list is one of its elements, without sorting by hand. -/
theorem median_mem {l : List Int} (hne : l ≠ []) : median l ∈ l := by
  have hp : List.Perm (l.mergeSort fun a b => decide (a ≤ b)) l := List.mergeSort_perm l _
  have hlen : (l.mergeSort fun a b => decide (a ≤ b)).length = l.length := hp.length_eq
  have hpos : 0 < l.length := by
    cases l with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hlt : l.length / 2 < (l.mergeSort fun a b => decide (a ≤ b)).length := by
    rw [hlen]; omega
  unfold median
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  exact hp.mem_iff.mp (List.getElem_mem hlt)

/-- The time check holds for any ancestor window whose timestamps are all below the child's. -/
theorem time_of_all_below {hdr : Header} {anc : List Header} (hne : (anc.take 11) ≠ [])
    (hall : ∀ a ∈ anc.take 11, a.nTime < hdr.nTime) :
    median ((anc.take 11).map Header.nTime) < hdr.nTime := by
  have hne' : ((anc.take 11).map Header.nTime) ≠ [] := by
    simpa using hne
  obtain ⟨a, ha, hav⟩ := List.mem_map.mp (median_mem hne')
  rw [← hav]
  exact hall a ha


/-- Block 2's context: block 1 is the parent, with its decoded body and model ring. -/
def ctx2 {B : Type} (bridge : B) : Context Sg RingM B :=
  { parent := b1Hdr, older := [gHdr], parentBody := Specie.RefChainDecode.b1BodyC,
    ring := Specie.RefChainRingTwin.ring1, bridge := bridge }


/-- Block 2's height is its parent's height plus one. -/
theorem nc_height_b2 {B : Type} (bridge : B) :
    b2Hdr.height = (ctx2 bridge).parent.height + 1 := model_height_step.2

/-- The ancestor list ends at genesis, whose height 0 is read. -/
theorem vp_covered_b2 {B : Type} (bridge : B) :
    (((ctx2 bridge).parent :: (ctx2 bridge).older).getLast?).map Header.height = some 0 := rfl

/-- Block 1's header commits its decoded body. -/
theorem vp_parent_body_b2 {B : Type} (bridge : B) :
    (ctx2 bridge).parent.payloadRoot = H.payloadRoot (ctx2 bridge).parentBody.words :=
  Specie.RefChainDecode.nc_payload_b1_constructed

/-- The parent body parses to its own components. -/
theorem vp_parent_parses_b2 {B : Type} (bridge : B) :
    Specie.RefChainPrim.decodeC (ctx2 bridge).parent.rulesVersion (ctx2 bridge).parentBody.words
      = some ((ctx2 bridge).parentBody.coinbase.map (fun c => (c.amount, c.owner)),
              (ctx2 bridge).parentBody.matured.map (·.2), (ctx2 bridge).parentBody.txs,
              (ctx2 bridge).parentBody.releases) :=
  Specie.RefChainDecode.nc_parses_b1

theorem vp_parent_parses_checked_b2 {B : Type} (bridge : B) :
    Specie.Machines.DecodeRefinement.decodeCheckedBody Specie.RefChainPrim.decodeC
        (ctx2 bridge).parent.rulesVersion (ctx2 bridge).parentBody.words
      = some ((ctx2 bridge).parentBody.coinbase.map (fun c => (c.amount, c.owner)),
              (ctx2 bridge).parentBody.matured.map (·.2), (ctx2 bridge).parentBody.txs,
              (ctx2 bridge).parentBody.releases) :=
  Specie.RefChainDecode.nc_parses_checked_b1

/-- Every timestamp in block 2's window is below block 2's timestamp. -/
theorem window_times_b2 {B : Type} (bridge : B) :
    ∀ a ∈ ((ctx2 bridge).parent :: (ctx2 bridge).older).take 11, a.nTime < b2Hdr.nTime := by
  intro a ha
  have : a = b1Hdr ∨ a = gHdr := by
    simpa [ctx2] using ha
  rcases this with h | h <;> subst h <;> decide

/-- Block 2's time check, through time_of_all_below. -/
theorem nc_time_b2 {B : Type} (bridge : B) :
    median ((((ctx2 bridge).parent :: (ctx2 bridge).older).take 11).map Header.nTime)
      < b2Hdr.nTime :=
  time_of_all_below (by simp [ctx2]) (window_times_b2 bridge)


theorem b1_payload_len : H.payloadLen Specie.RefChainDecode.b1BodyC.words = 69 := by decide

theorem b2_base_fee : b2Hdr.baseFee = 2 := by decide

/-- Block 2's base fee follows from block 1's own fee, occupancy and load. -/
theorem vp_base_fee_b2 {B : Type} (bridge : B) :
    b2Hdr.baseFee
      = H.baseFeeNext (ctx2 bridge).parent.baseFee
          (H.payloadLen (ctx2 bridge).parentBody.words)
          (H.blockLoad (ctx2 bridge).parentBody.coinbase.length
            (totalInputs (ctx2 bridge).parentBody)
            (totalOutputs (ctx2 bridge).parentBody)
            (countKind (ctx2 bridge).parentBody 2)
            (countKind (ctx2 bridge).parentBody 3)
            (ctx2 bridge).parentBody.releases.length) := by
  simp only [ctx2]
  rw [b2_base_fee, Specie.RefChainFields.b1_base_fee, b1_payload_len]
  decide


theorem b1_touches_no_state_slots :
    consumedSlots Specie.RefChainDecode.b1BodyC = [] ∧ writtenSlots Specie.RefChainDecode.b1BodyC = [] := by
  constructor <;> rfl

theorem exported_state_root_is_the_header_field :
    gRaw.stateRoot = stateRoot ∧ b1Raw.stateRoot = stateRoot ∧ b2Raw.stateRoot = stateRoot := by decide


theorem b1_body_is_coinbase_only :
    Specie.RefChainDecode.b1BodyC.txs = [] ∧ Specie.RefChainDecode.b1BodyC.matured = []
      ∧ Specie.RefChainDecode.b1BodyC.releases = [] := ⟨rfl, rfl, rfl⟩

theorem b1_nextState_is_empty :
    Specie.Protocol.ExecLink.nextState H emptyState Specie.RefChainDecode.b1BodyC = emptyState := by
  unfold Specie.Protocol.ExecLink.nextState
  rw [b1_body_is_coinbase_only.1, b1_body_is_coinbase_only.2.1, b1_body_is_coinbase_only.2.2]
  rfl


-- Used only to show nextState is not vacuously the identity: a matured insert moves the state.
def maturedBody : Body Sg :=
  { coinbase := [], txs := [], releases := [], matured := [(fun _ => (1 : Int), 0)], words := [] }

theorem nextState_moves_on_a_matured_insert :
    Specie.Protocol.ExecLink.nextState H emptyState maturedBody ≠ emptyState := by
  intro h
  exact absurd (congrFun (congrFun h 0) (⟨0, by omega⟩ : Fin 12)) (by decide)


theorem stateLadder_canon (i : Fin 12) :
    Specie.Machines.FieldCollision.Canon (levelUp Specie.Poseidon2.PZ 30 ZERO i) :=
  Specie.RefChainStateTwin.levelUp_canon 29 ZERO i

theorem stateLadder_canonical :
    RootCanonical (levelUp Specie.Poseidon2.PZ 30 ZERO) := by
  refine rootCanonical_of_lt_order (fun i => ?_)
  obtain ⟨h0, h1⟩ := stateLadder_canon i
  refine ⟨h0, ?_⟩
  have hord : ((Specie.Machines.PowSpec.ORDER : Nat) : Int) = 2130706433 := by
    unfold Specie.Machines.PowSpec.ORDER; norm_num
  rw [hord]
  exact h1

theorem ladder30_bytes :
    powDigestBytesA (Specie.RefChainStateTwin.levelUpA 30 (toA12 ZERO))
      = powDigestBytes (levelUp Specie.Poseidon2.PZ 30 ZERO) :=
  Specie.RefChainStateTwin.ladder_bytes 29 ZERO

/-- The parent's state root is the empty state tree's root, given the executed ladder comparison. -/
theorem vp_parent_state_b2 {B : Type} (bridge : B)
    (hexec : powDigestBytesA (Specie.RefChainStateTwin.levelUpA 30 (toA12 ZERO)) = stateRoot) :
    H.treeRoot emptyState = (ctx2 bridge).parent.stateRoot := by
  have hb : rootBytes48 (levelUp Specie.Poseidon2.PZ 30 ZERO) = b1Raw.stateRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes, ← ladder30_bytes, hexec]
    exact exported_state_root_is_the_header_field.2.1.symm
  show H.treeRoot emptyState = wordOfRoot b1Raw.stateRoot
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48 stateLadder_canonical, empty_state_root]

/-- The parent header commits the state that block 1's execution produced. -/
theorem vp_parent_state_is_block_1_exit {B : Type} (bridge : B)
    (hexec : powDigestBytesA (Specie.RefChainStateTwin.levelUpA 30 (toA12 ZERO)) = stateRoot) :
    H.treeRoot (Specie.Protocol.ExecLink.nextState H emptyState Specie.RefChainDecode.b1BodyC)
      = (ctx2 bridge).parent.stateRoot := by
  rw [b1_nextState_is_empty]
  exact vp_parent_state_b2 bridge hexec

/-- The model ring root equals the parent header's ring root, given the executed comparison. -/
theorem vp_parent_ring_b2 {B : Type} (bridge : B)
    (hring : powDigestBytesA (Specie.RefChainRingTwin.subR Specie.RefChainRingTwin.leafA1 [slotOf 7 1] 7 0) = ringRootB1) :
    ringRootM 7 Specie.Poseidon2.PZ (ctx2 bridge).ring = (ctx2 bridge).parent.ringRoot :=
  (Specie.RefChainRingTwin.b1_ringRoot_is_the_model_root hring).symm


/-- Block 2's prev link equals block 1's header identifier, given block 1's hash fact. -/
theorem prev_of_hash_fact_b2 (pre : List Nat) (hpre : powPreimage b1Raw = some pre)
    (hhash : Specie.Machines.Blake3.blake3Chunk pre = b1Id) : b2Hdr.prevId = headerIdOf b1Hdr := by
  rw [model_prev_is_the_exported_id.2]
  show digestWord b1Id = headerIdOf (modelOfRaw b1Raw 1)
  rw [headerIdOf_modelOfRaw b1Raw b1Raw_wf 1]
  simp only [hpre, hhash]

/-- Block 2's prev check against its context's parent. -/
theorem nc_prev_b2 {B : Type} (bridge : B) (pre : List Nat) (hpre : powPreimage b1Raw = some pre)
    (hhash : Specie.Machines.Blake3.blake3Chunk pre = b1Id) :
    b2Hdr.prevId = headerIdOf (ctx2 bridge).parent :=
  prev_of_hash_fact_b2 pre hpre hhash

/-- The ancestor list is a linked chain, with the identifier link from block 1 to genesis. -/
theorem vp_chain_b2 {B : Type} (bridge : B) (pre : List Nat) (hpre : powPreimage gRaw = some pre)
    (hhash : Specie.Machines.Blake3.blake3Chunk pre = genesisId) :
    Chain headerIdOf ((ctx2 bridge).parent :: (ctx2 bridge).older) :=
  ⟨⟨prev_of_hash_fact pre hpre hhash, model_height_step.1⟩, trivial⟩


theorem nc_difficulty_b2_both {B : Type} (bridge : B) (Q : Params)
    (hQ : Q.MAX_TARGET_NBITS = (Specie.Block.AsertSpec.compactEncode Specie.Block.AsertSpec.katAnchorTarget : Int)) :
    (2 ≤ b2Hdr.height → ∀ a ∈ (ctx2 bridge).parent :: (ctx2 bridge).older, a.height = 1 →
        b2Hdr.nBits = H.asertNbits a.nTime (ctx2 bridge).parent.nTime (ctx2 bridge).parent.height)
      ∧ (b2Hdr.height < 2 → b2Hdr.nBits = Q.MAX_TARGET_NBITS) := by
  refine ⟨fun _ a ha hh => ?_, fun h => absurd h (by decide)⟩
  have : a = b1Hdr ∨ a = gHdr := by simpa [ctx2] using ha
  rcases this with h | h
  · subst h; exact Specie.RefChainFields.nc_difficulty_b2
  · subst h; exact absurd hh (by decide)

/-- The height-1 anchor exists in the authenticated ancestor list. -/
theorem difficulty_anchor_b2 {B : Type} (bridge : B) (Q : Params)
    (hQ : Q.MAX_TARGET_NBITS = (Specie.Block.AsertSpec.compactEncode Specie.Block.AsertSpec.katAnchorTarget : Int))
    (pre : List Nat) (hpre : powPreimage gRaw = some pre)
    (hhash : Specie.Machines.Blake3.blake3Chunk pre = genesisId) :
    ∃ a ∈ (ctx2 bridge).parent :: (ctx2 bridge).older,
      a.height = 1 ∧ b2Hdr.nBits
        = H.asertNbits a.nTime (ctx2 bridge).parent.nTime (ctx2 bridge).parent.height :=
  Chain.difficulty_anchor (H := H) (ctx2 bridge).parent b2Hdr (ctx2 bridge).older
    (vp_chain_b2 bridge pre hpre hhash) (vp_covered_b2 bridge) (nc_height_b2 bridge)
    (nc_difficulty_b2_both bridge Q hQ).1 (by decide)


theorem bridge_root_is_unchanged :
    gRaw.bridgeRoot = b1Raw.bridgeRoot ∧ b1Raw.bridgeRoot = b2Raw.bridgeRoot := by decide


theorem parent_context_fields_b2 {B : Type} (bridge : B) (Q : Params)
    (hQ : Q.MAX_TARGET_NBITS = (Specie.Block.AsertSpec.compactEncode Specie.Block.AsertSpec.katAnchorTarget : Int))
    (preG : List Nat) (hpreG : powPreimage gRaw = some preG)
    (hhashG : Specie.Machines.Blake3.blake3Chunk preG = genesisId)
    (pre1 : List Nat) (hpre1 : powPreimage b1Raw = some pre1)
    (hhash1 : Specie.Machines.Blake3.blake3Chunk pre1 = b1Id)
    (hstate : powDigestBytesA (Specie.RefChainStateTwin.levelUpA 30 (toA12 ZERO)) = stateRoot)
    (hring : powDigestBytesA (Specie.RefChainRingTwin.subR Specie.RefChainRingTwin.leafA1 [slotOf 7 1] 7 0) = ringRootB1) :
    Chain headerIdOf ((ctx2 bridge).parent :: (ctx2 bridge).older)
  ∧ (((ctx2 bridge).parent :: (ctx2 bridge).older).getLast?).map Header.height = some 0
  ∧ (ctx2 bridge).parent.payloadRoot = H.payloadRoot (ctx2 bridge).parentBody.words
  ∧ Specie.Machines.DecodeRefinement.decodeCheckedBody Specie.RefChainPrim.decodeC
      (ctx2 bridge).parent.rulesVersion (ctx2 bridge).parentBody.words
      = some ((ctx2 bridge).parentBody.coinbase.map (fun c => (c.amount, c.owner)),
              (ctx2 bridge).parentBody.matured.map (·.2), (ctx2 bridge).parentBody.txs,
              (ctx2 bridge).parentBody.releases)
  ∧ H.treeRoot emptyState = (ctx2 bridge).parent.stateRoot
  ∧ H.treeRoot (Specie.Protocol.ExecLink.nextState H emptyState Specie.RefChainDecode.b1BodyC)
      = (ctx2 bridge).parent.stateRoot
  ∧ ringRootM 7 Specie.Poseidon2.PZ (ctx2 bridge).ring = (ctx2 bridge).parent.ringRoot
  ∧ b2Hdr.height = (ctx2 bridge).parent.height + 1
  ∧ b2Hdr.prevId = headerIdOf (ctx2 bridge).parent
  ∧ median ((((ctx2 bridge).parent :: (ctx2 bridge).older).take 11).map Header.nTime) < b2Hdr.nTime
  ∧ b2Hdr.baseFee = H.baseFeeNext (ctx2 bridge).parent.baseFee
      (H.payloadLen (ctx2 bridge).parentBody.words)
      (H.blockLoad (ctx2 bridge).parentBody.coinbase.length
        (totalInputs (ctx2 bridge).parentBody) (totalOutputs (ctx2 bridge).parentBody)
        (countKind (ctx2 bridge).parentBody 2) (countKind (ctx2 bridge).parentBody 3)
        (ctx2 bridge).parentBody.releases.length)
  ∧ ((2 ≤ b2Hdr.height → ∀ a ∈ (ctx2 bridge).parent :: (ctx2 bridge).older, a.height = 1 →
        b2Hdr.nBits = H.asertNbits a.nTime (ctx2 bridge).parent.nTime (ctx2 bridge).parent.height)
      ∧ (b2Hdr.height < 2 → b2Hdr.nBits = Q.MAX_TARGET_NBITS))
  ∧ (∃ a ∈ (ctx2 bridge).parent :: (ctx2 bridge).older,
      a.height = 1 ∧ b2Hdr.nBits
        = H.asertNbits a.nTime (ctx2 bridge).parent.nTime (ctx2 bridge).parent.height) :=
  ⟨vp_chain_b2 bridge preG hpreG hhashG, vp_covered_b2 bridge, vp_parent_body_b2 bridge,
   vp_parent_parses_checked_b2 bridge, vp_parent_state_b2 bridge hstate,
   vp_parent_state_is_block_1_exit bridge hstate, vp_parent_ring_b2 bridge hring,
   nc_height_b2 bridge, nc_prev_b2 bridge pre1 hpre1 hhash1, nc_time_b2 bridge,
   vp_base_fee_b2 bridge, nc_difficulty_b2_both bridge Q hQ,
   difficulty_anchor_b2 bridge Q hQ preG hpreG hhashG⟩

end Specie.RefChainParent
