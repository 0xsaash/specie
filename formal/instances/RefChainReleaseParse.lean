import Specie.Block.BatchPayload
import Specie.Block.ReleaseWireParse
import Specie.RefChainTxParse

/-!
The release-capable body decoder for the reference chain, the `Prim` over it, and the transport
of the transaction-capable chain onto it. Earlier blocks use the transaction decoder. For the
release at height 132, `decodeFixtureAt` parses the K=32 gross release records and covering batch
witnesses with `BatchPayload.parseTail`; the singleton-batch adapter derives net at the inclusion
height. The release payload leaf commits the gross amount, slot, batch count and witness.
`decodeOfWordsRel_of_tx` and `validBlock_rel` transport earlier blocks to the release-capable
primitive. Cross-implementation checks compare this fixture's roots and fields with the native
producer. Hand-written, not generated.
-/


namespace Specie.RefChainReleaseParse

open Specie.Protocol Specie.Machines.LockAuth
open Specie.CV2 (BodyBytes Decoded WireWitness)
open Specie.Block.BodyWireDecode (take? leNat decodeBodyExact payloadVbytesOf)

/-- Size cap on a release proof (512 KiB), matching the native witness parser. -/
def MAX_RELEASE_PROOF_BYTES : Nat := 524288
def MAX_RELEASE_VK_BYTES : Nat := 262144

/-- Decodes a body; at the release height it enforces the one-item batch layout. -/
def decodeFixtureAt (height : Int) (Q : Params) (Hb : Prim) (aMax : Nat) (bs : BodyBytes) :
    Option (Decoded Specie.Protocol.SigVerifyInst.SigWitness) := do
  let (d,rest) ← Specie.Block.BodyWireDecode.decodeBody Specie.RefChainPrim.wordOf48 aMax (fun bytes => do
    let ((slots, txs), tailBytes) ← Specie.RefChainTxParse.midDecTx Q Hb bytes
    let tail ← Specie.Block.BatchPayload.parseTail Q tailBytes
    guard (tail.batches.all (fun b => b.count == 1))
    return (⟨slots,txs,tail.records.map (fun r => r.atHeight Q Hb height),tail.batches.map (·.witness)⟩, [])) bs
  guard rest.isEmpty
  return d

def leafEncRel : Specie.CV2.LeafEnc Specie.Protocol.SigVerifyInst.SigWitness :=
  { Specie.RefChainTxParse.leafEncTx with releaseLeaf := fun r w => Specie.CV2.Inst.batchReleaseLeafC r 1 w }

/-- Release-capable decode: the transaction decoder first, the release decoder if it fails. -/
def decodeOfWordsRel (Q : Params) (Hb : Prim) (ws : List Word) : Option (Decoded Specie.Protocol.SigVerifyInst.SigWitness) :=
  match Specie.RefChainTxParse.decodeOfWordsTx Q Hb ws with
  | some d => some d
  | none => (Specie.RefChainPrim.bytesOfWords? ws).bind (decodeFixtureAt 132 Q Hb 4294967295)

def decodeCTxRel (Q : Params) (Hb : Prim) (_rulesVersion : Nat) (ws : List Word) :
    Option (List (Int × Word) × List Nat × List (Tx Specie.Protocol.SigVerifyInst.SigWitness) × List Release) :=
  (decodeOfWordsRel Q Hb ws).map Decoded.projected

-- spec: def:release
/-- The bridge-derived release salt `h2(nf, [DOM_BRIDGE_SALT, 0^11])`. -/
def relSalt (nf : Word) : Word :=
  Specie.RefChainPrim.H.P nf (Specie.Machines.BridgeModel.limb0 Specie.RefChainPrim.DOM_BRIDGE_SALT)

/-- The `Prim` of the release tip: `Htx` with release-capable payload fields and a real salt. -/
def Hrel (Q : Params) : Prim :=
  { Specie.RefChainTxParse.Htx Q with
    payloadLen := fun ws =>
      match decodeOfWordsRel Q Specie.RefChainPrim.H ws with
      | none => 0
      | some d => Specie.Block.BodyWireDecode.payloadVbytesOf d
    payloadRoot := fun ws =>
      match decodeOfWordsRel Q Specie.RefChainPrim.H ws with
      | none => ZERO
      | some d =>
        Specie.CV2.payloadRootOf leafEncRel (Specie.CV2.Inst.mthOf Specie.RefChainPrim.embW) d
    releaseSalt := relSalt }


theorem decodeOfWordsRel_of_tx {Q : Params} {Hb : Prim} {ws : List Word} {d : Decoded Specie.Protocol.SigVerifyInst.SigWitness}
    (h : Specie.RefChainTxParse.decodeOfWordsTx Q Hb ws = some d) : decodeOfWordsRel Q Hb ws = some d := by
  simp [decodeOfWordsRel, h]

theorem decodeCTxRel_of_tx {Q : Params} {Hb : Prim} {rv : Nat} {ws : List Word} {d : Decoded Specie.Protocol.SigVerifyInst.SigWitness}
    (h : Specie.RefChainTxParse.decodeOfWordsTx Q Hb ws = some d) :
    decodeCTxRel Q Hb rv ws = Specie.RefChainTxParse.decodeCTx Q Hb rv ws := by
  simp [decodeCTxRel, Specie.RefChainTxParse.decodeCTx, decodeOfWordsRel_of_tx h, h]

theorem payloadLen_rel_of_tx {Q : Params} {ws : List Word} {d : Decoded Specie.Protocol.SigVerifyInst.SigWitness}
    (h : Specie.RefChainTxParse.decodeOfWordsTx Q Specie.RefChainPrim.H ws = some d) :
    (Hrel Q).payloadLen ws = (Specie.RefChainTxParse.Htx Q).payloadLen ws := by
  simp [Hrel, Specie.RefChainTxParse.Htx, decodeOfWordsRel_of_tx h, h]

/-- A section read by an always-failing decoder is the empty list. -/
theorem sectionOpt_fail {α : Type} {bs : BodyBytes} {rest : BodyBytes} {ys : List α}
    (h : Specie.Block.BodyWireDecode.sectionOpt (fun _ => (none : Option (List α × BodyBytes))) bs = some (ys, rest)) : ys = [] := by
  unfold Specie.Block.BodyWireDecode.sectionOpt at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
  · simp at h

/-- The transaction-capable decoder never produces a release. -/
theorem decodeOfWordsTx_releases {Q : Params} {Hb : Prim} {ws : List Word} {d : Decoded Specie.Protocol.SigVerifyInst.SigWitness}
    (h : Specie.RefChainTxParse.decodeOfWordsTx Q Hb ws = some d) : d.releases = [] := by
  unfold Specie.RefChainTxParse.decodeOfWordsTx at h
  obtain ⟨bs, _, h2⟩ := Option.bind_eq_some_iff.mp h
  unfold Specie.RefChainTxParse.decodeFixtureTx decodeBodyExact Specie.Block.BodyWireDecode.decodeBodyFull at h2
  rcases hb : Specie.Block.BodyWireDecode.decodeBody Specie.RefChainPrim.wordOf48 4294967295
      (Specie.Block.BodyWireDecode.fullTail (Specie.RefChainTxParse.midDecTx Q Hb) (fun _ => none) (fun _ => none)) bs with _ | p
  · rw [hb] at h2; simp at h2
  · obtain ⟨d', rest⟩ := p
    rw [hb] at h2
    cases rest with
    | cons x xs => simp at h2
    | nil =>
      simp only [Option.some.injEq] at h2
      subst h2
      obtain ⟨r3, td, htl, _, _, hrel, _⟩ := Specie.Block.BodyWireDecode.decodeBody_tail_fields hb
      rw [hrel]
      unfold Specie.Block.BodyWireDecode.fullTail at htl
      rcases hm : Specie.RefChainTxParse.midDecTx Q Hb r3 with _ | pm
      · rw [hm] at htl; simp at htl
      · obtain ⟨⟨ms, txs⟩, r1⟩ := pm
        rw [hm] at htl
        simp only at htl
        rcases hs : Specie.Block.BodyWireDecode.sectionOpt (fun _ => (none : Option (List Release × BodyBytes))) r1 with _ | ps
        · rw [hs] at htl; simp at htl
        · obtain ⟨rs, r2⟩ := ps
          rw [hs] at htl
          simp only at htl
          have hrs := sectionOpt_fail hs
          rcases hw : Specie.Block.BodyWireDecode.sectionOpt (fun _ => (none : Option (List WireWitness × BodyBytes))) r2 with _ | pw
          · rw [hw] at htl; simp at htl
          · obtain ⟨ws', r3'⟩ := pw
            rw [hw] at htl
            simp only at htl
            split at htl
            · simp at htl
            · simp only [Option.some.injEq, Prod.mk.injEq] at htl
              rw [← htl.1]; exact hrs


theorem payloadRoot_rel_of_tx {Q : Params} {ws : List Word} {d : Decoded Specie.Protocol.SigVerifyInst.SigWitness}
    (h : Specie.RefChainTxParse.decodeOfWordsTx Q Specie.RefChainPrim.H ws = some d) :
    (Hrel Q).payloadRoot ws = (Specie.RefChainTxParse.Htx Q).payloadRoot ws := by
  have hempty := decodeOfWordsTx_releases h
  simp only [Hrel, Specie.RefChainTxParse.Htx, decodeOfWordsRel_of_tx h, h]
  unfold Specie.CV2.payloadRootOf Specie.CV2.payloadLeaves
  simp [hempty,leafEncRel]


abbrev SgW := Specie.Protocol.SigVerifyInst.SigWitness

/-- The chain's decoder over the transaction-capable parse. -/
noncomputable abbrev decTx : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx SgW) × List Release) :=
  Specie.Block.DecodeGate.decodeCheckedWire (Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)

/-- The chain's decoder over the release-capable parse. -/
noncomputable abbrev decRel : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx SgW) × List Release) :=
  Specie.Block.DecodeGate.decodeCheckedWire (decodeCTxRel Specie.RefChainPrim.Qprod Specie.RefChainPrim.H)

/-- A successful chain-decoder run is a successful transaction-capable decode. -/
theorem decTx_some {rv : Nat} {ws : List Word} {X : List (Int × Word) × List Nat × List (Tx SgW) × List Release}
    (h : decTx rv ws = some X) : ∃ d, Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H ws = some d := by
  unfold decTx Specie.Block.DecodeGate.decodeCheckedWire at h
  rcases hb : Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H rv ws with _ | p
  · rw [hb] at h; simp at h
  · unfold Specie.RefChainTxParse.decodeCTx at hb
    cases hd : Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H ws with
    | none => rw [hd] at hb; simp at hb
    | some d => exact ⟨d, rfl⟩

/-- A successful chain-decoder run never yields a release. -/
theorem decTx_releases {rv : Nat} {ws : List Word} {cb : List (Int × Word)} {mat : List Nat} {txs : List (Tx SgW)} {rel : List Release}
    (h : decTx rv ws = some (cb, mat, txs, rel)) : rel = [] := by
  unfold decTx Specie.Block.DecodeGate.decodeCheckedWire at h
  rcases hb : Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H rv ws with _ | p
  · rw [hb] at h; simp at h
  · obtain ⟨cb', mat', txs', rel'⟩ := p
    rw [hb] at h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      unfold Specie.RefChainTxParse.decodeCTx at hb
      cases hd : Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H ws with
      | none => rw [hd] at hb; simp at hb
      | some d =>
        rw [hd] at hb
        simp only [Option.map_some, Option.some.injEq, Specie.CV2.Decoded.projected, Prod.mk.injEq] at hb
        rw [← hb.2.2.2]
        exact decodeOfWordsTx_releases hd
    · simp at h

theorem decRel_eq {rv : Nat} {ws : List Word} {d : Decoded SgW}
    (hd : Specie.RefChainTxParse.decodeOfWordsTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H ws = some d) :
    decRel rv ws = decTx rv ws := by
  unfold decRel decTx Specie.Block.DecodeGate.decodeCheckedWire
  rw [decodeCTxRel_of_tx hd]

theorem runState_rel (Q : Params) (st : State) (txs : List (Tx SgW)) :
    ∀ k, runState (Hrel Q) st txs k = runState (Specie.RefChainTxParse.Htx Q) st txs k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runState, ih]
    rcases h : txs[k]? with _ | tx
    · simp [h]
    · simp only [h]
      rfl

theorem validTx_rel {Q : Params} {SigVerify : Word → Word → SgW → Prop} {height b : Int} {st run : State} {tx : Tx SgW}
    (V : ValidTx Q (Specie.RefChainTxParse.Htx Q) SigVerify height b st run tx) : ValidTx Q (Hrel Q) SigVerify height b st run tx :=
  { n_in := V.n_in, n_out := V.n_out, expiry := V.expiry, amounts := V.amounts, floor := V.floor, slots_in_range := V.slots_in_range,
    inputs_exist := V.inputs_exist, inputs_distinct := V.inputs_distinct, authorized := V.authorized, outputs_empty := V.outputs_empty,
    outputs_nonzero := V.outputs_nonzero, outputs_distinct := V.outputs_distinct, conservation := V.conservation, fee_ceiling := V.fee_ceiling,
    lock_amount := V.lock_amount, lock_chain := V.lock_chain, lock_commitment := V.lock_commitment, register_chain := V.register_chain }


/-- The bridge-op digest of a release-free body reads the `Prim` only through `P`. -/
theorem bridgeDigestM_P {H H' : Prim} (hP : H'.P = H.P) (txs : List (Tx SgW)) :
    Specie.Machines.BridgeModel.bridgeDigestM H' txs ([] : List Release) = Specie.Machines.BridgeModel.bridgeDigestM H txs ([] : List Release) := by
  simp only [Specie.Machines.BridgeModel.bridgeDigestM, Specie.Machines.BridgeModel.bridgeLeaves, Specie.Machines.BridgeModel.bridgeOps, opLeaf, hP, List.map_nil, List.append_nil]

/-- The op table of a release-free body reads the `Prim` only through `P`. -/
theorem opTable_P {H H' : Prim} (hP : H'.P = H.P) (b : Body SgW) (hrel : b.releases = []) : opTable H' b = opTable H b := by
  simp only [opTable, txOps, commit, opLeaf, hP, hrel, List.map_nil, List.append_nil]

/-- The bridge step of a release-free block is the same over `Hrel` as over `Htx`. -/
theorem bridgeStep_rel {Q : Params} {b b' : Specie.Machines.BridgeModel.BridgeM} {txs : List (Tx SgW)}
    (h : Specie.Machines.BridgeModel.BridgeStepM Q (Specie.RefChainTxParse.Htx Q) b txs [] b') :
    Specie.Machines.BridgeModel.BridgeStepM Q (Hrel Q) b txs [] b' := by
  obtain ⟨r1, ps1, ht, hc, hs⟩ := h
  refine ⟨r1, ps1, ht, fun rl hrl => by simp at hrl, ?_⟩
  simp only [Specie.Machines.BridgeModel.ReleasesStep] at hs ⊢
  rw [hs, bridgeDigestM_P (H := Specie.RefChainTxParse.Htx Q) (H' := Hrel Q) rfl]

open Specie.RingModel (RingM ringPopM ringStepM) in
open Specie.Machines.BridgeModel (BridgeM) in
/-- A release-free `ValidBlock` over `Htx` is also one over `Hrel`. -/
theorem validBlock_rel {SigVerify : Word → Word → SgW → Prop} {headerId : Header → Word} {PoWValid : Header → Prop}
    {ringRoot : RingM → Word} {bridgeRoot : BridgeM → Word} {ReleaseAccepted : BridgeM → Release → Prop}
    {ctx : Context SgW RingM BridgeM} {st : State} {hdr : Header} {body : Body SgW} {st' : State} {ring' : RingM} {bridge' : BridgeM}
    (V : ValidBlock Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) SigVerify headerId decTx PoWValid (ringPopM 7) (ringStepM 7) ringRoot
      (Specie.Machines.BridgeModel.BridgeStepM Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod)) bridgeRoot ReleaseAccepted
      ctx st hdr body st' ring' bridge') :
    ValidBlock Specie.RefChainPrim.Qprod (Hrel Specie.RefChainPrim.Qprod) SigVerify headerId decRel PoWValid (ringPopM 7) (ringStepM 7) ringRoot
      (Specie.Machines.BridgeModel.BridgeStepM Specie.RefChainPrim.Qprod (Hrel Specie.RefChainPrim.Qprod)) bridgeRoot ReleaseAccepted
      ctx st hdr body st' ring' bridge' := by
  obtain ⟨dp, hdp⟩ := decTx_some V.parent_parses
  obtain ⟨db, hdb⟩ := decTx_some V.parses
  have hrel : body.releases = [] := decTx_releases V.parses
  refine
    { chain := V.chain, covered := V.covered,
      parent_body := ?_, parent_parses := ?_, parent_state := V.parent_state, parent_ring := V.parent_ring, parent_bridge := V.parent_bridge,
      height := V.height, prev := V.prev, version := V.version, pow := V.pow, difficulty := V.difficulty, time := V.time,
      base_fee := ?_, parses := ?_, payload := ?_, size := V.size, capacity := V.capacity, cb_count := V.cb_count, cb_amounts := V.cb_amounts,
      cb_emission := V.cb_emission, cb_salt := V.cb_salt, cb_leaves := V.cb_leaves, matured_from_ring := V.matured_from_ring,
      ring := V.ring, ring_root := V.ring_root, txs := ?_, no_reuse := V.no_reuse, no_double_write := V.no_double_write,
      inserts_empty := V.inserts_empty, releases := V.releases, release_height := V.release_height, release_amounts := V.release_amounts,
      bridge := ?_, bridge_root := V.bridge_root, next_state := ?_, state_root := V.state_root, execution_root := ?_,
      bridge_count := V.bridge_count, bridge_position := V.bridge_position }
  · rw [payloadRoot_rel_of_tx hdp]; exact V.parent_body
  · rw [decRel_eq hdp]; exact V.parent_parses
  · rw [payloadLen_rel_of_tx hdp]; exact V.base_fee
  · rw [decRel_eq hdb]; exact V.parses
  · rw [payloadRoot_rel_of_tx hdb]; exact V.payload
  · intro k tx htx
    rw [runState_rel]
    exact validTx_rel (V.txs k tx htx)
  · have hbr := V.bridge
    rw [hrel] at hbr
    rw [hrel]
    exact bridgeStep_rel hbr
  · have h := V.next_state
    rw [hrel] at h ⊢
    simp only [List.foldl_nil] at h ⊢
    rw [runState_rel]
    exact h
  · rw [opTable_P (H := Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) (H' := Hrel Specie.RefChainPrim.Qprod) rfl body hrel]
    exact V.execution_root

open Specie.RingModel (RingM ringPopM ringStepM) in
open Specie.Machines.BridgeModel (BridgeM) in
/-- A `Chained` history over `Htx` of release-free blocks is also one over `Hrel`. -/
theorem chained_rel {SigVerify : Word → Word → SgW → Prop} {headerId : Header → Word} {PoWValid : Header → Prop}
    {ringRoot : RingM → Word} {bridgeRoot : BridgeM → Word} {ReleaseAccepted : BridgeM → Release → Prop}
    {g : Header} {st : State} {ring : RingM} {br : BridgeM} {sc : Specie.Protocol.SupplyLedger.StateCoins} {coins : Specie.Block.BlockComposition.RingCoins} {is : List Nat}
    {hdrN : Header} {st₂ : State} {ring₂ : RingM} {br₂ : BridgeM} {sc₂ : Specie.Protocol.SupplyLedger.StateCoins} {coins₂ : Specie.Block.BlockComposition.RingCoins} {osN : List Nat}
    {bs : List (Header × Body SgW × Nat)}
    (C : Specie.Protocol.ChainHistory.Chained 7 Specie.RefChainPrim.Qprod (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) SigVerify headerId decTx PoWValid
      ringRoot bridgeRoot ReleaseAccepted g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN bs) :
    Specie.Protocol.ChainHistory.Chained 7 Specie.RefChainPrim.Qprod (Hrel Specie.RefChainPrim.Qprod) SigVerify headerId decRel PoWValid
      ringRoot bridgeRoot ReleaseAccepted g st ring br sc coins is hdrN st₂ ring₂ br₂ sc₂ coins₂ osN bs := by
  induction C with
  | nil => exact Specie.Protocol.ChainHistory.Chained.nil _ _ _ _ _ _ _
  | step hpar hring hbr V hmaxcb hinz hrelnz hsa W tail ih =>
    rename_i prevHdr st0 ring0 br0 sc0 coins0 is0 ws0 os0 ctx hdr body Tgt st1 ring1 bridge1 hdrN1 st2 ring2 br2 sc2 coins2 osN1 bs1
    have hb : body.releases = [] := decTx_releases V.parses
    have hl : Specie.Protocol.SupplyLedger.nextLedger (Hrel Specie.RefChainPrim.Qprod) sc0 body (Specie.Protocol.SupplyBlock.mpsOf coins0 (Specie.RingModel.slotOf 7 hdr.height) body.matured)
        = Specie.Protocol.SupplyLedger.nextLedger (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) sc0 body (Specie.Protocol.SupplyBlock.mpsOf coins0 (Specie.RingModel.slotOf 7 hdr.height) body.matured) := by
      unfold Specie.Protocol.SupplyLedger.nextLedger
      rw [hb]
      simp only [List.foldl_nil]
    refine Specie.Protocol.ChainHistory.Chained.step hpar hring hbr (validBlock_rel V) hmaxcb hinz (fun r hrr => by rw [hb] at hrr; simp at hrr) hsa W ?_
    rw [hl]
    exact ih

end Specie.RefChainReleaseParse
