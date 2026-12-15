/-!
The `ValidBlock` instance for block 2 of the reference chain: the composition of all fields.
`ValidBlock` has 38 fields. Earlier files prove them piecewise; this file builds the structure,
so a field left out of the composition cannot go unnoticed.
Nothing is axiomatised: each field is discharged from earlier lemmas or taken as an explicit named
hypothesis of `validBlock_b2`, so the hypothesis list is the checked inventory of what remains.
There is no `sorry` and no new axiom.
The twenty premises are: nine agreements between the header and the `Params` record, four
parent preimage/BLAKE3 identifier facts, two of block 2's own precommit, and five Poseidon2
comparisons executed by the prim and ring lanes (state ladder, two ring roots, genesis bridge
root, coinbase commitment non-zero).
-/

namespace Specie.RefChainBlock

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel
open Specie.PermEval Specie.DigEval Specie.PowEval Specie.BridgeEval
open Specie.RingModel (RingM ringRootM ringStepM ringPopM slotOf)
open Specie.RefChainChainFixture Specie.RefChainPrim Specie.RefChainNative
open Specie.RefChainParent (ctx2 median_mem)


theorem b2_body_shape :
    Specie.RefChainDecode.b2BodyC.txs = [] ∧ Specie.RefChainDecode.b2BodyC.matured = []
      ∧ Specie.RefChainDecode.b2BodyC.releases = []
      ∧ Specie.RefChainDecode.b2BodyC.coinbase.length = 1 := ⟨rfl, rfl, rfl, rfl⟩

theorem b2_amount_is_the_rule :
    Specie.RefChainDecode.b2BodyC.coinbase.map Coin.amount = [H.emission 2] := by decide

theorem b2_salt_is_the_rule :
    ∀ k, ∀ c ∈ Specie.RefChainDecode.b2BodyC.coinbase[k]?, c.salt = H.coinbaseSalt 2 k := by
  intro k c hc
  match k, hc with
  | 0, hc => cases hc; rfl

theorem b2_size (Q : Params) (hQ : 73 ≤ Q.MAX_PAYLOAD) :
    H.payloadBytes Specie.RefChainDecode.b2BodyC.words ≤ Q.MAX_PAYLOAD := by
  show ((Specie.RefChainFields.b2Words.length : Nat) : Int) ≤ Q.MAX_PAYLOAD
  rw [show Specie.RefChainFields.b2Words.length = 73 from Specie.RefChainFields.word_lengths.2.2]
  exact_mod_cast hQ

theorem b2_capacity_load :
    blockCapacityLoadN Specie.RefChainDecode.b2BodyC.coinbase.length
      (totalInputs Specie.RefChainDecode.b2BodyC) (totalOutputs Specie.RefChainDecode.b2BodyC)
      (countKind Specie.RefChainDecode.b2BodyC 2) (countKind Specie.RefChainDecode.b2BodyC 3)
      Specie.RefChainDecode.b2BodyC.matured.length Specie.RefChainDecode.b2BodyC.releases.length = 1 := by decide

theorem b2_execution_root :
    b2Hdr.executionRoot = (opTable H Specie.RefChainDecode.b2BodyC).foldl H.P ZERO := by
  rw [show opTable H Specie.RefChainDecode.b2BodyC = [] from by
        simp [opTable, b2_body_shape.1, b2_body_shape.2.1, b2_body_shape.2.2.1]]
  show wordOfRoot b2Raw.executionRoot = ZERO
  rw [show b2Raw.executionRoot = List.replicate 48 0 from by decide]
  funext i
  fin_cases i <;> rfl

theorem b2_nextState_is_empty :
    Specie.Protocol.ExecLink.nextState H emptyState Specie.RefChainDecode.b2BodyC = emptyState := by
  unfold Specie.Protocol.ExecLink.nextState
  rw [b2_body_shape.1, b2_body_shape.2.1, b2_body_shape.2.2.1]
  rfl

theorem b2_state_root
    (hstate : powDigestBytesA (Specie.RefChainStateTwin.levelUpA 30 (toA12 ZERO)) = stateRoot) :
    b2Hdr.stateRoot = H.treeRoot emptyState := by
  have hb : rootBytes48 (levelUp Specie.Poseidon2.PZ 30 ZERO) = b2Raw.stateRoot := by
    rw [← Specie.RefChainRingTwin.digestBytes_is_rootBytes, ← Specie.RefChainParent.ladder30_bytes, hstate]
    exact Specie.RefChainParent.exported_state_root_is_the_header_field.2.2.symm
  show wordOfRoot b2Raw.stateRoot = _
  rw [← hb, Specie.RefChainRingTwin.wordOfRoot_rootBytes48 Specie.RefChainParent.stateLadder_canonical,
      empty_state_root]

theorem b2_matured_from_ring :
    Specie.RefChainDecode.b2BodyC.matured.map (·.1) = ringPopM 7 Specie.RefChainRingTwin.ring1 2 := by
  rw [b2_body_shape.2.1]
  show [] = (if slotOf 7 2 = slotOf 7 1 then [commit H Specie.RefChainRingTwin.cb1]
             else Specie.RefChainRingTwin.ringG (slotOf 7 2))
  rw [if_neg (by decide : ¬ (slotOf 7 2 = slotOf 7 1))]
  rfl

theorem b2Hdr_powValidOfModel (d : Word) (hd : powDigest b2Raw = some d)
    (hdig : powDigestBytes d = b2Dig) : powValidOfModel b2Hdr :=
  (powValidOfModel_modelOfRaw b2Raw b2Raw_wf 2).mpr (Specie.RefChainPowStage.b2_powValid d hd hdig)


theorem b2_tx_fields_vacuous (Q : Params) (SigVerify : Word → Word → Sg → Prop) :
    (∀ k, ∀ tx ∈ Specie.RefChainDecode.b2BodyC.txs[k]?,
        ValidTx Q H SigVerify b2Hdr.height b2Hdr.baseFee emptyState
          (runState H emptyState Specie.RefChainDecode.b2BodyC.txs k) tx)
    ∧ (consumedSlots Specie.RefChainDecode.b2BodyC).Nodup
    ∧ (writtenSlots Specie.RefChainDecode.b2BodyC).Nodup
    ∧ (∀ k ∈ Specie.RefChainDecode.b2BodyC.matured.map (·.2)
          ++ Specie.RefChainDecode.b2BodyC.releases.map (·.slot),
        k < Q.CAPACITY ∧ emptyState k = ZERO ∧ k ∉ consumedSlots Specie.RefChainDecode.b2BodyC) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k tx htx; rw [b2_body_shape.1] at htx; simp at htx
  · rw [show consumedSlots Specie.RefChainDecode.b2BodyC = [] from by
          simp [consumedSlots, b2_body_shape.1]]
    exact List.nodup_nil
  · rw [show writtenSlots Specie.RefChainDecode.b2BodyC = [] from by
          simp [writtenSlots, b2_body_shape.1, b2_body_shape.2.1, b2_body_shape.2.2.1]]
    exact List.nodup_nil
  · intro k hk
    rw [b2_body_shape.2.1, b2_body_shape.2.2.1] at hk
    simp at hk

theorem b2_release_fields_vacuous (Q : Params) (Bridge : Type)
    (ReleaseAccepted : Bridge → Release → Prop) (bridge : Bridge) :
    (∀ r ∈ Specie.RefChainDecode.b2BodyC.releases, ReleaseAccepted bridge r)
    ∧ (Specie.RefChainDecode.b2BodyC.releases ≠ [] → Q.AGG_LAG < b2Hdr.height)
    ∧ (∀ r ∈ Specie.RefChainDecode.b2BodyC.releases, 0 ≤ r.gross ∧ r.gross ≤ Q.A_MAX ∧ r.gross ≤ Q.MAX_RELEASE_AMOUNT ∧
      r.net = r.gross - releaseFee Q H b2Hdr.height r.gross ∧ Q.FLOOR ≤ r.net) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr; rw [b2_body_shape.2.2.1] at hr; simp at hr
  · rw [b2_body_shape.2.2.1]; exact fun h => absurd rfl h
  · intro r hr; rw [b2_body_shape.2.2.1] at hr; simp at hr


/-- Block 2 is a ValidBlock under any parameter record Q, given the named premises. -/
theorem validBlock_b2 (Q : Params)
    (SigVerify : Word → Word → Sg → Prop)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (hfv : b2Hdr.formatVersion = Q.FORMAT_VERSION)
    (hrv : b2Hdr.rulesVersion ∈ Q.ACCEPTED_RULES)
    (hQnbits : Q.MAX_TARGET_NBITS
      = (Specie.Block.AsertSpec.compactEncode Specie.Block.AsertSpec.katAnchorTarget : Int))
    (hQpayload : 73 ≤ Q.MAX_PAYLOAD) (hQload : 1 ≤ Q.MAX_BLOCK_LOAD) (hQmaxcb : 1 ≤ Q.MAXCB)
    (hQamax : H.emission 2 ≤ Q.A_MAX)
    (preG : List Nat) (hpreG : powPreimage gRaw = some preG)
    (hhashG : Specie.Machines.Blake3.blake3Chunk preG = genesisId)
    (pre1 : List Nat) (hpre1 : powPreimage b1Raw = some pre1)
    (hhash1 : Specie.Machines.Blake3.blake3Chunk pre1 = b1Id)
    (d : Word) (hd : powDigest b2Raw = some d) (hdig : powDigestBytes d = b2Dig)
    (hstate : powDigestBytesA (Specie.RefChainStateTwin.levelUpA 30 (toA12 ZERO)) = stateRoot)
    (hring1 : powDigestBytesA (Specie.RefChainRingTwin.subR Specie.RefChainRingTwin.leafA1 [slotOf 7 1] 7 0) = ringRootB1)
    (hring2 : powDigestBytesA
      (Specie.RefChainRingTwin.subR Specie.RefChainRingTwin.leafA2 [slotOf 7 1, slotOf 7 2] 7 0) = ringRootB2)
    (hcbexec : powDigestBytesA (Specie.RefChainRingTwin.commitA Specie.RefChainRingTwin.cb2 2)
      ≠ List.replicate 48 0)
    (hdomR : Q.DOM_REGISTRY = Specie.RefChainRingTwin.DOM_REGISTRY)
    (hdomB : Q.DOM_BRIDGE_ROOT = Specie.RefChainRingTwin.DOM_BRIDGE_ROOT)
    (hbexec : powDigestBytesA (bridgeRootA Specie.RefChainRingTwin.QB
        (registryRootS Specie.RefChainRingTwin.QB [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
        (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
      = b1Raw.bridgeRoot) :
    ValidBlock Q H SigVerify headerIdOf
      (Specie.Machines.DecodeRefinement.decodeCheckedBody Specie.RefChainPrim.decodeC) powValidOfModel
      (ringPopM 7) (ringStepM 7) (ringRootM 7 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.BridgeStepM Q H) (Specie.Machines.BridgeModel.bridgeRootM Q H) ReleaseAccepted
      (ctx2 Specie.Machines.BridgeModel.genesisBridge) emptyState b2Hdr Specie.RefChainDecode.b2BodyC
      (Specie.Protocol.ExecLink.nextState H emptyState Specie.RefChainDecode.b2BodyC)
      Specie.RefChainRingTwin.ring2 Specie.Machines.BridgeModel.genesisBridge where
  chain := Specie.RefChainParent.vp_chain_b2 Specie.Machines.BridgeModel.genesisBridge preG hpreG hhashG
  covered := Specie.RefChainParent.vp_covered_b2 Specie.Machines.BridgeModel.genesisBridge
  parent_body := Specie.RefChainParent.vp_parent_body_b2 Specie.Machines.BridgeModel.genesisBridge
  parent_parses := Specie.RefChainParent.vp_parent_parses_checked_b2 Specie.Machines.BridgeModel.genesisBridge
  parent_state := Specie.RefChainParent.vp_parent_state_b2 Specie.Machines.BridgeModel.genesisBridge hstate
  parent_ring := Specie.RefChainParent.vp_parent_ring_b2 Specie.Machines.BridgeModel.genesisBridge hring1
  parent_bridge :=
    (Specie.RefChainRingTwin.bridgeRootM_of_tags Q Specie.RefChainRingTwin.QB hdomR hdomB).trans
      (Specie.RefChainRingTwin.genesis_bridgeRoot_is_the_header_field Specie.RefChainRingTwin.QB hbexec)
  height := Specie.RefChainParent.nc_height_b2 Specie.Machines.BridgeModel.genesisBridge
  prev := Specie.RefChainParent.nc_prev_b2 Specie.Machines.BridgeModel.genesisBridge pre1 hpre1 hhash1
  version := ⟨hfv, hrv⟩
  pow := b2Hdr_powValidOfModel d hd hdig
  difficulty := Specie.RefChainParent.nc_difficulty_b2_both Specie.Machines.BridgeModel.genesisBridge Q hQnbits
  time := Specie.RefChainParent.nc_time_b2 Specie.Machines.BridgeModel.genesisBridge
  base_fee := Specie.RefChainParent.vp_base_fee_b2 Specie.Machines.BridgeModel.genesisBridge
  parses := Specie.RefChainDecode.nc_parses_checked_b2
  payload := Specie.RefChainDecode.nc_payload_b2_constructed
  size := b2_size Q hQpayload
  capacity := by
    show ((blockCapacityLoadN _ _ _ _ _ _ _ : Nat) : Int) ≤ Q.MAX_BLOCK_LOAD
    rw [b2_capacity_load]
    exact_mod_cast hQload
  cb_count := ⟨by rw [b2_body_shape.2.2.2], by rw [b2_body_shape.2.2.2]; exact hQmaxcb⟩
  cb_amounts := by
    intro c hc
    have : Specie.RefChainDecode.b2BodyC.coinbase.map Coin.amount = [H.emission 2] :=
      b2_amount_is_the_rule
    have hcm : c.amount ∈ [H.emission 2] := by
      rw [← this]; exact List.mem_map_of_mem hc
    rw [List.mem_singleton] at hcm
    rw [hcm]
    exact ⟨by decide, hQamax⟩
  cb_emission := by
    rw [b2_body_shape.1, b2_amount_is_the_rule]
    show H.emission 2 + 0
      = H.emission b2Hdr.height + ([] : List Int).sum
        + (Specie.RefChainDecode.b2BodyC.releases.map (fun r => releaseFee Q H b2Hdr.height r.gross)).sum
    rw [show b2Hdr.height = (2 : Int) from rfl]
    simp [b2_body_shape.2.2.1]
  cb_salt := by
    intro k c hc
    rw [show b2Hdr.height = (2 : Int) from rfl]
    exact b2_salt_is_the_rule k c hc
  cb_leaves := Specie.RefChainRingTwin.b2_cb_leaves hcbexec
  matured_from_ring := by
    rw [show b2Hdr.height = (2 : Int) from rfl]
    exact b2_matured_from_ring
  ring := by
    rw [show b2Hdr.height = (2 : Int) from rfl,
        Specie.RefChainRingTwin.pushed_is_the_bodys_coinbase_b2]
    exact Specie.RefChainRingTwin.step_to_ring2
  ring_root := Specie.RefChainRingTwin.b2_ringRoot_is_the_model_root hring2
  txs := (b2_tx_fields_vacuous Q SigVerify).1
  bridge_count := by
    apply le_trans (bridgeOpCount_le_lengths _)
    simp only [b2_body_shape.1, b2_body_shape.2.2.1, List.length_nil]; decide
  bridge_position := bridgeTxSuffix_of_last _ (fun k tx hk => by rw [b2_body_shape.1] at hk; simp at hk)
  no_reuse := (b2_tx_fields_vacuous Q SigVerify).2.1
  no_double_write := (b2_tx_fields_vacuous Q SigVerify).2.2.1
  inserts_empty := (b2_tx_fields_vacuous Q SigVerify).2.2.2
  releases := (b2_release_fields_vacuous Q Specie.Machines.BridgeModel.BridgeM ReleaseAccepted Specie.Machines.BridgeModel.genesisBridge).1
  release_height := (b2_release_fields_vacuous Q Specie.Machines.BridgeModel.BridgeM ReleaseAccepted Specie.Machines.BridgeModel.genesisBridge).2.1
  release_amounts := (b2_release_fields_vacuous Q Specie.Machines.BridgeModel.BridgeM ReleaseAccepted Specie.Machines.BridgeModel.genesisBridge).2.2
  bridge := Specie.RefChainRingTwin.genesis_bridgeStep_is_the_identity Q
  bridge_root :=
    ((Specie.RefChainRingTwin.bridgeRootM_of_tags Q Specie.RefChainRingTwin.QB hdomR hdomB).trans
      ((Specie.RefChainRingTwin.genesis_bridgeRoot_is_the_header_field Specie.RefChainRingTwin.QB hbexec).trans
        Specie.RefChainRingTwin.b1_b2_bridgeRoot)).symm
  next_state := rfl
  state_root := by rw [b2_state_root hstate, b2_nextState_is_empty]
  execution_root := b2_execution_root


/-- Block 2 is a ValidBlock at the production parameter record, given the executed comparisons. -/
theorem validBlock_at_Qprod
    (SigVerify : Word → Word → Sg → Prop)
    (ReleaseAccepted : Specie.Machines.BridgeModel.BridgeM → Release → Prop)
    (preG : List Nat) (hpreG : powPreimage gRaw = some preG)
    (hhashG : Specie.Machines.Blake3.blake3Chunk preG = genesisId)
    (pre1 : List Nat) (hpre1 : powPreimage b1Raw = some pre1)
    (hhash1 : Specie.Machines.Blake3.blake3Chunk pre1 = b1Id)
    (d : Word) (hd : powDigest b2Raw = some d) (hdig : powDigestBytes d = b2Dig)
    (hstate : powDigestBytesA (Specie.RefChainStateTwin.levelUpA 30 (toA12 ZERO)) = stateRoot)
    (hring1 : powDigestBytesA (Specie.RefChainRingTwin.subR Specie.RefChainRingTwin.leafA1 [slotOf 7 1] 7 0) = ringRootB1)
    (hring2 : powDigestBytesA
      (Specie.RefChainRingTwin.subR Specie.RefChainRingTwin.leafA2 [slotOf 7 1, slotOf 7 2] 7 0) = ringRootB2)
    (hcbexec : powDigestBytesA (Specie.RefChainRingTwin.commitA Specie.RefChainRingTwin.cb2 2)
      ≠ List.replicate 48 0)
    (hbexec : powDigestBytesA (bridgeRootA Specie.RefChainRingTwin.QB
        (registryRootS Specie.RefChainRingTwin.QB [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
        (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
      = b1Raw.bridgeRoot) :
    ValidBlock Specie.RefChainPrim.Qprod H SigVerify headerIdOf
      (Specie.Machines.DecodeRefinement.decodeCheckedBody Specie.RefChainPrim.decodeC) powValidOfModel
      (ringPopM 7) (ringStepM 7) (ringRootM 7 Specie.Poseidon2.PZ)
      (Specie.Machines.BridgeModel.BridgeStepM Specie.RefChainPrim.Qprod H)
      (Specie.Machines.BridgeModel.bridgeRootM Specie.RefChainPrim.Qprod H) ReleaseAccepted
      (ctx2 Specie.Machines.BridgeModel.genesisBridge) emptyState b2Hdr Specie.RefChainDecode.b2BodyC
      (Specie.Protocol.ExecLink.nextState H emptyState Specie.RefChainDecode.b2BodyC)
      Specie.RefChainRingTwin.ring2 Specie.Machines.BridgeModel.genesisBridge :=
  validBlock_b2 Specie.RefChainPrim.Qprod SigVerify ReleaseAccepted
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    preG hpreG hhashG pre1 hpre1 hhash1 d hd hdig
    hstate hring1 hring2 hcbexec (by decide) (by decide) hbexec

end Specie.RefChainBlock
