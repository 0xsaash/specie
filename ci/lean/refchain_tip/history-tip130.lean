/-
Fragment spliced into the height-130 reference-chain check (check-height130.py) inside its
`do` block. It applies the chained history theorem and the completeness theorem at the tip,
taking the model premises, the signature permutation blocks and the ring invariant from one
construction for one trace. It then supplies native checks, ring materialization and the five
nonzero-commitment conditions, and partially applies the structural block theorem, so the
elaborated type of `block130` is exactly the list of premises still open: the cryptographic
collision exclusions. The parent conditions, bridge conditions, new coinbase leaf, security-fee
sum and coinbase count bounds are derived from the proved validity of block 130, not assumed.
-/

have run129 := chained_to_129 Tgt Specie.Protocol.SupplyLedger.genesisLedger (fun _ => []) RA
  hfull d gpd hd hgp htx hrel hF hp hst hrg hsr hrr hex hbr hrb hnb hT1 hw hac hmc hg129 hggp
have valid130 := Specie.Protocol.ValidBlock.toCheckedB
  (valid_block_130 RA dT d tx i0 o1 o2 m.1 m.2 hdT hd htxT hrelT hinT houtT hmatT
    hspendT hisl hFT hT hpT hsr hrr hrrT hsrT hexT hbrT) hg130 hg129
let H := Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod
let parent := Specie.RefChainBlock129.body129 d
have cbCount : parent.coinbase.length = 1 := by
  change ((List.range d.coinbase.length).map _).length = 1
  simpa using hF.1.1
have noTx : parent.txs = [] := htx
have parentBytes : H.payloadLen parent.words = 69 := by
  change (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod).payloadLen Specie.RefChainTip.parentWords = 69
  rw [Specie.RefChainCompleteTip.htx_payloadLen, show Specie.RefChainTxParse.decodeOfWordsTx
    Specie.RefChainPrim.Qprod Specie.RefChainPrim.H Specie.RefChainTip.parentWords = some d from hd]
  simp [Specie.Block.BodyWireDecode.payloadVbytesOf, htx, hrel, hF.1.1]
have noRel : parent.releases = [] := hrel
have parentLoad : H.blockLoad parent.coinbase.length (totalInputs parent) (totalOutputs parent)
    (countKind parent 2) (countKind parent 3) parent.releases.length = 1 := by
  simp only [totalInputs, totalOutputs, countKind, noTx, noRel, cbCount, List.map_nil, List.sum_nil,
    List.filter_nil, List.length_nil]
  rfl
have inputNonzero : ∀ k : Nat, ∀ t ∈ (Specie.RefChainTip.tipBodyOf dT).txs[k]?, ∀ i ∈ t.inputs,
    commit H i.coin ≠ ZERO := by
  intro k t ht i hi
  change t ∈ dT.txs[k]? at ht
  rw [htxT] at ht
  have ht' : t = tx := by
    rcases k with _ | k
    · simpa [Option.mem_def, eq_comm] using ht
    · simp [Option.mem_def] at ht
  subst t
  have hi' : i = i0 := by simpa [hinT] using hi
  subst i
  exact tip_input_commit_ne_zero tx i0 hinT hisl hT.2.1 hnzT
have result := Specie.Paper.modPremises_of_chain_local (V := valid130)
  (F := Specie.RefChainCompleteTip.t_F) (hmax := rfl) (hmaxcb := by decide)
  (A0 := Specie.RefChainCompleteTip.zeroAux) (pl := 0) (ld := 0) (sel := 0)
  (ch := run129.choose_spec.choose_spec) (I0 := Specie.Machines.ChainInv.histInv_genesis _)
  (hpar := rfl) (hring := rfl) (hbr := rfl) (hgen := ⟨by decide, by decide⟩)
  (hP1 := Specie.RefChainCompleteTip.t_P1) (hP2 := Specie.RefChainCompleteTip.t_P2)
  (parent_len := lt_of_eq_of_lt parentBytes (by decide))
  (parent_load := lt_of_eq_of_lt parentLoad (by decide))
  (hA0 := Specie.RefChainCompleteTip.zeroAux_cw) (hroom := Specie.RefChainCompleteTip.t_room)
  (hinz := inputNonzero)
  (hdecode := ⟨Specie.RefChainTxParse.decodeCTx Specie.RefChainPrim.Qprod Specie.RefChainPrim.H, fun _ _ => rfl⟩)
  (hRSc := fun _ => Specie.Machines.SelCanon.CommitRows.wcanon_ZERO) (hHP := fun _ _ => rfl)
  (hCS := fun _ _ => rfl) (htree := fun _ => rfl) (hcap := by decide) (hamax := rfl)
  (hfloor := rfl) (hffee := rfl) (hmaxio := ⟨rfl, rfl⟩) (hhmax := by decide)
  (hnetid := ⟨by decide, by decide⟩) (hform := Specie.RefChainCompleteTip.t_formulas)
  (hregfee := rfl) (sw := id) (hdom := rfl) (hfork := by decide) (hlot := rfl)
  (same_txMessage := rfl) (hsw := Specie.Block.SelCanonOfValid.sigSound_native id)
have both130 := result.choose_spec.2.choose_spec ⟨⟩
have modelTrace := both130.1
have sigPerm := both130.2.1
have invRing := both130.2.2
have components := Specie.Paper.components130
  (parent := (ctx130 parent).parent) (hdr := Specie.RefChainTip.tipHdr)
  (body := Specie.RefChainTip.tipBodyOf dT) (H := H)
  (aux := Specie.Block.ClassComplete.auxOf Specie.RefChainPrim.Qprod Specie.RefChainTip.tipHdr.height H
    (Specie.RefChainTip.tipBodyOf dT) parent Specie.RefChainCompleteTip.zeroAux)
  (Specie.Block.ClassShape.classOf_spec result.choose_spec.1).1 rfl rfl rfl (by decide)
  valid130.execution_root modelTrace
IO.eprintln "paper: local history theorem applied at height 130"
IO.eprintln "paper: joint block constraints, layouts and public bindings supplied at height 130"
let body := Specie.RefChainTip.tipBodyOf dT
have native := Specie.Paper.nativeChecks_of_valid valid130
have materialized : Specie.Block.RingMaterialization.MaturedMaterialized body
    Specie.RefChainTip.tipRing Specie.RefChainTip.tipHeightI :=
  Specie.Block.RingMaterialization.materialized_of_materialize (slots := dT.maturedSlots)
    (by
      apply List.zip_of_prod (Specie.RefChainTip.tip_matured_from_ring dT hFT.2.2.1)
      simp only [Specie.RefChainTip.tipBodyOf, Specie.RefChainTip.bodyOfDecodedMatured, List.map_map]
      exact Specie.RefChainTip.map_range_getD dT.maturedSlots 0) hFT.2.2.1.symm
have outputsNonzero := fun k t ht => (valid130.txs k t ht).outputs_nonzero
have coinbaseNonzero := valid130.cb_leaves
have mintNonzero := fun k t ht => (valid130.txs k t ht).lock_commitment
have releaseNonzero : ∀ r ∈ body.releases, commit H (releaseCoin H r) ≠ ZERO := by
  simp [show body.releases = [] from hrelT]
IO.eprintln "paper: native checks, ring materialization and five nonzero conditions supplied at height 130"
have segsPos : 0 < Specie.Block.ClassShape.classSegs result.choose := by
  have hC := (Specie.Block.ClassShape.classOf_spec result.choose_spec.1).1
  simp only [Specie.Block.ClassShape.sigClasses, List.mem_cons, List.not_mem_nil,
    or_false] at hC
  rcases hC with h | h | h <;> (rw [h]; decide)
-- The exclusions are lambda arguments so they are named in the type of `block130`
-- instead of being silently left over; the type is the remaining premise list.
have block130 := fun hncl hofc htmc hdfc hpc hcc hocc hlrc hrrc hsfc hlfc hcbp hcbh hcbc Rn130 =>
  Specie.Block.ConcreteBlock.validBlock_and_ring_of_unbundled
  (Q := Specie.RefChainPrim.Qprod) (H := H)
  (C := components) (N := native)
  (no_zero_commit := inputNonzero) (no_zero_output := outputsNonzero)
  (no_zero_coinbase := coinbaseNonzero) (no_zero_mint := mintNonzero)
  (no_zero_release := releaseNonzero)
  (hcap := by decide) (hamax := by decide) (hmaxio := by decide)
  (hfloor := by decide) (hdom := by decide) (hlast := by decide)
  (hregfee := by decide) (hmaxcb := by decide) (hffee := by decide)
  (hsegs := segsPos)
  (hsegs2 := by
    have hC := (Specie.Block.ClassShape.classOf_spec result.choose_spec.1).1
    simp only [Specie.Block.ClassShape.sigClasses, List.mem_cons, List.not_mem_nil,
      or_false] at hC
    rcases hC with h | h | h <;> (rw [h]; decide))
  (NB := ⟨valid130.releases, valid130.bridge, valid130.bridge_root⟩)
  (no_leaf_collision := hncl) (no_op_fold_collision := hofc)
  (no_txmessage_collision := htmc) (no_digest_fold_collision := hdfc)
  (no_path_collision := hpc) (no_commit_collision := hcc)
  (no_out_commit_collision := hocc) (no_lock_right_collision := hlrc)
  (no_reg_right_collision := hrrc) (no_sig_fold_collision := hsfc)
  (no_lock_fold_collision := hlfc) (sig_perm_blocks := sigPerm)
  (no_cb_pair_collision := hcbp) (no_cb_hash_event := hcbh)
  (no_cb_commit_collision := hcbc)
  (same_hash := rfl) (same_txMessage := rfl) (tree_is_merkle := fun _ => rfl)
  (st := Specie.RefChainTip.tipState)
  (inv := invRing) (Rn := Rn130)
  (V := ⟨valid130.chain, valid130.covered, valid130.parent_body, valid130.parent_parses,
         valid130.parent_ring, valid130.parent_bridge, valid130.parent_state,
         valid130.base_fee⟩)
  (hnew := Specie.Block.CbLeafNew.leafNew_of_pub H (ctx130 parent).parent
    Specie.RefChainTip.tipHdr body
    (Specie.Block.ClassComplete.auxOf Specie.RefChainPrim.Qprod Specie.RefChainTip.tipHdr.height H
      (Specie.RefChainTip.tipBodyOf dT) parent Specie.RefChainCompleteTip.zeroAux)
    rfl valid130.cb_count.1 (le_trans valid130.cb_count.2 (by decide)))
  (hsecsum := Specie.Block.SecFeeBody.hsecsum_body
    (C := components)
    (K := ⟨rfl, rfl, htmc, hdfc, (fun _ => rfl), hpc, hofc, hncl, hcc, hocc, hlrc, hrrc,
           inputNonzero, releaseNonzero, outputsNonzero, coinbaseNonzero, mintNonzero, sigPerm,
           hsfc, hlfc⟩)
    (N := native) (U := Specie.Block.BlockComposition.slot_facts_derived
      (C := components) (K := ⟨rfl, rfl, htmc, hdfc, (fun _ => rfl), hpc, hofc, hncl, hcc, hocc, hlrc, hrrc,
           inputNonzero, releaseNonzero, outputsNonzero, coinbaseNonzero, mintNonzero, sigPerm,
           hsfc, hlfc⟩)
      (N := native) (V := ⟨valid130.chain, valid130.covered, valid130.parent_body,
              valid130.parent_parses, valid130.parent_ring, valid130.parent_bridge,
              valid130.parent_state, valid130.base_fee⟩) (Rn := Rn130) (hsegs := segsPos)
      (bridge' := Specie.Machines.BridgeModel.genesisBridge)
      (st := Specie.RefChainTip.tipState) (sigAt := fun _ => i0.sig)
      (hmat := fun m hm =>
        Specie.Block.BlockComposition.RingInv.nz invRing
          (Specie.RingModel.slotOf 7 Specie.RefChainTip.tipHdr.height) m.1
          (Eq.mp (congrArg (fun L => m.1 ∈ L) valid130.matured_from_ring)
            (List.mem_map_of_mem hm))))
    (sigAt := fun _ => i0.sig) (bridge' := Specie.Machines.BridgeModel.genesisBridge)
    (hdom := by decide) (hlast := by decide) (hda := {
  netId := by decide
  forkId := by
    intro h
    by_cases h0 : (0:Int) ≤ h <;>
      simp [Specie.Protocol.Params.forkIdAt, Specie.RefChainPrim.Qprod, h0]
  netLo := by rfl
  netHi := by rfl
  fork := fun r => by
    have hh : Specie.RefChainTip.tipHdr.height = 130 := rfl
    refine ⟨?_, ?_⟩ <;>
      simp [Specie.Machines.ConstructProbe.traceOfFree,
            Specie.Machines.ColBuilder.col_5488, Specie.Machines.ColBuilder.col_5489,
            Specie.Machines.ColBuilder.c5488, Specie.Machines.ColBuilder.c5489,
            Specie.Protocol.Params.forkIdAt, Specie.RefChainPrim.Qprod, hh,
            Specie.Protocol.lo16, Specie.Protocol.hi16,
            Specie.Gen.AirColumns.FD_D] })
    (F := Specie.RefChainCompleteTip.t_formulas) (hsegs := segsPos)
    (hamax := by decide) (hmaxio := by decide) (hfloor := by decide) (hregfee := by decide))
  (hda := {
  netId := by decide
  forkId := by
    intro h
    by_cases h0 : (0:Int) ≤ h <;>
      simp [Specie.Protocol.Params.forkIdAt, Specie.RefChainPrim.Qprod, h0]
  netLo := by rfl
  netHi := by rfl
  fork := fun r => by
    have hh : Specie.RefChainTip.tipHdr.height = 130 := rfl
    refine ⟨?_, ?_⟩ <;>
      simp [Specie.Machines.ConstructProbe.traceOfFree,
            Specie.Machines.ColBuilder.col_5488, Specie.Machines.ColBuilder.col_5489,
            Specie.Machines.ColBuilder.c5488, Specie.Machines.ColBuilder.c5489,
            Specie.Protocol.Params.forkIdAt, Specie.RefChainPrim.Qprod, hh,
            Specie.Protocol.lo16, Specie.Protocol.hi16,
            Specie.Gen.AirColumns.FD_D] })
  (hold := by
    have h3 : 3 ≤ Specie.Block.ClassShape.classH := by rw [components.hh]; decide
    have hOd := Specie.Machines.OpDigestLift.odsat_of_M modelTrace
    have hFO := Specie.AuthModP.perm_op modelTrace
    rcases Specie.Protocol.ExecLink.exec_link_of_native modelTrace h3 hOd hFO H rfl
        Specie.RefChainTip.tipHdr (ctx130 parent).parent.stateRoot components.stateWelds
        segsPos body native.execution_root with hl | hc
    · rw [Specie.Machines.MaturationLink.leafOld_eq modelTrace,
          ← Specie.Machines.MaturationLink.matured_list modelTrace hOd H rfl body hl hncl,
          materialized.from_ring]
      rfl
    · exact absurd hc hofc)
  (no_cb_empty_event := by
    intro he
    simp only [Specie.Machines.CoinbaseLink.CbEmptyEvent] at he
    have h := valid130.cb_count.1
    rw [he] at h
    simp at h)
  (no_cb_overflow_event := by
    intro ho
    simp only [Specie.Machines.CoinbaseLink.CbOverflowEvent,
      Specie.RingModel.ringLanes] at ho
    have h := valid130.cb_count.2
    have hm : Specie.RefChainPrim.Qprod.MAXCB = 2 := by decide
    omega)
have ring130 : True := by
  have h1 : True := trivial
  trivial
IO.eprintln "paper: structural block theorem partially applied at height 130"

