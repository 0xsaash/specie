import Specie

/-!
Probe: check positive and negative constant dependencies of the RefChain proof roots.

For each root theorem, every `wanted` declaration must lie in its transitive dependency
closure and every `forbidden` one must lie outside it. A name that is not a declaration fails
in both directions, so a misspelling cannot pass. The printed root lines report each closure.
Run from a built clone: lake env lean ci/lean/dep_probe_refchain.lean
-/

open Lean

namespace RefChain

def deps (ci : ConstantInfo) : Array Name :=
  match ci with
  | .axiomInfo _  => #[]
  | .defnInfo v   => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v    => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo _   => #[]
  | .ctorInfo v   => v.type.getUsedConstants
  | .recInfo v    => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray

/-- Transitive constant dependencies of the declarations in `work`. -/
partial def closure (env : Environment) (seen : NameSet) (work : Array Name) : NameSet :=
  if work.isEmpty then seen
  else
    let c := work.back!
    let rest := work.pop
    match env.find? c with
    | none => closure env seen rest
    | some ci =>
      let (seen, rest) := (deps ci).foldl (init := (seen, rest)) fun (s, w) d =>
        if s.contains d then (s, w) else (s.insert d, w.push d)
      closure env seen rest

/-- Checks wanted names are in the root's closure and forbidden names are not. -/
def checkRoot (root : Name) (wanted forbidden : Array Name) : CoreM Unit := do
  let env ← getEnv
  if (env.find? root).isNone then throwError "root declaration not found: {root}"
  let cl := closure env (({} : NameSet).insert root) #[root]
  let mut missing : Array Name := #[]
  for n in wanted do
    if (env.find? n).isNone then missing := missing.push (n ++ `NOT_A_DECLARATION)
    else if !cl.contains n then missing := missing.push n
  let mut leaked : Array Name := #[]
  for n in forbidden do
    if (env.find? n).isNone then leaked := leaked.push (n ++ `NOT_A_DECLARATION)
    else if cl.contains n then leaked := leaked.push n
  IO.println s!"── root {root}   closure size: {cl.toList.length}"
  for n in wanted do
    IO.println s!"  {if cl.contains n then "INVOKED " else "ABSENT  "} {n}"
  for n in forbidden do
    IO.println s!"  {if cl.contains n then "PRESENT!" else "absent  "} {n}   (negative probe)"
  if missing.size > 0 then throwError "{missing.size} expected dependency(ies) NOT invoked: {missing}"
  if leaked.size > 0 then
    throwError "{leaked.size} forbidden dependency(ies) PRESENT or not a declaration: {leaked}"

def probe : CoreM Unit := do
  checkRoot `Specie.Block.AggFullHistory.full_history_of_bound_path
    #[ `Specie.Block.ChainEndpoint.chained_one_block_of_endpoint_at,
       `Specie.Protocol.ChainHistory.chained_append,
       `Specie.Protocol.ChainHistory.chainHistory_supply_and_work,
       `Specie.Protocol.ChainHistory.stepWork_of_endpoint,
       `Specie.Protocol.ChainHistory.chainHistory_linked,
       `Specie.Protocol.ChainHistory.chainHistory_work,
       `Specie.Protocol.ChainHistory.chainHistory_targets,
       `Specie.Protocol.ChainHistory.chainHistory_heights_from_genesis,
       `Specie.Protocol.SupplyBlock.validHistory_from_genesis,
       `Specie.Block.AggDescent.inner_cum_bounded,
       `Specie.Block.AggDescent.base_height,
       `Specie.Block.AggDescent.base_effEntering,
       `Specie.Block.AggInterface.acc_chain_of_step,
       `Specie.Block.AggInterface.step_target_bits_decode,
       `Specie.Block.AggWorkWeld.work_weld_of_field,
       `Specie.Block.AggWorkWeld.work_split_of_field,
       `Specie.Block.AggWorkWeld.workTraceOf_of_field,
       `Specie.Block.WorkFieldLift.workSatZ_of_field,
       `Specie.Machines.WorkUnique.workPi_is_workFromTarget_of_nonempty,
       `Specie.Block.AggFullHistory.oneBlock_of_evidence,
       `Specie.Block.AggFullHistory.chained_of_boundPath,
       `Specie.Block.AggFullHistory.chained_exit_state_root,
       `Specie.Block.AggFullHistory.boundPath_nonempty,
       `Specie.Block.AggFullHistory.boundPath_base_height,
       `Specie.Block.AggFullHistory.vpath_of_boundPath,
       `Specie.Block.AggFullHistory.boundPath_exit_id,
       `Specie.Block.AggFullHistory.boundPath_exit_root,
       `Specie.Block.AggFullHistory.boundPath_exit_ring,
       `Specie.Block.AggFullHistory.boundPath_base_height_binds,
       `Specie.Block.AggFullHistory.NodeBinding.height,
       `Specie.Block.AggFullHistory.NodeBinding.id_latest,
       `Specie.Block.AggFullHistory.NodeBinding.r_latest,
       `Specie.Block.AggFullHistory.NodeBinding.q_latest,
       `Specie.Block.AggFullHistory.bytes32OfLimbs16,
       `Specie.Block.PowHeaderRel.digestBytes32,
       `Specie.Block.PowHeaderRel.headerIdOf ]
    #[
       `Specie.Block.AggFullHistory.NativeSupplier,
       `Specie.Block.AggFullHistory.nativeSupplier_false,
       `Specie.Block.AggDescent.reaches_base,
       `Specie.Block.AggFullHistory.NodeBinding.hash_prev,
       `Specie.Block.AggFullHistory.NodeBinding.old_root,
       `Specie.Block.AggFullHistory.NodeBinding.entering_q,
       `Specie.Block.AggFullHistory.IdLimbs16,
       `Specie.Block.AggFullHistory.limbs16_roundTrip,
       `Specie.Block.AggDescent.Usable.soundness,
       `Specie.Block.AggWorkWeld.ModelRefutation.workFieldTraceOf_false,
       `Specie.Block.AggInterface.hist_exit_is_model_append,
       `Specie.Block.AggComposition.fold_inputs_of_accepted ]
  checkRoot `Specie.Block.AggFullHistory.link_bridges_the_sides
    #[ `Specie.Block.AggFullHistory.NodeBinding.hash_prev,
       `Specie.Block.AggFullHistory.NodeBinding.old_root,
       `Specie.Block.AggFullHistory.NodeBinding.entering_q,
       `Specie.Block.AggDescent.continuity ]
    #[
       `Specie.Block.AggFullHistory.NodeBinding.r_latest,
       `Specie.Block.AggFullHistory.NodeBinding.q_latest ]
  checkRoot `Specie.Block.AggFullHistory.full_history_of_accepted
    #[ `Specie.Block.AggFullHistory.full_history_of_bound_descend,
       `Specie.Block.AggFullHistory.boundPath_of_boundDescend,
       `Specie.Block.AggFullHistory.boundDescend_of_nativeCorrespondence,
       `Specie.Block.AggFullHistory.BoundDescend.step,
       `Specie.Block.AggDescent.height_lt_of_enabled,
       `Specie.Block.AggFullHistory.full_history_of_bound_path,
       `Specie.Block.AggFullHistory.NativeCorrespondence.base,
       `Specie.Block.AggFullHistory.NativeCorrespondence.link,
       `Specie.Block.AggInterface.StepComponents,
       `Specie.Block.AggInterface.BlockComponents,
       `Specie.Block.AggFullHistory.HistoryFacts,
       `Specie.Block.ChainEndpoint.chained_one_block_of_endpoint_at,
       `Specie.Protocol.ChainHistory.chained_append,
       `Specie.Protocol.ChainHistory.chainHistory_supply_and_work,
       `Specie.Block.WorkFieldLift.workSatZ_of_field ]
    #[
       `Specie.Block.AggFullHistory.NativeSupplier,
       `Specie.Block.AggFullHistory.nativeSupplier_false,
       `Specie.Block.AggDescent.reaches_base,
       `Specie.Block.AggFullHistory.boundPath_of_accepted,
       `Specie.Block.AggFullHistory.NodeBinding.hash_prev,
       `Specie.Block.AggFullHistory.NodeBinding.old_root,
       `Specie.Block.AggFullHistory.NodeBinding.entering_q,
       `Specie.Block.AggFullHistory.IdLimbs16,
       `Specie.Block.AggDescent.Usable.soundness,
       `Specie.Block.AggWorkWeld.ModelRefutation.workFieldTraceOf_false,
       `Specie.Block.AggInterface.hist_exit_is_model_append,
       `Specie.Block.AggComposition.fold_inputs_of_accepted ]
  checkRoot `Specie.Block.AggFullHistory.full_history_of_chainWitness
    #[ `Specie.Block.AggFullHistory.boundPath_of_chainWitness,
       `Specie.Block.AggFullHistory.boundPath_at_position,
       `Specie.Block.AggFullHistory.ChainWitness.top,
       `Specie.Block.AggFullHistory.ChainWitness.evidence,
       `Specie.Block.AggFullHistory.ChainWitness.binding,
       `Specie.Block.AggFullHistory.ChainWitness.pred,
       `Specie.Block.AggFullHistory.ChainWitness.enc,
       `Specie.Block.AggFullHistory.ChainWitness.pf,
       `Specie.Block.AggFullHistory.ChainWitness.wit,
       `Specie.Block.AggFullHistory.ChainWitness.verified,
       `Specie.Block.AggFullHistory.ChainWitness.constraints,
       `Specie.Block.AggFullHistory.ChainWitness.stepComps,
       `Specie.Block.AggFullHistory.ChainWitness.workComps,
       `Specie.Block.AggFullHistory.ChainWitness.blockComps,
       `Specie.Block.AggFullHistory.ChainWitness.nbitsComps,
       `Specie.Block.AggFullHistory.ChainIndexed.bsUpTo,
       `Specie.Block.AggFullHistory.ChainWitness.tgtOf,
       `Specie.Block.AggFullHistory.ChainWitness.tgt_decodes,
       `Specie.Block.AggInterface.witness_target_is_header_decode,
       `Specie.Block.AggFullHistory.ChainIndexed.coinsAt,
       `Specie.Block.AggFullHistory.ChainIndexed.brAt,
       `Specie.Block.AggFullHistory.ChainIndexed.stAt,
       `Specie.Block.AggFullHistory.ChainIndexed.scAt,
       `Specie.Block.AggFullHistory.ChainIndexed.ringAt,
       `Specie.Block.AggFullHistory.ChainIndexed.prevHdrAt,
       `Specie.Block.AggFullHistory.full_history_of_bound_path,
       `Specie.Protocol.ChainHistory.chainHistory_supply_and_work ]
    #[
       `Specie.Block.AggFullHistory.NativeSupplier,
       `Specie.Block.AggFullHistory.NativeCorrespondence.base,
       `Specie.Block.AggFullHistory.NativeCorrespondence.link,
       `Specie.Block.AggFullHistory.BoundDescend.step,
       `Specie.Block.AggDescent.reaches_base,
       `Specie.Block.AggDescent.height_lt_of_enabled,
       `Specie.Block.AggDescent.Usable.soundness,
       `Specie.Block.AggInterface.hist_exit_is_model_append ]
  checkRoot `Specie.Block.AggFullHistory.boundPath_of_accepted
    #[ `Specie.Block.AggDescent.reaches_base,
       `Specie.Block.AggFullHistory.NativeCorrespondence.base,
       `Specie.Block.AggFullHistory.NativeCorrespondence.link ]
    #[ `Specie.Block.AggFullHistory.BoundDescend.step ]
  checkRoot `Specie.Block.AggFullHistory.correspondence_false_of_base_nbits_mismatch
    #[ `Specie.Block.AggFullHistory.NativeCorrespondence.base,
       `Specie.Block.AggFullHistory.correspondence_pins_base_nbits,
       `Specie.Protocol.ValidBlock.difficulty,
       `Specie.Protocol.ValidBlock.height ]
    #[
       `Specie.Block.AggFullHistory.NativeCorrespondence.link ]
  checkRoot `Specie.Block.AggFullHistory.id_limbs_recovered
    #[ `Specie.Block.AggFullHistory.IdLimbs16,
       `Specie.Block.AggFullHistory.limbs16_roundTrip,
       `Specie.Block.AggFullHistory.limbs16OfBytes32,
       `Specie.Block.AggFullHistory.bytes32OfLimbs16 ]
    #[ `Specie.Block.AggFullHistory.NodeBinding.id_latest ]
  checkRoot `Specie.Machines.PowSpec.blake3_collision_of_decode_ne
    #[
       `Specie.Machines.PowSpec.powPreimage_separates_of_decode_ne,
       `Specie.Machines.PowSpec.powPreimage_ne_of_decode_ne,
       `Specie.Machines.PowSpec.powPreimage_ne_of_powLimbs_ne,
       `Specie.Machines.PowSpec.serializePrefix_eq_of_preimage_eq,
       `Specie.Machines.PowSpec.prefix_ne_of_powLimbs_ne,
       `Specie.Machines.PowSpec.powLimbs_eq_of_prefix_eq,
       `Specie.Machines.PowSpec.decodeHeader_wf,
       `Specie.Machines.PowSpec.powLimbs_decodeHeader,
       `Specie.Machines.PowSpec.powPreimage_isSome_of_decode,
       `Specie.Machines.PowSpec.powPreimage_isSome,
       `Specie.Machines.PowSpec.powDigest_isSome,
       `Specie.Machines.PowSpec.foldWords_isSome,
       `Specie.Machines.PowSpec.decodedHeader_rootsCanonical,
       `Specie.Machines.PowSpec.decoded_root_canonical,
       `Specie.Machines.PowSpec.limbBoundAt_root,
       `Specie.Machines.PowSpec.sliceAt_mem_lt,
       `Specie.Machines.PowSpec.rootLimbs_unrootLimbs,
       `Specie.Machines.PowSpec.HashIdentified.agrees,
       `Specie.Machines.Blake3.blake3Chunk ]
    #[
       `Specie.Machines.PowSpec.goodVector,
       `Specie.Machines.PowSpec.separation_control,
       `Specie.Machines.PowSpec.canonicalDigestOf,
       `Specie.Machines.PowSpec.hashIdentified_canonical,
       `Specie.Machines.PowSpec.powValid,
       `Specie.Machines.PowSpec.meetsTarget,
       `Specie.Machines.PowSpec.zeroBlake3,
       `Specie.Machines.PowSpec.realBlake3,
       `Specie.Machines.PowSpec.wfHeader ]
  checkRoot `Specie.Machines.PowSpec.generic_reduction_control
    #[ `Specie.Machines.PowSpec.collision_of_decode_ne,
       `Specie.Machines.PowSpec.powPreimage_separates_of_decode_ne,
       `Specie.Machines.PowSpec.powPreimage_isSome_of_decode,
       `Specie.Machines.PowSpec.decodeHeader_isSome,
       `Specie.Machines.PowSpec.goodVector,
       `Specie.Machines.PowSpec.goodVector2,
       `Specie.Machines.PowSpec.goodVector2_domainOk,
       `Specie.Machines.PowSpec.goodVector_ne_goodVector2,
       `Specie.Machines.PowSpec.domainOk_set,
       `Specie.Machines.PowSpec.getD_set_ne ]
    #[
       `Specie.Machines.Blake3.blake3Chunk,
       `Specie.Machines.PowSpec.blake3_collision_of_decode_ne,
       `Specie.Machines.PowSpec.realBlake3,
       `Specie.Machines.PowSpec.hashIdentified_canonical,
       `Specie.Machines.PowSpec.canonicalDigestOf ]
  checkRoot `Specie.Block.AggInterface.blake3_collision_of_step_id_eq
    #[
       `Specie.Block.AggInterface.StepWitness.powWords,
       `Specie.Block.AggInterface.PowWordsComponents.len,
       `Specie.Block.AggInterface.PowWordsComponents.dom,
       `Specie.Block.AggInterface.PowWordsComponents.padding,
       `Specie.Block.AggInterface.PowWordsComponents.bounded,
       `Specie.Block.AggInterface.PowWordsComponents.id_combined,
       `Specie.Block.AggInterface.ProductionPowLayout.slots,
       `Specie.Block.AggInterface.ProductionPowLayout.meaningful,
       `Specie.Block.AggInterface.ProductionPowLayout.dom,
       `Specie.Block.AggInterface.ProductionPowLayout.bounds,
       `Specie.Block.AggInterface.PowIdIdentified.agrees,
       `Specie.Block.AggInterface.domainOk_of_powWords,
       `Specie.Machines.PowSpec.DomainOk,
       `Specie.Machines.PowSpec.decodeHeader_isSome,
       `Specie.Machines.PowSpec.powPreimage_separates_of_decode_ne,
       `Specie.Machines.PowSpec.powPreimage_isSome_of_decode,
       `Specie.Machines.PowSpec.powLimbs_decodeHeader,
       `Specie.Machines.PowSpec.bytes16_inj,
       `Specie.Machines.Blake3.blake3Chunk_length,
       `Specie.Machines.Blake3.blake3Chunk_bytes ]
    #[
       `Specie.Block.AggInterface.CombinerInjectiveOn,
       `Specie.Block.AggInterface.powWords_eq_of_id_eq,
       `Specie.Block.AggInterface.combiner_collision_of_mismatch,
       `Specie.Block.AggDescent.Usable.cfg,
       `Specie.Block.AggDescent.prodLayoutCfg,
       `Specie.Machines.PowSpec.powValid,
       `Specie.Machines.PowSpec.targetOfNBits ]
  checkRoot `Specie.Block.AggDescent.powWords_same_or_blake3_collision
    #[ `Specie.Block.AggInterface.Soundness.descend,
       `Specie.Block.AggInterface.Soundness.verified_of_accepted,
       `Specie.Block.AggInterface.PiBindingsOk,
       `Specie.Block.AggDescent.powWords_of_accepted,
       `Specie.Block.AggDescent.powWords_of_verified,
       `Specie.Block.AggInterface.domainOk_of_powWords,
       `Specie.Block.AggInterface.powWords_decodes,
       `Specie.Block.AggInterface.blake3_collision_of_powId_eq,
       `Specie.Block.AggInterface.PowIdIdentified.agrees,
       `Specie.Block.AggInterface.ProductionPowLayout.bounds,
       `Specie.Block.AggInterface.PowWordsComponents.id_combined,
       `Specie.Machines.PowSpec.decodeHeader_isSome,
       `Specie.Machines.PowSpec.powPreimage_separates_of_decode_ne,
       `Specie.Machines.PowSpec.powLimbs_decodeHeader ]
    #[
       `Specie.Block.AggDescent.VPath,
       `Specie.Block.AggDescent.reaches_base,
       `Specie.Block.AggDescent.reaches_base_of_verified,
       `Specie.Block.AggDescent.Usable.soundness,
       `Specie.Block.AggDescent.Usable.mk_pw,
       `Specie.Block.AggDescent.Usable.cfg,
       `Specie.Block.AggDescent.prodLayoutCfg,
       `Specie.Block.AggInterface.CombinerInjectiveOn ]
  checkRoot `Specie.Block.AggFullHistory.chainWitness_same_or_blake3_collision
    #[ `Specie.Block.AggFullHistory.ChainWitness.powComps,
       `Specie.Block.AggFullHistory.ChainWitness.wit,
       `Specie.Block.AggFullHistory.ChainWitness.pf,
       `Specie.Block.AggFullHistory.ChainWitness.len,
       `Specie.Block.AggInterface.domainOk_of_powWords,
       `Specie.Block.AggInterface.blake3_collision_of_powId_eq_prov,
       `Specie.Block.AggFullHistory.TwoPositionCollision,
       `Specie.Block.AggInterface.PowWordsComponents.id_combined,
       `Specie.Block.AggInterface.PowIdIdentified.agrees,
       `Specie.Block.AggInterface.ProductionPowLayout.bounds,
       `Specie.Machines.PowSpec.decodeHeader_isSome,
       `Specie.Machines.PowSpec.powPreimage_separates_of_decode_ne,
       `Specie.Machines.Blake3.blake3Chunk ]
    #[
       `Specie.Block.AggInterface.Soundness.descend,
       `Specie.Block.AggDescent.reaches_base,
       `Specie.Block.AggDescent.VPath,
       `Specie.Block.AggDescent.Usable.cfg,
       `Specie.Block.AggDescent.prodLayoutCfg,
       `Specie.Block.AggInterface.CombinerInjectiveOn ]
  checkRoot `Specie.Block.AggFullHistory.boundPath_of_chainWitness
    #[ `Specie.Block.AggFullHistory.ChainWitness.powComps,
       `Specie.Block.AggFullHistory.ChainWitness.nbitsComps,
       `Specie.Block.AggFullHistory.BoundPath ]
    #[ `Specie.Block.AggInterface.Soundness.descend ]
  checkRoot `Specie.Block.AggInterface.decoded_nBits
    #[ `Specie.Block.AggInterface.ProductionPowOffsets.nbits,
       `Specie.Block.AggInterface.ProductionPowLayout.slots,
       `Specie.Block.AggInterface.PowWordsComponents.nbits_lo,
       `Specie.Block.AggInterface.PowWordsComponents.nbits_hi,
       `Specie.Block.AggInterface.PowWordsComponents.len,
       `Specie.Machines.PowSpec.fromU16s_sliceAt_two,
       `Specie.Machines.PowSpec.wOff_nbits,
       `Specie.Machines.PowSpec.decodedHeader ]
    #[ `Specie.Machines.PowSpec.DomainOk,
       `Specie.Block.AggInterface.domainOk_of_powWords,
       `Specie.Machines.PowSpec.decodeHeader,
       `Specie.Block.AggInterface.PowIdIdentified.agrees ]
  checkRoot `Specie.Block.AggInterface.decoded_stateRoot_at
    #[ `Specie.Block.AggInterface.ProductionPowOffsets.stateRoot,
       `Specie.Block.AggInterface.PowWordsComponents.state_root,
       `Specie.Block.AggInterface.domainOk_of_powWords,
       `Specie.Machines.PowSpec.DomainOk,
       `Specie.Machines.PowSpec.rootLimbs_unrootLimbs,
       `Specie.Machines.PowSpec.limbBoundAt_root,
       `Specie.Machines.PowSpec.sliceAt_mem_lt,
       `Specie.Machines.PowSpec.wOff_stateroot ]
    #[ `Specie.Block.AggInterface.ProductionPowOffsets.nbits,
       `Specie.Machines.PowSpec.fromU16s_sliceAt_two ]
  checkRoot `Specie.Block.AggFullHistory.chainWitness_matches_or_collision
    #[ `Specie.Machines.PowSpec.rawHeader_eq_of_preimage_eq,
       `Specie.Machines.PowSpec.rawHeader_eq_of_prefix_eq,
       `Specie.Machines.PowSpec.serializePrefix_recovers_fields,
       `Specie.Machines.PowSpec.powPreimage_isSome_of_decode,
       `Specie.Block.AggInterface.powWords_decodes,
       `Specie.Block.AggInterface.PowIdIdentified.agrees,
       `Specie.Block.AggInterface.PowWordsComponents.id_combined,
       `Specie.Block.AggFullHistory.NodeBinding.id_latest,
       `Specie.Block.AggFullHistory.ChainWitness.binding,
       `Specie.Block.AggFullHistory.ChainWitness.evidence,
       `Specie.Block.AggFullHistory.ChainWitness.powComps,
       `Specie.Block.AggFullHistory.BlockEvidence.valid,
       `Specie.Protocol.ValidBlock.pow,
       `Specie.Block.AggFullHistory.bytes32OfLimbs16_bytes16,
       `Specie.Machines.PowSpec.unbytes16_bytes16,
       `Specie.Block.PowHeaderRel.digestBytes32_digestWord,
       `Specie.Block.PowHeaderRel.rawOf,
       `Specie.Machines.Blake3.blake3Chunk_length,
       `Specie.Machines.Blake3.blake3Chunk_bytes ]
    #[ `Specie.Block.AggInterface.ProductionPowOffsets,
       `Specie.Block.AggInterface.ProductionPowOffsets.hashPrev,
       `Specie.Block.AggFullHistory.IdLimbs16,
       `Specie.Block.AggFullHistory.IdLimbs16.len,
       `Specie.Block.AggFullHistory.limbs16_roundTrip,
       `Specie.Block.AggInterface.CombinerInjectiveOn,
       `Specie.Block.AggInterface.Soundness.descend,
       `Specie.Block.AggDescent.VPath,
       `Specie.Block.AggDescent.Usable.cfg,
       `Specie.Block.AggDescent.prodLayoutCfg ]
  checkRoot `Specie.Block.AggFullHistory.chainWitness_decoded_hashPrev
    #[ `Specie.Block.AggInterface.decoded_hashPrev_split,
       `Specie.Block.AggInterface.ProductionPowOffsets.hashPrev,
       `Specie.Block.AggInterface.ProductionPowLayout.slots,
       `Specie.Block.AggInterface.PowWordsComponents.hash_prev,
       `Specie.Block.AggFullHistory.NodeBinding.hash_prev,
       `Specie.Block.AggFullHistory.bytes32OfLimbs16_eq_unbytes16,
       `Specie.Block.AggFullHistory.bytes32OfLimbs16_congr,
       `Specie.Machines.PowSpec.unbytes16_getD,
       `Specie.Machines.PowSpec.sliceAt_getD,
       `Specie.Machines.PowSpec.wOff_hashprev ]
    #[ `Specie.Block.AggInterface.PowIdIdentified,
       `Specie.Block.AggInterface.PowIdIdentified.agrees,
       `Specie.Block.AggInterface.ProductionPowLayout.bounds,
       `Specie.Block.AggInterface.domainOk_of_powWords,
       `Specie.Block.AggFullHistory.bytes32OfLimbs16_bytes16 ]
  checkRoot `Specie.Block.AggFullHistory.chainWitness_idLimbs16
    #[ `Specie.Block.AggInterface.powId_len_and_bounded,
       `Specie.Block.AggInterface.PowIdIdentified.agrees,
       `Specie.Block.AggInterface.PowWordsComponents.id_combined,
       `Specie.Block.AggFullHistory.ChainWitness.powComps,
       `Specie.Block.AggFullHistory.IdLimbs16,
       `Specie.Machines.PowSpec.bytes16_length,
       `Specie.Machines.PowSpec.bytes16_mem_lt,
       `Specie.Machines.Blake3.blake3Chunk_length,
       `Specie.Machines.Blake3.blake3Chunk_bytes ]
    #[ `Specie.Block.AggFullHistory.IdLimbs16.len,
       `Specie.Block.AggFullHistory.IdLimbs16.bounded,
       `Specie.Block.AggFullHistory.NodeBinding.id_latest,
       `Specie.Block.AggInterface.ProductionPowOffsets ]
  checkRoot `Specie.Block.AggFullHistory.chainWitness_native_height
    #[ `Specie.Protocol.ValidBlock.height,
       `Specie.Block.AggFullHistory.BlockEvidence.par,
       `Specie.Block.AggFullHistory.BlockEvidence.valid,
       `Specie.Block.AggFullHistory.ChainWitness.evidence,
       `Specie.Block.AggFullHistory.ChainIndexed.prevHdrAt ]
    #[ `Specie.Block.AggInterface.ProductionPowLayout,
       `Specie.Block.AggInterface.ProductionPowOffsets,
       `Specie.Block.AggInterface.PowIdIdentified,
       `Specie.Block.AggInterface.Soundness.descend,
       `Specie.Block.AggFullHistory.ChainWitness.powComps,
       `Specie.Block.AggInterface.PowWordsComponents.id_combined,
       `Specie.Block.AggFullHistory.NodeBinding.id_latest ]
  checkRoot `Specie.Block.AggFullHistory.anchored_id_agrees
    #[ `Specie.Block.AggFullHistory.AnchoredWitness.tip_id,
       `Specie.Block.AggFullHistory.AnchoredWitness.pred,
       `Specie.Block.AggFullHistory.AnchoredWitness.link_cond,
       `Specie.Block.AggFullHistory.AnchoredWitness.constraints,
       `Specie.Block.AggFullHistory.AnchoredWitness.powComps,
       `Specie.Block.AggFullHistory.AnchoredWitness.evidence,
       `Specie.Block.AggFullHistory.anchored_id_agrees_step,
       `Specie.Block.AggFullHistory.match_of_id_agreement,
       `Specie.Block.AggFullHistory.decoded_hashPrev_bytes,
       `Specie.Block.AggInterface.id_select,
       `Specie.Block.AggInterface.StepConstraints.id_select_mod,
       `Specie.Block.AggInterface.selList_one,
       `Specie.Block.AggInterface.ProductionPowOffsets.hashPrev,
       `Specie.Block.AggInterface.PowIdIdentified.agrees,
       `Specie.Protocol.ValidBlock.prev,
       `Specie.Machines.PowSpec.decodedHeader_eq_of_decode ]
    #[
       `Specie.Block.AggFullHistory.NodeBinding,
       `Specie.Block.AggFullHistory.NodeBinding.id_latest,
       `Specie.Block.AggFullHistory.NodeBinding.hash_prev,
       `Specie.Block.AggFullHistory.ChainWitness,
       `Specie.Block.AggFullHistory.ChainWitness.binding,
       `Specie.Block.AggFullHistory.chainWitness_matches_or_collision,
       `Specie.Block.AggFullHistory.chainWitness_decoded_hashPrev,
       `Specie.Block.AggInterface.Soundness.descend,
       `Specie.Block.AggInterface.CombinerInjectiveOn ]
  checkRoot `Specie.Block.AggFullHistory.ChainWitness.toAnchored
    #[ `Specie.Block.AggFullHistory.ChainWitness.binding,
       `Specie.Block.AggFullHistory.NodeBinding.id_latest,
       `Specie.Block.AggFullHistory.AnchoredWitness ]
    #[ `Specie.Block.AggFullHistory.anchored_id_agrees,
       `Specie.Block.AggFullHistory.match_of_id_agreement ]
  checkRoot `Specie.Block.AggFullHistory.anchored_height_agrees
    #[ `Specie.Block.AggFullHistory.anchored_fold_height,
       `Specie.Block.AggFullHistory.anchored_native_height,
       `Specie.Block.AggFullHistory.native_height_of_evidence,
       `Specie.Block.AggFullHistory.AnchoredWitness.base_cond,
       `Specie.Block.AggFullHistory.AnchoredWitness.link_cond,
       `Specie.Block.AggFullHistory.AnchoredWitness.pred,
       `Specie.Block.AggDescent.height_succ_of_enabled,
       `Specie.Block.AggInterface.StepConstraints.height_field,
       `Specie.Block.AggInterface.HeightBounded,
       `Specie.Protocol.ValidBlock.height,
       `Specie.Block.AggFullHistory.BlockEvidence.par ]
    #[
       `Specie.Block.AggFullHistory.NodeBinding,
       `Specie.Block.AggFullHistory.NodeBinding.height,
       `Specie.Block.AggFullHistory.ChainWitness.binding,
       `Specie.Block.AggInterface.PowIdIdentified,
       `Specie.Block.AggFullHistory.match_of_id_agreement ]
  checkRoot `Specie.Block.AggDescent.continuity
    #[ `Specie.Block.AggDescent.id_continuity,
       `Specie.Block.AggDescent.height_succ_of_enabled,
       `Specie.Block.AggInterface.root_select,
       `Specie.Block.AggInterface.q_select ]
    #[ `Specie.Block.AggFullHistory.NodeBinding,
       `Specie.Block.AggFullHistory.AnchoredWitness ]
  checkRoot `Specie.Block.AggFullHistory.anchored_old_root_binding
    #[ `Specie.Block.AggFullHistory.anchored_stateRoot_binding,
       `Specie.Block.AggFullHistory.anchored_matches_or_collision,
       `Specie.Block.PowHeaderRel.rootLimbs_rootBytes48,
       `Specie.Block.PowHeaderRel.RootCanonical,
       `Specie.Block.AggDescent.root_continuity,
       `Specie.Block.AggInterface.decoded_stateRoot_at,
       `Specie.Block.AggInterface.ProductionPowOffsets.stateRoot,
       `Specie.Protocol.ValidBlock.parent_state,
       `Specie.Block.AggFullHistory.AnchoredWitness.pred,
       `Specie.Block.AggFullHistory.AnchoredWitness.link_cond ]
    #[
       `Specie.Block.AggFullHistory.NodeBinding,
       `Specie.Block.AggFullHistory.NodeBinding.old_root,
       `Specie.Block.AggFullHistory.NodeBinding.r_latest,
       `Specie.Block.AggFullHistory.ChainWitness.binding,
       `Specie.Block.AggDescent.q_continuity,
       `Specie.Block.AggFullHistory.anchored_ringRoot_binding ]
  checkRoot `Specie.Block.AggFullHistory.anchored_stateRoot_binding_of_mapped
    #[ `Specie.Block.AggFullHistory.anchored_stateRoot_binding,
       `Specie.Block.PowHeaderRel.rootCanonical_of_mapped_wf,
       `Specie.Block.PowHeaderRel.rootCanonical_of_mapped,
       `Specie.Block.PowHeaderRel.rootCanonical_wordOfRoot,
       `Specie.Block.PowHeaderRel.HeaderIsMapped,
       `Specie.Machines.PowSpec.HeaderWF,
       `Specie.Protocol.ValidBlock.pow,
       `Specie.Block.AggFullHistory.AnchoredWitness.evidence ]
    #[ `Specie.Block.PowHeaderRel.rootCanonical_of_lt_order,
       `Specie.Block.PowHeaderRel.encodingRange_not_field_canonical,
       `Specie.Block.AggDescent.prodLayoutCfg,
       `Specie.Block.AggFullHistory.NodeBinding.r_latest ]
  checkRoot `Specie.Block.AggDescent.foldAligned_of_accepted
    #[ `Specie.Block.AggDescent.foldAligned_of_vpath,
       `Specie.Block.AggDescent.reaches_base,
       `Specie.Block.AggDescent.VPath,
       `Specie.Block.AggDescent.FoldAligned,
       `Specie.Block.AggDescent.BaseData,
       `Specie.Block.AggInterface.Soundness.descend,
       `Specie.Block.AggInterface.Soundness.verified_of_accepted ]
    #[ `Specie.Block.AggFullHistory.BlockEvidence,
       `Specie.Protocol.ValidBlock,
       `Specie.Block.AggFullHistory.ChainWitness,
       `Specie.Block.AggFullHistory.AnchoredWitness,
       `Specie.Block.AggFullHistory.NodeBinding,
       `Specie.Block.AggFullHistory.NativeCorrespondence ]
  checkRoot `Specie.Block.AggFullHistory.anchoredWitness_of_accepted
    #[ `Specie.Block.AggDescent.foldAligned_of_accepted,
       `Specie.Block.AggFullHistory.anchoredWitness_of_foldAligned,
       `Specie.Block.AggFullHistory.AnchoredWitness,
       `Specie.Block.AggFullHistory.BlockEvidence,
       `Specie.Block.AggDescent.FoldAligned ]
    #[ `Specie.Block.AggFullHistory.ChainWitness,
       `Specie.Block.AggFullHistory.ChainWitness.binding,
       `Specie.Block.AggFullHistory.NodeBinding,
       `Specie.Block.AggFullHistory.NativeSupplier,
       `Specie.Block.AggFullHistory.nativeSupplier_false ]
  checkRoot `Specie.Block.AggFullHistory.anchoredWitness_of_accepted_at_tip_height
    #[ `Specie.Block.AggDescent.foldAligned_of_accepted,
       `Specie.Block.AggDescent.foldAligned_len_eq_tip_height,
       `Specie.Block.AggDescent.fold_height_of_fields,
       `Specie.Block.AggDescent.height_succ_of_enabled,
       `Specie.Block.AggDescent.heightBounded_of_foldAligned,
       `Specie.Block.AggInterface.height_of_accepted,
       `Specie.Block.AggFullHistory.anchoredWitness_of_foldAligned,
       `Specie.Block.AggFullHistory.AnchoredWitness,
       `Specie.Block.AggFullHistory.BlockEvidence ]
    #[ `Specie.Block.AggFullHistory.ChainWitness,
       `Specie.Block.AggFullHistory.ChainWitness.binding,
       `Specie.Block.AggFullHistory.NodeBinding,
       `Specie.Block.AggFullHistory.NativeSupplier,
       `Specie.Block.AggFullHistory.heightBounded_of_chainWitness ]
  checkRoot `Specie.Block.AggFullHistory.anchoredWitness_of_accepted_at_tip_height
    #[ `Specie.Block.AggDescent.FoldAligned.stepComps,
       `Specie.Block.AggDescent.FoldAligned.workComps,
       `Specie.Block.AggDescent.FoldAligned.blockComps,
       `Specie.Block.AggDescent.FoldAligned.nbitsComps,
       `Specie.Block.AggDescent.FoldAligned.verified ]
    #[ `Specie.Block.AggFullHistory.ChainWitness.powComps ]
  checkRoot `Specie.Block.AggDescent.foldAligned_of_vpath
    #[ `Specie.Block.AggDescent.FoldAligned.stepComps,
       `Specie.Block.AggDescent.FoldAligned.workComps,
       `Specie.Block.AggDescent.FoldAligned.blockComps,
       `Specie.Block.AggDescent.FoldAligned.nbitsComps,
       `Specie.Block.AggDescent.FoldAligned.powComps,
       `Specie.Block.AggDescent.FoldAligned.constraints,
       `Specie.Block.AggDescent.FoldAligned.verified,
       `Specie.Block.AggDescent.BaseData ]
    #[ `Specie.Block.AggInterface.Soundness.descend,
       `Specie.Block.AggFullHistory.BlockEvidence ]
  checkRoot `Specie.Block.AggFullHistory.matching_endpoint_of_accepted
    #[ `Specie.Block.AggFullHistory.anchoredWitness_of_accepted_at_tip_height,
       `Specie.Block.AggDescent.foldAligned_of_accepted,
       `Specie.Block.AggDescent.foldAligned_len_eq_tip_height,
       `Specie.Block.AggDescent.heightBounded_of_foldAligned,
       `Specie.Block.AggFullHistory.all_or_collision,
       `Specie.Block.AggFullHistory.anchored_matches_or_collision,
       `Specie.Block.AggFullHistory.anchored_stateRoot_binding_of_mapped,
       `Specie.Block.AggFullHistory.anchored_ringRoot_binding_of_mapped,
       `Specie.Block.AggFullHistory.anchored_height_agrees,
       `Specie.Block.PowHeaderRel.HeaderIsMapped,
       `Specie.Block.PowHeaderRel.rootCanonical_of_mapped_wf,
       `Specie.Block.AggInterface.PowIdIdentified.agrees,
       `Specie.Block.AggInterface.ProductionPowOffsets.stateRoot,
       `Specie.Block.AggDescent.FoldAligned.stepComps,
       `Specie.Block.AggDescent.FoldAligned.workComps,
       `Specie.Block.AggFullHistory.PositionCollision,
       `Specie.Machines.PowSpec.powPreimage,
       `Specie.Machines.PowSpec.powValid ]
    #[
       `Specie.Block.AggInterface.blake3_collision_of_powId_eq,
       `Specie.Block.AggFullHistory.ChainWitness,
       `Specie.Block.AggFullHistory.ChainWitness.binding,
       `Specie.Block.AggFullHistory.NodeBinding,
       `Specie.Block.AggFullHistory.NativeSupplier,
       `Specie.Block.AggFullHistory.heightBounded_of_chainWitness,
       `Specie.Block.AggFullHistory.anchored_old_root_binding,
       `Specie.Block.AggFullHistory.anchored_entering_q_binding ]
  checkRoot `Specie.Block.AggFullHistory.anchored_nodeBinding_or_collision
    #[ `Specie.Block.AggFullHistory.NodeBinding,
       `Specie.Block.AggFullHistory.anchored_height_agrees,
       `Specie.Block.AggFullHistory.anchored_hash_prev_or_collision,
       `Specie.Block.AggFullHistory.anchored_id_agrees,
       `Specie.Block.AggFullHistory.anchored_stateRoot_binding_of_mapped,
       `Specie.Block.AggFullHistory.anchored_ringRoot_binding_of_mapped,
       `Specie.Block.AggFullHistory.anchored_old_root_binding_of_mapped,
       `Specie.Block.AggFullHistory.anchored_entering_q_binding_of_mapped,
       `Specie.Block.AggFullHistory.GenesisAnchors,
       `Specie.Block.AggFullHistory.PositionCollision ]
    #[ `Specie.Block.AggFullHistory.NodeBinding.height,
       `Specie.Block.AggFullHistory.NodeBinding.id_latest,
       `Specie.Block.AggFullHistory.NodeBinding.old_root,
       `Specie.Block.AggFullHistory.ChainWitness,
       `Specie.Block.AggFullHistory.ChainWitness.binding ]
  checkRoot `Specie.Block.AggFullHistory.history_of_accepted_and_native
    #[ `Specie.Block.AggDescent.foldAligned_of_accepted,
       `Specie.Block.AggFullHistory.anchoredWitness_of_accepted_at_tip_height,
       `Specie.Block.AggFullHistory.anchored_nodeBinding_or_collision,
       `Specie.Block.AggFullHistory.anchored_enc_or_collision,
       `Specie.Block.AggFullHistory.anchored_target_or_collision,
       `Specie.Block.AggFullHistory.genesisAnchors_of_config,
       `Specie.Block.AggFullHistory.GenesisConfigAnchors,
       `Specie.Block.AggDescent.foldAligned_base_oldRoot_eq_genesis,
       `Specie.Block.AggDescent.foldAligned_base_enteringQ_eq_qGenesis,
       `Specie.Block.AggInterface.StepConstraints.q_genesis_pinned,
       `Specie.Block.AggFullHistory.full_history_of_chainWitness,
       `Specie.Block.AggFullHistory.HistoryFacts,
       `Specie.Block.AggWorkWeld.WorkFieldTraceOf,
       `Specie.Block.AggFullHistory.ChainWitness ]
    #[ `Specie.Block.AggFullHistory.heightBounded_of_chainWitness,
       `Specie.Block.AggFullHistory.NativeSupplier,
       `Specie.Block.AggFullHistory.nativeSupplier_false,
       `Specie.Block.AggInterface.blake3_collision_of_powId_eq ]

#eval RefChain.probe
