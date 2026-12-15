/-!
Proof of work for the fixture chain, reduced to one fact about the Poseidon2 fold.
`powValid` hashes `DOM_POW_OUTER ‖ len ‖ header[0,292) ‖ pow_digest`, where `pow_digest` is eight
width-24 Poseidon2 compressions over the limb stream (`POW_WORDS = 9`: the first word seeds
the fold and the other eight are compressed in). Evaluating that fold in the kernel is
impractical, so the producer exports the 48-byte precommit and the 348-byte preimage, and
this file checks in the kernel:
  * the preimage is exactly what `powPreimage` constructs (`preimages_are_constructed`);
  * the precommit is available for all three headers (`precommit_available`);
  * Blake3 of each preimage is that block's exported identifier (`*_blake3`).
What remains per block is one equation, `powDigestBytes d = <exported 48 bytes>`, carried as an
explicit hypothesis and discharged by the executed check in `RefChainPowTwin`.
-/

namespace Specie.RefChainPowStage

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel
open Specie.RefChainChainFixture Specie.RefChainNative


/-- The precommit digest exists for the genesis, block 1 and block 2 headers. -/
theorem precommit_available :
    (powDigest gRaw).isSome ∧ (powDigest b1Raw).isSome ∧ (powDigest b2Raw).isSome := by decide


/-- `powPreimage` of a header whose precommit is `d` is the tagged, length-prefixed bytes. -/
theorem preimage_of_digest {r : RawHeader} {d : Word} (hd : powDigest r = some d) :
    powPreimage r
      = some (beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix r ++ powDigestBytes d) := by
  unfold powPreimage
  rw [hd]
  rfl

/-- The exported preimages equal `powPreimage`'s construction over the exported precommits. -/
theorem preimages_are_constructed :
    beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix gRaw ++ genesisDig = genesisPre
  ∧ beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix b1Raw ++ b1Dig = b1Pre
  ∧ beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix b2Raw ++ b2Dig = b2Pre := by decide


theorem genesis_blake3 : Specie.Machines.Blake3.blake3Chunk genesisPre = genesisId := by decide
theorem b1_blake3 : Specie.Machines.Blake3.blake3Chunk b1Pre = b1Id := by decide
theorem b2_blake3 : Specie.Machines.Blake3.blake3Chunk b2Pre = b2Id := by decide


/-- `powValid` follows from the precommit bytes equation, the target decode and the Blake3 check. -/
theorem powValid_of_precommit_bytes {r : RawHeader} {idb dig : List Nat} (W : HeaderWF r)
    (ht : targetOfNBits r.nBits = some (2 ^ 232))
    (hmeet : meetsTarget (leToNat idb) (2 ^ 232))
    (d : Word) (hd : powDigest r = some d) (hdig : powDigestBytes d = dig)
    (hblake : Specie.Machines.Blake3.blake3Chunk
        (beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix r ++ dig) = idb) :
    powValid realBlake3 r := by
  refine ⟨W, _, 2 ^ 232, preimage_of_digest hd, ht, ?_⟩
  show meetsTarget (leToNat (Specie.Machines.Blake3.blake3Chunk
    (beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix r ++ powDigestBytes d))) (2 ^ 232)
  rw [hdig, hblake]
  exact hmeet

/-- Block 1's proof of work holds given the single 48-byte precommit equation. -/
theorem b1_powValid (d : Word) (hd : powDigest b1Raw = some d) (hdig : powDigestBytes d = b1Dig) :
    powValid realBlake3 b1Raw :=
  powValid_of_precommit_bytes b1Raw_wf nbits_decodes_to_max_target.2.1
    exported_ids_meet_the_target.1 d hd hdig
    (by rw [preimages_are_constructed.2.1]; exact b1_blake3)

/-- Block 2's proof of work holds given the single 48-byte precommit equation. -/
theorem b2_powValid (d : Word) (hd : powDigest b2Raw = some d) (hdig : powDigestBytes d = b2Dig) :
    powValid realBlake3 b2Raw :=
  powValid_of_precommit_bytes b2Raw_wf nbits_decodes_to_max_target.2.2
    exported_ids_meet_the_target.2 d hd hdig
    (by rw [preimages_are_constructed.2.2]; exact b2_blake3)

/-- Block 1 satisfies the model-side proof-of-work predicate used by block validity. -/
theorem b1Hdr_powValidOfModel (d : Word) (hd : powDigest b1Raw = some d)
    (hdig : powDigestBytes d = b1Dig) : powValidOfModel b1Hdr :=
  (powValidOfModel_modelOfRaw b1Raw b1Raw_wf 1).mpr (b1_powValid d hd hdig)

/-- Block 1's parent field is genesis's identifier, given genesis's precommit equation. -/
theorem prev_is_the_parents_identifier (d : Word) (hd : powDigest gRaw = some d)
    (hdig : powDigestBytes d = genesisDig) : b1Hdr.prevId = headerIdOf gHdr := by
  rw [model_prev_is_the_exported_id.1]
  show digestWord genesisId = headerIdOf (modelOfRaw gRaw 0)
  rw [headerIdOf_modelOfRaw gRaw gRaw_wf 0, preimage_of_digest hd, hdig,
      preimages_are_constructed.1]
  show digestWord genesisId = digestWord (Specie.Machines.Blake3.blake3Chunk genesisPre)
  rw [genesis_blake3]


/-- The kernel-checked part of the stage, stated as one conjunction. -/
theorem pow_stage_is_kernel_checked :
    ((powDigest gRaw).isSome ∧ (powDigest b1Raw).isSome ∧ (powDigest b2Raw).isSome)
    ∧ beBytes4 DOM_POW_OUTER ++ leBytes4 PREFIX_LEN ++ serializePrefix b1Raw ++ b1Dig = b1Pre
    ∧ Specie.Machines.Blake3.blake3Chunk genesisPre = genesisId
    ∧ Specie.Machines.Blake3.blake3Chunk b1Pre = b1Id
    ∧ Specie.Machines.Blake3.blake3Chunk b2Pre = b2Id :=
  ⟨precommit_available, preimages_are_constructed.2.1, genesis_blake3, b1_blake3, b2_blake3⟩

end Specie.RefChainPowStage
