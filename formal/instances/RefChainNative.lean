/-!
Maps the fixture's 292-byte wire headers to formal Protocol headers.
rawOfBytes reads each RawHeader field from the byte list at its deployed offset, and
serializePrefix of the result is kernel-decided to reproduce the exported bytes. This is a layout
theorem: it is insensitive to byte values, and ties the parser to production's serialization.
modelOfRaw at heights 0, 1, 2 gives the formal headers; the height is supplied, since the wire
header has no height field. Difficulty decoding and the target comparison are decided by evaluation.
The one assumption left is that the exported identifier is the header's own PoW hash: the preimage
and Blake3 facts appear as explicit hypotheses of powValid_of_hash_facts.
-/

namespace Specie.RefChainNative

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel
open Specie.RefChainChainFixture


/-- Reads a RawHeader out of a 292-byte wire header by fixed offsets. -/
def rawOfBytes (h : List Nat) : RawHeader :=
  { nVersion     := leToNat ((h.drop 0).take 4),
    hashPrev     := (h.drop 4).take 32,
    payloadRoot  := (h.drop 36).take 32,
    nTime        := leToNat ((h.drop 68).take 4),
    nBits        := leToNat ((h.drop 72).take 4),
    nNonce       := leToNat ((h.drop 76).take 4),
    stateRoot    := (h.drop 80).take 48,
    rulesVersion := leToNat ((h.drop 128).take 4),
    extraNonce   := leToNat ((h.drop 132).take 8),
    ringRoot     := (h.drop 140).take 48,
    executionRoot := (h.drop 188).take 48,
    bridgeRoot   := (h.drop 236).take 48,
    baseFee      := leToNat ((h.drop 284).take 8) }

def gRaw  : RawHeader := rawOfBytes genesisHeader
def b1Raw : RawHeader := rawOfBytes b1Header
def b2Raw : RawHeader := rawOfBytes b2Header


theorem raws_serialize_back :
    serializePrefix gRaw = genesisHeader
      ∧ serializePrefix b1Raw = b1Header
      ∧ serializePrefix b2Raw = b2Header := by decide

theorem prefix_lengths :
    (serializePrefix gRaw).length = PREFIX_LEN
      ∧ (serializePrefix b1Raw).length = PREFIX_LEN
      ∧ (serializePrefix b2Raw).length = PREFIX_LEN := by decide


theorem gRaw_wf  : HeaderWF gRaw  := headerWFB_iff.mp (by decide)
theorem b1Raw_wf : HeaderWF b1Raw := headerWFB_iff.mp (by decide)
theorem b2Raw_wf : HeaderWF b2Raw := headerWFB_iff.mp (by decide)


def gHdr  : Header := modelOfRaw gRaw 0
def b1Hdr : Header := modelOfRaw b1Raw 1
def b2Hdr : Header := modelOfRaw b2Raw 2

theorem heights : gHdr.height = 0 ∧ b1Hdr.height = 1 ∧ b2Hdr.height = 2 := ⟨rfl, rfl, rfl⟩

/-- Each formal header is the canonical model of a raw header that re-serializes to its bytes. -/
theorem headers_are_mapped :
    HeaderIsMapped gHdr gRaw ∧ HeaderIsMapped b1Hdr b1Raw ∧ HeaderIsMapped b2Hdr b2Raw :=
  ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩⟩


theorem model_height_step : b1Hdr.height = gHdr.height + 1 ∧ b2Hdr.height = b1Hdr.height + 1 := by
  constructor <;> rfl

/-- Each header's parent field encodes the preceding block's exported identifier. -/
theorem model_prev_is_the_exported_id :
    b1Hdr.prevId = digestWord genesisId ∧ b2Hdr.prevId = digestWord b1Id := by
  constructor
  · show digestWord b1Raw.hashPrev = digestWord genesisId
    congr 1
  · show digestWord b2Raw.hashPrev = digestWord b1Id
    congr 1


theorem nbits_decodes_to_max_target :
    targetOfNBits gRaw.nBits = some (2 ^ 232)
      ∧ targetOfNBits b1Raw.nBits = some (2 ^ 232)
      ∧ targetOfNBits b2Raw.nBits = some (2 ^ 232) := by decide

/-- Blocks 1 and 2's exported identifiers meet the target as production compares them. -/
theorem exported_ids_meet_the_target :
    meetsTarget (leToNat b1Id) (2 ^ 232) ∧ meetsTarget (leToNat b2Id) (2 ^ 232) := by decide

/-- Negative control: unmined genesis fails the target comparison. -/
theorem genesis_id_does_not_meet_the_target : ¬ meetsTarget (leToNat genesisId) (2 ^ 232) := by decide


/-- Proof of work follows from well-formedness, the target decode and the two hash facts. -/
theorem powValid_of_hash_facts {r : RawHeader} {idb : List Nat} (W : HeaderWF r)
    (ht : targetOfNBits r.nBits = some (2 ^ 232))
    (hmeet : meetsTarget (leToNat idb) (2 ^ 232))
    (pre : List Nat) (hpre : powPreimage r = some pre)
    (hhash : Specie.Machines.Blake3.blake3Chunk pre = idb) :
    powValid realBlake3 r := by
  refine ⟨W, pre, 2 ^ 232, hpre, ht, ?_⟩
  show meetsTarget (leToNat (Specie.Machines.Blake3.blake3Chunk pre)) (2 ^ 232)
  rw [hhash]
  exact hmeet

/-- Block 1's proof of work, from the preimage and Blake3 hash facts alone. -/
theorem b1_powValid (pre : List Nat) (hpre : powPreimage b1Raw = some pre)
    (hhash : Specie.Machines.Blake3.blake3Chunk pre = b1Id) : powValid realBlake3 b1Raw :=
  powValid_of_hash_facts b1Raw_wf nbits_decodes_to_max_target.2.1
    exported_ids_meet_the_target.1 pre hpre hhash

/-- Block 2's proof of work, from the preimage and Blake3 hash facts alone. -/
theorem b2_powValid (pre : List Nat) (hpre : powPreimage b2Raw = some pre)
    (hhash : Specie.Machines.Blake3.blake3Chunk pre = b2Id) : powValid realBlake3 b2Raw :=
  powValid_of_hash_facts b2Raw_wf nbits_decodes_to_max_target.2.2
    exported_ids_meet_the_target.2 pre hpre hhash

/-- Block 1's model-side proof of work, from the same two hash facts. -/
theorem b1Hdr_powValidOfModel (pre : List Nat) (hpre : powPreimage b1Raw = some pre)
    (hhash : Specie.Machines.Blake3.blake3Chunk pre = b1Id) : powValidOfModel b1Hdr :=
  (powValidOfModel_modelOfRaw b1Raw b1Raw_wf 1).mpr (b1_powValid pre hpre hhash)

/-- Block 1's prev link equals genesis's header identifier, given genesis's hash fact. -/
theorem prev_of_hash_fact (pre : List Nat) (hpre : powPreimage gRaw = some pre)
    (hhash : Specie.Machines.Blake3.blake3Chunk pre = genesisId) : b1Hdr.prevId = headerIdOf gHdr := by
  rw [model_prev_is_the_exported_id.1]
  show digestWord genesisId = headerIdOf (modelOfRaw gRaw 0)
  rw [headerIdOf_modelOfRaw gRaw gRaw_wf 0]
  simp only [hpre, hhash]


theorem fixture_headers_are_formal_headers :
    (serializePrefix gRaw = genesisHeader ∧ serializePrefix b1Raw = b1Header
      ∧ serializePrefix b2Raw = b2Header)
    ∧ (HeaderWF gRaw ∧ HeaderWF b1Raw ∧ HeaderWF b2Raw)
    ∧ (HeaderIsMapped gHdr gRaw ∧ HeaderIsMapped b1Hdr b1Raw ∧ HeaderIsMapped b2Hdr b2Raw)
    ∧ (b1Hdr.height = gHdr.height + 1 ∧ b2Hdr.height = b1Hdr.height + 1)
    ∧ (b1Hdr.prevId = digestWord genesisId ∧ b2Hdr.prevId = digestWord b1Id)
    ∧ targetOfNBits b1Raw.nBits = some (2 ^ 232)
    ∧ meetsTarget (leToNat b1Id) (2 ^ 232)
    ∧ meetsTarget (leToNat b2Id) (2 ^ 232)
    ∧ ¬ meetsTarget (leToNat genesisId) (2 ^ 232) :=
  ⟨raws_serialize_back, ⟨gRaw_wf, b1Raw_wf, b2Raw_wf⟩, headers_are_mapped, model_height_step,
   model_prev_is_the_exported_id, nbits_decodes_to_max_target.2.1,
   exported_ids_meet_the_target.1, exported_ids_meet_the_target.2,
   genesis_id_does_not_meet_the_target⟩

end Specie.RefChainNative
