import Specie.Protocol.ValidBlock
import Specie.Block.CV2TxCount
import Specie.Machines.DecodeRefinement
import Mathlib.Tactic

/-!
Specification of the correspondence between the producer-body decoder and the payload root.
Defines the byte representation of a body, the decoder's full output, and the payload-root
projection (optional coinbase leaf, always-present matured leaf, transaction leaves, and the
release/witness leaves), then states the decoder obligations as fields of one structure indexed
by the same input bytes, so they cannot be met by unrelated numbers.
Leaf encodings, the Merkle hash and successful decoding are parameters; the conformance vectors
test agreement at specific inputs but do not prove the algorithms. Proves that the obligations
imply the body gate's transaction-count bound and that adding the gate never rejects a body the
production decoder accepted. Nothing here claims an implementation satisfies the specification.
-/

set_option autoImplicit false

namespace Specie.CV2

open Specie.Protocol Specie.Machines.LockAuth

/-- A wire byte; `UInt8` so the representation cannot hold values a byte cannot. -/
abbrev Byte := UInt8

/-- The producer body as the decoder receives it. -/
abbrev BodyBytes := List Byte

/-- A release witness as the wire carries it: batch proof, verifier key and registration words. -/
structure WireWitness where
  proofBytes : List Byte
  vkBytes : List Byte
  paramWords : RegParams

/-- All six components the production body decoder returns, including the two the model drops. -/
structure Decoded (Sig : Type) (Witness : Type := WireWitness) where
  emission : Nat
  coinbase : List (Int × Word)
  maturedSlots : List Nat
  txs : List (Tx Sig)
  releases : List Release
  witnesses : List Witness

/-- The four components the model's `decode` keeps. -/
def Decoded.projected {Sig Witness : Type} (d : Decoded Sig Witness) :
    List (Int × Word) × List Nat × List (Tx Sig) × List Release :=
  (d.coinbase, d.maturedSlots, d.txs, d.releases)

/-- The byte-level leaf encoders, as parameters pinned by the payload conformance vectors. -/
structure LeafEnc (Sig : Type) (Witness : Type := WireWitness) where
  coinbaseLeaf : List (Int × Word) → List Byte
  maturedLeaf : List Nat → List Byte
  txLeaf : Tx Sig → List Byte
  releaseLeaf : Release → Witness → List Byte

/-- The payload-root leaf list of a decoded body, in wire order. -/
def payloadLeaves {Sig Witness : Type} (E : LeafEnc Sig Witness) (d : Decoded Sig Witness) : List (List Byte) :=
  -- An empty coinbase contributes no leaf; the matured leaf is always present, even when empty.
  -- Either difference changes the leaf count and therefore the root.
  (if d.coinbase.isEmpty then [] else [E.coinbaseLeaf d.coinbase])
  ++ [E.maturedLeaf d.maturedSlots]
  ++ d.txs.map E.txLeaf
  ++ (d.releases.zip d.witnesses).map (fun p => E.releaseLeaf p.1 p.2)

/-- The leaf count of the projection, given equal numbers of releases and witnesses. -/
theorem payloadLeaves_length {Sig Witness : Type} (E : LeafEnc Sig Witness) (d : Decoded Sig Witness)
    (pairing : d.releases.length = d.witnesses.length) :
    (payloadLeaves E d).length
      = (if d.coinbase.isEmpty then 0 else 1) + 1 + d.txs.length + d.releases.length := by
  simp only [payloadLeaves, List.length_append, List.length_map, List.length_zip, pairing]
  split <;> simp [Nat.min_self]

/-- An empty body projects to exactly one leaf, the empty matured leaf. -/
theorem payloadLeaves_empty {Sig Witness : Type} (E : LeafEnc Sig Witness) (d : Decoded Sig Witness)
    (hcb : d.coinbase.isEmpty) (htx : d.txs = []) (hrel : d.releases = []) :
    payloadLeaves E d = [E.maturedLeaf d.maturedSlots] := by
  simp only [payloadLeaves, hcb, htx, hrel, if_pos]
  simp


/-- The decoder obligations, all about one input: decode, full consumption, size cap, pairing. -/
structure Correspondence {Sig : Type}
    (Decodes : BodyBytes → Decoded Sig → Nat → Prop)
    (bytes : BodyBytes) (d : Decoded Sig) (consumed txBytes : Nat) : Prop where
  decodes : Decodes bytes d consumed
  consumed_exact : consumed = bytes.length
  cap : bytes.length ≤ MAX_PAYLOAD
  tx_min_record : WIRE_FIXED * d.txs.length ≤ txBytes
  tx_bytes_le_body : txBytes ≤ bytes.length
  pairing : d.releases.length = d.witnesses.length
  emission_redundant : (d.emission : Int) = (d.coinbase.map (·.1)).sum

/-- The obligations yield the parse-size links for the decoded transaction count. -/
theorem links_of_correspondence {Sig : Type}
    {Decodes : BodyBytes → Decoded Sig → Nat → Prop}
    {bytes : BodyBytes} {d : Decoded Sig} {consumed txBytes : Nat}
    (C : Correspondence Decodes bytes d consumed txBytes) :
    ParseSizeLinks d.txs.length txBytes bytes.length :=
  { min_record := C.tx_min_record
    consumed_le_body := C.tx_bytes_le_body
    body_le_cap := C.cap }

/-- The body gate's transaction-count bound holds for the list this input decodes to. -/
theorem bodyGate_count_of_correspondence {Sig : Type}
    {Decodes : BodyBytes → Decoded Sig → Nat → Prop}
    {bytes : BodyBytes} {d : Decoded Sig} {consumed txBytes : Nat}
    (C : Correspondence Decodes bytes d consumed txBytes) :
    d.txs.length < TX_COUNT_BOUND :=
  count_lt_of_links (links_of_correspondence C)

/-- The payload root a header must carry: the Merkle hash of the projection. -/
def payloadRootOf {Sig Witness : Type} (E : LeafEnc Sig Witness) (mth : List (List Byte) → Word) (d : Decoded Sig Witness) : Word :=
  mth (payloadLeaves E d)

/-- The header's payload root is the projection's Merkle hash for the body the bytes decode to. -/
def HeaderBindsPayload {Sig : Type}
    (Decodes : BodyBytes → Decoded Sig → Nat → Prop) (E : LeafEnc Sig)
    (mth : List (List Byte) → Word) (hdrPayloadRoot : Word) (bytes : BodyBytes) : Prop :=
  ∃ d consumed txBytes, Correspondence Decodes bytes d consumed txBytes
    ∧ hdrPayloadRoot = payloadRootOf E mth d


/-- Links the model's word list and structural parser to the same input bytes. -/
structure DecodeIdent {Sig : Type}
    (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (toWords : BodyBytes → List Word)
    (rv : Nat) (bytes : BodyBytes) (words : List Word) (d : Decoded Sig) : Prop where
  words_eq : words = toWords bytes
  base_decodes : base rv words = some d.projected

/-- The remaining body-gate range conjuncts the production parser enforces. -/
structure RangeObligations {Sig : Type} (d : Decoded Sig) : Prop where
  tx_ranges : Specie.Machines.DecodeRefinement.TxRanges d.txs
  matured_bound : ∀ s ∈ d.maturedSlots, s < 1073741824
  release_bound : ∀ r ∈ d.releases, r.slot < 1073741824
  release_gross : ∀ r ∈ d.releases, 0 ≤ r.gross ∧ r.gross ≤ 4294967295

/-- Given the obligations, the gated decode succeeds on every body production accepted. -/
theorem decodeCheckedBody_of_adapter {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {toWords : BodyBytes → List Word} {rv : Nat} {bytes : BodyBytes} {words : List Word}
    {d : Decoded Sig} {consumed txBytes : Nat}
    {Decodes : BodyBytes → Decoded Sig → Nat → Prop}
    (I : DecodeIdent base toWords rv bytes words d)
    (R : RangeObligations d)
    (C : Correspondence Decodes bytes d consumed txBytes) :
    Specie.Machines.DecodeRefinement.decodeCheckedBody base rv words = some d.projected := by
  have hgate : Specie.Machines.DecodeRefinement.BodyGate d.maturedSlots d.txs d.releases :=
    ⟨R.tx_ranges, R.matured_bound, R.release_bound, bodyGate_count_of_correspondence C, R.release_gross⟩
  simp only [Specie.Machines.DecodeRefinement.decodeCheckedBody, I.base_decodes, Decoded.projected]
  rw [if_pos hgate]

end Specie.CV2
