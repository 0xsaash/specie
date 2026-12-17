/-!
Decodes the three exported fixture bodies (genesis, blocks 1 and 2) with the body decoder.
Applies decodeBodyExact-style decoding to real bytes, recovers the coinbase owners, and builds the
formal Body values from the decode alone; only the height-derived coinbase salt is supplied.
The release and witness decoders are never called: bodies end after the transaction count.
midDecNoTx is deliberately partial: a body with transactions is rejected, not mis-decoded.
No amount cap is pinned here; theorems state the cap value 4294967295 (A_MAX) in their statements.
Also states the parse and payload-root obligations over the constructed bodies, including the
checked decoder (with its body gate) that the aggregate endpoint consumes.
-/

namespace Specie.RefChainDecode

open Specie.Protocol Specie.Machines.LockAuth
open Specie.CV2 (BodyBytes Decoded)
open Specie.Block.BodyWireDecode (take? leNat decodeBodyExact payloadVbytesOf)
open Specie.RefChainFields (gBytes b1Bytes b2Bytes)

abbrev Sg := Specie.RefChainPrim.Sg


open Specie.RefChainPrim (wordOf48 midDecNoTx decodeFixture bytesOfWords?)


/-- Genesis's body decodes to the empty body: no emission, coinbase, transactions or sections. -/
theorem genesis_decodes :
    (decodeFixture 4294967295 gBytes).map
        (fun d => (d.emission, d.coinbase.length, d.maturedSlots, d.txs.length, d.releases.length,
                   d.witnesses.length))
      = some (0, 0, [], 0, 0, 0) := by decide

/-- Block 1's body decodes to one coinbase coin at the emission amount and nothing else. -/
theorem b1_decode_shape :
    (decodeFixture 4294967295 b1Bytes).map
        (fun d => (d.emission, d.coinbase.map Prod.fst, d.maturedSlots, d.txs.length,
                   d.releases.length, d.witnesses.length))
      = some (50000000, [(50000000 : Int)], [], 0, 0, 0) := by decide

theorem b2_decode_shape :
    (decodeFixture 4294967295 b2Bytes).map
        (fun d => (d.emission, d.coinbase.map Prod.fst, d.maturedSlots, d.txs.length,
                   d.releases.length, d.witnesses.length))
      = some (50000000, [(50000000 : Int)], [], 0, 0, 0) := by decide


def b1Owner : Option Word := (decodeFixture 4294967295 b1Bytes).bind (fun d => (d.coinbase.map Prod.snd).head?)
def b2Owner : Option Word := (decodeFixture 4294967295 b2Bytes).bind (fun d => (d.coinbase.map Prod.snd).head?)

theorem owners_exist : b1Owner.isSome ∧ b2Owner.isSome := by decide

/-- The coinbase owners of blocks 1 and 2 are different words. -/
theorem owners_differ : b1Owner ≠ b2Owner := by decide

/-- The decoded owner word of block 1 losslessly represents its 48 owner bytes. -/
theorem b1_owner_round_trips :
    b1Owner.map (fun w =>
        (List.range 48).map (fun k => ((w ⟨k / 4 % 12, by omega⟩).toNat / 256 ^ (k % 4)) % 256))
      = some (((b1Bytes.drop 17).take 48).map UInt8.toNat) := by decide

theorem b2_owner_round_trips :
    b2Owner.map (fun w =>
        (List.range 48).map (fun k => ((w ⟨k / 4 % 12, by omega⟩).toNat / 256 ^ (k % 4)) % 256))
      = some (((b2Bytes.drop 17).take 48).map UInt8.toNat) := by decide


theorem occupancies :
    (decodeFixture 4294967295 gBytes).map payloadVbytesOf = some 13
  ∧ (decodeFixture 4294967295 b1Bytes).map payloadVbytesOf = some 69
  ∧ (decodeFixture 4294967295 b2Bytes).map payloadVbytesOf = some 69 := by decide

/-- A transaction-free body's literal length is its occupancy plus four placement bytes. -/
theorem occupancy_plus_placement :
    (gBytes.length : Int) = 13 + 4 ∧ (b1Bytes.length : Int) = 69 + 4 := by decide


/-- Builds a Body from a decode at a height, with the height-derived coinbase salt. -/
def bodyOfDecoded (height : Int) (d : Decoded Sg) (ws : List Word) : Body Sg :=
  { coinbase := (List.range d.coinbase.length).map (fun k =>
      { amount := (d.coinbase.getD k (0, ZERO)).1,
        owner := (d.coinbase.getD k (0, ZERO)).2,
        salt := Specie.RefChainPrim.H.coinbaseSalt height k }),
    txs := d.txs, releases := d.releases, matured := [], words := ws }

/-- Genesis's body constructed from its decode. -/
def gBodyOf : Option (Body Sg) :=
  (decodeFixture 4294967295 gBytes).map (fun d => bodyOfDecoded 0 d Specie.RefChainFields.gWords)
def b1BodyOf : Option (Body Sg) :=
  (decodeFixture 4294967295 b1Bytes).map (fun d => bodyOfDecoded 1 d Specie.RefChainFields.b1Words)
def b2BodyOf : Option (Body Sg) :=
  (decodeFixture 4294967295 b2Bytes).map (fun d => bodyOfDecoded 2 d Specie.RefChainFields.b2Words)

theorem bodies_exist : gBodyOf.isSome ∧ b1BodyOf.isSome ∧ b2BodyOf.isSome := by decide

/-- The constructed bodies have the expected coinbase, transaction and word counts. -/
theorem body_shapes :
    gBodyOf.map (fun b => (b.coinbase.length, b.txs.length, b.releases.length, b.matured.length,
                           b.words.length))
      = some (0, 0, 0, 0, 17)
  ∧ b1BodyOf.map (fun b => (b.coinbase.length, b.txs.length, b.releases.length, b.matured.length,
                            b.words.length))
      = some (1, 0, 0, 0, 73)
  ∧ b1BodyOf.map (fun b => b.coinbase.map Coin.amount) = some [(50000000 : Int)]
  ∧ b2BodyOf.map (fun b => b.coinbase.map Coin.amount) = some [(50000000 : Int)] := by decide

/-- The constructed block-1 coinbase amount equals the model's emission rule at height 1. -/
theorem constructed_amount_is_the_rule :
    b1BodyOf.map (fun b => b.coinbase.map Coin.amount) = some [Specie.RefChainPrim.H.emission 1] := by decide

/-- The capacity and fee loads computed from the constructed bodies' own counts. -/
theorem constructed_loads :
    b1BodyOf.map (fun b => Specie.RefChainPrim.blockCapacityLoadN b.coinbase.length (totalInputs b)
        (totalOutputs b) (countKind b 2) (countKind b 3) b.matured.length b.releases.length)
      = some 1
  ∧ gBodyOf.map (fun b => Specie.RefChainPrim.blockLoadN b.coinbase.length (totalInputs b) (totalOutputs b)
        (countKind b 2) (countKind b 3) b.releases.length)
      = some 0 := by decide


/-- Block 1's constructed body as a total value. -/
def b1BodyC : Body Sg :=
  b1BodyOf.getD (bodyOfDecoded 1 ⟨0, [], [], [], [], []⟩ [])

def b2BodyC : Body Sg :=
  b2BodyOf.getD (bodyOfDecoded 2 ⟨0, [], [], [], [], []⟩ [])

/-- The parse obligation for block 1 holds over the body the decode produced. -/
theorem nc_parses_b1 :
    Specie.RefChainPrim.decodeC Specie.RefChainNative.b1Hdr.rulesVersion b1BodyC.words
      = some (b1BodyC.coinbase.map (fun c => (c.amount, c.owner)), b1BodyC.matured.map (·.2),
              b1BodyC.txs, b1BodyC.releases) := by rfl

theorem nc_parses_b2 :
    Specie.RefChainPrim.decodeC Specie.RefChainNative.b2Hdr.rulesVersion b2BodyC.words
      = some (b2BodyC.coinbase.map (fun c => (c.amount, c.owner)), b2BodyC.matured.map (·.2),
              b2BodyC.txs, b2BodyC.releases) := by rfl

set_option maxHeartbeats 4000000

/-- Block 1's payload root equals the model payload root of the constructed body's words. -/
theorem nc_payload_b1_constructed :
    Specie.RefChainNative.b1Hdr.payloadRoot = Specie.RefChainPrim.H.payloadRoot b1BodyC.words := by
  show Specie.Block.PowHeaderRel.digestWord Specie.RefChainNative.b1Raw.payloadRoot = _
  congr 1

set_option maxHeartbeats 4000000
theorem nc_payload_b2_constructed :
    Specie.RefChainNative.b2Hdr.payloadRoot = Specie.RefChainPrim.H.payloadRoot b2BodyC.words := by
  show Specie.Block.PowHeaderRel.digestWord Specie.RefChainNative.b2Raw.payloadRoot = _
  congr 1


/-- The body gate holds on an empty body. -/
theorem bodyGate_empty :
    Specie.Machines.DecodeRefinement.BodyGate ([] : List Nat) ([] : List (Tx Sg)) ([] : List Release) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tx htx; simp at htx
  · intro s hs; simp at hs
  · intro r hr; simp at hr
  · norm_num

/-- Genesis's parse obligation holds through the checked decoder. -/
theorem nc_parses_checked_genesis :
    Specie.Machines.DecodeRefinement.decodeCheckedBody Specie.RefChainPrim.decodeC
        Specie.RefChainNative.gHdr.rulesVersion (Specie.RefChainFields.emptyBody Specie.RefChainFields.gWords).words
      = some ((Specie.RefChainFields.emptyBody Specie.RefChainFields.gWords).coinbase.map
                (fun c => (c.amount, c.owner)),
              (Specie.RefChainFields.emptyBody Specie.RefChainFields.gWords).matured.map (·.2),
              (Specie.RefChainFields.emptyBody Specie.RefChainFields.gWords).txs,
              (Specie.RefChainFields.emptyBody Specie.RefChainFields.gWords).releases) := by
  unfold Specie.Machines.DecodeRefinement.decodeCheckedBody
  rw [Specie.RefChainFields.nc_parses_genesis]
  exact if_pos bodyGate_empty

/-- Block 1's parse obligation holds through the checked decoder. -/
theorem nc_parses_checked_b1 :
    Specie.Machines.DecodeRefinement.decodeCheckedBody Specie.RefChainPrim.decodeC
        Specie.RefChainNative.b1Hdr.rulesVersion b1BodyC.words
      = some (b1BodyC.coinbase.map (fun c => (c.amount, c.owner)), b1BodyC.matured.map (·.2),
              b1BodyC.txs, b1BodyC.releases) := by
  unfold Specie.Machines.DecodeRefinement.decodeCheckedBody
  rw [nc_parses_b1]
  exact if_pos bodyGate_empty

theorem nc_parses_checked_b2 :
    Specie.Machines.DecodeRefinement.decodeCheckedBody Specie.RefChainPrim.decodeC
        Specie.RefChainNative.b2Hdr.rulesVersion b2BodyC.words
      = some (b2BodyC.coinbase.map (fun c => (c.amount, c.owner)), b2BodyC.matured.map (·.2),
              b2BodyC.txs, b2BodyC.releases) := by
  unfold Specie.Machines.DecodeRefinement.decodeCheckedBody
  rw [nc_parses_b2]
  exact if_pos bodyGate_empty

end Specie.RefChainDecode
