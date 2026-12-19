/-!
States the fixture's checks as the actual NativeChecks and ValidParent fields for block 1.
Block 1 sits at height 1 with genesis as its parent. Each field is classified as discharged,
vacuous, a hypothesis, or satisfied by a placeholder, which is not evidence.
The coinbase owner and wire word list are parameters: statements quantify over both, so the
fields that read them are exactly the ones that remain dependent on them.
Two placeholder traps motivate the file: a constant-zero payload size makes the size check
true of any body, and a constant-zero payload length makes the base-fee check hold wrongly.
The exported bodies are also lifted from byte lists to word lists here.
-/

namespace Specie.RefChainFields

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec Specie.Block.PowHeaderRel
open Specie.RefChainChainFixture Specie.RefChainNative Specie.RefChainPrim

abbrev Sg := Specie.RefChainPrim.Sg


def bytesOf (l : List Nat) : Specie.CV2.BodyBytes := l.map (fun n => UInt8.ofNat n)

def gBytes : Specie.CV2.BodyBytes := bytesOf genesisBody
def b1Bytes : Specie.CV2.BodyBytes := bytesOf b1Body
def b2Bytes : Specie.CV2.BodyBytes := bytesOf b2Body

/-- Converting the exported body bytes through UInt8 and back loses nothing. -/
theorem bytes_round_trip :
    gBytes.map UInt8.toNat = genesisBody
  ∧ b1Bytes.map UInt8.toNat = b1Body
  ∧ b2Bytes.map UInt8.toNat = b2Body := by decide

def gWords : List Word := Specie.Block.BodyWireDecode.encodeBodyBytes gBytes
def b1Words : List Word := Specie.Block.BodyWireDecode.encodeBodyBytes b1Bytes
def b2Words : List Word := Specie.Block.BodyWireDecode.encodeBodyBytes b2Bytes

/-- The exported bodies have 17, 73 and 73 words. -/
theorem word_lengths : gWords.length = 17 ∧ b1Words.length = 73 ∧ b2Words.length = 73 := by decide


/-- Genesis's body is seventeen zero bytes. -/
theorem genesis_body_is_all_zero : genesisBody = List.replicate 17 0 := by decide

/-- Block 1's body bytes at the serializer's coinbase offsets read emission, count and amount. -/
theorem b1_body_bytes_at_the_coinbase_offsets :
    leToNat (b1Body.take 8) = 50000000
  ∧ b1Body.getD 8 0 = 1
  ∧ leToNat ((b1Body.drop 9).take 8) = 50000000 := by decide

/-- The emission in block 1's body bytes equals the model rule at height 1. -/
theorem b1_body_emission_is_the_rule : (leToNat (b1Body.take 8) : Int) = H.emission 1 := by decide


/-- A coinbase-only body at a height: one coinbase coin and nothing else. -/
def cbBody (height : Int) (ow : Word) (ws : List Word) : Body Sg :=
  { coinbase := [{ amount := H.emission height, owner := ow, salt := H.coinbaseSalt height 0 }],
    txs := [], releases := [], matured := [], words := ws }

/-- Genesis's body as exported: no coinbase, transactions, releases or matured entries. -/
def emptyBody (ws : List Word) : Body Sg :=
  { coinbase := [], txs := [], releases := [], matured := [], words := ws }

/-- Block 1's context: genesis is the parent and there are no older ancestors. -/
def ctx1 {R B : Type} (ring : R) (bridge : B) : Context Sg R B :=
  { parent := gHdr, older := [], parentBody := emptyBody gWords, ring := ring, bridge := bridge }


/-- Block 1's height is its parent's height plus one. -/
theorem nc_height {R B : Type} (ring : R) (bridge : B) :
    b1Hdr.height = (ctx1 ring bridge).parent.height + 1 := by
  show (1 : Int) = 0 + 1
  norm_num

/-- The ancestor list bottoms out at height 0. -/
theorem vp_covered {R B : Type} (ring : R) (bridge : B) :
    (((ctx1 ring bridge).parent :: (ctx1 ring bridge).older).getLast?).map Header.height
      = some 0 := rfl

/-- A single-element ancestor list is a chain for any header identifier. -/
theorem vp_chain {R B : Type} (hid : Header → Word) (ring : R) (bridge : B) :
    Chain hid ((ctx1 ring bridge).parent :: (ctx1 ring bridge).older) := trivial

/-- The median of a one-element list is that element. -/
theorem median_singleton (a : Int) : median [a] = a := by simp [median]

/-- Block 1's timestamp is above the median of its ancestor window. -/
theorem nc_time {R B : Type} (ring : R) (bridge : B) :
    median ((((ctx1 ring bridge).parent :: (ctx1 ring bridge).older).take 11).map
      Header.nTime) < b1Hdr.nTime := by
  show median [(1700000000 : Int)] < 1700000600
  rw [median_singleton]
  norm_num


/-- A coinbase-only body has an empty op table, for any height, owner and words. -/
theorem opTable_empty (height : Int) (ow : Word) (ws : List Word) :
    opTable H (cbBody height ow ws) = [] := by simp [opTable, cbBody]

theorem exec_bytes_are_zero : b1Raw.executionRoot = List.replicate 48 0 := by decide

/-- Block 1's execution root is the empty fold of its op table. -/
theorem nc_execution_root (ow : Word) (ws : List Word) :
    b1Hdr.executionRoot = (opTable H (cbBody 1 ow ws)).foldl H.P ZERO := by
  rw [opTable_empty]
  show wordOfRoot b1Raw.executionRoot = ZERO
  rw [exec_bytes_are_zero]
  funext i
  fin_cases i <;> rfl


/-- Block 1's capacity load is within the block load bound, given 1 ≤ MAX_BLOCK_LOAD. -/
theorem nc_capacity (Q : Params) (ow : Word) (ws : List Word) (hQ : 1 ≤ Q.MAX_BLOCK_LOAD) :
    H.blockCapacityLoad (cbBody 1 ow ws).coinbase.length (totalInputs (cbBody 1 ow ws))
      (totalOutputs (cbBody 1 ow ws)) (countKind (cbBody 1 ow ws) 2) (countKind (cbBody 1 ow ws) 3)
      (cbBody 1 ow ws).matured.length (cbBody 1 ow ws).releases.length ≤ Q.MAX_BLOCK_LOAD := by
  show ((blockCapacityLoadN 1 0 0 0 0 0 0 : Nat) : Int) ≤ Q.MAX_BLOCK_LOAD
  rw [show blockCapacityLoadN 1 0 0 0 0 0 0 = 1 from fixture_loads.2]
  exact_mod_cast hQ


theorem nc_tx_fields_vacuous (Q : Params) (hgt : Int) (SigVerify : Word → Word → Sg → Prop)
    (ow : Word) (ws : List Word) :
    (∀ k : Nat, ∀ tx ∈ (cbBody 1 ow ws).txs[k]?, tx.inputs ≠ [] ∧ (tx.kind = .spend → tx.outputs ≠ []))
    ∧ (∀ k : Nat, ∀ tx ∈ (cbBody 1 ow ws).txs[k]?, ∀ inp ∈ tx.inputs,
        SigVerify inp.coin.owner (message (height := hgt) Q H tx) inp.sig)
    ∧ (∀ k : Nat, ∀ tx ∈ (cbBody 1 ow ws).txs[k]?, ∀ a o mc, tx.kind = .lock a o mc →
        Q.FLOOR ≤ a ∧ a ≤ Q.A_MAX) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro k tx htx <;> simp [cbBody] at htx

theorem nc_release_fields_vacuous (Q : Params) (ow : Word) (ws : List Word) :
    ((cbBody 1 ow ws).releases ≠ [] → Q.AGG_LAG < b1Hdr.height)
    ∧ (∀ r ∈ (cbBody 1 ow ws).releases, 0 ≤ r.gross ∧ r.gross ≤ Q.A_MAX ∧ r.gross ≤ Q.MAX_RELEASE_AMOUNT ∧
      r.net = r.gross - releaseFee Q H b1Hdr.height r.gross ∧ Q.FLOOR ≤ r.net) := by
  refine ⟨fun h => absurd rfl h, ?_⟩
  intro r hr
  simp [cbBody] at hr


theorem nc_pow_of_hash (pre : List Nat) (hpre : powPreimage b1Raw = some pre)
    (hhash : Specie.Machines.Blake3.blake3Chunk pre = b1Id) : powValidOfModel b1Hdr :=
  b1Hdr_powValidOfModel pre hpre hhash

theorem nc_prev_of_hash {R B : Type} (ring : R) (bridge : B)
    (pre : List Nat) (hpre : powPreimage gRaw = some pre)
    (hhash : Specie.Machines.Blake3.blake3Chunk pre = genesisId) :
    b1Hdr.prevId = headerIdOf (ctx1 ring bridge).parent :=
  prev_of_hash_fact pre hpre hhash


/-- Genesis's payload size is within the cap, given 17 ≤ MAX_PAYLOAD. -/
theorem nc_size_genesis (Q : Params) (hQ : 17 ≤ Q.MAX_PAYLOAD) :
    H.payloadBytes (emptyBody gWords).words ≤ Q.MAX_PAYLOAD := by
  show ((gWords.length : Nat) : Int) ≤ Q.MAX_PAYLOAD
  rw [show gWords.length = 17 from word_lengths.1]
  exact_mod_cast hQ

theorem nc_size_b1 (Q : Params) (ow : Word) (hQ : 73 ≤ Q.MAX_PAYLOAD) :
    H.payloadBytes (cbBody 1 ow b1Words).words ≤ Q.MAX_PAYLOAD := by
  show ((b1Words.length : Nat) : Int) ≤ Q.MAX_PAYLOAD
  rw [show b1Words.length = 73 from word_lengths.2.1]
  exact_mod_cast hQ


theorem b1_base_fee : b1Hdr.baseFee = 2 := by decide

theorem g_base_fee : gHdr.baseFee = 2 := by decide

/-- Genesis's occupancy is 13, the framing of an empty body. -/
theorem genesis_payload_len : H.payloadLen gWords = 13 := by decide

/-- Block 1's base fee follows from genesis's fee, occupancy and fee load. -/
theorem vp_base_fee {R B : Type} (ring : R) (bridge : B) :
    b1Hdr.baseFee
      = H.baseFeeNext (ctx1 ring bridge).parent.baseFee
          (H.payloadLen (ctx1 ring bridge).parentBody.words)
          (H.blockLoad (ctx1 ring bridge).parentBody.coinbase.length
            (totalInputs (ctx1 ring bridge).parentBody)
            (totalOutputs (ctx1 ring bridge).parentBody)
            (countKind (ctx1 ring bridge).parentBody 2)
            (countKind (ctx1 ring bridge).parentBody 3)
            (ctx1 ring bridge).parentBody.releases.length) := by
  simp only [ctx1, emptyBody, totalInputs, totalOutputs, countKind, List.length_cons, List.length_nil,
             List.map_nil, List.sum_nil, List.filter_nil]
  rw [b1_base_fee, g_base_fee, genesis_payload_len]
  decide


/-- Genesis's payload root commits its empty body's words. -/
theorem nc_payload_genesis : gHdr.payloadRoot = H.payloadRoot (emptyBody gWords).words := by
  show Specie.Block.PowHeaderRel.digestWord gRaw.payloadRoot = _
  congr 1

set_option maxHeartbeats 4000000

/-- Block 1's payload root commits its two-leaf payload tree. -/
theorem nc_payload_b1 : b1Hdr.payloadRoot = H.payloadRoot (cbBody 1 ZERO b1Words).words := by
  show Specie.Block.PowHeaderRel.digestWord b1Raw.payloadRoot = _
  congr 1

/-- The decoder returns the four components the parse obligation compares for genesis. -/
theorem nc_parses_genesis :
    Specie.RefChainPrim.decodeC gHdr.rulesVersion (emptyBody gWords).words
      = some ((emptyBody gWords).coinbase.map (fun c => (c.amount, c.owner)),
              (emptyBody gWords).matured.map (·.2), (emptyBody gWords).txs,
              (emptyBody gWords).releases) := by
  rfl



/-- Block 1's nBits equals the parameter maximum target, which is the anchor encoding. -/
theorem nc_difficulty_b1 (Q : Params)
    (hQ : Q.MAX_TARGET_NBITS
        = (Specie.Block.AsertSpec.compactEncode Specie.Block.AsertSpec.katAnchorTarget : Int)) :
    b1Hdr.nBits = Q.MAX_TARGET_NBITS := by
  rw [hQ]; decide

/-- Block 2's nBits is the ASERT output, stationary at the anchor value. -/
theorem nc_difficulty_b2 :
    b2Hdr.nBits = H.asertNbits b1Hdr.nTime b1Hdr.nTime b1Hdr.height := by decide

end Specie.RefChainFields
