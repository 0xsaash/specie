import Specie.Block.CV2PayloadSpec
import Specie.Block.CV2PayloadEnc

/-!
Concrete payload-root suppliers: the byte encoders and the RFC-6962 Merkle hash.

CV2PayloadSpec takes the leaf encoders and the Merkle hash as parameters. This module instantiates
the coinbase, matured and release leaf encoders (from CV2PayloadEnc) and the Merkle hash (over
CV2Sha256), and proves that encoding a 12-limb Word as 48 bytes is lossless when each limb is a u32.

Agreement with production is established by execution (formal/kat/run_payload.sh: published
SHA-256 vectors, conformance/payload_kats.json and extra vectors), not by a refinement proof.
Still parameters: txLeaf (the transaction wire serializer, not implemented here) and emb (how a
32-byte digest sits in the model's Word-typed header field, a header-serialization question).
-/

set_option autoImplicit false

namespace Specie.CV2.Inst

open Specie.CV2 Specie.CV2.Enc Specie.CV2.Sha256 Specie.Protocol Specie.Machines.LockAuth

/-- The twelve limbs of a Word as naturals, in limb order. -/
def limbsOf (x : Word) : List Nat := List.ofFn (fun i : Fin 12 => (x i).toNat)

/-- A Word as its 48 wire bytes: twelve little-endian u32 limbs. -/
def wordBytes (x : Word) : Array UInt8 := word48 (limbsOf x)

/-- Every limb of the Word lies in the u32 range, so wordBytes loses nothing. -/
def LimbsU32 (x : Word) : Prop := ∀ i : Fin 12, 0 ≤ x i ∧ x i < 4294967296

/-- A canonical-limb Word has u32 limbs, since the field modulus is below 2^32. -/
theorem limbsU32_of_canon {x : Word} (h : ∀ i, Specie.Machines.FieldCollision.Canon (x i)) : LimbsU32 x := by
  intro i
  obtain ⟨h0, hp⟩ := h i
  exact ⟨h0, by omega⟩

/-- Little-endian reader for a four-byte field. -/
def u32dec (b : Array UInt8) : Nat :=
  (b.getD 0 0).toNat + 256 * (b.getD 1 0).toNat + 65536 * (b.getD 2 0).toNat
    + 16777216 * (b.getD 3 0).toNat

/-- u32le round-trips through u32dec on values below 2^32. -/
theorem u32dec_u32le {a : Nat} (ha : a < 4294967296) : u32dec (u32le a) = a := by
  simp only [u32le, u32dec, List.range, List.range.loop, List.foldl, Array.getD]
  simp
  omega

/-- u32le is injective on values below 2^32. -/
theorem u32le_inj {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) (h : u32le a = u32le b) :
    a = b := by
  rw [← u32dec_u32le ha, ← u32dec_u32le hb, h]

/-- Reads limb i back out of a 48-byte Word encoding. -/
def limbDec (b : Array UInt8) (i : Nat) : Nat :=
  (b.getD (4*i) 0).toNat + 256 * (b.getD (4*i+1) 0).toNat
    + 65536 * (b.getD (4*i+2) 0).toNat + 16777216 * (b.getD (4*i+3) 0).toNat

/-- Each 4-byte window of word48 decodes back to its limb when the limb is below 2^32. -/
theorem limbDec_word48 (xs : List Nat) (i : Fin 12) (h : xs.getD i.val 0 < 4294967296) :
    limbDec (word48 xs) i.val = xs.getD i.val 0 := by
  fin_cases i <;>
    (simp only [word48, limbDec, u32le, List.range, List.range.loop, List.foldl]
     simp only [List.getD_eq_getElem?_getD] at h
     simp
     omega)

theorem limbsOf_get (x : Word) (i : Fin 12) : (limbsOf x).getD i.val 0 = (x i).toNat := by
  simp only [limbsOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

/-- Under LimbsU32, every limb reads back out of the Word's 48 bytes. -/
theorem wordBytes_faithful {x : Word} (hx : LimbsU32 x) (i : Fin 12) :
    limbDec (wordBytes x) i.val = (x i).toNat := by
  have hb : (limbsOf x).getD i.val 0 < 4294967296 := by
    rw [limbsOf_get]; have := (hx i).1; have := (hx i).2; omega
  rw [wordBytes, limbDec_word48 _ i hb, limbsOf_get]

/-- wordBytes is injective on Words whose limbs are all u32. -/
theorem wordBytes_inj {x y : Word} (hx : LimbsU32 x) (hy : LimbsU32 y)
    (h : wordBytes x = wordBytes y) : x = y := by
  funext i
  have hfx := wordBytes_faithful hx i
  have hfy := wordBytes_faithful hy i
  have : (x i).toNat = (y i).toNat := by rw [← hfx, ← hfy, h]
  have hx0 := (hx i).1
  have hy0 := (hy i).1
  omega


/-- The concrete coinbase leaf at the LeafEnc type. -/
def coinbaseLeafC (outs : List (Int × Word)) : List Byte :=
  (coinbaseLeaf (outs.map (fun p => (p.1.toNat, limbsOf p.2)))).toList

/-- The concrete matured leaf: a u32 LE count then u32 LE slots, present even when empty. -/
def maturedLeafC (slots : List Nat) : List Byte := (maturedLeaf slots).toList

def releaseWitnessBytes (W : WireWitness) : Array UInt8 :=
  let p := W.paramWords
  witnessPreimage W.proofBytes.toArray W.vkBytes.toArray
    [limbsOf p.burnContract, limbsOf p.anchorGenesis, limbsOf p.recoveryRule, limbsOf p.releaseVkCommit,
     limbsOf p.config]

/-- The concrete release leaf, with the witness's parameter words in RegParams field order. -/
def releaseLeafC (r : Release) (W : WireWitness) : List Byte :=
  (releaseLeaf (limbsOf r.chain) r.net.toNat (limbsOf r.dest) (limbsOf r.nf) r.slot
    (releaseWitnessBytes W)).toList

def batchReleaseLeafC (r : Release) (count : Nat) (W : WireWitness) : List Byte :=
  (releaseLeaf (limbsOf r.chain) r.gross.toNat (limbsOf r.dest) (limbsOf r.nf) r.slot
    (u32le count ++ releaseWitnessBytes W)).toList

/-- The leaf encoders with three of four concrete; txLeaf is supplied by the caller. -/
def leafEncOf {Sig : Type} (txLeaf : Tx Sig → List Byte) : LeafEnc Sig :=
  { coinbaseLeaf := coinbaseLeafC, maturedLeaf := maturedLeafC, txLeaf := txLeaf,
    releaseLeaf := releaseLeafC }

/-- The concrete Merkle hash, up to how a 32-byte digest is read as a header Word. -/
def mthOf (emb : Array UInt8 → Word) (ds : List (List Byte)) : Word :=
  emb (mth (ds.map List.toArray))

/-- The empty leaf list hashes to the embedding of SHA-256 of the empty string. -/
theorem mthOf_empty (emb : Array UInt8 → Word) : mthOf emb [] = emb (sha256 #[]) := by
  simp only [mthOf, List.map_nil, mth, mthFuel]

/-- An empty decoded body commits the single-leaf hash of the empty matured leaf. -/
theorem payloadRootOf_empty {Sig : Type} (txLeaf : Tx Sig → List Byte) (emb : Array UInt8 → Word)
    (d : Decoded Sig) (hcb : d.coinbase.isEmpty) (htx : d.txs = []) (hrel : d.releases = []) :
    payloadRootOf (leafEncOf txLeaf) (mthOf emb) d
      = emb (sha256 (#[(0 : UInt8)] ++ maturedLeaf d.maturedSlots)) := by
  simp only [payloadRootOf, payloadLeaves_empty _ d hcb htx hrel, leafEncOf, maturedLeafC,
    mthOf, mth, mthFuel, List.map, Array.toArray_toList]

end Specie.CV2.Inst
