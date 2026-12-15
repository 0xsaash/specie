import Specie.Block.CV2Sha256
import Mathlib.Tactic

/-!
Payload-root construction, defined: the RFC-6962 Merkle Tree Hash and the leaf encoders.

Together with `CV2Sha256` this replaces the abstract `mth` / `LeafEnc` parameters of
`CV2PayloadSpec` with definitions. The obligation moves from "abstract parameters are the
production algorithms" to "these definitions are", checkable by execution against
`conformance/payload_kats.json`.

Validation (`formal/kat/gen_payloadkat.py` -> `PayloadKat.lean`) establishes agreement with the
conformance vectors at those vectors only. It is not a refinement proof against
`prover/validity/src/header.rs::payload_root` or `node/consensus/payload.hpp`.

Tree shape: an odd subtree is promoted at the largest power-of-two split, not by Bitcoin's
odd-node duplication, so three leaves split (2,1) and there is no second spelling of a root.
-/

set_option autoImplicit false

namespace Specie.CV2.Enc

open Specie.CV2.Sha256

/-- Largest power of two strictly below n (the RFC-6962 split point), for n ≥ 2. -/
def splitPoint : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let rec go (k acc : Nat) : Nat :=
      match k with
      | 0 => acc
      | k + 1 => if acc * 2 < n + 2 then go k (acc * 2) else acc
    go (n + 2) 1

/-- RFC-6962 Merkle Tree Hash with a fuel bound on the recursion. -/
def mthFuel : Nat → List (Array UInt8) → Array UInt8
  | _, [] => sha256 #[]
  | _, [d] => sha256 (#[(0 : UInt8)] ++ d)
  | 0, _ => sha256 #[]
  | fuel + 1, ds =>
    let k := splitPoint ds.length
    let l := mthFuel fuel (ds.take k)
    let r := mthFuel fuel (ds.drop k)
    sha256 (#[(1 : UInt8)] ++ l ++ r)

/-- Merkle Tree Hash of a leaf list. -/
def mth (ds : List (Array UInt8)) : Array UInt8 := mthFuel (ds.length + 1) ds


/-- A u64 as 8 little-endian bytes. -/
def u64le (x : Nat) : Array UInt8 :=
  (List.range 8).foldl (fun a i => a.push (UInt8.ofNat ((x / (256 ^ i)) % 256))) #[]

/-- A u32 as 4 little-endian bytes. -/
def u32le (x : Nat) : Array UInt8 :=
  (List.range 4).foldl (fun a i => a.push (UInt8.ofNat ((x / (256 ^ i)) % 256))) #[]

/-- A 12-limb Word as 48 bytes, each limb a little-endian u32. -/
def word48 (limbs : List Nat) : Array UInt8 :=
  (List.range 12).foldl (fun a i => a ++ u32le (limbs.getD i 0)) #[]

/-- Coinbase leaf: output count byte, then (amount u64 LE, owner 48 bytes) per output. -/
def coinbaseLeaf (outs : List (Nat × List Nat)) : Array UInt8 :=
  (outs.foldl (fun a p => a ++ u64le p.1 ++ word48 p.2) #[(UInt8.ofNat outs.length)])

/-- Matured-slot leaf: u32 LE count then u32 LE slots; always present, empty is 0x00000000. -/
def maturedLeaf (slots : List Nat) : Array UInt8 :=
  u32le slots.length ++ slots.foldl (fun a s => a ++ u32le s) #[]

/-- Release leaf of 188 bytes: chain id, net, dest, nullifier, slot index, SHA-256 of witness. -/
def releaseLeaf (chainId : List Nat) (net : Nat) (dest nf : List Nat) (idx : Nat)
    (witnessBytes : Array UInt8) : Array UInt8 :=
  word48 chainId ++ u64le net ++ word48 dest ++ word48 nf ++ u32le idx ++ sha256 witnessBytes

/-- Witness preimage hashed by a release leaf: length-prefixed proof and vk, then param words. -/
def witnessPreimage (proof vk : Array UInt8) (paramWords : List (List Nat)) : Array UInt8 :=
  u32le proof.size ++ proof ++ u32le vk.size ++ vk
    ++ paramWords.foldl (fun a w => a ++ word48 w) #[]

end Specie.CV2.Enc
