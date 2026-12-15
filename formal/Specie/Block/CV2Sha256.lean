import Mathlib.Tactic

/-!
SHA-256 (FIPS 180-4) defined in Lean, for use by the payload-root Merkle hash.

Defining the algorithm here, rather than taking it as a parameter, shrinks the obligation to 'this
definition is SHA-256', which can be checked against published test vectors.

Agreement is validated by execution against those vectors, not proved; it has the standing of a
known-answer test and is not a refinement proof against the Rust or C++ implementations.
The definitions work over Array with explicit index recursion, since closure-valued intermediates
are re-derived on every read in this corpus.
-/

set_option autoImplicit false

namespace Specie.CV2.Sha256

/-- The 64 round constants. -/
def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial hash value. -/
def H0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def bigSig0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def bigSig1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def smallSig0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
def smallSig1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ ((~~~x) &&& z)
def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- FIPS 180-4 padding: message, 0x80, zeros, then the bit length as 64-bit big-endian. -/
def pad (msg : Array UInt8) : Array UInt8 :=
  let len := msg.size
  let bitLen : UInt64 := (UInt64.ofNat len) * 8
  let withOne := msg.push 0x80
  let zeros := (64 - ((withOne.size + 8) % 64)) % 64
  let padded := (List.range zeros).foldl (fun (a : Array UInt8) _ => a.push 0) withOne
  (List.range 8).foldl
    (fun (a : Array UInt8) i => a.push (UInt8.ofNat ((bitLen >>> (UInt64.ofNat ((7 - i) * 8))).toNat % 256)))
    padded

/-- The 64-entry message schedule for one block. -/
def schedule (blk : Array UInt8) (off : Nat) : Array UInt32 :=
  let w0 : Array UInt32 := (List.range 16).foldl (fun (a : Array UInt32) i =>
    let b := fun (k : Nat) => (blk.getD (off + i * 4 + k) 0).toUInt32
    a.push (((b 0) <<< 24) ||| ((b 1) <<< 16) ||| ((b 2) <<< 8) ||| (b 3))) #[]
  (List.range 48).foldl (fun (a : Array UInt32) j =>
    let t := 16 + j
    a.push (smallSig1 (a.getD (t - 2) 0) + a.getD (t - 7) 0
            + smallSig0 (a.getD (t - 15) 0) + a.getD (t - 16) 0)) w0

/-- Compresses one 64-byte block into the running state. -/
def compress (st : Array UInt32) (blk : Array UInt8) (off : Nat) : Array UInt32 :=
  let w := schedule blk off
  let fin := (List.range 64).foldl (fun (v : Array UInt32) t =>
    let a := v.getD 0 0; let b := v.getD 1 0; let c := v.getD 2 0; let d := v.getD 3 0
    let e := v.getD 4 0; let f := v.getD 5 0; let g := v.getD 6 0; let h := v.getD 7 0
    let t1 := h + bigSig1 e + ch e f g + K.getD t 0 + w.getD t 0
    let t2 := bigSig0 a + maj a b c
    #[t1 + t2, a, b, c, d + t1, e, f, g]) st
  (List.range 8).foldl (fun (a : Array UInt32) i => a.push (st.getD i 0 + fin.getD i 0)) #[]

/-- SHA-256 of a byte array, as the 32 output bytes. -/
def sha256 (msg : Array UInt8) : Array UInt8 :=
  let p := pad msg
  let nblocks := p.size / 64
  let st := (List.range nblocks).foldl (fun (s : Array UInt32) i => compress s p (i * 64)) H0
  (List.range 8).foldl (fun (o : Array UInt8) i =>
    let x := st.getD i 0
    ((o.push (UInt8.ofNat ((x >>> 24).toNat % 256))).push (UInt8.ofNat ((x >>> 16).toNat % 256))
      |>.push (UInt8.ofNat ((x >>> 8).toNat % 256))).push (UInt8.ofNat (x.toNat % 256))) #[]

end Specie.CV2.Sha256
