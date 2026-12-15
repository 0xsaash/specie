import Mathlib.Tactic

/-!
Concrete BLAKE3 restricted to a single chunk, executable and kernel-evaluable.
It defines the compression function, message schedule, chunk chaining and output encoding over
modular `Nat` words, giving the abstract hash of the proof-of-work spec a concrete instance.
Scope: the PoW preimage is a fixed 380 bytes (4 + 4 + 324 + 48), so it is always one chunk of
six blocks and BLAKE3's parent-node tree never arises. `blake3Chunk` is only valid for inputs
of at most 1024 bytes, which is why the PoW entry point fixes the length.
Keyed hashing and key derivation are out of scope: the PoW hash is unkeyed, so the chaining
value starts at `IV` and the keyed and derive-key flags are never set.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Machines.Blake3

/-- A 32-bit word as a `Nat` below 2^32, arithmetic mod 2^32 (the kernel cannot reduce `UInt32`). -/
abbrev W := Nat

/-- The word modulus, 2^32. -/
def M : Nat := 4294967296

def wadd (x y : W) : W := (x + y) % M
def wxor (x y : W) : W := x ^^^ y
/-- Rotate a 32-bit word right by `n` bits. -/
def rotr (x : W) (n : Nat) : W := ((x >>> n) ||| (x <<< (32 - n))) % M

/-- The BLAKE2s/BLAKE3 initialisation vector. -/
def IV : Array W :=
  #[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

/-- Domain flags; only chunk-start, chunk-end and root can be set on this path. -/
def CHUNK_START : W := 1
def CHUNK_END : W := 2
def ROOT : W := 8

/-- The message-word permutation applied between rounds. -/
def MSG_PERMUTATION : Array Nat := #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

/-- The G mixing function on a 16-word state held as an `Array`. -/
def g (s : Array W) (a b c d : Nat) (mx my : W) : Array W :=
  let va := s.getD a 0; let vb := s.getD b 0; let vc := s.getD c 0; let vd := s.getD d 0
  let va := wadd (wadd va vb) mx
  let vd := rotr (wxor vd va) 16
  let vc := wadd vc vd
  let vb := rotr (wxor vb vc) 12
  let va := wadd (wadd va vb) my
  let vd := rotr (wxor vd va) 8
  let vc := wadd vc vd
  let vb := rotr (wxor vb vc) 7
  ((((s.setIfInBounds a va).setIfInBounds b vb).setIfInBounds c vc).setIfInBounds d vd)

/-- One round: four column mixes followed by four diagonal mixes. -/
def roundFn (s : Array W) (m : Array W) : Array W :=
  let s := g s 0 4 8 12 (m.getD 0 0) (m.getD 1 0)
  let s := g s 1 5 9 13 (m.getD 2 0) (m.getD 3 0)
  let s := g s 2 6 10 14 (m.getD 4 0) (m.getD 5 0)
  let s := g s 3 7 11 15 (m.getD 6 0) (m.getD 7 0)
  let s := g s 0 5 10 15 (m.getD 8 0) (m.getD 9 0)
  let s := g s 1 6 11 12 (m.getD 10 0) (m.getD 11 0)
  let s := g s 2 7 8 13 (m.getD 12 0) (m.getD 13 0)
  let s := g s 3 4 9 14 (m.getD 14 0) (m.getD 15 0)
  s

def permuteMsg (m : Array W) : Array W :=
  Array.ofFn (n := 16) (fun i : Fin 16 => m.getD (MSG_PERMUTATION.getD i.val 0) 0)

/-- The compression function: full 16-word output, whose first eight words are the chaining value. -/
def compress (cv : Array W) (block : Array W) (counterLo counterHi blockLen flags : W) : Array W :=
  let s0 : Array W :=
    #[cv.getD 0 0, cv.getD 1 0, cv.getD 2 0, cv.getD 3 0,
      cv.getD 4 0, cv.getD 5 0, cv.getD 6 0, cv.getD 7 0,
      IV.getD 0 0, IV.getD 1 0, IV.getD 2 0, IV.getD 3 0,
      counterLo, counterHi, blockLen, flags]
  let go := fun (p : Array W × Array W) =>
    (roundFn p.1 p.2, permuteMsg p.2)
  let p := go (s0, block)
  let p := go p
  let p := go p
  let p := go p
  let p := go p
  let p := go p
  let s := (roundFn p.1 p.2)
  Array.ofFn (n := 16) (fun i : Fin 16 =>
    if i.val < 8 then wxor (s.getD i.val 0) (s.getD (i.val + 8) 0)
    else wxor (s.getD i.val 0) (cv.getD (i.val - 8) 0))


/-- A 64-byte block as 16 little-endian words; a short final block is zero-padded. -/
def blockWords (b : List Nat) : Array W :=
  Array.ofFn (n := 16) (fun i : Fin 16 =>
    let o := i.val * 4
    b.getD o 0 + 256 * b.getD (o + 1) 0 + 65536 * b.getD (o + 2) 0 + 16777216 * b.getD (o + 3) 0)

/-- The 32-byte output: the first eight words, little-endian. -/
def cvBytes (s : Array W) : List Nat :=
  (List.range 32).map (fun k => (s.getD (k / 4) 0 / 256 ^ (k % 4)) % 256)

theorem cvBytes_length (s : Array W) : (cvBytes s).length = 32 := by
  simp [cvBytes]

theorem cvBytes_bytes (s : Array W) : ∀ x ∈ cvBytes s, x < 256 := by
  intro x hx
  simp only [cvBytes, List.mem_map] at hx
  obtain ⟨k, -, rfl⟩ := hx
  exact Nat.mod_lt _ (by omega)

-- Structural recursion on a fuel argument, not `termination_by`: well-founded recursion does not
-- reduce in the kernel, which would break `decide`-checked known-answer tests.
def chunkBlocksAux : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _, [] => []
  | n + 1, l => l.take 64 :: chunkBlocksAux n (l.drop 64)

def chunkBlocks (l : List Nat) : List (List Nat) := chunkBlocksAux (l.length / 64 + 1) l


/-- Folds a chunk's blocks; the last block carries the chunk-end and root flags. -/
def chunkFold : Array W → List (List Nat) → Bool → Array W
  | cv, [], _ => cv
  | cv, [b], first =>
      let flags := (if first then CHUNK_START else 0) ||| CHUNK_END ||| ROOT
      compress cv (blockWords b) 0 0 b.length flags
  | cv, b :: rest, first =>
      let flags := if first then CHUNK_START else 0
      let out := compress cv (blockWords b) 0 0 64 flags
      chunkFold (Array.ofFn (n := 8) (fun i : Fin 8 => out.getD i.val 0)) rest false

/-- Unkeyed BLAKE3 of a single chunk (at most 1024 bytes); empty input is one empty block. -/
def blake3Chunk (msg : List Nat) : List Nat :=
  let blocks := if msg.isEmpty then [[]] else chunkBlocks msg
  cvBytes (chunkFold IV blocks true)

theorem blake3Chunk_length (m : List Nat) : (blake3Chunk m).length = 32 := by
  simp [blake3Chunk, cvBytes_length]

theorem blake3Chunk_bytes (m : List Nat) : ∀ x ∈ blake3Chunk m, x < 256 := by
  intro x hx; exact cvBytes_bytes _ x hx

end Specie.Machines.Blake3
