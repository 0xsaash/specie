import Specie.Gen.Poseidon2Consts
import Specie.Machines.LockAuth
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Specification of the width-24 Poseidon2 permutation that the protocol's compression `Prim.P` is.

A function over `ZMod p` with p = 2^31 - 2^24 + 1 (KoalaBear). Every constant is read from
the generated `Poseidon2Consts`, emitted from the prover's frozen round constants and diffusion
tables, so the spec cannot drift from the implementation's tables. The structure follows the
prover's `poseidon2_w24.rs`: external layer (per 4-element block the fixed 4x4 MDS, then the outer
circulant `state[i] += sum_{j = i mod 4} state[j]`); internal layer
(`state[i] = sumCoeff*sum(state) + state[i]*diag[i]`); 4 full rounds, 23 partial rounds (constant
added to and cube taken on lane 0 only), 4 full rounds; output = first 12 lanes.
`P a b = perm([a(12) || b(12)])[0..12]`, one permutation. That these equations are the AIR's
perm-block constraints is checked by an executable twin, a random-evaluation identity test against
the AIR's symbolic constraints.
-/

set_option linter.unusedVariables false

namespace Specie.Poseidon2

/-- The KoalaBear prime, `2^31 - 2^24 + 1`. This is the single definition of the field
modulus; `Specie.Machines.KoalaLift.p` and the `P` of `LiftCore` and `ChainIdO13Lift`
coerce it to `Int`. Transparent, so arithmetic tactics see the numeral. -/
abbrev p : Nat := 2130706433
abbrev K : Type := ZMod p

/-- A permutation state: lane `i` for `i < 24`; lanes at or above 24 are never read. -/
abbrev St : Type := Nat → K

def cst (l : List Nat) (i : Nat) : K := ((l.getD i 0 : Nat) : K)

/-- Beginning full-round constants, from the extracted tables. -/
def begC (k i : Nat) : K := cst (Specie.Gen.Poseidon2Consts.beg.getD k []) i
def endC (k i : Nat) : K := cst (Specie.Gen.Poseidon2Consts.end.getD k []) i
def partC (k : Nat) : K := cst Specie.Gen.Poseidon2Consts.part k
def diag (i : Nat) : K := cst Specie.Gen.Poseidon2Consts.diag i
def sumCoeff : K := (Specie.Gen.Poseidon2Consts.sumCoeff : Nat)

/-- The fixed 4x4 MDS applied to the block containing lane `i`. -/
def mds4 (s : St) (i : Nat) : K :=
  let b := 4 * (i / 4)
  let x0 := s b; let x1 := s (b + 1); let x2 := s (b + 2); let x3 := s (b + 3)
  let t01 := x0 + x1
  let t23 := x2 + x3
  let t0123 := t01 + t23
  let t01123 := t0123 + x1
  let t01233 := t0123 + x3
  match i % 4 with
  | 0 => t01123 + t01
  | 1 => t01123 + x2 + x2
  | 2 => t01233 + t23
  | _ => t01233 + x0 + x0

/-- The outer circulant's column sum over lanes congruent to `k` mod 4. -/
def colSum (s : St) (k : Nat) : K := s k + s (k + 4) + s (k + 8) + s (k + 12) + s (k + 16) + s (k + 20)

/-- The external linear layer: the 4x4 blocks, then the circulant column sums. -/
def extLin (s : St) : St := fun i => mds4 s i + colSum (mds4 s) (i % 4)

/-- The sum of all 24 lanes. -/
def fullSum (s : St) : K :=
  s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 + s 10 + s 11 +
  s 12 + s 13 + s 14 + s 15 + s 16 + s 17 + s 18 + s 19 + s 20 + s 21 + s 22 + s 23

/-- The internal linear layer. -/
def intLin (s : St) : St := fun i => sumCoeff * fullSum s + s i * diag i

/-- One full round: add constants, cube every lane, external layer. -/
def fullRound (rc : Nat → K) (s : St) : St := extLin (fun i => (s i + rc i) ^ 3)

/-- One partial round: add and cube on lane 0, then the internal layer. -/
def partRound (c : K) (s : St) : St := intLin (fun i => if i = 0 then (s 0 + c) ^ 3 else s i)

/-- State after the first `k` beginning full rounds; index 0 is the input's external layer. -/
def begState (x : St) : Nat → St
  | 0 => extLin x
  | k + 1 => fullRound (begC k) (begState x k)

/-- State after the first `k` partial rounds. -/
def partState (x : St) : Nat → St
  | 0 => begState x 4
  | k + 1 => partRound (partC k) (partState x k)

/-- State after the first `k` ending full rounds. -/
def endState (x : St) : Nat → St
  | 0 => partState x 23
  | k + 1 => fullRound (endC k) (endState x k)

/-- The width-24 permutation: 4 full, 23 partial, 4 full rounds. -/
def permute (x : St) : St := endState x 4

/-- The protocol's compression `P a b = permute([a || b])[0..12]` packs two words into a state. -/
def packW (a b : Nat → K) : St := fun i => if i < 12 then a i else b (i - 12)
def compress (a b : Nat → K) : Nat → K := fun i => permute (packW a b) i

/-- A 12-limb integer `Word` as the spec's lane vector. -/
def ofWord (w : Specie.Machines.LockAuth.Word) : Nat → K := fun i => if h : i < 12 then ((w ⟨i, h⟩ : Int) : K) else 0

/-- The protocol's compression as an integer word, each limb the canonical representative. -/
def PZ (a b : Specie.Machines.LockAuth.Word) : Specie.Machines.LockAuth.Word :=
  fun i => ((compress (ofWord a) (ofWord b) i.val).val : Int)

/-- A canonical integer cell equals the canonical representative of its `ZMod p` image. -/
theorem val_of_canon {x : Int} (h : 0 ≤ x ∧ x < 2130706433) : (((x : Int) : K).val : Int) = x := by
  obtain ⟨h0, h1⟩ := h
  lift x to Nat using h0 with n hn
  have : ((n : Int) : K) = ((n : Nat) : K) := by push_cast; ring
  rw [this, ZMod.val_natCast_of_lt (by exact_mod_cast h1)]

end Specie.Poseidon2
