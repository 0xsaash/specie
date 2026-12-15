import Specie.Block.JointModelConfig

/-!
Symbolic identifier family: shape facts about the PoW header identifier, without its value.

A joint endpoint instance needs the aggregate's `idLatest` to equal the configuration's identifier
function applied to the header limbs. Evaluating that function (a Poseidon2 digest fold feeding
Blake3) is too slow for the kernel or `#eval`, so identifiers stay symbolic: the identity
`cfg.powIdOf v = idOf v` holds by `rfl`, and the constraints only need the shape (sixteen limbs,
each under `2^16`, hence canonical).
The shape lemmas hold for every input, including the default zero branches.
Nothing here bounds the identifier's value, which native PoW validation (hash meets target) needs.
-/

set_option autoImplicit false

namespace Specie.Block.JointIdentifier

open Specie.Block.AggInterface

/-- The identifier of a limb vector, as `JointModel.cfg` computes it. -/
def idOf (v : List Nat) : List Nat := Specie.JointModel.realPowIdOf v

/-- The configuration's identifier function is `idOf`, by reflexivity. -/
@[simp] theorem cfg_powIdOf (v : List Nat) : Specie.JointModel.cfg.powIdOf v = idOf v := rfl

/-- An identifier always has sixteen limbs. -/
theorem idOf_len (v : List Nat) : (idOf v).length = 16 := by
  unfold idOf Specie.JointModel.realPowIdOf
  split
  · split
    · exact Specie.Machines.PowSpec.bytes16_length 16 _ (by rw [Specie.Machines.Blake3.blake3Chunk_length])
    · simp
  · simp

/-- Every identifier limb is under 2^16. -/
theorem idOf_bounded (v : List Nat) : ∀ z ∈ idOf v, z < 65536 := by
  unfold idOf Specie.JointModel.realPowIdOf
  split
  · split
    · exact Specie.Machines.PowSpec.bytes16_mem_lt 16 _
        (by rw [Specie.Machines.Blake3.blake3Chunk_length]) (Specie.Machines.Blake3.blake3Chunk_bytes _)
    · intro z hz; simp at hz; omega
  · intro z hz; simp at hz; omega

/-- Every identifier limb is a canonical field element. -/
theorem idOf_canonical (v : List Nat) : ∀ z ∈ idOf v, z < Specie.Machines.PowSpec.ORDER := by
  intro z hz
  exact Specie.Machines.PowSpec.bytes16_limb_canonical z (idOf_bounded v z hz)

end Specie.Block.JointIdentifier
