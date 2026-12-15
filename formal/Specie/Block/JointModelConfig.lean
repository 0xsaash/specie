import Specie.Block.AggDescent

/-!
One configuration satisfying all three PoW premises of the joint endpoint at once.

The endpoint takes `ProductionPowLayout`, `ProductionPowOffsets` and `PowIdIdentified` together.
`Usable.cfg` meets the offsets but is refuted for the layout (its uniform `limbBound` of `p` clashes
with production's 16-bit scalar limbs), and `prodLayoutCfg` keeps a constant `powIdOf`, which cannot
satisfy `PowIdIdentified`. Here `powIdOf` is the real combiner (decode, preimage, Blake3, encode),
so that premise holds by reduction, and production's limb-bound table gives the layout.
This is the configuration half only; the model half (public inputs, verification predicate,
witnesses) lives in the later Joint modules.
-/

set_option autoImplicit false

namespace Specie.JointModel

open Specie.Block.AggInterface

/-- The real identifier: decode, take the PoW preimage, Blake3-hash, encode as sixteen limbs. -/
def realPowIdOf (v : List Nat) : List Nat :=
  match Specie.Machines.PowSpec.decodeHeader v with
  | some h =>
      match Specie.Machines.PowSpec.powPreimage h with
      | some pre => Specie.Machines.PowSpec.bytes16 (Specie.Machines.Blake3.blake3Chunk pre)
      | none => List.replicate 16 0
  | none => List.replicate 16 0

/-- `Usable.cfg` with production's limb bounds and the real identifier function. -/
noncomputable def cfg : Config :=
  { Specie.Block.AggDescent.Usable.cfg with
      limbBound := Specie.Block.AggDescent.prodPowLimbBound
      powIdOf := realPowIdOf }

/-- The configuration meets `ProductionPowLayout`. -/
theorem cfg_productionPowLayout : ProductionPowLayout cfg where
  slots := rfl
  meaningful := rfl
  dom := rfl
  bounds := by
    intro j h1 _
    show Specie.Block.AggDescent.prodPowLimbBound j = Specie.Machines.PowSpec.limbBoundAt j
    unfold Specie.Block.AggDescent.prodPowLimbBound
    rw [if_neg (by omega)]

/-- The configuration meets `ProductionPowOffsets`. -/
theorem cfg_productionPowOffsets : ProductionPowOffsets cfg := ⟨rfl, rfl, rfl, rfl⟩

/-- The layout is well-formed: every meaningful bound is at most `p`. -/
theorem cfg_powLayoutOk : PowLayoutOk cfg where
  meaningful_le := by norm_num [cfg, Specie.Block.AggDescent.Usable.cfg]
  dom_fits := by norm_num [cfg, Specie.Block.AggDescent.Usable.cfg]
  hashPrev_fits := by norm_num [cfg, Specie.Block.AggDescent.Usable.cfg]
  nbits_fits := by norm_num [cfg, Specie.Block.AggDescent.Usable.cfg]
  stateRoot_fits := by norm_num [cfg, Specie.Block.AggDescent.Usable.cfg]
  ringRoot_fits := by norm_num [cfg, Specie.Block.AggDescent.Usable.cfg]
  bound_le_p := by
    intro j _
    show Specie.Block.AggDescent.prodPowLimbBound j ≤ Specie.Block.AggInterface.p
    unfold Specie.Block.AggDescent.prodPowLimbBound Specie.Machines.PowSpec.limbBoundAt Specie.Block.AggInterface.p
      Specie.Poseidon2.p Specie.Machines.PowSpec.ORDER
    split_ifs <;> omega

/-- `powIdOf` agrees with `bytes16 (blake3Chunk pre)` on every vector the decoder accepts. -/
theorem cfg_powIdIdentified : PowIdIdentified cfg where
  agrees := by
    intro v h pre hd hp
    show realPowIdOf v = Specie.Machines.PowSpec.bytes16 (Specie.Machines.Blake3.blake3Chunk pre)
    simp only [realPowIdOf, hd, hp]

/-- The configuration enables history. -/
theorem cfg_historyEnabled : cfg.historyEnabled = true := rfl

end Specie.JointModel
