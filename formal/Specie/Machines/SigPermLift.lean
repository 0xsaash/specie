import Specie.Machines.BlockPermLift
import Specie.Machines.SigState
import Specie.Machines.CoinbaseLink
import Specie.Machines.StateSeq
import Mathlib.Tactic

/-!
Faithfulness of the Poseidon2 permutations that fold owner sets, message sets, coinbase salts
and the release pair, derived from the AIR's block equations.
Each theorem turns the raw column equations in `BlockPermBlocks2` into the `*PermFaithful`
premise that the signature-state and coinbase proofs assume, with the concrete permutation `PZ`.
This module sits above `SigState` in the import order: the premise (column equations) is stated
below that cut, while its conclusion names `SigState` structures.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.SigPermLift

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Machines.BlockPermLift

/-- Derives owner-set and message-set fold permutation faithfulness from the block equations. -/
theorem blk_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : BlockPermBlocks2 t) :
    Specie.Machines.SigState.BlkPermFaithful t PZ where
  owner := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.owner r hr))
  msg := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.msg r hr))

/-- Derives faithfulness of the coinbase salt permutation from the block equations. -/
theorem salt_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : BlockPermBlocks2 t) :
    Specie.Machines.CoinbaseLink.SaltPermFaithful t PZ where
  salt := fun r hr => by
    have := block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.salt r hr))
    first | exact this | simpa [Specie.Machines.BlockPermLift.heightW, Specie.Machines.CoinbaseLink.heightWord] using this

theorem salt1_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : BlockPermBlocks2 t) :
    Specie.Machines.CoinbaseLink.SaltPerm1Faithful t PZ where
  salt := fun r hr => by
    have := block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.salt1 r hr))
    first | exact this | simpa [Specie.Machines.BlockPermLift.heightW, Specie.Machines.BlockPermLift.indexW, Specie.Machines.CoinbaseLink.heightWord, Specie.Machines.CoinbaseLink.indexWord] using this

/-- Derives faithfulness of the release-pair permutation from the block equations. -/
theorem relpair_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : BlockPermBlocks2 t) :
    Specie.Machines.StateSeq.RelPairFaithful t PZ where
  rel := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.relpair r hr))

end Specie.Machines.SigPermLift
