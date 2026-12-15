import Specie.Gen.GenPermConnect
import Specie.Machines.AuthPathFold
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Faithfulness of the signature-side Poseidon2 permutations, derived from the production AIR.
Covers the auth path's inner and outer node hashes, the batch's message-set digest fold and
the root-set digest fold. Each `*PermFaithful` premise is obtained from the equations the AIR
exports for a compression block (`RawPermBlock`) via `raw_to_perm`, with the concrete `PZ`.
The block bases and wired input lanes are those recovered from the composed signature AIR by
matching each of its compression blocks against the permutation emitter.
The outer node hash takes [inner output || tweak], with tweak = [DOM_TREE, ht, idx, kp, 0^5].
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.SigPermLiftRaw

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Gen.GenPerm

/-- What the composed signature AIR gives for its four compression blocks on every row. -/
structure SigPermBlocks (t : Trace) : Prop where
  apInner : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 8061 (packW (ofWord (word t r 8037)) (ofWord (word t r 8049)))
  apOuter : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 8276
      (packW (ofWord (word t r 8252))
             (ofWord (Specie.Machines.SigState.tweakW (fun i => t.main r (8033 + i)) (t.pp r 60) (t.main r c_XM_PIDX))))
  msd : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 7575 (packW (ofWord (word t r 7563)) (ofWord (word t r 7539)))
  rsd : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 8503 (packW (ofWord (word t r 8491)) (ofWord (word t r 8467)))

/-- Derives auth-path inner and outer node hash faithfulness from the block equations. -/
theorem ap_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : SigPermBlocks t) :
    Specie.Machines.SigState.ApPermFaithful t PZ where
  inner := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.apInner r hr))
  outer := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.apOuter r hr))

/-- Derives faithfulness of the batch message-set digest fold permutation. -/
theorem msd_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : SigPermBlocks t) :
    Specie.Machines.SigState.MsdPermFaithful t PZ :=
  fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.msd r hr))

/-- Derives faithfulness of the root-set digest fold permutation. -/
theorem rsd_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : SigPermBlocks t) :
    Specie.Machines.SigState.RsdPermFaithful t PZ :=
  fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.rsd r hr))

end Specie.Machines.SigPermLiftRaw
