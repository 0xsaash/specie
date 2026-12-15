import Specie.Machines.SigPermLiftRaw
import Specie.Block.PermRawCarried

/-!
The four signature permutation windows and the premise they discharge.
SigWindows states, for each of the four permutation sites the signature check needs, that the
window of 215 cells agrees with the expected permutation input. sigPermBlocks_of_windows turns
these windows into SigPermBlocks.
Kept in its own module so that nothing existing imports it and downstream files avoid the extra
elaboration cost. A generator script parses the structure below (one field per line), so the
window definitions cannot drift from the premise they discharge.
-/

set_option linter.unusedVariables false

namespace Specie.Block.SigPermWindows

open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Gen.GenPerm
open Specie.Block.PermRawCarried
open Specie.Machines.SigPermLiftRaw

/-- Window agreement on the 215 cells of each of the four signature permutation sites. -/
structure SigWindows (t : Trace) : Prop where
  msd : WindowCarries t 7575 (fun r => (packW (ofWord (word t r 7563)) (ofWord (word t r 7539))))
  apInner : WindowCarries t 8061 (fun r => (packW (ofWord (word t r 8037)) (ofWord (word t r 8049))))
  apOuter : WindowCarries t 8276 (fun r => (packW (ofWord (word t r 8252)) (ofWord (Specie.Machines.SigState.tweakW (fun i => t.main r (8033 + i)) (t.pp r 60) (t.main r 8032)))))
  rsd : WindowCarries t 8503 (fun r => (packW (ofWord (word t r 8491)) (ofWord (word t r 8467))))

/-- The signature permutation-block premise follows from the four windows. -/
theorem sigPermBlocks_of_windows {t : Trace} (W : SigWindows t) :
    Specie.Machines.SigPermLiftRaw.SigPermBlocks t :=
  { apInner := fun r _ => rawPermBlock_of_window W.apInner r
    apOuter := fun r _ => rawPermBlock_of_window W.apOuter r
    msd := fun r _ => rawPermBlock_of_window W.msd r
    rsd := fun r _ => rawPermBlock_of_window W.rsd r }

end Specie.Block.SigPermWindows
