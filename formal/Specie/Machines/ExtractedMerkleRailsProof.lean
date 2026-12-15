
import Specie.Gen.ExtractedMerkleRails
import Specie.Gen.AirColumnSymbols

/-!
Proves the root-threading skeleton of the Merkle rails against the extracted block AIR welds.
The generated module Specie.Gen.ExtractedMerkleRails is produced from the block AIR's eval.
Two facts are proved: the carried root CR is anchored to the header's entering-root public input
R (crSeedRprev), and CR is held unchanged between fold updates (crHeld). Columns: CR[0] = 515,
smlast = preprocessed column 3, R[0] = public input 0.
The Poseidon2 fold permutations are not re-derived: membership in R from the fold reproducing R
rests on the external hash-injectivity premise shared by the whole corpus.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.Rails

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- On the first-CR gate (lp 7 = 1) the carried root CR[0] equals the entering-root input R[0]. -/
theorem extracted_cr_seeds_rprev
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hg : lp 7 = 1)
    (h : crSeedRprev l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_CR = pub_ 0 := by
  rw [crSeedRprev_eq] at h
  rw [hg] at h
  omega

/-- Off a segment boundary on a transition, the next row's CR[0] equals the current CR[0]. -/
theorem extracted_cr_held
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1) (hnb : lp 3 = 0)
    (h : crHeld l n lp np pub_ FIRST LAST TRANS = 0) :
    n 515 = l c_CR := by
  rw [crHeld_eq] at h
  rw [htrans, hnb] at h
  omega

end Specie.Extracted.Rails
