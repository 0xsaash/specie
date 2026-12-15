
import Specie.Gen.ExtractedRing

/-!
Extract-and-prove for the coinbase-maturity ring AIR (`Ring24Air`).
The Poseidon2 fold permutations are large consumers, skipped under the external hash premise.
The extractable part is the structural welds. The generated module `Specie.Gen.ExtractedRing`
comes from `Ring24Air::eval`; `ringSeedsLeafOld` is the first-row weld that seeds the
membership fold at the matured leaf.
Columns: ONODE[0] = 1 (running node of the old-leaf fold), leaf_old[0] = public input 0.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.Ring

/-- On the first fold row the running node equals the matured leaf (public input 0). -/
theorem extracted_ring_seeds_leaf_old
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hfirst : FIRST = 1)
    (h : ringSeedsLeafOld l n lp np pub_ FIRST LAST TRANS = 0) :
    l 1 = pub_ 0 := by
  rw [ringSeedsLeafOld_eq] at h
  rw [hfirst] at h
  omega

end Specie.Extracted.Ring
