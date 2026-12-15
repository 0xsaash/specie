import Specie.Gen.ExtractedChained
import Mathlib.Tactic.Ring
import Specie.Gen.AirColumnSymbols

/-!
Chained spends are unprovable: the leaf's Merkle fold must reproduce the entering root.

On a leaf-touching segment's last fold row, the extracted fixed-root RPNODE welds (gc1..gc12) bind
the reproduced root (permutation output columns 1269..1280) to the R_prev public input (pub 0..11).
The spent leaf is then a member of R_prev, while a leaf that exists only in the threaded root of the
current block cannot reproduce R_prev. The permutation rounds are the Merkle/Poseidon2 premise.
The selector is SEL = smlast*(sdel+sins+smat).
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.Chained

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- On a leaf-touching last fold row, the reproduced root equals the entering root R_prev. -/
theorem extracted_chained_bind
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hsel : lp 3 * (l c_DEL + l c_INS + l c_MAT) = 1)
    (h1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (h2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0)
    (h3 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0)
    (h4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0)
    (h6 : ogc6 l n lp np pub_ FIRST LAST TRANS = 0)
    (h7 : ogc7 l n lp np pub_ FIRST LAST TRANS = 0)
    (h8 : ogc8 l n lp np pub_ FIRST LAST TRANS = 0)
    (h9 : ogc9 l n lp np pub_ FIRST LAST TRANS = 0)
    (h10 : ogc10 l n lp np pub_ FIRST LAST TRANS = 0)
    (h11 : ogc11 l n lp np pub_ FIRST LAST TRANS = 0)
    (h12 : ogc12 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_RPPERM_191 = pub_ 0 ∧ l c_RPPERM_192 = pub_ 1 ∧ l c_RPPERM_193 = pub_ 2 ∧ l c_RPPERM_194 = pub_ 3 ∧ l c_RPPERM_195 = pub_ 4 ∧ l c_RPPERM_196 = pub_ 5 ∧ l c_RPPERM_197 = pub_ 6 ∧ l c_RPPERM_198 = pub_ 7 ∧ l c_RPPERM_199 = pub_ 8 ∧ l c_RPPERM_200 = pub_ 9 ∧ l c_RPPERM_201 = pub_ 10 ∧ l c_RPPERM_202 = pub_ 11 := by
  simp only [ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11, ogc12, hsel, one_mul] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  omega

end Specie.Extracted.Chained
