import Specie.Gen.ExtractedSalt
import Mathlib.Tactic.Ring
import Specie.Gen.AirColumnSymbols

/-!
Coinbase salt binding: the witnessed salt limbs equal the salt permutation output.
The extracted salt welds (gc1..gc12) tie each witnessed coinbase-salt limb (input columns
12..23) to the matching output limb of the salt permutation, so the witnessed salt equals the
derived salt. This discharges the provable-salt premise of the coinbase seam.
The derived salt is the Poseidon2 hash of the block height and the output index; that the
permutation rounds compute it is the standing Poseidon2 premise, as for the ring seam.
The selector is the product of two preprocessed columns (lp 6 * lp 1).
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.Salt

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- If the salt selector is 1, each witnessed salt limb equals its salt-permutation output limb. -/
theorem extracted_salt_bind
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hsel : lp 6 * lp 1 = 1)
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
    l c_INO_12 = l c_SALTPERM_191 ∧ l c_INO_13 = l c_SALTPERM_192 ∧ l c_INO_14 = l c_SALTPERM_193 ∧ l c_INO_15 = l c_SALTPERM_194 ∧ l c_INO_16 = l c_SALTPERM_195 ∧ l c_INO_17 = l c_SALTPERM_196 ∧ l c_INO_18 = l c_SALTPERM_197 ∧ l c_INO_19 = l c_SALTPERM_198 ∧ l c_INO_20 = l c_SALTPERM_199 ∧ l c_INO_21 = l c_SALTPERM_200 ∧ l c_INO_22 = l c_SALTPERM_201 ∧ l c_INO_23 = l c_SALTPERM_202 := by
  simp only [ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11, ogc12, hsel, one_mul] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  omega

end Specie.Extracted.Salt
