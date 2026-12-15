import Specie.Gen.ExtractedWots
import Specie.Gen.AirColumnSymbols

/-!
Extract-and-prove for the WOTS signature batch AIR (bad-signature check).
The hash chains are large consumers, skipped under the Poseidon2 one-wayness premise.
The extractable part is the checksum invariant. The generated module `Specie.Gen.ExtractedWots`
comes from `MultiWotsBatchAir::eval`; `wotsChecksumTotal` is the WOTS checksum identity.
Columns: TACC accumulates the total; the message digits are weighted by a preprocessed
coefficient. The constant 384 (the sum of maximum chain lengths) comes from eval.
-/

set_option linter.unusedVariables false
namespace Specie.Extracted.Wots

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

/-- On the checksum row, TACC plus the weighted digits equals 384, the WOTS checksum total. -/
theorem extracted_wots_checksum
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hg : lp 46 = 1)
    (h : wotsChecksumTotal l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_MB_TACC + (l c_MB_D0 + l c_MB_D1 * 2) * lp 51 = 384 := by
  rw [wotsChecksumTotal_eq] at h
  rw [hg] at h
  omega

end Specie.Extracted.Wots
