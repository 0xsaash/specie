
import Specie.Gen.ExtractedWordCmpCanon

/-!
Proves the canonical-boundary gate of `word_cmp24` (the comparison under the ordering weld).
A KoalaBear limb is a 31-bit value and the field prime is p = 2^31 - 2^24 + 1, so only the top
band (high == 127) can reach p or more. The gadget requires is_max * (sum of low bits) == 0,
pinning the value to 127 * 2^24 < p. This blocks the x + p non-canonical wrap.
Gates come from the generated `Specie.Gen.ExtractedWordCmpCanon` (limb 0, a-side):
l 1488 = is_max, l 1489 = inv; ogc1 = is_max*low_sum, ogc2 = is_max*(high - 127),
ogc3 = is_max*(is_max - 1). The is-equal gate ogc0 uses a field inverse, which does not
translate faithfully to Int, so it is a premise here; only ogc1 to ogc3 are proved.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.WordCmpCanon

/-- When is_max = 1, the high band is 127 and every low bit is zero, so the limb is below p. -/
theorem canonical_boundary_forced
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (g1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (g2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0)
    (g3 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0)
    (hmax : l 1488 = 1) :
    (l 24 + 2 * l 25 + 4 * l 26 + 8 * l 27 + 16 * l 28 + 32 * l 29 + 64 * l 30 = 127)
      ∧ (l 0 + l 1 + l 2 + l 3 + l 4 + l 5 + l 6 + l 7 + l 8 + l 9 + l 10 + l 11
          + l 12 + l 13 + l 14 + l 15 + l 16 + l 17 + l 18 + l 19 + l 20 + l 21 + l 22 + l 23 = 0) := by
  unfold ogc1 at g1
  unfold ogc2 at g2
  rw [hmax] at g1 g2
  omega

end Specie.Extracted.WordCmpCanon
