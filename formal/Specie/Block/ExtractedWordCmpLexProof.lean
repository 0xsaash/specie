
import Specie.Gen.ExtractedWordCmpLex

/-!
Proves the lexicographic recurrence of `word_cmp24` (the comparison under the ordering weld).
The scan runs MSB-first with two flags, `decided` (a differing bit was seen) and `lt_running`
(a < b so far). Per step:
  decided'    = decided + (1 - decided) * (a - b)^2
  lt_running' = lt_running + (1 - decided) * (1 - a) * b
The recurrence is boolean and linear, so it is modeled faithfully over Int.
Gates come from the generated `Specie.Gen.ExtractedWordCmpLex` (scan step 1): ogc4 is the
decided update and ogc1 the lt_running update. The theorems show the decision latches, so the
first (most significant) differing bit wins, and that a deciding bit records a < b.
-/

set_option linter.unusedVariables false

namespace Specie.Extracted.WordCmpLex

/-- Once decided = 1, the next step keeps decided = 1 and leaves lt_running unchanged. -/
theorem lex_step_latches
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (g1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (g4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0)
    (hdec : l 744 = 1) :
    l 745 = 1 ∧ l 1117 = l 1116 := by
  unfold ogc1 at g1
  unfold ogc4 at g4
  rw [hdec] at g1 g4
  omega

/-- Undecided with a = 0 and b = 1, the step decides and increments lt_running. -/
theorem lex_step_decides_lt
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (g1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (g4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0)
    (hdec : l 744 = 0) (ha : l 370 = 0) (hb : l 742 = 1) :
    l 745 = 1 ∧ l 1117 = l 1116 + 1 := by
  unfold ogc1 at g1
  unfold ogc4 at g4
  rw [hdec, ha, hb] at g1 g4
  omega

end Specie.Extracted.WordCmpLex
