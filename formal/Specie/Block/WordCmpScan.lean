
import Specie.Block.WordCmpN

/-!
Lex induction for `word_cmp24`: the stateful scan computes the lexicographic order.

The AIR scans bit pairs most significant first, carrying `decided` and `lt_running` flags.
One scan step was checked against the extracted gates (`ExtractedWordCmpLexProof`): latch once
decided, otherwise a differing position decides and records `a < b`. This file chains those steps
over the whole 372-position sequence: by induction, folding `scanStep` MSB-first yields exactly
`Specie.lexLt`. Composed with `Specie.Block.WordCmpN.lex_faithful` (`lexLt` iff packed order),
the scan computes the true integer `<` for any length. No Mathlib.
-/

set_option linter.unusedVariables false

namespace Specie

/-- One scan step: latch once decided, else a differing position decides and records its direction. -/
def scanStep (dec ltr : Bool) (a b : Nat) : Bool × Bool :=
  if dec then (true, ltr)
  else if a = b then (false, ltr)
  else (true, decide (a < b))

/-- Folds `scanStep` over the position list, MSB first, carrying (decided, lt_running). -/
def scan : Bool → Bool → List (Nat × Nat) → Bool × Bool
  | dec, ltr, [] => (dec, ltr)
  | dec, ltr, (a, b) :: rest =>
      let s := scanStep dec ltr a b
      scan s.1 s.2 rest

/-- Once decided, later positions cannot change the scan result. -/
theorem scan_latched (ltr : Bool) : ∀ ps, scan true ltr ps = (true, ltr)
  | [] => rfl
  | (a, b) :: rest => by
      simp only [scan, scanStep, if_pos rfl]
      exact scan_latched ltr rest

/-- Starting undecided, the scan's final `lt_running` equals `lexLt` of the two sequences. -/
theorem scan_computes_lexLt :
    ∀ (ps : List (Nat × Nat)),
      (scan false false ps).2 = lexLt (ps.map Prod.fst) (ps.map Prod.snd)
  | [] => by simp [scan, lexLt]
  | (a, b) :: rest => by
      simp only [scan, scanStep, if_neg (by decide : ¬ (false = true)), List.map_cons, lexLt]
      by_cases hab : a < b
      ·
        have hne : ¬ (a = b) := by omega
        simp only [if_neg hne, scan_latched, if_pos hab, decide_eq_true_eq]
        exact hab
      · by_cases heq : a = b
        ·
          simp only [if_pos heq, if_neg hab, if_pos heq]
          exact scan_computes_lexLt rest
        ·
          simp only [if_neg heq, scan_latched, if_neg hab, if_neg heq, decide_eq_false_iff_not]
          exact hab

end Specie
