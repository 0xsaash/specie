-- AUTO-GENERATED from WordCmp24Air::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- word_cmp_lex gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.WordCmpLex

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1117) * ((l 1117) - (1)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1117) - ((l 1116) + (((1) - (l 744)) * (((1) - (l 370)) * (l 742)))))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1118) - ((l 1117) + (((1) - (l 745)) * (((1) - (l 369)) * (l 741)))))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 745) * ((l 745) - (1)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 745) - ((l 744) + (((1) - (l 744)) * (((l 370) - (l 742)) * ((l 370) - (l 742))))))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 746) - ((l 745) + (((1) - (l 745)) * (((l 369) - (l 741)) * ((l 369) - (l 741))))))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/word_cmp24_lex_gate_identities.tsv
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1117) - ((l 1116) + (((1) - (l 744)) * (((1) - (l 370)) * (l 742)))))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 745) - ((l 744) + (((1) - (l 744)) * (((l 370) - (l 742)) * ((l 370) - (l 742))))))
theorem ogc4_at : ogc4 = gc4 := rfl
-- 2 identity-pinned gates.
end Specie.Extracted.WordCmpLex
