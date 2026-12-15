-- AUTO-GENERATED from WordCmp24Air::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- word_cmp_canon gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.WordCmpCanon

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((((((((0) + ((l 24) * (1))) + ((l 25) * (2))) + ((l 26) * (4))) + ((l 27) * (8))) + ((l 28) * (16))) + ((l 29) * (32))) + ((l 30) * (64))) - (127)) * (l 1489)) - ((1) - (l 1488)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1488) * (((((((((((((((((((((((((0) + (l 0)) + (l 1)) + (l 2)) + (l 3)) + (l 4)) + (l 5)) + (l 6)) + (l 7)) + (l 8)) + (l 9)) + (l 10)) + (l 11)) + (l 12)) + (l 13)) + (l 14)) + (l 15)) + (l 16)) + (l 17)) + (l 18)) + (l 19)) + (l 20)) + (l 21)) + (l 22)) + (l 23)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1488) * (((((((((0) + ((l 24) * (1))) + ((l 25) * (2))) + ((l 26) * (4))) + ((l 27) * (8))) + ((l 28) * (16))) + ((l 29) * (32))) + ((l 30) * (64))) - (127)))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1488) * ((l 1488) - (1)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/word_cmp24_canon_gate_identities.tsv
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1488) * (((((((((((((((((((((((((0) + (l 0)) + (l 1)) + (l 2)) + (l 3)) + (l 4)) + (l 5)) + (l 6)) + (l 7)) + (l 8)) + (l 9)) + (l 10)) + (l 11)) + (l 12)) + (l 13)) + (l 14)) + (l 15)) + (l 16)) + (l 17)) + (l 18)) + (l 19)) + (l 20)) + (l 21)) + (l 22)) + (l 23)))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1488) * (((((((((0) + ((l 24) * (1))) + ((l 25) * (2))) + ((l 26) * (4))) + ((l 27) * (8))) + ((l 28) * (16))) + ((l 29) * (32))) + ((l 30) * (64))) - (127)))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1488) * ((l 1488) - (1)))
theorem ogc3_at : ogc3 = gc3 := rfl
-- 3 identity-pinned gates.
end Specie.Extracted.WordCmpCanon
