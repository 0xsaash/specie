-- AUTO-GENERATED from BalanceWeld24Air::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- balance_weld gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.BalanceWeld

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((((pub_ 10) * (pub_ 4)) + (((1) - (pub_ 10)) * (pub_ 0))) + (pub_ 8)) + (0)) - ((((pub_ 10) * (pub_ 0)) + (((1) - (pub_ 10)) * (pub_ 4))) + ((l 160) * (65536))))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((((pub_ 10) * (pub_ 5)) + (((1) - (pub_ 10)) * (pub_ 1))) + (pub_ 9)) + (l 160)) - ((((pub_ 10) * (pub_ 1)) + (((1) - (pub_ 10)) * (pub_ 5))) + ((l 161) * (65536))))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((((pub_ 10) * (pub_ 6)) + (((1) - (pub_ 10)) * (pub_ 2))) + (0)) + (l 161)) - ((((pub_ 10) * (pub_ 2)) + (((1) - (pub_ 10)) * (pub_ 6))) + ((l 162) * (65536))))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((((pub_ 10) * (pub_ 7)) + (((1) - (pub_ 10)) * (pub_ 3))) + (0)) + (l 162)) - ((((pub_ 10) * (pub_ 3)) + (((1) - (pub_ 10)) * (pub_ 7))) + ((l 163) * (65536))))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 160) * ((l 160) - (1)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 161) * ((l 161) - (1)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 162) * ((l 162) - (1)))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 163) * ((l 163) - (1)))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (l 163)


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/balance_weld24_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((((pub_ 10) * (pub_ 4)) + (((1) - (pub_ 10)) * (pub_ 0))) + (pub_ 8)) + (0)) - ((((pub_ 10) * (pub_ 0)) + (((1) - (pub_ 10)) * (pub_ 4))) + ((l 160) * (65536))))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((((pub_ 10) * (pub_ 5)) + (((1) - (pub_ 10)) * (pub_ 1))) + (pub_ 9)) + (l 160)) - ((((pub_ 10) * (pub_ 1)) + (((1) - (pub_ 10)) * (pub_ 5))) + ((l 161) * (65536))))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((((pub_ 10) * (pub_ 6)) + (((1) - (pub_ 10)) * (pub_ 2))) + (0)) + (l 161)) - ((((pub_ 10) * (pub_ 2)) + (((1) - (pub_ 10)) * (pub_ 6))) + ((l 162) * (65536))))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((((pub_ 10) * (pub_ 7)) + (((1) - (pub_ 10)) * (pub_ 3))) + (0)) + (l 162)) - ((((pub_ 10) * (pub_ 3)) + (((1) - (pub_ 10)) * (pub_ 7))) + ((l 163) * (65536))))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (l 163)
theorem ogc8_at : ogc8 = gc8 := rfl
-- 5 identity-pinned gates.
end Specie.Extracted.BalanceWeld
