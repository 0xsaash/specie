-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- chained_spend gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.Chained

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((l 1150) + (1475309711)) * ((l 1150) + (1475309711))) * ((l 1150) + (1475309711))) - (l 1174))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1269) - (pub_ 0)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1270) - (pub_ 1)))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1271) - (pub_ 2)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1272) - (pub_ 3)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1273) - (pub_ 4)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1274) - (pub_ 5)))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1275) - (pub_ 6)))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1276) - (pub_ 7)))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1277) - (pub_ 8)))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1278) - (pub_ 9)))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1279) - (pub_ 10)))
def gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1280) - (pub_ 11)))
def gc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1030) - (l 1269))))
def gc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1031) - (l 1270))))
def gc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1032) - (l 1271))))
def gc16 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1033) - (l 1272))))
def gc17 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1034) - (l 1273))))
def gc18 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1035) - (l 1274))))
def gc19 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1036) - (l 1275))))
def gc20 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1037) - (l 1276))))
def gc21 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1038) - (l 1277))))
def gc22 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1039) - (l 1278))))
def gc23 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1040) - (l 1279))))
def gc24 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 2) * ((1) - (lp 3))) * ((n 1041) - (l 1280))))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_chained_spend_gate_identities.tsv
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1269) - (pub_ 0)))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1270) - (pub_ 1)))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1271) - (pub_ 2)))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1272) - (pub_ 3)))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1273) - (pub_ 4)))
theorem ogc5_at : ogc5 = gc5 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1274) - (pub_ 5)))
theorem ogc6_at : ogc6 = gc6 := rfl
/-- identity-pinned gate `ogc7`: resolved by exact expression; `ogc7_at` records today's position. -/
def ogc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1275) - (pub_ 6)))
theorem ogc7_at : ogc7 = gc7 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1276) - (pub_ 7)))
theorem ogc8_at : ogc8 = gc8 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1277) - (pub_ 8)))
theorem ogc9_at : ogc9 = gc9 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1278) - (pub_ 9)))
theorem ogc10_at : ogc10 = gc10 := rfl
/-- identity-pinned gate `ogc11`: resolved by exact expression; `ogc11_at` records today's position. -/
def ogc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1279) - (pub_ 10)))
theorem ogc11_at : ogc11 = gc11 := rfl
/-- identity-pinned gate `ogc12`: resolved by exact expression; `ogc12_at` records today's position. -/
def ogc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (((l 2954) + (l 2955)) + (l 2969))) * ((l 1280) - (pub_ 11)))
theorem ogc12_at : ogc12 = gc12 := rfl
-- 12 identity-pinned gates.
end Specie.Extracted.Chained
