-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- occupancy gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.Occupancy

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 5025))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 5026))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 5027))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 5388))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((((l 5025) + ((l 2963) * (((((19) + ((l 4378) * (156))) + ((l 4380) * (200))) + ((l 4827) * (7300))) + ((l 4828) * (104))))) + ((13) + (((1) + (pub_ 144)) * (56)))) + (((l 5388) + (l 4375)) * (152))) - (pub_ 158)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((((l 5026) + (((((((lp 6) + (l 4608)) + (l 2954)) + (l 2959)) + (l 4374)) + (l 4376)) + (l 4375))) + (7)) - ((8) * (l 5029))) - ((((0) + ((l 5030) * (1))) + ((l 5031) * (2))) + ((l 5032) * (4)))))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((l 5028) - ((l 5027) + (l 2954))) - ((((((((((((((0) + ((l 5034) * (1))) + ((l 5035) * (2))) + ((l 5036) * (4))) + ((l 5037) * (8))) + ((l 5038) * (16))) + ((l 5039) * (32))) + ((l 5040) * (64))) + ((l 5041) * (128))) + ((l 5042) * (256))) + ((l 5043) * (512))) + ((l 5044) * (1024))) + ((l 5045) * (2048))) + ((l 5046) * (4096)))))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((l 5028) - ((l 5033) * ((l 5027) + (l 2954)))) - (((1) - (l 5033)) * (l 5029))))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5025) - (l 5025))))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5026) - (l 5026))))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5027) - (l 5027))))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5388) - (l 5388))))
def gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 5025) - (l 5025)) - ((l 2963) * (((((19) + ((l 4378) * (156))) + ((l 4380) * (200))) + ((l 4827) * (7300))) + ((l 4828) * (104)))))))
def gc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 5026) - (l 5026)) - (((((((lp 6) + (l 4608)) + (l 2954)) + (l 2959)) + (l 4374)) + (l 4376)) + (l 4375)))))
def gc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 5027) - (l 5027)) - (l 2954))))
def gc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 5388) - (l 5388)) - (l 4375))))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_occupancy_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 5025))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 5026))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 5027))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 5388))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((((l 5025) + ((l 2963) * (((((19) + ((l 4378) * (156))) + ((l 4380) * (200))) + ((l 4827) * (7300))) + ((l 4828) * (104))))) + ((13) + (((1) + (pub_ 144)) * (56)))) + (((l 5388) + (l 4375)) * (152))) - (pub_ 158)))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5025) - (l 5025))))
theorem ogc8_at : ogc8 = gc8 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5026) - (l 5026))))
theorem ogc9_at : ogc9 = gc9 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5027) - (l 5027))))
theorem ogc10_at : ogc10 = gc10 := rfl
/-- identity-pinned gate `ogc11`: resolved by exact expression; `ogc11_at` records today's position. -/
def ogc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5388) - (l 5388))))
theorem ogc11_at : ogc11 = gc11 := rfl
/-- identity-pinned gate `ogc12`: resolved by exact expression; `ogc12_at` records today's position. -/
def ogc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 5025) - (l 5025)) - ((l 2963) * (((((19) + ((l 4378) * (156))) + ((l 4380) * (200))) + ((l 4827) * (7300))) + ((l 4828) * (104)))))))
theorem ogc12_at : ogc12 = gc12 := rfl
/-- identity-pinned gate `ogc15`: resolved by exact expression; `ogc15_at` records today's position. -/
def ogc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 5388) - (l 5388)) - (l 4375))))
theorem ogc15_at : ogc15 = gc15 := rfl
-- 11 identity-pinned gates.
end Specie.Extracted.Occupancy
