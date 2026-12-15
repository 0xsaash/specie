-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- op_selectors gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.OpSelectors

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6056))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6057))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6058))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6059))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((l 4374) * (lp 0)) * (l 6052))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * ((l 2953) * (l 2954)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2954) * ((l 2954) - (1)))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2955) * ((l 2955) - (1)))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2956) - ((lp 0) * (l 2954)))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2957) - ((lp 1) * (l 2954)))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2958) - ((lp 1) * (l 2955)))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2962) * ((1) - (l 2954)))
def gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2969) * ((l 2969) - (1)))
def gc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2970) - ((lp 1) * (l 2969)))
def gc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4374) * ((l 4374) - (1)))
def gc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4375) * ((1) - (l 2955)))
def gc16 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4375) * ((l 4375) - (1)))
def gc17 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4376) * ((1) - (l 2965)))
def gc18 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4376) * ((l 4376) - (1)))
def gc19 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4608) * ((1) - (l 2955)))
def gc20 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 6) * ((1) - (l 2955)))
def gc21 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 6) * (l 2954))
def gc22 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 4827) - (l 2954)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_op_selectors_gate_identities.tsv
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * ((l 2953) * (l 2954)))
theorem ogc1_at : ogc1 = gc5 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2954) * ((l 2954) - (1)))
theorem ogc2_at : ogc2 = gc6 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2955) * ((l 2955) - (1)))
theorem ogc3_at : ogc3 = gc7 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2956) - ((lp 0) * (l 2954)))
theorem ogc4_at : ogc4 = gc8 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2957) - ((lp 1) * (l 2954)))
theorem ogc5_at : ogc5 = gc9 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2958) - ((lp 1) * (l 2955)))
theorem ogc6_at : ogc6 = gc10 := rfl
/-- identity-pinned gate `ogc7`: resolved by exact expression; `ogc7_at` records today's position. -/
def ogc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2962) * ((1) - (l 2954)))
theorem ogc7_at : ogc7 = gc11 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2969) * ((l 2969) - (1)))
theorem ogc8_at : ogc8 = gc12 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2970) - ((lp 1) * (l 2969)))
theorem ogc9_at : ogc9 = gc13 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4374) * ((l 4374) - (1)))
theorem ogc10_at : ogc10 = gc14 := rfl
/-- identity-pinned gate `ogc11`: resolved by exact expression; `ogc11_at` records today's position. -/
def ogc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4375) * ((1) - (l 2955)))
theorem ogc11_at : ogc11 = gc15 := rfl
/-- identity-pinned gate `ogc13`: resolved by exact expression; `ogc13_at` records today's position. -/
def ogc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4376) * ((1) - (l 2965)))
theorem ogc13_at : ogc13 = gc17 := rfl
/-- identity-pinned gate `ogc14`: resolved by exact expression; `ogc14_at` records today's position. -/
def ogc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4376) * ((l 4376) - (1)))
theorem ogc14_at : ogc14 = gc18 := rfl
/-- identity-pinned gate `ogc15`: resolved by exact expression; `ogc15_at` records today's position. -/
def ogc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4608) * ((1) - (l 2955)))
theorem ogc15_at : ogc15 = gc19 := rfl
/-- identity-pinned gate `ogc16`: resolved by exact expression; `ogc16_at` records today's position. -/
def ogc16 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 6) * ((1) - (l 2955)))
theorem ogc16_at : ogc16 = gc20 := rfl
/-- identity-pinned gate `ogc18`: resolved by exact expression; `ogc18_at` records today's position. -/
def ogc18 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 4827) - (l 2954)))
theorem ogc18_at : ogc18 = gc22 := rfl
-- 16 identity-pinned gates.
end Specie.Extracted.OpSelectors
