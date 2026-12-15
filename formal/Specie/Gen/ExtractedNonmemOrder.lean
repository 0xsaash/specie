-- AUTO-GENERATED from NonmemOrder24Air::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- nonmem_order gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.NonmemOrder

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 3107)) * ((1) - (l 3023)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3096) - ((1) * (l 3072)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3097) - ((l 3096) * (l 3073)))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3098) - ((l 3097) * (l 3074)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3099) - ((l 3098) * (l 3075)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3100) - ((l 3099) * (l 3076)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3101) - ((l 3100) * (l 3077)))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3102) - ((l 3101) * (l 3078)))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3103) - ((l 3102) * (l 3079)))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3104) - ((l 3103) * (l 3080)))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3105) - ((l 3104) * (l 3081)))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3106) - ((l 3105) * (l 3082)))
def gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3107) - ((l 3106) * (l 3083)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/nonmem_order24_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 3107)) * ((1) - (l 3023)))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3096) - ((1) * (l 3072)))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3097) - ((l 3096) * (l 3073)))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3098) - ((l 3097) * (l 3074)))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3099) - ((l 3098) * (l 3075)))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3100) - ((l 3099) * (l 3076)))
theorem ogc5_at : ogc5 = gc5 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3101) - ((l 3100) * (l 3077)))
theorem ogc6_at : ogc6 = gc6 := rfl
/-- identity-pinned gate `ogc7`: resolved by exact expression; `ogc7_at` records today's position. -/
def ogc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3102) - ((l 3101) * (l 3078)))
theorem ogc7_at : ogc7 = gc7 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3103) - ((l 3102) * (l 3079)))
theorem ogc8_at : ogc8 = gc8 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3104) - ((l 3103) * (l 3080)))
theorem ogc9_at : ogc9 = gc9 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3105) - ((l 3104) * (l 3081)))
theorem ogc10_at : ogc10 = gc10 := rfl
/-- identity-pinned gate `ogc11`: resolved by exact expression; `ogc11_at` records today's position. -/
def ogc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3106) - ((l 3105) * (l 3082)))
theorem ogc11_at : ogc11 = gc11 := rfl
/-- identity-pinned gate `ogc12`: resolved by exact expression; `ogc12_at` records today's position. -/
def ogc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3107) - ((l 3106) * (l 3083)))
theorem ogc12_at : ogc12 = gc12 := rfl
-- 13 identity-pinned gates.
end Specie.Extracted.NonmemOrder
