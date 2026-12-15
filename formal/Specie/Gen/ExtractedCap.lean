-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- tx_cap gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.Cap

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * (((l 4827) + (((((((0) + ((l 4829) * (1))) + ((l 4830) * (2))) + ((l 4831) * (4))) + ((l 4832) * (8))) + ((l 4833) * (16))) + ((l 4834) * (32)))) - (32)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * (((l 4828) + (((((((0) + ((l 4835) * (1))) + ((l 4836) * (2))) + ((l 4837) * (4))) + ((l 4838) * (8))) + ((l 4839) * (16))) + ((l 4840) * (32)))) - (32)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4829) * ((l 4829) - (1)))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4830) * ((l 4830) - (1)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4831) * ((l 4831) - (1)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4832) * ((l 4832) - (1)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4833) * ((l 4833) - (1)))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4834) * ((l 4834) - (1)))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4835) * ((l 4835) - (1)))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4836) * ((l 4836) - (1)))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4837) * ((l 4837) - (1)))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4838) * ((l 4838) - (1)))
def gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4839) * ((l 4839) - (1)))
def gc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4840) * ((l 4840) - (1)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_tx_cap_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * (((l 4827) + (((((((0) + ((l 4829) * (1))) + ((l 4830) * (2))) + ((l 4831) * (4))) + ((l 4832) * (8))) + ((l 4833) * (16))) + ((l 4834) * (32)))) - (32)))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * (((l 4828) + (((((((0) + ((l 4835) * (1))) + ((l 4836) * (2))) + ((l 4837) * (4))) + ((l 4838) * (8))) + ((l 4839) * (16))) + ((l 4840) * (32)))) - (32)))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4829) * ((l 4829) - (1)))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4830) * ((l 4830) - (1)))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4831) * ((l 4831) - (1)))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4832) * ((l 4832) - (1)))
theorem ogc5_at : ogc5 = gc5 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4833) * ((l 4833) - (1)))
theorem ogc6_at : ogc6 = gc6 := rfl
/-- identity-pinned gate `ogc7`: resolved by exact expression; `ogc7_at` records today's position. -/
def ogc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4834) * ((l 4834) - (1)))
theorem ogc7_at : ogc7 = gc7 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4835) * ((l 4835) - (1)))
theorem ogc8_at : ogc8 = gc8 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4836) * ((l 4836) - (1)))
theorem ogc9_at : ogc9 = gc9 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4837) * ((l 4837) - (1)))
theorem ogc10_at : ogc10 = gc10 := rfl
/-- identity-pinned gate `ogc11`: resolved by exact expression; `ogc11_at` records today's position. -/
def ogc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4838) * ((l 4838) - (1)))
theorem ogc11_at : ogc11 = gc11 := rfl
/-- identity-pinned gate `ogc12`: resolved by exact expression; `ogc12_at` records today's position. -/
def ogc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4839) * ((l 4839) - (1)))
theorem ogc12_at : ogc12 = gc12 := rfl
/-- identity-pinned gate `ogc13`: resolved by exact expression; `ogc13_at` records today's position. -/
def ogc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4840) * ((l 4840) - (1)))
theorem ogc13_at : ogc13 = gc13 := rfl
-- 14 identity-pinned gates.
end Specie.Extracted.Cap
