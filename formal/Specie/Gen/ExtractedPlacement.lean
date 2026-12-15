-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- placement gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.Placement

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((lp 6) + (l 4608)) + (l 4374)) + (l 4376)) * (l 5389))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((lp 6) + (l 4608)) + (l 4374)) + (l 4376)) * (l 5390))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 2953)) * (l 5389))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 2953)) * (l 5390))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (l 5395)) * ((l 5389) - (l 5393)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (l 5395)) * ((l 5390) - (l 5394)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5389) - (l 5389))))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5390) - (l 5390))))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) + (lp 1)) * ((n 5391) - (l 5391))))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) + (lp 1)) * ((n 5392) - (l 5392))))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 39) * (((n 5391) - (l 5391)) - ((l 514) * (lp 37)))))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 39) * (((n 5392) - (l 5392)) - ((l 514) * (lp 38)))))
def gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 5395) - ((l 2953) * (((((1) - (lp 6)) - (l 4608)) - (l 4374)) - (l 4376))))
def gc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * (l 5391))
def gc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * (l 5392))
def gc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 3) * (((l 5393) - (l 5391)) - ((l 514) * (lp 37))))
def gc16 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 3) * (((l 5394) - (l 5392)) - ((l 514) * (lp 38))))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_placement_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((lp 6) + (l 4608)) + (l 4374)) + (l 4376)) * (l 5389))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((lp 6) + (l 4608)) + (l 4374)) + (l 4376)) * (l 5390))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 2953)) * (l 5389))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 2953)) * (l 5390))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (l 5395)) * ((l 5389) - (l 5393)))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 3) * (l 5395)) * ((l 5390) - (l 5394)))
theorem ogc5_at : ogc5 = gc5 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5389) - (l 5389))))
theorem ogc6_at : ogc6 = gc6 := rfl
/-- identity-pinned gate `ogc7`: resolved by exact expression; `ogc7_at` records today's position. -/
def ogc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5390) - (l 5390))))
theorem ogc7_at : ogc7 = gc7 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) + (lp 1)) * ((n 5391) - (l 5391))))
theorem ogc8_at : ogc8 = gc8 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) + (lp 1)) * ((n 5392) - (l 5392))))
theorem ogc9_at : ogc9 = gc9 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 39) * (((n 5391) - (l 5391)) - ((l 514) * (lp 37)))))
theorem ogc10_at : ogc10 = gc10 := rfl
/-- identity-pinned gate `ogc11`: resolved by exact expression; `ogc11_at` records today's position. -/
def ogc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 39) * (((n 5392) - (l 5392)) - ((l 514) * (lp 38)))))
theorem ogc11_at : ogc11 = gc11 := rfl
/-- identity-pinned gate `ogc12`: resolved by exact expression; `ogc12_at` records today's position. -/
def ogc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 5395) - ((l 2953) * (((((1) - (lp 6)) - (l 4608)) - (l 4374)) - (l 4376))))
theorem ogc12_at : ogc12 = gc12 := rfl
/-- identity-pinned gate `ogc13`: resolved by exact expression; `ogc13_at` records today's position. -/
def ogc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * (l 5391))
theorem ogc13_at : ogc13 = gc13 := rfl
/-- identity-pinned gate `ogc14`: resolved by exact expression; `ogc14_at` records today's position. -/
def ogc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * (l 5392))
theorem ogc14_at : ogc14 = gc14 := rfl
/-- identity-pinned gate `ogc15`: resolved by exact expression; `ogc15_at` records today's position. -/
def ogc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 3) * (((l 5393) - (l 5391)) - ((l 514) * (lp 37))))
theorem ogc15_at : ogc15 = gc15 := rfl
/-- identity-pinned gate `ogc16`: resolved by exact expression; `ogc16_at` records today's position. -/
def ogc16 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 3) * (((l 5394) - (l 5392)) - ((l 514) * (lp 38))))
theorem ogc16_at : ogc16 = gc16 := rfl
-- 17 identity-pinned gates.
end Specie.Extracted.Placement
