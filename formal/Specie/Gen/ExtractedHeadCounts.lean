-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- head_counts gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.HeadCounts

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (n 3444)) * ((n 5423) - (l 5423))))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (n 3444)) * ((n 5424) - (l 5424))))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((l 4827) - (l 5423)))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((l 4828) - (l 5424)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3444) * ((l 5423) - (l 2971)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3444) * ((l 5424) - (l 2972)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_head_counts_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (n 3444)) * ((n 5423) - (l 5423))))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (n 3444)) * ((n 5424) - (l 5424))))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((l 4827) - (l 5423)))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((l 4828) - (l 5424)))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3444) * ((l 5423) - (l 2971)))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3444) * ((l 5424) - (l 2972)))
theorem ogc5_at : ogc5 = gc5 := rfl
-- 6 identity-pinned gates.
end Specie.Extracted.HeadCounts
