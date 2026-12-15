-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- slf_host gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.SlfHost

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (l 5422))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5422) - (l 5422))))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((l 5422) - (n 4374)) - (n 4376))))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4379) - ((l 5422) * ((lp 40) + (((lp 41) + (lp 42)) * ((1) - (l 4380))))))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 5422) * ((l 5422) - (1)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_slf_host_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (l 5422))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5422) - (l 5422))))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((l 5422) - (n 4374)) - (n 4376))))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4379) - ((l 5422) * ((lp 40) + (((lp 41) + (lp 42)) * ((1) - (l 4380))))))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 5422) * ((l 5422) - (1)))
theorem ogc4_at : ogc4 = gc4 := rfl
-- 5 identity-pinned gates.
end Specie.Extracted.SlfHost
