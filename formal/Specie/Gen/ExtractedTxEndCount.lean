-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- tx_end_count gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.TxEndCount

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 5024))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5024) - (l 5024))))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 5024) - (l 5024)) - (l 2963))))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * (((l 4373) - (l 5024)) - (l 2963)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_tx_end_count_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 5024))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 5024) - (l 5024))))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 5024) - (l 5024)) - (l 2963))))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * (((l 4373) - (l 5024)) - (l 2963)))
theorem ogc3_at : ogc3 = gc3 := rfl
-- 4 identity-pinned gates.
end Specie.Extracted.TxEndCount
