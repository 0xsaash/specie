-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- bridge_suffix gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.BridgeSuffix

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((l 2962) * (l 2961)) * (((1) - (l 2965)) - (l 6053)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((l 2962) * (l 6054)) * (((1) - (l 4378)) - (l 4380)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 6053))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 6054))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 6055))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6053) - (l 6053))))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6054) - (l 6054))))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6055) - (l 6055))))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * ((n 6053) - ((l 4374) + (l 4376)))))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * ((n 6054) - (((l 6054) + ((l 4374) + (l 4376))) - ((l 6054) * ((l 4374) + (l 4376)))))))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * ((n 6055) - (((l 6055) + (l 4375)) - ((l 6055) * (l 4375))))))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2962) * (l 6055))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_bridge_suffix_gate_identities.tsv
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((l 2962) * (l 6054)) * (((1) - (l 4378)) - (l 4380)))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6054) - (l 6054))))
theorem ogc6_at : ogc6 = gc6 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * ((n 6054) - (((l 6054) + ((l 4374) + (l 4376))) - ((l 6054) * ((l 4374) + (l 4376)))))))
theorem ogc9_at : ogc9 = gc9 := rfl
-- 3 identity-pinned gates.
end Specie.Extracted.BridgeSuffix
