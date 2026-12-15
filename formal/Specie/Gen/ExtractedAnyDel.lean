-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- anydel_recurrence gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.AnyDel

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((l 2962) * (l 2961)) * (((1) - (l 2965)) - (l 6053)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((l 3443) - ((lp 1) * ((l 2954) + ((l 2959) * (l 2961))))) - (l 4379))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 2961))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 66)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 67)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 68)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 69)))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 70)))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 71)))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 72)))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 73)))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 74)))
def gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 75)))
def gc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 76)))
def gc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 77)))
def gc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 2961) - (l 2961))))
def gc16 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * ((n 2961) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954))))))
def gc17 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2964) - (((lp 1) * (l 2954)) * ((1) - (l 2961))))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_anydel_gate_identities.tsv
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((l 3443) - ((lp 1) * ((l 2954) + ((l 2959) * (l 2961))))) - (l 4379))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 2961))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 2961) - (l 2961))))
theorem ogc3_at : ogc3 = gc15 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * ((n 2961) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954))))))
theorem ogc4_at : ogc4 = gc16 := rfl
/-- identity-pinned gate `pin_gc3`: resolved by exact expression; `pin_gc3_at` records today's position. -/
def pin_gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 66)))
theorem pin_gc3_at : pin_gc3 = gc3 := rfl
/-- identity-pinned gate `pin_gc4`: resolved by exact expression; `pin_gc4_at` records today's position. -/
def pin_gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 67)))
theorem pin_gc4_at : pin_gc4 = gc4 := rfl
/-- identity-pinned gate `pin_gc5`: resolved by exact expression; `pin_gc5_at` records today's position. -/
def pin_gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 68)))
theorem pin_gc5_at : pin_gc5 = gc5 := rfl
/-- identity-pinned gate `pin_gc6`: resolved by exact expression; `pin_gc6_at` records today's position. -/
def pin_gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 69)))
theorem pin_gc6_at : pin_gc6 = gc6 := rfl
/-- identity-pinned gate `pin_gc7`: resolved by exact expression; `pin_gc7_at` records today's position. -/
def pin_gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 70)))
theorem pin_gc7_at : pin_gc7 = gc7 := rfl
/-- identity-pinned gate `pin_gc8`: resolved by exact expression; `pin_gc8_at` records today's position. -/
def pin_gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 71)))
theorem pin_gc8_at : pin_gc8 = gc8 := rfl
/-- identity-pinned gate `pin_gc9`: resolved by exact expression; `pin_gc9_at` records today's position. -/
def pin_gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 72)))
theorem pin_gc9_at : pin_gc9 = gc9 := rfl
/-- identity-pinned gate `pin_gc10`: resolved by exact expression; `pin_gc10_at` records today's position. -/
def pin_gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 73)))
theorem pin_gc10_at : pin_gc10 = gc10 := rfl
/-- identity-pinned gate `pin_gc11`: resolved by exact expression; `pin_gc11_at` records today's position. -/
def pin_gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 74)))
theorem pin_gc11_at : pin_gc11 = gc11 := rfl
/-- identity-pinned gate `pin_gc12`: resolved by exact expression; `pin_gc12_at` records today's position. -/
def pin_gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 75)))
theorem pin_gc12_at : pin_gc12 = gc12 := rfl
/-- identity-pinned gate `pin_gc13`: resolved by exact expression; `pin_gc13_at` records today's position. -/
def pin_gc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 76)))
theorem pin_gc13_at : pin_gc13 = gc13 := rfl
/-- identity-pinned gate `pin_gc14`: resolved by exact expression; `pin_gc14_at` records today's position. -/
def pin_gc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))) * (pub_ 77)))
theorem pin_gc14_at : pin_gc14 = gc14 := rfl
-- 16 identity-pinned gates.
/-- The ANYDEL seg-end recurrence `TRANS·smlast·(next.ANYDEL − OR(ANYDEL, SDEL))` (ANYDEL=2961): on a segment boundary the carry advances to ANYDEL OR SDEL, extracted from eval. -/
abbrev anydelOr : Row → Row → Row → Row → Row → Int → Int → Int → Int := ogc4
theorem anydelOr_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  anydelOr l n lp np pub_ FIRST LAST TRANS = (TRANS * ((lp 3) * ((n 2961) - (((l 2961) + (l 2954)) - ((l 2961) * (l 2954)))))) := rfl

end Specie.Extracted.AnyDel
