-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- w0_mux gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.W0Mux

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2977)) - ((l 3444) * (1397773400))) - (((1) - (l 3444)) * (l 2989)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2978)) - ((l 3444) * ((((((1) - (l 4378)) - (l 4380)) * (1)) + ((l 4378) * (2))) + ((l 4380) * (3))))) - (((1) - (l 3444)) * (l 2990)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2979)) - ((l 3444) * (l 2971))) - (((1) - (l 3444)) * (l 2991)))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2980)) - ((l 3444) * (l 2972))) - (((1) - (l 3444)) * (l 2992)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2981)) - ((l 3444) * (l 2973))) - (((1) - (l 3444)) * (l 2993)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2982)) - ((l 3444) * (l 2974))) - (((1) - (l 3444)) * (l 2994)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2983)) - ((l 3444) * (l 2975))) - (((1) - (l 3444)) * (l 2995)))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2984)) - ((l 3444) * (l 2976))) - (((1) - (l 3444)) * (l 2996)))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2985)) - ((l 3444) * (pub_ 164))) - (((1) - (l 3444)) * (l 2997)))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2986)) - ((l 3444) * (pub_ 165))) - (((1) - (l 3444)) * (l 2998)))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2987)) - ((l 3444) * (l 5488))) - (((1) - (l 3444)) * (l 2999)))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2988)) - ((l 3444) * (l 5489))) - (((1) - (l 3444)) * (l 3000)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_w0_mux_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2977)) - ((l 3444) * (1397773400))) - (((1) - (l 3444)) * (l 2989)))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2978)) - ((l 3444) * ((((((1) - (l 4378)) - (l 4380)) * (1)) + ((l 4378) * (2))) + ((l 4380) * (3))))) - (((1) - (l 3444)) * (l 2990)))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2979)) - ((l 3444) * (l 2971))) - (((1) - (l 3444)) * (l 2991)))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2980)) - ((l 3444) * (l 2972))) - (((1) - (l 3444)) * (l 2992)))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2981)) - ((l 3444) * (l 2973))) - (((1) - (l 3444)) * (l 2993)))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2982)) - ((l 3444) * (l 2974))) - (((1) - (l 3444)) * (l 2994)))
theorem ogc5_at : ogc5 = gc5 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2983)) - ((l 3444) * (l 2975))) - (((1) - (l 3444)) * (l 2995)))
theorem ogc6_at : ogc6 = gc6 := rfl
/-- identity-pinned gate `ogc7`: resolved by exact expression; `ogc7_at` records today's position. -/
def ogc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2984)) - ((l 3444) * (l 2976))) - (((1) - (l 3444)) * (l 2996)))
theorem ogc7_at : ogc7 = gc7 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2985)) - ((l 3444) * (pub_ 164))) - (((1) - (l 3444)) * (l 2997)))
theorem ogc8_at : ogc8 = gc8 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2986)) - ((l 3444) * (pub_ 165))) - (((1) - (l 3444)) * (l 2998)))
theorem ogc9_at : ogc9 = gc9 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2987)) - ((l 3444) * (l 5488))) - (((1) - (l 3444)) * (l 2999)))
theorem ogc10_at : ogc10 = gc10 := rfl
/-- identity-pinned gate `ogc11`: resolved by exact expression; `ogc11_at` records today's position. -/
def ogc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((1) * (l 2988)) - ((l 3444) * (l 5489))) - (((1) - (l 3444)) * (l 3000)))
theorem ogc11_at : ogc11 = gc11 := rfl
-- 12 identity-pinned gates.
end Specie.Extracted.W0Mux
