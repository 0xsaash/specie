-- AUTO-GENERATED from ChainIdFold24Air::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- chain_id_o13 gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.ChainIdO13

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 48) - (1))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 50) - (0))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 51) - (0))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 52) - (0))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 53) - (0))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 54) - (0))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 55) - (0))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 56) - (0))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 57) - (0))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 58) - (0))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 59) - (0))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/chain_id_fold24_o13_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 48) - (1))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 50) - (0))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 51) - (0))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 52) - (0))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 53) - (0))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 54) - (0))
theorem ogc5_at : ogc5 = gc5 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 55) - (0))
theorem ogc6_at : ogc6 = gc6 := rfl
/-- identity-pinned gate `ogc7`: resolved by exact expression; `ogc7_at` records today's position. -/
def ogc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 56) - (0))
theorem ogc7_at : ogc7 = gc7 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 57) - (0))
theorem ogc8_at : ogc8 = gc8 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 58) - (0))
theorem ogc9_at : ogc9 = gc9 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((pub_ 59) - (0))
theorem ogc10_at : ogc10 = gc10 := rfl
-- 11 identity-pinned gates.
/-- The config word's limb 0 (PI 48) is pinned to ENVELOPE_VERSION_V1 — one admitted verifier profile, and the whole of in-circuit envelope conformance. Extracted from eval. -/
abbrev envelopeVersionPinned : Row → Row → Row → Row → Row → Int → Int → Int → Int := ogc0
theorem envelopeVersionPinned_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  envelopeVersionPinned l n lp np pub_ FIRST LAST TRANS = ((pub_ 48) - (1)) := rfl

/-- The config word's reserved limb 2 (PI 50) is pinned to zero; its nine siblings are pinned by the same gate shape, so no future field can ride into chain_id unchecked. Extracted from eval. -/
abbrev cfgReservedPinned2 : Row → Row → Row → Row → Row → Int → Int → Int → Int := ogc1
theorem cfgReservedPinned2_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  cfgReservedPinned2 l n lp np pub_ FIRST LAST TRANS = ((pub_ 50) - (0)) := rfl

end Specie.Extracted.ChainIdO13
