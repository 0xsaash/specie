-- AUTO-GENERATED from MonoAdvance24Air::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- mono_advance gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.MonoAdvance

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((pub_ 0) + (((((((((((((((((0) + ((l 64) * (1))) + ((l 65) * (2))) + ((l 66) * (4))) + ((l 67) * (8))) + ((l 68) * (16))) + ((l 69) * (32))) + ((l 70) * (64))) + ((l 71) * (128))) + ((l 72) * (256))) + ((l 73) * (512))) + ((l 74) * (1024))) + ((l 75) * (2048))) + ((l 76) * (4096))) + ((l 77) * (8192))) + ((l 78) * (16384))) + ((l 79) * (32768)))) + (1)) + (0)) - ((pub_ 2) + ((l 96) * (65536))))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((pub_ 1) + (((((((((((((((((0) + ((l 80) * (1))) + ((l 81) * (2))) + ((l 82) * (4))) + ((l 83) * (8))) + ((l 84) * (16))) + ((l 85) * (32))) + ((l 86) * (64))) + ((l 87) * (128))) + ((l 88) * (256))) + ((l 89) * (512))) + ((l 90) * (1024))) + ((l 91) * (2048))) + ((l 92) * (4096))) + ((l 93) * (8192))) + ((l 94) * (16384))) + ((l 95) * (32768)))) + (0)) + (l 96)) - ((pub_ 3) + ((l 97) * (65536))))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 96) * ((l 96) - (1)))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 97) * ((l 97) - (1)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (l 97)


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/mono_advance24_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((pub_ 0) + (((((((((((((((((0) + ((l 64) * (1))) + ((l 65) * (2))) + ((l 66) * (4))) + ((l 67) * (8))) + ((l 68) * (16))) + ((l 69) * (32))) + ((l 70) * (64))) + ((l 71) * (128))) + ((l 72) * (256))) + ((l 73) * (512))) + ((l 74) * (1024))) + ((l 75) * (2048))) + ((l 76) * (4096))) + ((l 77) * (8192))) + ((l 78) * (16384))) + ((l 79) * (32768)))) + (1)) + (0)) - ((pub_ 2) + ((l 96) * (65536))))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((pub_ 1) + (((((((((((((((((0) + ((l 80) * (1))) + ((l 81) * (2))) + ((l 82) * (4))) + ((l 83) * (8))) + ((l 84) * (16))) + ((l 85) * (32))) + ((l 86) * (64))) + ((l 87) * (128))) + ((l 88) * (256))) + ((l 89) * (512))) + ((l 90) * (1024))) + ((l 91) * (2048))) + ((l 92) * (4096))) + ((l 93) * (8192))) + ((l 94) * (16384))) + ((l 95) * (32768)))) + (0)) + (l 96)) - ((pub_ 3) + ((l 97) * (65536))))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (l 97)
theorem ogc4_at : ogc4 = gc4 := rfl
-- 3 identity-pinned gates.
end Specie.Extracted.MonoAdvance
