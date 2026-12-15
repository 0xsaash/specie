-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- block_load gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.BlockLoad

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((l 5028) - ((l 5027) + (l 2954))) - ((((((((((((((0) + ((l 5034) * (1))) + ((l 5035) * (2))) + ((l 5036) * (4))) + ((l 5037) * (8))) + ((l 5038) * (16))) + ((l 5039) * (32))) + ((l 5040) * (64))) + ((l 5041) * (128))) + ((l 5042) * (256))) + ((l 5043) * (512))) + ((l 5044) * (1024))) + ((l 5045) * (2048))) + ((l 5046) * (4096)))))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((l 5028) - ((l 5033) * ((l 5027) + (l 2954)))) - (((1) - (l 5033)) * (l 5029))))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((l 5028) - (l 5029)) - ((((((((((((((0) + ((l 5047) * (1))) + ((l 5048) * (2))) + ((l 5049) * (4))) + ((l 5050) * (8))) + ((l 5051) * (16))) + ((l 5052) * (32))) + ((l 5053) * (64))) + ((l 5054) * (128))) + ((l 5055) * (256))) + ((l 5056) * (512))) + ((l 5057) * (1024))) + ((l 5058) * (2048))) + ((l 5059) * (4096)))))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * ((l 5028) - (pub_ 159)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_block_load_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * ((l 5028) - (pub_ 159)))
theorem ogc0_at : ogc0 = gc3 := rfl
-- 1 identity-pinned gates.
end Specie.Extracted.BlockLoad
