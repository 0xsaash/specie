-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- acb_bind gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.AcbBind

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 531) - ((l 531) + (((np 0) * ((np 6) + (n 4608))) * (n 0)))))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 532) - ((l 532) + (((np 0) * ((np 6) + (n 4608))) * (n 1)))))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 531) - (((lp 6) + (l 4608)) * (l 0))))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 532) - (((lp 6) + (l 4608)) * (l 1))))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * (((((l 531) - (pub_ 24)) - ((l 5941) + ((l 2963) * (l 5864)))) - ((l 6060) + (l 6058))) - (((((((((((((((0) + ((l 5978) * (1))) + ((l 5979) * (2))) + ((l 5980) * (4))) + ((l 5981) * (8))) + ((l 5982) * (16))) + ((l 5983) * (32))) + ((l 5984) * (64))) + ((l 5985) * (128))) + ((l 5986) * (256))) + ((l 5987) * (512))) + ((l 5988) * (1024))) + ((l 5989) * (2048))) - (2048)) * (65536))))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * (((((l 532) - (pub_ 25)) - ((l 5942) + ((l 2963) * (l 5865)))) - ((l 6061) + (l 6059))) + ((((((((((((((0) + ((l 5978) * (1))) + ((l 5979) * (2))) + ((l 5980) * (4))) + ((l 5981) * (8))) + ((l 5982) * (16))) + ((l 5983) * (32))) + ((l 5984) * (64))) + ((l 5985) * (128))) + ((l 5986) * (256))) + ((l 5987) * (512))) + ((l 5988) * (1024))) + ((l 5989) * (2048))) - (2048))))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_acb_bind_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 531) - ((l 531) + (((np 0) * ((np 6) + (n 4608))) * (n 0)))))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 532) - ((l 532) + (((np 0) * ((np 6) + (n 4608))) * (n 1)))))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 531) - (((lp 6) + (l 4608)) * (l 0))))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 532) - (((lp 6) + (l 4608)) * (l 1))))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * (((((l 531) - (pub_ 24)) - ((l 5941) + ((l 2963) * (l 5864)))) - ((l 6060) + (l 6058))) - (((((((((((((((0) + ((l 5978) * (1))) + ((l 5979) * (2))) + ((l 5980) * (4))) + ((l 5981) * (8))) + ((l 5982) * (16))) + ((l 5983) * (32))) + ((l 5984) * (64))) + ((l 5985) * (128))) + ((l 5986) * (256))) + ((l 5987) * (512))) + ((l 5988) * (1024))) + ((l 5989) * (2048))) - (2048)) * (65536))))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * (((((l 532) - (pub_ 25)) - ((l 5942) + ((l 2963) * (l 5865)))) - ((l 6061) + (l 6059))) + ((((((((((((((0) + ((l 5978) * (1))) + ((l 5979) * (2))) + ((l 5980) * (4))) + ((l 5981) * (8))) + ((l 5982) * (16))) + ((l 5983) * (32))) + ((l 5984) * (64))) + ((l 5985) * (128))) + ((l 5986) * (256))) + ((l 5987) * (512))) + ((l 5988) * (1024))) + ((l 5989) * (2048))) - (2048))))
theorem ogc5_at : ogc5 = gc5 := rfl
-- 6 identity-pinned gates.
end Specie.Extracted.AcbBind
