-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- coinbase_carry gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.CoinbaseCarry

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5978)) * ((l 5978) - (1)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5979)) * ((l 5979) - (1)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5980)) * ((l 5980) - (1)))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5981)) * ((l 5981) - (1)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5982)) * ((l 5982) - (1)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5983)) * ((l 5983) - (1)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5984)) * ((l 5984) - (1)))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5985)) * ((l 5985) - (1)))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5986)) * ((l 5986) - (1)))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5987)) * ((l 5987) - (1)))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5988)) * ((l 5988) - (1)))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5989)) * ((l 5989) - (1)))
def gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * (((((l 531) - (pub_ 24)) - ((l 5941) + ((l 2963) * (l 5864)))) - ((l 6060) + (l 6058))) - (((((((((((((((0) + ((l 5978) * (1))) + ((l 5979) * (2))) + ((l 5980) * (4))) + ((l 5981) * (8))) + ((l 5982) * (16))) + ((l 5983) * (32))) + ((l 5984) * (64))) + ((l 5985) * (128))) + ((l 5986) * (256))) + ((l 5987) * (512))) + ((l 5988) * (1024))) + ((l 5989) * (2048))) - (2048)) * (65536))))
def gc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * (((((l 532) - (pub_ 25)) - ((l 5942) + ((l 2963) * (l 5865)))) - ((l 6061) + (l 6059))) + ((((((((((((((0) + ((l 5978) * (1))) + ((l 5979) * (2))) + ((l 5980) * (4))) + ((l 5981) * (8))) + ((l 5982) * (16))) + ((l 5983) * (32))) + ((l 5984) * (64))) + ((l 5985) * (128))) + ((l 5986) * (256))) + ((l 5987) * (512))) + ((l 5988) * (1024))) + ((l 5989) * (2048))) - (2048))))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_coinbase_carry_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5978)) * ((l 5978) - (1)))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5979)) * ((l 5979) - (1)))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5980)) * ((l 5980) - (1)))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5981)) * ((l 5981) - (1)))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5982)) * ((l 5982) - (1)))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5983)) * ((l 5983) - (1)))
theorem ogc5_at : ogc5 = gc5 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5984)) * ((l 5984) - (1)))
theorem ogc6_at : ogc6 = gc6 := rfl
/-- identity-pinned gate `ogc7`: resolved by exact expression; `ogc7_at` records today's position. -/
def ogc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5985)) * ((l 5985) - (1)))
theorem ogc7_at : ogc7 = gc7 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5986)) * ((l 5986) - (1)))
theorem ogc8_at : ogc8 = gc8 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5987)) * ((l 5987) - (1)))
theorem ogc9_at : ogc9 = gc9 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5988)) * ((l 5988) - (1)))
theorem ogc10_at : ogc10 = gc10 := rfl
/-- identity-pinned gate `ogc11`: resolved by exact expression; `ogc11_at` records today's position. -/
def ogc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 8) * (l 5989)) * ((l 5989) - (1)))
theorem ogc11_at : ogc11 = gc11 := rfl
-- 12 identity-pinned gates.
end Specie.Extracted.CoinbaseCarry
