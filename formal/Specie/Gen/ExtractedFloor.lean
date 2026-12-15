-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- floor gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.Floor

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((l 2968) + ((l 2967) * (l 4378))) + ((lp 0) * (l 4375))) * (((((l 1) - (0)) - (l 2951)) - (((((((((((((((((0) + ((l 2935) * (1))) + ((l 2936) * (2))) + ((l 2937) * (4))) + ((l 2938) * (8))) + ((l 2939) * (16))) + ((l 2940) * (32))) + ((l 2941) * (64))) + ((l 2942) * (128))) + ((l 2943) * (256))) + ((l 2944) * (512))) + ((l 2945) * (1024))) + ((l 2946) * (2048))) + ((l 2947) * (4096))) + ((l 2948) * (8192))) + ((l 2949) * (16384))) + ((l 2950) * (32768)))) + ((l 2952) * (65536))))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((l 2968) + ((l 2967) * (l 4378))) + ((lp 0) * (l 4375))) * ((((l 0) - (21000)) - (((((((((((((((((0) + ((l 2919) * (1))) + ((l 2920) * (2))) + ((l 2921) * (4))) + ((l 2922) * (8))) + ((l 2923) * (16))) + ((l 2924) * (32))) + ((l 2925) * (64))) + ((l 2926) * (128))) + ((l 2927) * (256))) + ((l 2928) * (512))) + ((l 2929) * (1024))) + ((l 2930) * (2048))) + ((l 2931) * (4096))) + ((l 2932) * (8192))) + ((l 2933) * (16384))) + ((l 2934) * (32768)))) + ((l 2951) * (65536))))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((l 2968) + ((l 2967) * (l 4378))) + ((lp 0) * (l 4375))) * (l 2952))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2919) * ((l 2919) - (1)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2935) * ((l 2935) - (1)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2951) * ((l 2951) - (1)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2952) * ((l 2952) - (1)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_floor_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2919) * ((l 2919) - (1)))
theorem ogc0_at : ogc0 = gc3 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2935) * ((l 2935) - (1)))
theorem ogc1_at : ogc1 = gc4 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2951) * ((l 2951) - (1)))
theorem ogc2_at : ogc2 = gc5 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2952) * ((l 2952) - (1)))
theorem ogc3_at : ogc3 = gc6 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((l 2968) + ((l 2967) * (l 4378))) + ((lp 0) * (l 4375))) * (((((l 1) - (0)) - (l 2951)) - (((((((((((((((((0) + ((l 2935) * (1))) + ((l 2936) * (2))) + ((l 2937) * (4))) + ((l 2938) * (8))) + ((l 2939) * (16))) + ((l 2940) * (32))) + ((l 2941) * (64))) + ((l 2942) * (128))) + ((l 2943) * (256))) + ((l 2944) * (512))) + ((l 2945) * (1024))) + ((l 2946) * (2048))) + ((l 2947) * (4096))) + ((l 2948) * (8192))) + ((l 2949) * (16384))) + ((l 2950) * (32768)))) + ((l 2952) * (65536))))
theorem ogc4_at : ogc4 = gc0 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((l 2968) + ((l 2967) * (l 4378))) + ((lp 0) * (l 4375))) * ((((l 0) - (21000)) - (((((((((((((((((0) + ((l 2919) * (1))) + ((l 2920) * (2))) + ((l 2921) * (4))) + ((l 2922) * (8))) + ((l 2923) * (16))) + ((l 2924) * (32))) + ((l 2925) * (64))) + ((l 2926) * (128))) + ((l 2927) * (256))) + ((l 2928) * (512))) + ((l 2929) * (1024))) + ((l 2930) * (2048))) + ((l 2931) * (4096))) + ((l 2932) * (8192))) + ((l 2933) * (16384))) + ((l 2934) * (32768)))) + ((l 2951) * (65536))))
theorem ogc5_at : ogc5 = gc1 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((l 2968) + ((l 2967) * (l 4378))) + ((lp 0) * (l 4375))) * (l 2952))
theorem ogc6_at : ogc6 = gc2 := rfl
-- 7 identity-pinned gates.
/-- The lo-limb FLOOR compare `g_floor·(amount_lo − FLOOR − d_lo + CB1·2^16)` (INO_lo=0, FLOOR=21000, CDLO=2919.., CB1=2951), extracted from eval. -/
abbrev floorCompareLo : Row → Row → Row → Row → Row → Int → Int → Int → Int := ogc5
theorem floorCompareLo_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  floorCompareLo l n lp np pub_ FIRST LAST TRANS = ((((l 2968) + ((l 2967) * (l 4378))) + ((lp 0) * (l 4375))) * ((((l 0) - (21000)) - (((((((((((((((((0) + ((l 2919) * (1))) + ((l 2920) * (2))) + ((l 2921) * (4))) + ((l 2922) * (8))) + ((l 2923) * (16))) + ((l 2924) * (32))) + ((l 2925) * (64))) + ((l 2926) * (128))) + ((l 2927) * (256))) + ((l 2928) * (512))) + ((l 2929) * (1024))) + ((l 2930) * (2048))) + ((l 2931) * (4096))) + ((l 2932) * (8192))) + ((l 2933) * (16384))) + ((l 2934) * (32768)))) + ((l 2951) * (65536)))) := rfl

/-- The FLOOR final-borrow pin `g_floor·CB2` (CB2=2952); CB2==0 ⇔ amount ≥ FLOOR, extracted from eval. -/
abbrev floorCb2Pin : Row → Row → Row → Row → Row → Int → Int → Int → Int := ogc6
theorem floorCb2Pin_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  floorCb2Pin l n lp np pub_ FIRST LAST TRANS = ((((l 2968) + ((l 2967) * (l 4378))) + ((lp 0) * (l 4375))) * (l 2952)) := rfl

end Specie.Extracted.Floor
