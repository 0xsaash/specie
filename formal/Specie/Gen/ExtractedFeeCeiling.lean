-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- fee_ceiling gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.FeeCeil

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (n 3444)) * ((n 3960) - (l 3960))))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((((((((((((((((((0) + ((l 3962) * (1))) + ((l 3963) * (2))) + ((l 3964) * (4))) + ((l 3965) * (8))) + ((l 3966) * (16))) + ((l 3967) * (32))) + ((l 3968) * (64))) + ((l 3969) * (128))) + ((l 3970) * (256))) + ((l 3971) * (512))) + ((l 3972) * (1024))) + ((l 3973) * (2048))) + ((l 3974) * (4096))) + ((l 3975) * (8192))) + ((l 3976) * (16384))) + ((l 3977) * (32768))) - (l 3960)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * (((((l 3961) - (l 5944)) - (l 4058)) - (((((((((((((((((0) + ((l 4042) * (1))) + ((l 4043) * (2))) + ((l 4044) * (4))) + ((l 4045) * (8))) + ((l 4046) * (16))) + ((l 4047) * (32))) + ((l 4048) * (64))) + ((l 4049) * (128))) + ((l 4050) * (256))) + ((l 4051) * (512))) + ((l 4052) * (1024))) + ((l 4053) * (2048))) + ((l 4054) * (4096))) + ((l 4055) * (8192))) + ((l 4056) * (16384))) + ((l 4057) * (32768)))) + ((l 4059) * (65536))))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((((l 3960) - (l 5943)) - (((((((((((((((((0) + ((l 4026) * (1))) + ((l 4027) * (2))) + ((l 4028) * (4))) + ((l 4029) * (8))) + ((l 4030) * (16))) + ((l 4031) * (32))) + ((l 4032) * (64))) + ((l 4033) * (128))) + ((l 4034) * (256))) + ((l 4035) * (512))) + ((l 4036) * (1024))) + ((l 4037) * (2048))) + ((l 4038) * (4096))) + ((l 4039) * (8192))) + ((l 4040) * (16384))) + ((l 4041) * (32768)))) + ((l 4058) * (65536))))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * (l 4059))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3444) * ((l 3960) - (l 2973)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4059) * ((l 4059) - (1)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_fee_ceiling_gate_identities.tsv
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((((((((((((((((((0) + ((l 3962) * (1))) + ((l 3963) * (2))) + ((l 3964) * (4))) + ((l 3965) * (8))) + ((l 3966) * (16))) + ((l 3967) * (32))) + ((l 3968) * (64))) + ((l 3969) * (128))) + ((l 3970) * (256))) + ((l 3971) * (512))) + ((l 3972) * (1024))) + ((l 3973) * (2048))) + ((l 3974) * (4096))) + ((l 3975) * (8192))) + ((l 3976) * (16384))) + ((l 3977) * (32768))) - (l 3960)))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((((l 3960) - (l 5943)) - (((((((((((((((((0) + ((l 4026) * (1))) + ((l 4027) * (2))) + ((l 4028) * (4))) + ((l 4029) * (8))) + ((l 4030) * (16))) + ((l 4031) * (32))) + ((l 4032) * (64))) + ((l 4033) * (128))) + ((l 4034) * (256))) + ((l 4035) * (512))) + ((l 4036) * (1024))) + ((l 4037) * (2048))) + ((l 4038) * (4096))) + ((l 4039) * (8192))) + ((l 4040) * (16384))) + ((l 4041) * (32768)))) + ((l 4058) * (65536))))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * (l 4059))
theorem ogc4_at : ogc4 = gc4 := rfl
-- 3 identity-pinned gates.
/-- The lo-limb fee-ceiling compare `gstxe·(FMAX_lo − FSUM_lo − d_lo + FCB1·2^16)` (FMAX=3960, FSUM_LO=5943, FDB=4026, FCB1=4058), extracted from eval. The subtrahend is the canonical FEE + SEC sum: the ceiling bounds BOTH fee components. -/
abbrev feeCeilCompareLo : Row → Row → Row → Row → Row → Int → Int → Int → Int := ogc3
theorem feeCeilCompareLo_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  feeCeilCompareLo l n lp np pub_ FIRST LAST TRANS = ((l 2963) * ((((l 3960) - (l 5943)) - (((((((((((((((((0) + ((l 4026) * (1))) + ((l 4027) * (2))) + ((l 4028) * (4))) + ((l 4029) * (8))) + ((l 4030) * (16))) + ((l 4031) * (32))) + ((l 4032) * (64))) + ((l 4033) * (128))) + ((l 4034) * (256))) + ((l 4035) * (512))) + ((l 4036) * (1024))) + ((l 4037) * (2048))) + ((l 4038) * (4096))) + ((l 4039) * (8192))) + ((l 4040) * (16384))) + ((l 4041) * (32768)))) + ((l 4058) * (65536)))) := rfl

/-- The fee-ceiling pin `gstxe·FCB2` (FCB2=4059); FCB2==0 ⇔ realized ≤ fee_max, extracted from eval. -/
abbrev feeCeilCb2Pin : Row → Row → Row → Row → Row → Int → Int → Int → Int := ogc4
theorem feeCeilCb2Pin_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  feeCeilCb2Pin l n lp np pub_ FIRST LAST TRANS = ((l 2963) * (l 4059)) := rfl

end Specie.Extracted.FeeCeil
