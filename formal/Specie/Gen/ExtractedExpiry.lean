-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- expiry gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.Expiry

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3444) * (((((l 2976) - (pub_ 119)) - (l 4156)) - (((((((((((((((((0) + ((l 4140) * (1))) + ((l 4141) * (2))) + ((l 4142) * (4))) + ((l 4143) * (8))) + ((l 4144) * (16))) + ((l 4145) * (32))) + ((l 4146) * (64))) + ((l 4147) * (128))) + ((l 4148) * (256))) + ((l 4149) * (512))) + ((l 4150) * (1024))) + ((l 4151) * (2048))) + ((l 4152) * (4096))) + ((l 4153) * (8192))) + ((l 4154) * (16384))) + ((l 4155) * (32768)))) + ((l 4157) * (65536))))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3444) * ((((l 2975) - (pub_ 118)) - (((((((((((((((((0) + ((l 4124) * (1))) + ((l 4125) * (2))) + ((l 4126) * (4))) + ((l 4127) * (8))) + ((l 4128) * (16))) + ((l 4129) * (32))) + ((l 4130) * (64))) + ((l 4131) * (128))) + ((l 4132) * (256))) + ((l 4133) * (512))) + ((l 4134) * (1024))) + ((l 4135) * (2048))) + ((l 4136) * (4096))) + ((l 4137) * (8192))) + ((l 4138) * (16384))) + ((l 4139) * (32768)))) + ((l 4156) * (65536))))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3444) * (l 4157))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4156) * ((l 4156) - (1)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 4157) * ((l 4157) - (1)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_expiry_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3444) * (((((l 2976) - (pub_ 119)) - (l 4156)) - (((((((((((((((((0) + ((l 4140) * (1))) + ((l 4141) * (2))) + ((l 4142) * (4))) + ((l 4143) * (8))) + ((l 4144) * (16))) + ((l 4145) * (32))) + ((l 4146) * (64))) + ((l 4147) * (128))) + ((l 4148) * (256))) + ((l 4149) * (512))) + ((l 4150) * (1024))) + ((l 4151) * (2048))) + ((l 4152) * (4096))) + ((l 4153) * (8192))) + ((l 4154) * (16384))) + ((l 4155) * (32768)))) + ((l 4157) * (65536))))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3444) * ((((l 2975) - (pub_ 118)) - (((((((((((((((((0) + ((l 4124) * (1))) + ((l 4125) * (2))) + ((l 4126) * (4))) + ((l 4127) * (8))) + ((l 4128) * (16))) + ((l 4129) * (32))) + ((l 4130) * (64))) + ((l 4131) * (128))) + ((l 4132) * (256))) + ((l 4133) * (512))) + ((l 4134) * (1024))) + ((l 4135) * (2048))) + ((l 4136) * (4096))) + ((l 4137) * (8192))) + ((l 4138) * (16384))) + ((l 4139) * (32768)))) + ((l 4156) * (65536))))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 3444) * (l 4157))
theorem ogc2_at : ogc2 = gc2 := rfl
-- 3 identity-pinned gates.
end Specie.Extracted.Expiry
