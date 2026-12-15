-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- conservation gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.Cons

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((((((((((((((((((0) + ((l 3994) * (1))) + ((l 3995) * (2))) + ((l 3996) * (4))) + ((l 3997) * (8))) + ((l 3998) * (16))) + ((l 3999) * (32))) + ((l 4000) * (64))) + ((l 4001) * (128))) + ((l 4002) * (256))) + ((l 4003) * (512))) + ((l 4004) * (1024))) + ((l 4005) * (2048))) + ((l 4006) * (4096))) + ((l 4007) * (8192))) + ((l 4008) * (16384))) + ((l 4009) * (32768))) - (l 2658)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((((((((((((((((((0) + ((l 4010) * (1))) + ((l 4011) * (2))) + ((l 4012) * (4))) + ((l 4013) * (8))) + ((l 4014) * (16))) + ((l 4015) * (32))) + ((l 4016) * (64))) + ((l 4017) * (128))) + ((l 4018) * (256))) + ((l 4019) * (512))) + ((l 4020) * (1024))) + ((l 4021) * (2048))) + ((l 4022) * (4096))) + ((l 4023) * (8192))) + ((l 4024) * (16384))) + ((l 4025) * (32768))) - (l 2659)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * (((((((l 538) - (l 540)) - ((l 4377) * (l 1759))) - ((l 4380) * (13392))) - (l 2658)) - (l 5864)) - (((((((((((((((((((0) + ((l 544) * (1))) + ((l 545) * (2))) + ((l 546) * (4))) + ((l 547) * (8))) + ((l 548) * (16))) + ((l 549) * (32))) + ((l 550) * (64))) + ((l 551) * (128))) + ((l 552) * (256))) + ((l 553) * (512))) + ((l 554) * (1024))) + ((l 555) * (2048))) + ((l 556) * (4096))) + ((l 557) * (8192))) + ((l 558) * (16384))) + ((l 559) * (32768))) - (64)) * (65536))))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * (((((((l 539) - (l 541)) - ((l 4377) * (l 1760))) - ((l 4380) * (3))) - (l 2659)) - (l 5865)) + ((((((((((((((((((0) + ((l 544) * (1))) + ((l 545) * (2))) + ((l 546) * (4))) + ((l 547) * (8))) + ((l 548) * (16))) + ((l 549) * (32))) + ((l 550) * (64))) + ((l 551) * (128))) + ((l 552) * (256))) + ((l 553) * (512))) + ((l 554) * (1024))) + ((l 555) * (2048))) + ((l 556) * (4096))) + ((l 557) * (8192))) + ((l 558) * (16384))) + ((l 559) * (32768))) - (64))))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((((l 2658) + (l 5864)) - (l 5943)) - ((l 5945) * (65536))))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((((l 2659) + (l 5865)) + (l 5945)) - (l 5944)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_conservation_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((((((((((((((((((0) + ((l 3994) * (1))) + ((l 3995) * (2))) + ((l 3996) * (4))) + ((l 3997) * (8))) + ((l 3998) * (16))) + ((l 3999) * (32))) + ((l 4000) * (64))) + ((l 4001) * (128))) + ((l 4002) * (256))) + ((l 4003) * (512))) + ((l 4004) * (1024))) + ((l 4005) * (2048))) + ((l 4006) * (4096))) + ((l 4007) * (8192))) + ((l 4008) * (16384))) + ((l 4009) * (32768))) - (l 2658)))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((((((((((((((((((0) + ((l 4010) * (1))) + ((l 4011) * (2))) + ((l 4012) * (4))) + ((l 4013) * (8))) + ((l 4014) * (16))) + ((l 4015) * (32))) + ((l 4016) * (64))) + ((l 4017) * (128))) + ((l 4018) * (256))) + ((l 4019) * (512))) + ((l 4020) * (1024))) + ((l 4021) * (2048))) + ((l 4022) * (4096))) + ((l 4023) * (8192))) + ((l 4024) * (16384))) + ((l 4025) * (32768))) - (l 2659)))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * (((((((l 538) - (l 540)) - ((l 4377) * (l 1759))) - ((l 4380) * (13392))) - (l 2658)) - (l 5864)) - (((((((((((((((((((0) + ((l 544) * (1))) + ((l 545) * (2))) + ((l 546) * (4))) + ((l 547) * (8))) + ((l 548) * (16))) + ((l 549) * (32))) + ((l 550) * (64))) + ((l 551) * (128))) + ((l 552) * (256))) + ((l 553) * (512))) + ((l 554) * (1024))) + ((l 555) * (2048))) + ((l 556) * (4096))) + ((l 557) * (8192))) + ((l 558) * (16384))) + ((l 559) * (32768))) - (64)) * (65536))))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * (((((((l 539) - (l 541)) - ((l 4377) * (l 1760))) - ((l 4380) * (3))) - (l 2659)) - (l 5865)) + ((((((((((((((((((0) + ((l 544) * (1))) + ((l 545) * (2))) + ((l 546) * (4))) + ((l 547) * (8))) + ((l 548) * (16))) + ((l 549) * (32))) + ((l 550) * (64))) + ((l 551) * (128))) + ((l 552) * (256))) + ((l 553) * (512))) + ((l 554) * (1024))) + ((l 555) * (2048))) + ((l 556) * (4096))) + ((l 557) * (8192))) + ((l 558) * (16384))) + ((l 559) * (32768))) - (64))))
theorem ogc3_at : ogc3 = gc3 := rfl
-- 4 identity-pinned gates.
/-- The lo-limb conservation borrow gate `STXEW·(IAMT_lo − OSUM_lo − a_lock_lo − reg_lo·SRGTX − FEE_LO − q·2^16)` (cols IAMT=538 OSUM=540 FEE_LO=2658; reg_lo = REGISTRATION_FEE lo, registration-fee weld), extracted from eval. -/
abbrev consBorrowLo : Row → Row → Row → Row → Row → Int → Int → Int → Int := ogc2
theorem consBorrowLo_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  consBorrowLo l n lp np pub_ FIRST LAST TRANS = ((l 2963) * (((((((l 538) - (l 540)) - ((l 4377) * (l 1759))) - ((l 4380) * (13392))) - (l 2658)) - (l 5864)) - (((((((((((((((((((0) + ((l 544) * (1))) + ((l 545) * (2))) + ((l 546) * (4))) + ((l 547) * (8))) + ((l 548) * (16))) + ((l 549) * (32))) + ((l 550) * (64))) + ((l 551) * (128))) + ((l 552) * (256))) + ((l 553) * (512))) + ((l 554) * (1024))) + ((l 555) * (2048))) + ((l 556) * (4096))) + ((l 557) * (8192))) + ((l 558) * (16384))) + ((l 559) * (32768))) - (64)) * (65536)))) := rfl

/-- The hi-limb conservation borrow gate `STXEW·(IAMT_hi − OSUM_hi − a_lock_hi − reg_hi·SRGTX − FEE_HI + q)` (cols IAMT_hi=539 OSUM_hi=541 FEE_HI=2659; reg_hi = REGISTRATION_FEE hi, registration-fee weld), extracted from eval. -/
abbrev consBorrowHi : Row → Row → Row → Row → Row → Int → Int → Int → Int := ogc3
theorem consBorrowHi_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  consBorrowHi l n lp np pub_ FIRST LAST TRANS = ((l 2963) * (((((((l 539) - (l 541)) - ((l 4377) * (l 1760))) - ((l 4380) * (3))) - (l 2659)) - (l 5865)) + ((((((((((((((((((0) + ((l 544) * (1))) + ((l 545) * (2))) + ((l 546) * (4))) + ((l 547) * (8))) + ((l 548) * (16))) + ((l 549) * (32))) + ((l 550) * (64))) + ((l 551) * (128))) + ((l 552) * (256))) + ((l 553) * (512))) + ((l 554) * (1024))) + ((l 555) * (2048))) + ((l 556) * (4096))) + ((l 557) * (8192))) + ((l 558) * (16384))) + ((l 559) * (32768))) - (64)))) := rfl

end Specie.Extracted.Cons
