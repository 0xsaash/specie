-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- release_fee_accum gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.ReleaseFeeAccum

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((((lp 0) * (l 4375)) * (15258)) - ((lp 0) * (l 6057))) - (l 6126)) - (((((((((((((((((0) + ((l 6110) * (1))) + ((l 6111) * (2))) + ((l 6112) * (4))) + ((l 6113) * (8))) + ((l 6114) * (16))) + ((l 6115) * (32))) + ((l 6116) * (64))) + ((l 6117) * (128))) + ((l 6118) * (256))) + ((l 6119) * (512))) + ((l 6120) * (1024))) + ((l 6121) * (2048))) + ((l 6122) * (4096))) + ((l 6123) * (8192))) + ((l 6124) * (16384))) + ((l 6125) * (32768))))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((((lp 0) * (l 4375)) * (51712)) - ((lp 0) * (l 6056))) - (((((((((((((((((0) + ((l 6094) * (1))) + ((l 6095) * (2))) + ((l 6096) * (4))) + ((l 6097) * (8))) + ((l 6098) * (16))) + ((l 6099) * (32))) + ((l 6100) * (64))) + ((l 6101) * (128))) + ((l 6102) * (256))) + ((l 6103) * (512))) + ((l 6104) * (1024))) + ((l 6105) * (2048))) + ((l 6106) * (4096))) + ((l 6107) * (8192))) + ((l 6108) * (16384))) + ((l 6109) * (32768)))) + ((l 6126) * (65536)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((lp 0) * (l 4375)) * (l 0)) + ((lp 0) * ((l 6058) - (l 6056)))) - ((l 6202) * (65536)))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((lp 0) * (l 4375)) * (l 1)) + ((lp 0) * ((l 6059) - (l 6057)))) + (l 6202))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((lp 0) * ((((((((((((((((((((((((((((((((0) + ((l 5766) * (4))) + ((l 5767) * (4))) + ((l 5768) * (4))) + ((l 5769) * (4))) + ((l 5770) * (4))) + ((l 5771) * (4))) + ((l 5772) * (4))) + ((l 5773) * (12))) + ((l 5774) * (16))) + ((l 5775) * (18))) + ((l 5776) * (19))) + ((l 5777) * (20))) + ((l 5778) * (20))) + ((l 5779) * (20))) + ((l 5780) * (20))) + ((l 5781) * (20))) + ((l 5782) * (20))) + ((l 5783) * (20))) + ((l 5784) * (20))) + ((l 5785) * (20))) + ((l 5786) * (20))) + ((l 5787) * (20))) + ((l 5788) * (20))) + ((l 5789) * (20))) + ((l 5790) * (20))) + ((l 5791) * (20))) + ((l 5792) * (20))) + ((l 5793) * (20))) * (2)) * (l 6056)) - ((l 6058) * (10000)))) - (((((((((((((((0) + ((l 6159) * (1))) + ((l 6160) * (2))) + ((l 6161) * (4))) + ((l 6162) * (8))) + ((l 6163) * (16))) + ((l 6164) * (32))) + ((l 6165) * (64))) + ((l 6166) * (128))) + ((l 6167) * (256))) + ((l 6168) * (512))) + ((l 6169) * (1024))) + ((l 6170) * (2048))) + ((l 6171) * (4096))) + ((l 6172) * (8192)))) - ((((((((((((((((((0) + ((l 6187) * (1))) + ((l 6188) * (2))) + ((l 6189) * (4))) + ((l 6190) * (8))) + ((l 6191) * (16))) + ((l 6192) * (32))) + ((l 6193) * (64))) + ((l 6194) * (128))) + ((l 6195) * (256))) + ((l 6196) * (512))) + ((l 6197) * (1024))) + ((l 6198) * (2048))) + ((l 6199) * (4096))) + ((l 6200) * (8192))) + ((l 6201) * (16384))) - (((lp 0) * (l 4375)) * (16384))) * (65536)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6056))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6057))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6058))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6059))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 0) * ((((((((((((((((((((((((((((((((0) + ((l 5766) * (4))) + ((l 5767) * (4))) + ((l 5768) * (4))) + ((l 5769) * (4))) + ((l 5770) * (4))) + ((l 5771) * (4))) + ((l 5772) * (4))) + ((l 5773) * (12))) + ((l 5774) * (16))) + ((l 5775) * (18))) + ((l 5776) * (19))) + ((l 5777) * (20))) + ((l 5778) * (20))) + ((l 5779) * (20))) + ((l 5780) * (20))) + ((l 5781) * (20))) + ((l 5782) * (20))) + ((l 5783) * (20))) + ((l 5784) * (20))) + ((l 5785) * (20))) + ((l 5786) * (20))) + ((l 5787) * (20))) + ((l 5788) * (20))) + ((l 5789) * (20))) + ((l 5790) * (20))) + ((l 5791) * (20))) + ((l 5792) * (20))) + ((l 5793) * (20))) * (2)) * (l 6057)) - ((l 6059) * (10000)))) + (((((((((((((((((0) + ((l 6187) * (1))) + ((l 6188) * (2))) + ((l 6189) * (4))) + ((l 6190) * (8))) + ((l 6191) * (16))) + ((l 6192) * (32))) + ((l 6193) * (64))) + ((l 6194) * (128))) + ((l 6195) * (256))) + ((l 6196) * (512))) + ((l 6197) * (1024))) + ((l 6198) * (2048))) + ((l 6199) * (4096))) + ((l 6200) * (8192))) + ((l 6201) * (16384))) - (((lp 0) * (l 4375)) * (16384))))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 0) * (l 6056)) - (((((((((((((((((0) + ((l 6062) * (1))) + ((l 6063) * (2))) + ((l 6064) * (4))) + ((l 6065) * (8))) + ((l 6066) * (16))) + ((l 6067) * (32))) + ((l 6068) * (64))) + ((l 6069) * (128))) + ((l 6070) * (256))) + ((l 6071) * (512))) + ((l 6072) * (1024))) + ((l 6073) * (2048))) + ((l 6074) * (4096))) + ((l 6075) * (8192))) + ((l 6076) * (16384))) + ((l 6077) * (32768))))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 0) * (l 6057)) - (((((((((((((((((0) + ((l 6078) * (1))) + ((l 6079) * (2))) + ((l 6080) * (4))) + ((l 6081) * (8))) + ((l 6082) * (16))) + ((l 6083) * (32))) + ((l 6084) * (64))) + ((l 6085) * (128))) + ((l 6086) * (256))) + ((l 6087) * (512))) + ((l 6088) * (1024))) + ((l 6089) * (2048))) + ((l 6090) * (4096))) + ((l 6091) * (8192))) + ((l 6092) * (16384))) + ((l 6093) * (32768))))
def gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 0) * (l 6058)) - (((((((((((((((((0) + ((l 6127) * (1))) + ((l 6128) * (2))) + ((l 6129) * (4))) + ((l 6130) * (8))) + ((l 6131) * (16))) + ((l 6132) * (32))) + ((l 6133) * (64))) + ((l 6134) * (128))) + ((l 6135) * (256))) + ((l 6136) * (512))) + ((l 6137) * (1024))) + ((l 6138) * (2048))) + ((l 6139) * (4096))) + ((l 6140) * (8192))) + ((l 6141) * (16384))) + ((l 6142) * (32768))))
def gc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 0) * (l 6059)) - (((((((((((((((((0) + ((l 6143) * (1))) + ((l 6144) * (2))) + ((l 6145) * (4))) + ((l 6146) * (8))) + ((l 6147) * (16))) + ((l 6148) * (32))) + ((l 6149) * (64))) + ((l 6150) * (128))) + ((l 6151) * (256))) + ((l 6152) * (512))) + ((l 6153) * (1024))) + ((l 6154) * (2048))) + ((l 6155) * (4096))) + ((l 6156) * (8192))) + ((l 6157) * (16384))) + ((l 6158) * (32768))))
def gc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 6060))
def gc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 6061))
def gc16 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (lp 3)) * (l 6056)))
def gc17 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (lp 3)) * (l 6057)))
def gc18 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (lp 3)) * (l 6058)))
def gc19 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * (((1) - (lp 3)) * (l 6059)))
def gc20 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6056) - (l 6056))))
def gc21 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6057) - (l 6057))))
def gc22 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6058) - (l 6058))))
def gc23 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6059) - (l 6059))))
def gc24 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6060) - (l 6060))))
def gc25 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6061) - (l 6061))))
def gc26 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 6060) - (l 6060)) - (l 6058))))
def gc27 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 6061) - (l 6061)) - (l 6059))))
def gc28 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * (((((l 531) - (pub_ 24)) - ((l 5941) + ((l 2963) * (l 5864)))) - ((l 6060) + (l 6058))) - (((((((((((((((0) + ((l 5978) * (1))) + ((l 5979) * (2))) + ((l 5980) * (4))) + ((l 5981) * (8))) + ((l 5982) * (16))) + ((l 5983) * (32))) + ((l 5984) * (64))) + ((l 5985) * (128))) + ((l 5986) * (256))) + ((l 5987) * (512))) + ((l 5988) * (1024))) + ((l 5989) * (2048))) - (2048)) * (65536))))
def gc29 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * (((((l 532) - (pub_ 25)) - ((l 5942) + ((l 2963) * (l 5865)))) - ((l 6061) + (l 6059))) + ((((((((((((((0) + ((l 5978) * (1))) + ((l 5979) * (2))) + ((l 5980) * (4))) + ((l 5981) * (8))) + ((l 5982) * (16))) + ((l 5983) * (32))) + ((l 5984) * (64))) + ((l 5985) * (128))) + ((l 5986) * (256))) + ((l 5987) * (512))) + ((l 5988) * (1024))) + ((l 5989) * (2048))) - (2048))))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_release_fee_accum_gate_identities.tsv
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((lp 0) * (l 4375)) * (l 0)) + ((lp 0) * ((l 6058) - (l 6056)))) - ((l 6202) * (65536)))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((((lp 0) * (l 4375)) * (l 1)) + ((lp 0) * ((l 6059) - (l 6057)))) + (l 6202))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((((lp 0) * ((((((((((((((((((((((((((((((((0) + ((l 5766) * (4))) + ((l 5767) * (4))) + ((l 5768) * (4))) + ((l 5769) * (4))) + ((l 5770) * (4))) + ((l 5771) * (4))) + ((l 5772) * (4))) + ((l 5773) * (12))) + ((l 5774) * (16))) + ((l 5775) * (18))) + ((l 5776) * (19))) + ((l 5777) * (20))) + ((l 5778) * (20))) + ((l 5779) * (20))) + ((l 5780) * (20))) + ((l 5781) * (20))) + ((l 5782) * (20))) + ((l 5783) * (20))) + ((l 5784) * (20))) + ((l 5785) * (20))) + ((l 5786) * (20))) + ((l 5787) * (20))) + ((l 5788) * (20))) + ((l 5789) * (20))) + ((l 5790) * (20))) + ((l 5791) * (20))) + ((l 5792) * (20))) + ((l 5793) * (20))) * (2)) * (l 6056)) - ((l 6058) * (10000)))) - (((((((((((((((0) + ((l 6159) * (1))) + ((l 6160) * (2))) + ((l 6161) * (4))) + ((l 6162) * (8))) + ((l 6163) * (16))) + ((l 6164) * (32))) + ((l 6165) * (64))) + ((l 6166) * (128))) + ((l 6167) * (256))) + ((l 6168) * (512))) + ((l 6169) * (1024))) + ((l 6170) * (2048))) + ((l 6171) * (4096))) + ((l 6172) * (8192)))) - ((((((((((((((((((0) + ((l 6187) * (1))) + ((l 6188) * (2))) + ((l 6189) * (4))) + ((l 6190) * (8))) + ((l 6191) * (16))) + ((l 6192) * (32))) + ((l 6193) * (64))) + ((l 6194) * (128))) + ((l 6195) * (256))) + ((l 6196) * (512))) + ((l 6197) * (1024))) + ((l 6198) * (2048))) + ((l 6199) * (4096))) + ((l 6200) * (8192))) + ((l 6201) * (16384))) - (((lp 0) * (l 4375)) * (16384))) * (65536)))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6056))
theorem ogc5_at : ogc5 = gc5 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6057))
theorem ogc6_at : ogc6 = gc6 := rfl
/-- identity-pinned gate `ogc7`: resolved by exact expression; `ogc7_at` records today's position. -/
def ogc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6058))
theorem ogc7_at : ogc7 = gc7 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((1) - (l 4375)) * (l 6059))
theorem ogc8_at : ogc8 = gc8 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 0) * ((((((((((((((((((((((((((((((((0) + ((l 5766) * (4))) + ((l 5767) * (4))) + ((l 5768) * (4))) + ((l 5769) * (4))) + ((l 5770) * (4))) + ((l 5771) * (4))) + ((l 5772) * (4))) + ((l 5773) * (12))) + ((l 5774) * (16))) + ((l 5775) * (18))) + ((l 5776) * (19))) + ((l 5777) * (20))) + ((l 5778) * (20))) + ((l 5779) * (20))) + ((l 5780) * (20))) + ((l 5781) * (20))) + ((l 5782) * (20))) + ((l 5783) * (20))) + ((l 5784) * (20))) + ((l 5785) * (20))) + ((l 5786) * (20))) + ((l 5787) * (20))) + ((l 5788) * (20))) + ((l 5789) * (20))) + ((l 5790) * (20))) + ((l 5791) * (20))) + ((l 5792) * (20))) + ((l 5793) * (20))) * (2)) * (l 6057)) - ((l 6059) * (10000)))) + (((((((((((((((((0) + ((l 6187) * (1))) + ((l 6188) * (2))) + ((l 6189) * (4))) + ((l 6190) * (8))) + ((l 6191) * (16))) + ((l 6192) * (32))) + ((l 6193) * (64))) + ((l 6194) * (128))) + ((l 6195) * (256))) + ((l 6196) * (512))) + ((l 6197) * (1024))) + ((l 6198) * (2048))) + ((l 6199) * (4096))) + ((l 6200) * (8192))) + ((l 6201) * (16384))) - (((lp 0) * (l 4375)) * (16384))))
theorem ogc9_at : ogc9 = gc9 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 0) * (l 6056)) - (((((((((((((((((0) + ((l 6062) * (1))) + ((l 6063) * (2))) + ((l 6064) * (4))) + ((l 6065) * (8))) + ((l 6066) * (16))) + ((l 6067) * (32))) + ((l 6068) * (64))) + ((l 6069) * (128))) + ((l 6070) * (256))) + ((l 6071) * (512))) + ((l 6072) * (1024))) + ((l 6073) * (2048))) + ((l 6074) * (4096))) + ((l 6075) * (8192))) + ((l 6076) * (16384))) + ((l 6077) * (32768))))
theorem ogc10_at : ogc10 = gc10 := rfl
/-- identity-pinned gate `ogc11`: resolved by exact expression; `ogc11_at` records today's position. -/
def ogc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 0) * (l 6057)) - (((((((((((((((((0) + ((l 6078) * (1))) + ((l 6079) * (2))) + ((l 6080) * (4))) + ((l 6081) * (8))) + ((l 6082) * (16))) + ((l 6083) * (32))) + ((l 6084) * (64))) + ((l 6085) * (128))) + ((l 6086) * (256))) + ((l 6087) * (512))) + ((l 6088) * (1024))) + ((l 6089) * (2048))) + ((l 6090) * (4096))) + ((l 6091) * (8192))) + ((l 6092) * (16384))) + ((l 6093) * (32768))))
theorem ogc11_at : ogc11 = gc11 := rfl
/-- identity-pinned gate `ogc12`: resolved by exact expression; `ogc12_at` records today's position. -/
def ogc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 0) * (l 6058)) - (((((((((((((((((0) + ((l 6127) * (1))) + ((l 6128) * (2))) + ((l 6129) * (4))) + ((l 6130) * (8))) + ((l 6131) * (16))) + ((l 6132) * (32))) + ((l 6133) * (64))) + ((l 6134) * (128))) + ((l 6135) * (256))) + ((l 6136) * (512))) + ((l 6137) * (1024))) + ((l 6138) * (2048))) + ((l 6139) * (4096))) + ((l 6140) * (8192))) + ((l 6141) * (16384))) + ((l 6142) * (32768))))
theorem ogc12_at : ogc12 = gc12 := rfl
/-- identity-pinned gate `ogc13`: resolved by exact expression; `ogc13_at` records today's position. -/
def ogc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((lp 0) * (l 6059)) - (((((((((((((((((0) + ((l 6143) * (1))) + ((l 6144) * (2))) + ((l 6145) * (4))) + ((l 6146) * (8))) + ((l 6147) * (16))) + ((l 6148) * (32))) + ((l 6149) * (64))) + ((l 6150) * (128))) + ((l 6151) * (256))) + ((l 6152) * (512))) + ((l 6153) * (1024))) + ((l 6154) * (2048))) + ((l 6155) * (4096))) + ((l 6156) * (8192))) + ((l 6157) * (16384))) + ((l 6158) * (32768))))
theorem ogc13_at : ogc13 = gc13 := rfl
/-- identity-pinned gate `ogc14`: resolved by exact expression; `ogc14_at` records today's position. -/
def ogc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 6060))
theorem ogc14_at : ogc14 = gc14 := rfl
/-- identity-pinned gate `ogc15`: resolved by exact expression; `ogc15_at` records today's position. -/
def ogc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * (l 6061))
theorem ogc15_at : ogc15 = gc15 := rfl
/-- identity-pinned gate `ogc20`: resolved by exact expression; `ogc20_at` records today's position. -/
def ogc20 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6056) - (l 6056))))
theorem ogc20_at : ogc20 = gc20 := rfl
/-- identity-pinned gate `ogc21`: resolved by exact expression; `ogc21_at` records today's position. -/
def ogc21 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6057) - (l 6057))))
theorem ogc21_at : ogc21 = gc21 := rfl
/-- identity-pinned gate `ogc22`: resolved by exact expression; `ogc22_at` records today's position. -/
def ogc22 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6058) - (l 6058))))
theorem ogc22_at : ogc22 = gc22 := rfl
/-- identity-pinned gate `ogc23`: resolved by exact expression; `ogc23_at` records today's position. -/
def ogc23 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6059) - (l 6059))))
theorem ogc23_at : ogc23 = gc23 := rfl
/-- identity-pinned gate `ogc24`: resolved by exact expression; `ogc24_at` records today's position. -/
def ogc24 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6060) - (l 6060))))
theorem ogc24_at : ogc24 = gc24 := rfl
/-- identity-pinned gate `ogc25`: resolved by exact expression; `ogc25_at` records today's position. -/
def ogc25 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((1) - (lp 3)) * ((n 6061) - (l 6061))))
theorem ogc25_at : ogc25 = gc25 := rfl
/-- identity-pinned gate `ogc26`: resolved by exact expression; `ogc26_at` records today's position. -/
def ogc26 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 6060) - (l 6060)) - (l 6058))))
theorem ogc26_at : ogc26 = gc26 := rfl
/-- identity-pinned gate `ogc27`: resolved by exact expression; `ogc27_at` records today's position. -/
def ogc27 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((lp 3) * (((n 6061) - (l 6061)) - (l 6059))))
theorem ogc27_at : ogc27 = gc27 := rfl
-- 22 identity-pinned gates.
end Specie.Extracted.ReleaseFeeAccum
