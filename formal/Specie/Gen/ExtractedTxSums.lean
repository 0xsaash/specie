-- AUTO-GENERATED from BlockAir::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- tx_sums gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.TxSums

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((l 2963) * (l 4378)) * ((l 4828) - (1)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((l 2963) * (l 4380)) * ((l 4828) - (1)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 4827) - (((l 4827) + ((np 0) * (n 2954))) - (((np 0) * (n 2962)) * (l 4827)))))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 4828) - (((l 4828) * ((1) - ((np 0) * (n 2962)))) + ((np 0) * ((((n 2955) - (np 6)) - (n 4608)) - (n 4375))))))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 527) - ((l 527) + (((np 0) * (n 2954)) * (n 0)))))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 528) - ((l 528) + (((np 0) * (n 2954)) * (n 1)))))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 529) - ((l 529) + (((np 0) * (((((n 2955) - (np 6)) - (n 4608)) + (n 4374)) - (n 4375))) * (n 0)))))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 530) - ((l 530) + (((np 0) * (((((n 2955) - (np 6)) - (n 4608)) + (n 4374)) - (n 4375))) * (n 1)))))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 538) - (((l 538) + (((np 0) * (n 2954)) * (n 0))) - (((np 0) * (n 2962)) * (l 538)))))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 539) - (((l 539) + (((np 0) * (n 2954)) * (n 1))) - (((np 0) * (n 2962)) * (l 539)))))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 540) - (((l 540) * ((1) - ((np 0) * (n 2962)))) + (((np 0) * ((((n 2955) - (np 6)) - (n 4608)) - (n 4375))) * (n 0)))))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 541) - (((l 541) * ((1) - ((np 0) * (n 2962)))) + (((np 0) * ((((n 2955) - (np 6)) - (n 4608)) - (n 4375))) * (n 1)))))
def gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((l 4827) - (l 5423)))
def gc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 2963) * ((l 4828) - (l 5424)))
def gc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 4827) - (l 2954)))
def gc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 4828) - ((((l 2955) - (lp 6)) - (l 4608)) - (l 4375))))
def gc16 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 527) - ((l 2954) * (l 0))))
def gc17 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 528) - ((l 2954) * (l 1))))
def gc18 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 529) - ((((((l 2955) - (lp 6)) - (l 4608)) + (l 4374)) - (l 4375)) * (l 0))))
def gc19 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 530) - ((((((l 2955) - (lp 6)) - (l 4608)) + (l 4374)) - (l 4375)) * (l 1))))
def gc20 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 538) - ((l 2954) * (l 0))))
def gc21 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 539) - ((l 2954) * (l 1))))
def gc22 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 540) - (((((l 2955) - (lp 6)) - (l 4608)) - (l 4375)) * (l 0))))
def gc23 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 541) - (((((l 2955) - (lp 6)) - (l 4608)) - (l 4375)) * (l 1))))
def gc24 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * ((l 527) - (pub_ 38)))
def gc25 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * ((l 528) - (pub_ 39)))
def gc26 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * ((l 529) - (pub_ 40)))
def gc27 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * ((l 530) - (pub_ 41)))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/block_tx24_tx_sums_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((l 2963) * (l 4378)) * ((l 4828) - (1)))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (((l 2963) * (l 4380)) * ((l 4828) - (1)))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 4827) - (((l 4827) + ((np 0) * (n 2954))) - (((np 0) * (n 2962)) * (l 4827)))))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 4828) - (((l 4828) * ((1) - ((np 0) * (n 2962)))) + ((np 0) * ((((n 2955) - (np 6)) - (n 4608)) - (n 4375))))))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 527) - ((l 527) + (((np 0) * (n 2954)) * (n 0)))))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 528) - ((l 528) + (((np 0) * (n 2954)) * (n 1)))))
theorem ogc5_at : ogc5 = gc5 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 529) - ((l 529) + (((np 0) * (((((n 2955) - (np 6)) - (n 4608)) + (n 4374)) - (n 4375))) * (n 0)))))
theorem ogc6_at : ogc6 = gc6 := rfl
/-- identity-pinned gate `ogc7`: resolved by exact expression; `ogc7_at` records today's position. -/
def ogc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 530) - ((l 530) + (((np 0) * (((((n 2955) - (np 6)) - (n 4608)) + (n 4374)) - (n 4375))) * (n 1)))))
theorem ogc7_at : ogc7 = gc7 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 538) - (((l 538) + (((np 0) * (n 2954)) * (n 0))) - (((np 0) * (n 2962)) * (l 538)))))
theorem ogc8_at : ogc8 = gc8 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 539) - (((l 539) + (((np 0) * (n 2954)) * (n 1))) - (((np 0) * (n 2962)) * (l 539)))))
theorem ogc9_at : ogc9 = gc9 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 540) - (((l 540) * ((1) - ((np 0) * (n 2962)))) + (((np 0) * ((((n 2955) - (np 6)) - (n 4608)) - (n 4375))) * (n 0)))))
theorem ogc10_at : ogc10 = gc10 := rfl
/-- identity-pinned gate `ogc11`: resolved by exact expression; `ogc11_at` records today's position. -/
def ogc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 541) - (((l 541) * ((1) - ((np 0) * (n 2962)))) + (((np 0) * ((((n 2955) - (np 6)) - (n 4608)) - (n 4375))) * (n 1)))))
theorem ogc11_at : ogc11 = gc11 := rfl
/-- identity-pinned gate `ogc14`: resolved by exact expression; `ogc14_at` records today's position. -/
def ogc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 4827) - (l 2954)))
theorem ogc14_at : ogc14 = gc14 := rfl
/-- identity-pinned gate `ogc15`: resolved by exact expression; `ogc15_at` records today's position. -/
def ogc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 4828) - ((((l 2955) - (lp 6)) - (l 4608)) - (l 4375))))
theorem ogc15_at : ogc15 = gc15 := rfl
/-- identity-pinned gate `ogc16`: resolved by exact expression; `ogc16_at` records today's position. -/
def ogc16 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 527) - ((l 2954) * (l 0))))
theorem ogc16_at : ogc16 = gc16 := rfl
/-- identity-pinned gate `ogc17`: resolved by exact expression; `ogc17_at` records today's position. -/
def ogc17 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 528) - ((l 2954) * (l 1))))
theorem ogc17_at : ogc17 = gc17 := rfl
/-- identity-pinned gate `ogc18`: resolved by exact expression; `ogc18_at` records today's position. -/
def ogc18 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 529) - ((((((l 2955) - (lp 6)) - (l 4608)) + (l 4374)) - (l 4375)) * (l 0))))
theorem ogc18_at : ogc18 = gc18 := rfl
/-- identity-pinned gate `ogc19`: resolved by exact expression; `ogc19_at` records today's position. -/
def ogc19 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 530) - ((((((l 2955) - (lp 6)) - (l 4608)) + (l 4374)) - (l 4375)) * (l 1))))
theorem ogc19_at : ogc19 = gc19 := rfl
/-- identity-pinned gate `ogc20`: resolved by exact expression; `ogc20_at` records today's position. -/
def ogc20 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 538) - ((l 2954) * (l 0))))
theorem ogc20_at : ogc20 = gc20 := rfl
/-- identity-pinned gate `ogc21`: resolved by exact expression; `ogc21_at` records today's position. -/
def ogc21 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 539) - ((l 2954) * (l 1))))
theorem ogc21_at : ogc21 = gc21 := rfl
/-- identity-pinned gate `ogc22`: resolved by exact expression; `ogc22_at` records today's position. -/
def ogc22 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 540) - (((((l 2955) - (lp 6)) - (l 4608)) - (l 4375)) * (l 0))))
theorem ogc22_at : ogc22 = gc22 := rfl
/-- identity-pinned gate `ogc23`: resolved by exact expression; `ogc23_at` records today's position. -/
def ogc23 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 7) * ((l 541) - (((((l 2955) - (lp 6)) - (l 4608)) - (l 4375)) * (l 1))))
theorem ogc23_at : ogc23 = gc23 := rfl
/-- identity-pinned gate `ogc24`: resolved by exact expression; `ogc24_at` records today's position. -/
def ogc24 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * ((l 527) - (pub_ 38)))
theorem ogc24_at : ogc24 = gc24 := rfl
/-- identity-pinned gate `ogc25`: resolved by exact expression; `ogc25_at` records today's position. -/
def ogc25 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * ((l 528) - (pub_ 39)))
theorem ogc25_at : ogc25 = gc25 := rfl
/-- identity-pinned gate `ogc26`: resolved by exact expression; `ogc26_at` records today's position. -/
def ogc26 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * ((l 529) - (pub_ 40)))
theorem ogc26_at : ogc26 = gc26 := rfl
/-- identity-pinned gate `ogc27`: resolved by exact expression; `ogc27_at` records today's position. -/
def ogc27 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 8) * ((l 530) - (pub_ 41)))
theorem ogc27_at : ogc27 = gc27 := rfl
-- 26 identity-pinned gates.
end Specie.Extracted.TxSums
