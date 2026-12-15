-- AUTO-GENERATED from ChainIdFold24Air::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- chain_id_fold gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.ChainId

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1051) - (pub_ 60))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1052) - (pub_ 61))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1053) - (pub_ 62))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1054) - (pub_ 63))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1055) - (pub_ 64))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1056) - (pub_ 65))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1057) - (pub_ 66))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1058) - (pub_ 67))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1059) - (pub_ 68))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1060) - (pub_ 69))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1061) - (pub_ 70))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1062) - (pub_ 71))


-- ── STABLE GATE IDENTITIES ── resolved by EXACT EXPRESSION against this region's extracted
-- gates, from the golden named below. Consumers depend on THESE names, never on a `gcN`
-- position: one inserted constraint renumbers every later gate, and a consumer naming the old
-- index then states something about a DIFFERENT constraint. Use `<alias>_eq` to unfold.
-- golden: formal/extracted/chain_id_fold24_gate_identities.tsv
/-- identity-pinned gate `ogc0`: resolved by exact expression; `ogc0_at` records today's position. -/
def ogc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1051) - (pub_ 60))
theorem ogc0_at : ogc0 = gc0 := rfl
/-- identity-pinned gate `ogc1`: resolved by exact expression; `ogc1_at` records today's position. -/
def ogc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1052) - (pub_ 61))
theorem ogc1_at : ogc1 = gc1 := rfl
/-- identity-pinned gate `ogc2`: resolved by exact expression; `ogc2_at` records today's position. -/
def ogc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1053) - (pub_ 62))
theorem ogc2_at : ogc2 = gc2 := rfl
/-- identity-pinned gate `ogc3`: resolved by exact expression; `ogc3_at` records today's position. -/
def ogc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1054) - (pub_ 63))
theorem ogc3_at : ogc3 = gc3 := rfl
/-- identity-pinned gate `ogc4`: resolved by exact expression; `ogc4_at` records today's position. -/
def ogc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1055) - (pub_ 64))
theorem ogc4_at : ogc4 = gc4 := rfl
/-- identity-pinned gate `ogc5`: resolved by exact expression; `ogc5_at` records today's position. -/
def ogc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1056) - (pub_ 65))
theorem ogc5_at : ogc5 = gc5 := rfl
/-- identity-pinned gate `ogc6`: resolved by exact expression; `ogc6_at` records today's position. -/
def ogc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1057) - (pub_ 66))
theorem ogc6_at : ogc6 = gc6 := rfl
/-- identity-pinned gate `ogc7`: resolved by exact expression; `ogc7_at` records today's position. -/
def ogc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1058) - (pub_ 67))
theorem ogc7_at : ogc7 = gc7 := rfl
/-- identity-pinned gate `ogc8`: resolved by exact expression; `ogc8_at` records today's position. -/
def ogc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1059) - (pub_ 68))
theorem ogc8_at : ogc8 = gc8 := rfl
/-- identity-pinned gate `ogc9`: resolved by exact expression; `ogc9_at` records today's position. -/
def ogc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1060) - (pub_ 69))
theorem ogc9_at : ogc9 = gc9 := rfl
/-- identity-pinned gate `ogc10`: resolved by exact expression; `ogc10_at` records today's position. -/
def ogc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1061) - (pub_ 70))
theorem ogc10_at : ogc10 = gc10 := rfl
/-- identity-pinned gate `ogc11`: resolved by exact expression; `ogc11_at` records today's position. -/
def ogc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((l 1062) - (pub_ 71))
theorem ogc11_at : ogc11 = gc11 := rfl
-- 12 identity-pinned gates.
/-- The chain_id OUTPUT weld `acc_final[0] − chain_id[0]` (out col 1051 = (NW−1)·PB2+pend_out(0); chain_id = PI 60): chain_id is FORCED to equal the computed fold output, not a free PI — a chain cannot expose chain_id ≠ fold(its 5 params). Extracted from eval. -/
abbrev foldOutputIsChainId : Row → Row → Row → Row → Row → Int → Int → Int → Int := ogc0
theorem foldOutputIsChainId_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  foldOutputIsChainId l n lp np pub_ FIRST LAST TRANS = ((l 1051) - (pub_ 60)) := rfl

end Specie.Extracted.ChainId
