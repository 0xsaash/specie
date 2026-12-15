-- AUTO-GENERATED from Ring24Air::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- ring_maturity gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.Ring

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 10) - (pub_ 9)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 11) - (pub_ 10)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 12) - (pub_ 11)))
def gc3 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 1) - (pub_ 0)))
def gc4 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 2) - (pub_ 1)))
def gc5 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 3) - (pub_ 2)))
def gc6 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 4) - (pub_ 3)))
def gc7 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 5) - (pub_ 4)))
def gc8 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 6) - (pub_ 5)))
def gc9 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 7) - (pub_ 6)))
def gc10 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 8) - (pub_ 7)))
def gc11 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 9) - (pub_ 8)))
def gc12 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 10) - (l 285))))
def gc13 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 11) - (l 286))))
def gc14 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 12) - (l 287))))
def gc15 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 1) - (l 276))))
def gc16 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 2) - (l 277))))
def gc17 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 3) - (l 278))))
def gc18 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 4) - (l 279))))
def gc19 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 5) - (l 280))))
def gc20 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 6) - (l 281))))
def gc21 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 7) - (l 282))))
def gc22 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 8) - (l 283))))
def gc23 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * (((lp 0) * ((1) - (lp 1))) * ((n 9) - (l 284))))
def gc24 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 37) - ((((1) - (l 0)) * (l 1)) + ((l 0) * (l 25)))))
def gc25 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 38) - ((((1) - (l 0)) * (l 2)) + ((l 0) * (l 26)))))
def gc26 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 39) - ((((1) - (l 0)) * (l 3)) + ((l 0) * (l 27)))))
def gc27 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 40) - ((((1) - (l 0)) * (l 4)) + ((l 0) * (l 28)))))
def gc28 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 41) - ((((1) - (l 0)) * (l 5)) + ((l 0) * (l 29)))))
def gc29 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 42) - ((((1) - (l 0)) * (l 6)) + ((l 0) * (l 30)))))
def gc30 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 43) - ((((1) - (l 0)) * (l 7)) + ((l 0) * (l 31)))))
def gc31 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 44) - ((((1) - (l 0)) * (l 8)) + ((l 0) * (l 32)))))
def gc32 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 45) - ((((1) - (l 0)) * (l 9)) + ((l 0) * (l 33)))))
def gc33 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 46) - ((((1) - (l 0)) * (l 10)) + ((l 0) * (l 34)))))
def gc34 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 47) - ((((1) - (l 0)) * (l 11)) + ((l 0) * (l 35)))))
def gc35 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 48) - ((((1) - (l 0)) * (l 12)) + ((l 0) * (l 36)))))
def gc36 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 49) - ((((1) - (l 0)) * (l 25)) + ((l 0) * (l 1)))))
def gc37 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 50) - ((((1) - (l 0)) * (l 26)) + ((l 0) * (l 2)))))
def gc38 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 51) - ((((1) - (l 0)) * (l 27)) + ((l 0) * (l 3)))))
def gc39 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 52) - ((((1) - (l 0)) * (l 28)) + ((l 0) * (l 4)))))
def gc40 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 53) - ((((1) - (l 0)) * (l 29)) + ((l 0) * (l 5)))))
def gc41 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 54) - ((((1) - (l 0)) * (l 30)) + ((l 0) * (l 6)))))
def gc42 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 55) - ((((1) - (l 0)) * (l 31)) + ((l 0) * (l 7)))))
def gc43 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 56) - ((((1) - (l 0)) * (l 32)) + ((l 0) * (l 8)))))
def gc44 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 57) - ((((1) - (l 0)) * (l 33)) + ((l 0) * (l 9)))))
def gc45 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 58) - ((((1) - (l 0)) * (l 34)) + ((l 0) * (l 10)))))
def gc46 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 59) - ((((1) - (l 0)) * (l 35)) + ((l 0) * (l 11)))))
def gc47 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := ((lp 0) * ((l 60) - ((((1) - (l 0)) * (l 36)) + ((l 0) * (l 12)))))

/-- The ring fold-seed weld `FIRST·(ONODE[0] − leaf_old[0])` (ONODE=1, leaf_old = public input 0): the old-fold running node starts at the matured-coinbase leaf, extracted from eval. -/
abbrev ringSeedsLeafOld : Row → Row → Row → Row → Row → Int → Int → Int → Int := gc3
theorem ringSeedsLeafOld_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  ringSeedsLeafOld l n lp np pub_ FIRST LAST TRANS = (FIRST * ((l 1) - (pub_ 0))) := rfl

end Specie.Extracted.Ring
