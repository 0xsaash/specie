-- AUTO-GENERATED from RegistryTransition24Air::eval (option-3 extractor) — DO NOT EDIT. Regenerate: EXTRACT_WRITE=1.
-- registry gates as Int polynomials the AIR asserts == 0. l/n=local/next main; lp/np=preprocessed; FIRST/LAST/TRANS=selectors.
set_option linter.unusedVariables false

namespace Specie.Extracted.Reg

abbrev Row := Nat → Int

def gc0 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (FIRST * ((l 1) - (l 0)))
def gc1 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (LAST * ((l 1) - (30)))
def gc2 (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) : Int := (TRANS * ((n 1) - ((l 1) + (n 0))))

/-- The registry fold-length counter reaching DEPTH `LAST·(CNT − 30)` (CNT=1, DEPTH=30): the transition folds the full tree depth, extracted from eval. -/
abbrev registryCntFull : Row → Row → Row → Row → Row → Int → Int → Int → Int := gc1
theorem registryCntFull_eq (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
  registryCntFull l n lp np pub_ FIRST LAST TRANS = (LAST * ((l 1) - (30))) := rfl

end Specie.Extracted.Reg
