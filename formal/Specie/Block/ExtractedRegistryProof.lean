/-
  Specie — extract-and-prove for the REGISTRY-TRANSITION AIR (nullifier / chain registry). `ExtractedRegistry
  .lean` is AUTO-GENERATED from `RegistryTransition24Air::eval`; `registryCntFull` is the fold-length counter
  reaching the tree depth. Cols: CNT=1, DEPTH=30 (both pulled from eval). NOTE the known open item
  `nullifier-registry-ordering-gap` is about low-leaf ORDERING in the in-circuit NonMem, a separate obligation;
  this weld is the fold-coverage counter (mutation-census K=4).
-/
import Specie.Gen.ExtractedRegistry
set_option linter.unusedVariables false
namespace Specie.Extracted.Reg

/-- **EXTRACTED REGISTRY fold-length = DEPTH.** `LAST = 1 ⇒ CNT = 30`: the registry transition folds the full
    tree depth (30) — the fold cannot short-circuit. Extracted from eval (DEPTH=30 is code-sourced). -/
theorem extracted_registry_cnt_full
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hlast : LAST = 1)
    (h : registryCntFull l n lp np pub_ FIRST LAST TRANS = 0) :
    l 1 = 30 := by
  rw [registryCntFull_eq] at h
  rw [hlast] at h
  omega

end Specie.Extracted.Reg
