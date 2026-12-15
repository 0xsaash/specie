/-!
Trace semantics: one definition of "the AIR is satisfied on a trace" for the extracted gates.
The extract theorems' per-row hypotheses (selector values and `gate = 0` at a row) are derived
from it instead of being assumed theorem by theorem. plonky3 evaluates every constraint on every
row r < T with `next` = row (r + 1) mod T and selectors FIRST = [r = 0], LAST = [r = T - 1],
TRANS = [r < T - 1]; `Sat t g` says exactly that, over the integers.
It does not say that a verified STARK implies `Sat` (FRI and Merkle soundness, a stated premise in
`Specie.Machines.BlockPremises.Crypto`), nor that the preprocessed rows are the canonical layout.
-/
set_option linter.unusedVariables false

namespace Specie.Trace

abbrev Row := Nat → Int
/-- An extracted gate: the polynomial the AIR asserts equal to zero, from rows and selectors. -/
abbrev Gate := Row → Row → Row → Row → Row → Int → Int → Int → Int

/-- A trace of height T: main rows, preprocessed rows and public inputs. -/
structure Trace where
  T : Nat
  main : Nat → Row
  pp : Nat → Row
  pub_ : Row

def first (r : Nat) : Int := if r = 0 then 1 else 0
def last (T r : Nat) : Int := if r + 1 = T then 1 else 0
def trans (T r : Nat) : Int := if r + 1 < T then 1 else 0
/-- plonky3's cyclic next row. -/
def nextRow (T r : Nat) : Nat := (r + 1) % T

/-- The gate vanishes on every row of the trace, with plonky3's row selectors and cyclic next. -/
def Sat (t : Trace) (g : Gate) : Prop :=
  ∀ r, r < t.T →
    g (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r) = 0

/-- Every gate of a region vanishes. -/
def SatAll (t : Trace) (gs : List Gate) : Prop := ∀ g, g ∈ gs → Sat t g

/-- The gate vanishes on every row where the preprocessed selector column c is 1. -/
def SatOn (t : Trace) (g : Gate) (c : Nat) : Prop :=
  ∀ r, r < t.T → t.pp r c = 1 →
    g (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r) = 0
def SatAllOn (t : Trace) (gs : List Gate) (c : Nat) : Prop := ∀ g, g ∈ gs → SatOn t g c

theorem SatAll.on {t : Trace} {gs : List Gate} (h : SatAll t gs) (c : Nat) : SatAllOn t gs c :=
  fun g hg r hr _ => h g hg r hr

theorem first_zero : first 0 = 1 := by unfold first; split <;> omega
theorem first_succ (r : Nat) : first (r + 1) = 0 := by unfold first; split <;> omega
theorem last_of_eq {T r : Nat} (h : r + 1 = T) : last T r = 1 := by unfold last; split <;> omega
theorem last_of_lt {T r : Nat} (h : r + 1 < T) : last T r = 0 := by unfold last; split <;> omega
theorem trans_of_lt {T r : Nat} (h : r + 1 < T) : trans T r = 1 := by unfold trans; split <;> omega
theorem trans_of_eq {T r : Nat} (h : r + 1 = T) : trans T r = 0 := by unfold trans; split <;> omega
theorem first_01 (r : Nat) : first r = 0 ∨ first r = 1 := by unfold first; split <;> simp
theorem last_01 (T r : Nat) : last T r = 0 ∨ last T r = 1 := by unfold last; split <;> simp
theorem trans_01 (T r : Nat) : trans T r = 0 ∨ trans T r = 1 := by unfold trans; split <;> simp
theorem nextRow_of_lt {T r : Nat} (h : r + 1 < T) : nextRow T r = r + 1 := by
  unfold nextRow; exact Nat.mod_eq_of_lt h

/-- The instance of a satisfied gate on an interior row: next = r + 1, LAST = 0, TRANS = 1. -/
theorem Sat.interior {t : Trace} {g : Gate} (hg : Sat t g) (r : Nat) (hr : r + 1 < t.T) :
    g (t.main r) (t.main (r + 1)) (t.pp r) (t.pp (r + 1)) t.pub_ (first r) 0 1 = 0 := by
  have h := hg r (by omega)
  rw [nextRow_of_lt hr, last_of_lt hr, trans_of_lt hr] at h
  exact h

/-- The instance on the last row: LAST = 1, TRANS = 0, with next wrapping to row 0. -/
theorem Sat.lastRow {t : Trace} {g : Gate} (hg : Sat t g) (r : Nat) (hr : r + 1 = t.T) :
    g (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_ (first r) 1 0 = 0 := by
  have h := hg r (by omega)
  rw [last_of_eq hr, trans_of_eq hr] at h
  exact h

/-- The instance on any row, with the row selectors left symbolic. -/
theorem Sat.row {t : Trace} {g : Gate} (hg : Sat t g) (r : Nat) (hr : r < t.T) :
    g (t.main r) (t.main (nextRow t.T r)) (t.pp r) (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r) = 0 :=
  hg r hr

theorem SatAll.get {t : Trace} {gs : List Gate} (h : SatAll t gs) {g : Gate} (hg : g ∈ gs) : Sat t g := h g hg

end Specie.Trace
