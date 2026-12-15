import Specie.Machines.AuthorizationModP
import Specie.Machines.SigState
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Where an active delete row can sit in the constructed block trace.

`delRows` collects the rows with `dgate t r = main r 2956 * main r 2953`. The gate
`SDCM0 = sc0 * DEL` forces `sc0` on any such row, and `sc0` holds only at the first row of a
segment, so an active delete row is always a commit-row-0 (row `j * h`), never row `j * h + 1`.

The lemmas here prove that placement and its converse: a delete segment does carry an active
`dgate` at its row 0, and every element of `delRows` has that form. Theorems about selected delete
rows use these facts instead of assuming a row index.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 400000

namespace Specie.Block.DeleteRows

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Layout Specie.AuthModP Specie.Machines.SigState

variable {t : Trace} {P : Word → Word → Word} {E : Word → Specie.Machines.MsgLane.Lanes} {segs h : Nat}

/-- An active delete gate forces the row-0 selector `sc0` to be nonzero. -/
theorem dgate_sc0 (M : ModPremises t segs h E P) (r : Nat) (hrT : r < t.T) (hdg : dgate t r ≠ 0) :
    t.pp r 0 ≠ 0 := by
  have hg := (sat_op_selectors M Specie.Extracted.OpSelectors.ogc4 (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])).row r hrT
  simp only [Specie.Extracted.OpSelectors.ogc4] at hg
  intro hz
  apply hdg
  simp only [dgate]
  have h56 : t.main r c_DCM0 = 0 := by rw [hz] at hg; linarith
  rw [h56]; ring

/-- An active delete row is a segment's row 0: `r % h = 0` and `r < segs * h`. -/
theorem dgate_row0 (M : ModPremises t segs h E P) (r : Nat) (hrT : r < t.T) (hdg : dgate t r ≠ 0) :
    r % h = 0 ∧ r < segs * h := by
  have hne := dgate_sc0 M r hrT hdg
  have hsc := M.layout.sc0 r
  by_cases hc : r < segs * h ∧ r % h = 0
  · exact ⟨hc.2, hc.1⟩
  · rw [if_neg hc] at hsc; exact absurd hsc hne

/-- The delete gate is zero at row 1 of every segment. -/
theorem dgate_mid_zero (M : ModPremises t segs h E P) (j : Nat) (hjT : j * h + 1 < t.T) :
    dgate t (j * h + 1) = 0 := by
  have h2 := M.layout.two_le
  by_contra hne
  obtain ⟨hmod, _⟩ := dgate_row0 M (j * h + 1) hjT hne
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at hmod
  omega

/-- An active delete gate at a segment's row 0 puts that row in `delRows`. -/
theorem delRow_of_segment (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hdg : dgate t (j * h) ≠ 0) : (j * h) ∈ delRows t (t.T - 1) := by
  have h2 := M.layout.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  exact delRows_mem (j * h) hdg (t.T - 1) (by have := M.hpad; omega)

/-- A segment whose delete flag is set has an active delete gate at its row 0. -/
theorem dgate_of_del_segment (M : ModPremises t segs h E P)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hdel : t.main (j * h) c_DEL = 1) :
    dgate t (j * h) ≠ 0 := by
  have h2 := M.layout.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hrT : j * h < t.T := by have := M.hpad; omega
  have hsc0 : t.pp (j * h) 0 = 1 := by
    rw [M.layout.sc0, if_pos ⟨by omega, Nat.mul_mod_left j h⟩]
  have hg := (sat_op_selectors M Specie.Extracted.OpSelectors.ogc4
    (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])).row (j * h) hrT
  simp only [Specie.Extracted.OpSelectors.ogc4, hsc0, hdel] at hg
  have h56 : t.main (j * h) c_DCM0 = 1 := by linarith
  have hpart := Specie.Machines.Grammar.partition (parseSat M).partition (j * h) hrT
  have hins := (bools M).b 2955 (by decide) (j * h) hrT
  have hlk := (bools M).b 4374 (by decide) (j * h) hrT
  have hrg := (bools M).b 4376 (by decide) (j * h) hrT
  have hmat := (bools M).b 2969 (by decide) (j * h) hrT
  have hia := (bools M).b 2953 (by decide) (j * h) hrT
  have h53 : t.main (j * h) c_ISACT = 1 := by
    rcases hins with h|h <;> rcases hlk with h'|h' <;> rcases hrg with h''|h'' <;>
      rcases hmat with h3|h3 <;> rcases hia with h4|h4 <;> omega
  simp only [dgate, h56, h53]; norm_num

/-- Every element of `delRows` is the row 0 of some real segment. -/
theorem delRows_form (M : ModPremises t segs h E P) :
    ∀ q ∈ delRows t (t.T - 1), ∃ j, q = j * h ∧ (j + 1) * h ≤ segs * h := by
  intro q hq
  obtain ⟨hlt, hdg⟩ := delRows_elem (t.T - 1) q hq
  have h2 := M.layout.two_le
  have hqT : q < t.T := by have := M.hpad; omega
  obtain ⟨hmod, hreal⟩ := dgate_row0 M q hqT hdg
  refine ⟨q / h, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm, ?_⟩
  have hh : 0 < h := by omega
  have : q / h < segs := by
    by_contra hc
    have : segs * h ≤ q / h * h := Nat.mul_le_mul_right h (by omega)
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)] at this
    omega
  exact Nat.mul_le_mul_right h (by omega)

/-- `msgAt` reads column 1520 at the given row (definitional). -/
theorem msgAt_def (q : Nat) : msgAt t q = word t q 1520 := rfl

end Specie.Block.DeleteRows
