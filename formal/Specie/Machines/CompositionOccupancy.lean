import Specie.Machines.TraceSemantics
import Specie.Machines.CanonicalLayout
import Specie.Machines.ExtractedOccupancyProof
import Specie.Machines.ExtractedPaddingTailProof
import Specie.Machines.ExtractedOpSelectorsProof
import Specie.Machines.ExtractedLastRowStxeProof
import Specie.Gen.AirColumnSymbols

/-!
Derives the payload-occupancy public input from a satisfied trace, on exact-fill and padded traces.
PI_PAYLOAD_LEN = sum over segment ends of STXE*vsize + 13 + (1 + has2)*56 + (sum of SREL)*152.
The last-row weld reads the accumulators on the trace's absolute last row. On an exact-fill trace
that row is the final segment's own contribution. On a padded trace both terms must vanish: STXE
by its last-row pin, SREL by the padding-tail chain (boundary pin, hold, op-selector partition).
Proved over the integers; the field lift is a separate module and the rest is `BlockPremises`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Composition

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout
open Specie.Extracted

def occupancyGates : List Gate := [Occupancy.ogc0, Occupancy.ogc3, Occupancy.ogc4, Occupancy.ogc8, Occupancy.ogc11, Occupancy.ogc12, Occupancy.ogc15]
def paddingTailGates : List Gate := [PaddingTail.ogc0, PaddingTail.ogc64, PaddingTail.ogc127, PaddingTail.ogc128]
/-- Selector facts the compositions consume: booleanity of the partition members and a release pin. -/
def opSelectorGates : List Gate := [OpSelectors.ogc2, OpSelectors.ogc3, OpSelectors.ogc8,
  OpSelectors.ogc10, OpSelectors.ogc11, OpSelectors.ogc14]
/-- The last-row lock-tx-end backstop of `block_tx24.rs` (`when_last_row * STXEW * SLKTX = 0`):
    a lock transaction may not end on the trace's last row, the exact-fill corner the padded
    `Terminal` discharge does not reach. Stated as the gate polynomial itself; the rebake's
    extractor run re-extracts this region and pins the extracted twin by exact expression, at
    which point this entry switches to the pinned alias. -/
def lastRowLockTxEnd : Gate := fun l n lp np pub_ FIRST LAST TRANS =>
  LAST * ((l c_STXEW) * (l c_SLKTX))
/-- The register twin of `lastRowLockTxEnd` (`when_last_row * STXEW * SRGTX = 0`), with the
    same rebake note. -/
def lastRowRegTxEnd : Gate := fun l n lp np pub_ FIRST LAST TRANS =>
  LAST * ((l c_STXEW) * (l c_SRGTX))
/-- Last-row STXE gates: the padded-tail pin and the exact-fill lock/register tx-end backstop. -/
def lastRowStxeGates : List Gate := [LastRowStxe.ogc14, lastRowLockTxEnd, lastRowRegTxEnd]

/-- A segment end's vbytes contribution: smlast * STXE * vsize. -/
def occStep (t : Trace) (i : Nat) : Int := t.pp i 3 * (t.main i c_STXEW * Occupancy.vsizeOf (t.main i))
def occSum (t : Trace) : Nat → Int
  | 0 => 0
  | k + 1 => occSum t k + occStep t k
/-- A segment end's release contribution: smlast * SREL. -/
def relStep (t : Trace) (i : Nat) : Int := t.pp i 3 * t.main i c_SRELW
def relSum (t : Trace) : Nat → Int
  | 0 => 0
  | k + 1 => relSum t k + relStep t k

/-- The accumulator columns are the running sums of the step contributions. -/
theorem accumulators_are_sums (t : Trace) (segs h : Nat) (L : Layout segs h t.pp) (hO : SatAll t occupancyGates) :
    ∀ k, k < t.T → t.main k c_VSACC = occSum t k ∧ t.main k c_BFN_COL_HI = relSum t k := by
  intro k
  induction k with
  | zero =>
    intro h0
    have f := Occupancy.extracted_occupancy_first (t.main 0) (t.main (nextRow t.T 0)) (t.pp 0) (t.pp (nextRow t.T 0)) t.pub_
      (first 0) (last t.T 0) (trans t.T 0) first_zero
      ((hO.get (g := Occupancy.ogc0) (by simp [occupancyGates])).row 0 h0)
      ((hO.get (g := Occupancy.ogc3) (by simp [occupancyGates])).row 0 h0)
    exact ⟨f.1, f.2⟩
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hpp := L.smlast k
    have g3 := (hO.get (g := Occupancy.ogc8) (by simp [occupancyGates])).interior k hk
    have g4 := (hO.get (g := Occupancy.ogc11) (by simp [occupancyGates])).interior k hk
    have g5 := (hO.get (g := Occupancy.ogc12) (by simp [occupancyGates])).interior k hk
    have g6 := (hO.get (g := Occupancy.ogc15) (by simp [occupancyGates])).interior k hk
    show t.main (k + 1) c_VSACC = occSum t k + occStep t k ∧ t.main (k + 1) c_BFN_COL_HI = relSum t k + relStep t k
    unfold occStep relStep
    split at hpp
    ·
      have a := Occupancy.extracted_occupancy_advance (t.main k) (t.main (k + 1)) (t.pp k) (t.pp (k + 1)) t.pub_ (first k) 0 1 rfl hpp g5 g6
      rw [hpp, Int.one_mul, Int.one_mul, a.1, a.2, ih'.1, ih'.2]
      exact ⟨rfl, rfl⟩
    ·
      have hd := Occupancy.extracted_occupancy_hold (t.main k) (t.main (k + 1)) (t.pp k) (t.pp (k + 1)) t.pub_ (first k) 0 1 rfl hpp g3 g4
      rw [hpp, Int.zero_mul, Int.zero_mul, Int.add_zero, Int.add_zero, hd.1, hd.2, ih'.1, ih'.2]
      exact ⟨rfl, rfl⟩

/-- Padding rows contribute nothing: the sums are constant from `real` on. -/
theorem sums_constant_on_padding (t : Trace) (segs h : Nat) (L : Layout segs h t.pp) :
    ∀ k, segs * h ≤ k → occSum t k = occSum t (segs * h) ∧ relSum t k = relSum t (segs * h) := by
  intro k
  induction k with
  | zero => intro h0; have : segs * h = 0 := by omega
            rw [this]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    rcases Nat.lt_or_ge k (segs * h) with hlt | hge
    · have : segs * h = k + 1 := by omega
      rw [this]; exact ⟨rfl, rfl⟩
    · have ih' := ih hge
      have hz : t.pp k 3 = 0 := L.smlast_padding k hge
      show occSum t k + occStep t k = _ ∧ relSum t k + relStep t k = _
      unfold occStep relStep
      rw [hz, Int.zero_mul, Int.zero_mul, Int.add_zero, Int.add_zero]
      exact ih'

/-- On a padded trace, ISACT is 0 on every padding row. -/
theorem isact_zero_on_padding (t : Trace) (segs h : Nat) (L : Layout segs h t.pp)
    (hpos : 0 < segs * h) (hpad : segs * h < t.T) (hP : SatAll t paddingTailGates) :
    ∀ j, segs * h ≤ j → j < t.T → t.main j c_ISACT = 0 := by
  intro j
  induction j with
  | zero => intro h0; omega
  | succ j ih =>
    intro hj hjT
    rcases Nat.lt_or_ge j (segs * h) with hlt | hge
    ·
      have hj' : j + 1 = segs * h := by omega
      have hsfin : t.pp j 8 = 1 := by rw [L.sfin]; split <;> omega
      exact PaddingTail.extracted_isact_boundary (t.main j) (t.main (j + 1)) (t.pp j) (t.pp (j + 1)) t.pub_ (first j) 0 1 rfl hsfin
        ((hP.get (g := PaddingTail.ogc127) (by simp [paddingTailGates])).interior j hjT)
    ·
      have hz : t.pp j 3 = 0 := L.smlast_padding j hge
      have hold := PaddingTail.extracted_isact_hold (t.main j) (t.main (j + 1)) (t.pp j) (t.pp (j + 1)) t.pub_ (first j) 0 1 rfl hz
        ((hP.get (g := PaddingTail.ogc64) (by simp [paddingTailGates])).interior j hjT)
      rw [hold]; exact ih hge (by omega)

/-- The payload-length public input equals the derived occupancy, on both trace shapes. -/
theorem occupancy_from_trace (t : Trace) (segs h : Nat) (L : Layout segs h t.pp)
    (hpos : 0 < segs * h) (hT : segs * h ≤ t.T)
    (hO : SatAll t occupancyGates) (hP : SatAll t paddingTailGates) (hS : SatAll t opSelectorGates) (hX : SatAll t lastRowStxeGates) :
    t.pub_ 158 = occSum t (segs * h) + 13 + (1 + t.pub_ 144) * 56 + relSum t (segs * h) * 152 := by
  have hT0 : 0 < t.T := by omega
  have hlast : t.T - 1 + 1 = t.T := by omega
  have hlt : t.T - 1 < t.T := by omega
  have w := Occupancy.extracted_occupancy_weld (t.main (t.T - 1)) (t.main (nextRow t.T (t.T - 1))) (t.pp (t.T - 1)) (t.pp (nextRow t.T (t.T - 1))) t.pub_
    (first (t.T - 1)) 1 0 rfl ((hO.get (g := Occupancy.ogc4) (by simp [occupancyGates])).lastRow (t.T - 1) hlast)
  have acc := accumulators_are_sums t segs h L hO (t.T - 1) hlt
  rcases Nat.lt_or_ge (segs * h) t.T with hpad | hfull
  ·
    have hz : t.pp (t.T - 1) 3 = 0 := L.smlast_padding (t.T - 1) (by omega)
    have stxe0 : t.main (t.T - 1) c_STXEW = 0 :=
      LastRowStxe.extracted_a54_padding_stxe_zero (t.main (t.T - 1)) (t.main (nextRow t.T (t.T - 1))) (t.pp (t.T - 1)) (t.pp (nextRow t.T (t.T - 1))) t.pub_
        (first (t.T - 1)) 1 0 rfl hz ((hX.get (g := LastRowStxe.ogc14) (by simp [lastRowStxeGates])).lastRow (t.T - 1) hlast)
    have ia0 : t.main (t.T - 1) c_ISACT = 0 := isact_zero_on_padding t segs h L hpos hpad hP (t.T - 1) (by omega) hlt
    have part := PaddingTail.extracted_partition (t.main (t.T - 1)) (t.main (nextRow t.T (t.T - 1))) (t.pp (t.T - 1)) (t.pp (nextRow t.T (t.T - 1))) t.pub_
      (first (t.T - 1)) (last t.T (t.T - 1)) (trans t.T (t.T - 1)) ((hP.get (g := PaddingTail.ogc0) (by simp [paddingTailGates])).row (t.T - 1) hlt)
    have sel := OpSelectors.extracted_inactive_row_no_release (t.main (t.T - 1)) (t.main (nextRow t.T (t.T - 1))) (t.pp (t.T - 1)) (t.pp (nextRow t.T (t.T - 1))) t.pub_
      (first (t.T - 1)) (last t.T (t.T - 1)) (trans t.T (t.T - 1)) part ia0
      ((hS.get (g := OpSelectors.ogc2) (by simp [opSelectorGates])).row (t.T - 1) hlt)
      ((hS.get (g := OpSelectors.ogc3) (by simp [opSelectorGates])).row (t.T - 1) hlt)
      ((hS.get (g := OpSelectors.ogc8) (by simp [opSelectorGates])).row (t.T - 1) hlt)
      ((hS.get (g := OpSelectors.ogc10) (by simp [opSelectorGates])).row (t.T - 1) hlt)
      ((hS.get (g := OpSelectors.ogc14) (by simp [opSelectorGates])).row (t.T - 1) hlt)
      ((hS.get (g := OpSelectors.ogc11) (by simp [opSelectorGates])).row (t.T - 1) hlt)
    have cst := sums_constant_on_padding t segs h L (t.T - 1) (by omega)
    rw [w, acc.1, acc.2, stxe0, sel.2, cst.1, cst.2]
    omega
  ·
    have heq : segs * h = t.T := by omega
    have hsm : t.pp (t.T - 1) 3 = 1 := by rw [← heq]; exact L.smlast_last_real hpos
    have step : occSum t t.T = occSum t (t.T - 1) + occStep t (t.T - 1) ∧ relSum t t.T = relSum t (t.T - 1) + relStep t (t.T - 1) := by
      rw [← hlast]; exact ⟨rfl, rfl⟩
    rw [heq, w, acc.1, acc.2, step.1, step.2]
    unfold occStep relStep
    rw [hsm, Int.one_mul, Int.one_mul]

end Specie.Composition
