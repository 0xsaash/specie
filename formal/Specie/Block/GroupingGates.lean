
import Specie.Block.Grouping

/-!
Grounds the grouping in the per-row AIR gates that `block_tx24.rs` emits.

`Specie.Block.Grouping` takes the pin `PinnedStxsw` (stxsw = derivedStxsw false ops) as a given
predicate. This module transcribes the row-local gate equations (PREVDEL carry, TXIDX counter,
the STXSW derivation pin and its grammar clauses) and proves by list induction that they force the
pin and fix the TXIDX column to the grouping function.
PREVDEL and TXIDX are constant within a segment and change only at the boundary, so collapsing a
segment to one entry that carries `prev` and the incoming count is exactly the semantics.
The coinbase segment is an insert, so STXSW_0 = 0 and the TXIDX_0 = 0 boundary is subsumed.
-/

set_option linter.unusedVariables false

namespace Specie.Block.Grouping

/-- A segment's witnessed grouping cells: its op, tx-start flag and running TXIDX value. -/
structure SegRow where
  op    : Op
  stxsw : Bool
  txcol : Nat

/-- STXSW as a field element in {0,1}. -/
def boolN (b : Bool) : Nat := if b then 1 else 0

/-- TXIDX column fixed by the counter gate, threaded from an incoming count. -/
def circTxidx : Nat → List SegRow → List Nat
  | _,   []        => []
  | cnt, s :: rest => (cnt + boolN s.stxsw) :: circTxidx (cnt + boolN s.stxsw) rest

/-- The row-local gates as a predicate threaded over segments with a PREVDEL and count carry. -/
def GatesOk : Bool → Nat → List SegRow → Prop
  | _,    _,   []        => True
  | prev, cnt, s :: rest =>
      s.stxsw = stxswDerived prev s.op
      ∧ s.txcol = cnt + boolN s.stxsw
      ∧ GatesOk (isDel s.op) s.txcol rest


/-- The derivation gate, threaded, forces the witnessed STXSW to the derived value. -/
theorem gates_imply_stxsw (prev : Bool) (cnt : Nat) (segs : List SegRow)
    (h : GatesOk prev cnt segs) :
    segs.map (·.stxsw) = derivedStxsw prev (segs.map (·.op)) := by
  induction segs generalizing prev cnt with
  | nil => rfl
  | cons s rest ih =>
      obtain ⟨hstx, htx, hrest⟩ := h
      simp only [List.map_cons, derivedStxsw]
      rw [hstx]
      exact congrArg _ (ih (isDel s.op) s.txcol hrest)

/-- The counter gates, threaded, force the TXIDX column to `circTxidx`. -/
theorem gates_imply_txcol (prev : Bool) (cnt : Nat) (segs : List SegRow)
    (h : GatesOk prev cnt segs) :
    segs.map (·.txcol) = circTxidx cnt segs := by
  induction segs generalizing prev cnt with
  | nil => rfl
  | cons s rest ih =>
      obtain ⟨hstx, htx, hrest⟩ := h
      simp only [List.map_cons, circTxidx]
      rw [htx]
      congr 1
      rw [← htx]
      exact ih (isDel s.op) s.txcol hrest

/-- The first TXIDX is zero when the first segment is an insert, as the coinbase is. -/
theorem coinbase_first_zero (s : SegRow) (rest : List SegRow)
    (hins : isDel s.op = false) (hstx : s.stxsw = stxswDerived false s.op) :
    (circTxidx 0 (s :: rest)).headD 0 = 0 := by
  simp only [circTxidx, List.headD, hstx, stxswDerived, hins]
  decide


/-- The gates alone give the grouping pin and fix the TXIDX column. -/
theorem gates_ground_grouping (segs : List SegRow) (h : GatesOk false 0 segs) :
    PinnedStxsw (segs.map (·.stxsw)) (segs.map (·.op))
    ∧ segs.map (·.txcol) = circTxidx 0 segs :=
  ⟨gates_imply_stxsw false 0 segs h, gates_imply_txcol false 0 segs h⟩


def grammarGatesOk : List SegRow → Bool
  | []        => true
  | s :: rest => (!s.stxsw || isDel s.op) && grammarGatesOk rest

/-- The grammar-only gates do not force the pin; the derivation gate is what carries it. -/
theorem m2_vacuity_control :
    ∃ segs : List SegRow,
      grammarGatesOk segs = true
      ∧ segs.map (·.stxsw) ≠ derivedStxsw false (segs.map (·.op)) := by
  refine ⟨[⟨Op.del, false, 0⟩], ?_, ?_⟩ <;> decide

end Specie.Block.Grouping
