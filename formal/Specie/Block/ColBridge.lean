import Specie.Machines.ColBuilder
import Specie.Block.GroupingComplete
import Mathlib.Tactic

/-!
Checks the generated column builder against the hand-written grouping proof. `GroupingComplete`
builds the grouping region's twenty-one owned columns by hand and proves its gates vanish on
them. `ColBuilder` derives the same columns mechanically from the extracted gate bodies. Each
theorem here shows one generated column equals its hand-written counterpart, so a disagreement
between the generator and the hand proof breaks the build. The only hypothesis is
`PrevdelDerived`: the hand proof takes `PREVDEL` as free witness, while the generator derives it
from the segment-end gates. The other derived columns are not reached by any of the twenty-one
definitions, so they need no hypothesis.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.ColBridge

open Specie.Trace

variable {free pp : Nat → Row} {pub : Row}

/-- The witness carries the value the generator derives for `PREVDEL`. -/
def PrevdelDerived (free pp : Nat → Row) (pub : Row) : Prop :=
  ∀ r, free r 2960 = Specie.Machines.ColBuilder.c2960 free pp pub r


/-- The generated `STXSW` (derived tx-start) equals the hand-built column. -/
theorem stxsw_eq (h : PrevdelDerived free pp pub) (r : Nat) :
    Specie.Machines.ColBuilder.c2962 free pp pub r = Specie.Block.GroupingComplete.stxswOf free r := by
  simp only [Specie.Machines.ColBuilder.c2962, Specie.Block.GroupingComplete.stxswOf, h r]

/-- The generated `TXIDX` counter equals the hand-built one. -/
theorem txidx_eq (h : PrevdelDerived free pp pub) (r : Nat) :
    Specie.Machines.ColBuilder.c4373 free pp pub r = Specie.Block.GroupingComplete.txidxOf free pp r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [Specie.Machines.ColBuilder.c4373, Specie.Block.GroupingComplete.txidxOf, ih,
        stxsw_eq h (r + 1)]
      ring

/-- The generated `SDIGRST` (commit-row-1 weld) equals the hand-built column. -/
theorem sdigrst_eq (h : PrevdelDerived free pp pub) (r : Nat) :
    Specie.Machines.ColBuilder.c3444 free pp pub r = Specie.Block.GroupingComplete.mainOf free pp r 3444 := by
  simp [Specie.Machines.ColBuilder.c3444, Specie.Block.GroupingComplete.mainOf, stxsw_eq h r]

/-- The generated `FEEG` per-tx delete count equals the hand-built column. -/
theorem feeg_eq (h : PrevdelDerived free pp pub) (r : Nat) :
    Specie.Machines.ColBuilder.c4827 free pp pub r = Specie.Block.GroupingComplete.feegOf free pp r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [Specie.Machines.ColBuilder.c4827, Specie.Block.GroupingComplete.feegOf, ih,
        stxsw_eq h (r + 1)]

/-- The generated `NOUT` per-tx output count equals the hand-built column. -/
theorem nout_eq (h : PrevdelDerived free pp pub) (r : Nat) :
    Specie.Machines.ColBuilder.c4828 free pp pub r = Specie.Block.GroupingComplete.noutOf free pp r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [Specie.Machines.ColBuilder.c4828, Specie.Block.GroupingComplete.noutOf, ih,
        stxsw_eq h (r + 1)]

/-- The generated delete-side input-amount accumulator equals the hand-built one. -/
theorem iamtDel0_eq (h : PrevdelDerived free pp pub) (r : Nat) :
    Specie.Machines.ColBuilder.c538 free pp pub r = Specie.Block.GroupingComplete.iamtDelOf free pp 0 r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [Specie.Machines.ColBuilder.c538, Specie.Block.GroupingComplete.iamtDelOf, ih,
        stxsw_eq h (r + 1)]

/-- The generated insert-side input-amount accumulator equals the hand-built one. -/
theorem iamtIns0_eq (h : PrevdelDerived free pp pub) (r : Nat) :
    Specie.Machines.ColBuilder.c540 free pp pub r = Specie.Block.GroupingComplete.iamtInsOf free pp 0 r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [Specie.Machines.ColBuilder.c540, Specie.Block.GroupingComplete.iamtInsOf, ih,
        stxsw_eq h (r + 1)]

-- The generator must load AND hold; a hold-only lane stays at its zero seed and satisfies the gates
-- vacuously, which is the degenerate this equality rules out.
/-- A generated `TXMSG` lane loads from its `MSG` source at a tx start and holds otherwise. -/
theorem latch0_eq (h : PrevdelDerived free pp pub) (r : Nat) :
    Specie.Machines.ColBuilder.c3948 free pp pub r = Specie.Block.GroupingComplete.latchOf free pp 1520 r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [Specie.Machines.ColBuilder.c3948, Specie.Block.GroupingComplete.latchOf,
        Specie.Block.GroupingComplete.loadOf, ih, stxsw_eq h (r+1)]

/-- The second `TXMSG` lane has the same load-and-hold shape as the first. -/
theorem latch1_eq (h : PrevdelDerived free pp pub) (r : Nat) :
    Specie.Machines.ColBuilder.c3949 free pp pub r = Specie.Block.GroupingComplete.latchOf free pp 1521 r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [Specie.Machines.ColBuilder.c3949, Specie.Block.GroupingComplete.latchOf,
        Specie.Block.GroupingComplete.loadOf, ih, stxsw_eq h (r+1)]

end Specie.Block.ColBridge
