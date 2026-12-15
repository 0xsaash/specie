import Specie.Machines.EnvOf
import Specie.Machines.DefBridge
import Specie.Machines.ConstructProbe

/-!
Discharges the `WrapQuiet` obligation for the constructed trace layout.

`WrapQuiet` (in `DefBridge`) asks that the authentication link selector (column 59) and the
seam-load selector (column 61) are zero on the last row. Those gates read the next row, and at
the cyclic last row the next row wraps to row 0, so the gates must vanish there.
For `LayoutJoint.ppAll` they do: both columns require `r < n * 256`, or a group offset that the
last row of a 256-row group never has. This is a condition on the row count only, not on the
free assignment of the trace.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace Specie.Machines.WrapOf

open Specie.Trace Specie.Machines.ConstructProbe

/-- The link selector (column 59) is zero on any row past the signature span. -/
theorem link_off (segs h n r : Nat) (hr : n * 256 ≤ r) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 59 = 0 := by
  rw [Specie.Machines.EnvOf.pp_59]
  split_ifs with hc
  · omega
  · rfl

/-- The link selector is zero on the last row of a 256-row group. -/
theorem link_off_group_end (segs h n r : Nat) (hr : r % 256 = 255) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 59 = 0 := by
  rw [Specie.Machines.EnvOf.pp_59]
  split_ifs with hc
  · omega
  · rfl

/-- The seam-load selector (column 61) is zero on any row past the signature span. -/
theorem seam_off (segs h n r : Nat) (hr : n * 256 ≤ r) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 61 = 0 := by
  rw [Specie.Machines.EnvOf.pp_61]
  split_ifs with hc
  · omega
  · rfl

/-- The seam-load selector is zero on the last row of a 256-row group. -/
theorem seam_off_group_end (segs h n r : Nat) (hr : r % 256 = 255) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 61 = 0 := by
  rw [Specie.Machines.EnvOf.pp_61]
  split_ifs with hc
  · omega
  · rfl

/-- The last row is past the signature span or ends a 256-row group. -/
def LinkClear (T n : Nat) : Prop := n * 256 ≤ T - 1 ∨ (T - 1) % 256 = 255

/-- A trace whose height is a positive multiple of 256 satisfies `LinkClear`. -/
theorem linkClear_of_group_height (C n : Nat) (hC : 0 < C) : LinkClear (256 * C) n := by
  right; omega

/-- `WrapQuiet` holds for the constructed trace whenever `LinkClear` holds. -/
theorem wrapQuiet_traceOfFree (segs h n T : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row)
    (pub : Specie.Machines.ColBuilder.Row) (hT : LinkClear T n) :
    Specie.Machines.DefBridge.WrapQuiet
      (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub) := by
  rcases hT with hT | hT
  · constructor <;> first | exact link_off segs h n (T - 1) hT | exact seam_off segs h n (T - 1) hT
  · constructor <;> first | exact link_off_group_end segs h n (T - 1) hT | exact seam_off_group_end segs h n (T - 1) hT

end Specie.Machines.WrapOf
