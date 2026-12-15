import Specie.Machines.AuthorizationModP
import Specie.Machines.TxToState
import Mathlib.Tactic

/-!
Lifts the placement gates from modular arithmetic to the integers.

The 17 gates of `Specie.Machines.TxToState.placementGates` feed the slot-recording chain
(`Specie.Machines.Placement.recorded_slot`, `Specie.Machines.StateSeq.op_seg_slot`). They are
obtained from the mod-p premise `ModPremises.placement_gates` through the generated `LiftPlacement`.
The accumulator steps (gc10 / gc11 on FMID rows, gc15 / gc16 on SMLAST rows) lift under their
preprocessed selector, where `DRanges.gpr` bounds IDXLO / IDXHI and `DRanges.gb` makes BIT boolean;
their plain `Sat` form follows because the selector is a factor.
Consumed by `BlockComposition` (`placement_of_M`).
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.PlacementLift
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Machines.LiftCore

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- The mod-p premises imply every placement gate over the integers. -/
theorem placement_of_M (M : ModPremises t segs h E P) : SatAll t Specie.Machines.TxToState.placementGates := by
  intro g hg
  apply sat_placement M
  simp only [Specie.Machines.TxToState.placementGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Specie.Gen.LiftPlacement.gates, Specie.Gen.LiftPlacement.gates0]

end Specie.Machines.PlacementLift
