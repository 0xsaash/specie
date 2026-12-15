import Specie.Machines.AuthorizationModP
import Specie.Machines.RprevRail
import Specie.Machines.TxToState
import Mathlib.Tactic

/-!
Lifts the rail-region and tx-index gate sets from the mod-p premises to integer satisfaction.

`rp_of_M` derives `RprevRail.RpSat` (the R_prev rail region: the advance, seed, lo and hi gates
of the Merkle rails, the lo/hi mux gates under the fold selector, and the op-structure welds).
`txidx_of_M` derives satisfaction of `TxToState.txidxGates` (the tx index counter: seed, hold,
step). Both come from `ModPremises` through the generated lifts; the counter step relies on
the derived range bound on the tx index. Consumed by `BlockComposition`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.RailsLift
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Machines.LiftCore

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- The R_prev rail region holds over the integers, given the mod-p premises. -/
theorem rp_of_M (M : ModPremises t segs h E P) : Specie.Machines.RprevRail.RpSat t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_merkle_rails M _ (by simp [Specie.Gen.LiftMerkleRails.gates, Specie.Gen.LiftMerkleRails.gates0, Specie.Gen.LiftMerkleRails.gates1, Specie.Gen.LiftMerkleRails.gates2])
  · intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_merkle_rails M _ (by simp [Specie.Gen.LiftMerkleRails.gates, Specie.Gen.LiftMerkleRails.gates0, Specie.Gen.LiftMerkleRails.gates1, Specie.Gen.LiftMerkleRails.gates2])
  · intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_merkle_rails M _ (by simp [Specie.Gen.LiftMerkleRails.gates, Specie.Gen.LiftMerkleRails.gates0, Specie.Gen.LiftMerkleRails.gates1, Specie.Gen.LiftMerkleRails.gates2])
  · intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_merkle_rails M _ (by simp [Specie.Gen.LiftMerkleRails.gates, Specie.Gen.LiftMerkleRails.gates0, Specie.Gen.LiftMerkleRails.gates1, Specie.Gen.LiftMerkleRails.gates2])
  · intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_op_structure M _ (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])

/-- The tx index counter gates are satisfied, given the mod-p premises. -/
theorem txidx_of_M (M : ModPremises t segs h E P) : SatAll t Specie.Machines.TxToState.txidxGates := by
  intro g hg
  simp only [Specie.Machines.TxToState.txidxGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> exact sat_grouping M _ (by simp [Specie.Gen.LiftGrouping.gates, Specie.Gen.LiftGrouping.gates0])

end Specie.Machines.RailsLift
