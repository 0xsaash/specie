import Specie.Machines.AuthorizationModP
import Specie.Machines.BridgeOpFold
import Mathlib.Tactic

/-!
Bridge-op-digest lift: the integer-level BdSat from the mod-p premises.
Derives BridgeOpFold.BdSat, the BDACC accumulator region over the integers (seed on the first
row, the last-row public-input weld, hold off gate rows, advance to the BDFPERM output), from the
mod-p premise ModPremises.bridge_opdigest_gates through the generated LiftBridgeOpDigest
(all 48 gates lift from canonical cells and the boolean facts alone).
It is consumed by BlockComposition and BridgeDispatch.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.BdLift
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Machines.LiftCore

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- The mod-p premises imply the integer-level bridge-op-digest constraints (BdSat). -/
theorem bd_of_M (M : ModPremises t segs h E P) : Specie.Machines.BridgeOpFold.BdSat t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_bridge_opdigest M _ (by simp [Specie.Gen.LiftBridgeOpDigest.gates, Specie.Gen.LiftBridgeOpDigest.gates0, Specie.Gen.LiftBridgeOpDigest.gates1, Specie.Gen.LiftBridgeOpDigest.gates2])
  · intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_bridge_opdigest M _ (by simp [Specie.Gen.LiftBridgeOpDigest.gates, Specie.Gen.LiftBridgeOpDigest.gates0, Specie.Gen.LiftBridgeOpDigest.gates1, Specie.Gen.LiftBridgeOpDigest.gates2])
  · intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_bridge_opdigest M _ (by simp [Specie.Gen.LiftBridgeOpDigest.gates, Specie.Gen.LiftBridgeOpDigest.gates0, Specie.Gen.LiftBridgeOpDigest.gates1, Specie.Gen.LiftBridgeOpDigest.gates2])
  · intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact sat_bridge_opdigest M _ (by simp [Specie.Gen.LiftBridgeOpDigest.gates, Specie.Gen.LiftBridgeOpDigest.gates0, Specie.Gen.LiftBridgeOpDigest.gates1, Specie.Gen.LiftBridgeOpDigest.gates2])

end Specie.Machines.BdLift
