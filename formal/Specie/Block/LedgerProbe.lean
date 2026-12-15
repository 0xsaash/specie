import Specie.Machines.AnchorSat
import Specie.Machines.BitSat
import Specie.Machines.HoldSat
import Specie.Machines.DefBridge0
import Specie.Gen.LiftAnyDel

/-!
Probe: can one `SatAllModP` field of `ModPremises` be assembled from discharged modules plus a
named residual?
Each gate-list field of `ModPremises` is `forall g in list, SatModP t g`, so it can be proved
entry by entry: each entry is a theorem from a module that discharged that gate, or a hypothesis
naming what is still owed. The `anydel` list is the probe because its four gates use three
modules (row-0 anchor, hold off the load guard, the builder bridge) plus one residual.
The residual is not proved: `owed` is an explicit hypothesis, which keeps what remains small.
-/

set_option linter.unusedVariables false

namespace Specie.Block.LedgerProbe

open Specie.Trace Specie.Lift

variable {t : Trace}

/-- One `ModPremises` field assembled: three gates from modules, the fourth taken as owed. -/
theorem satAll_anydel
    (owed : SatModP t Specie.Extracted.AnyDel.ogc1)
    (hA : Specie.Machines.AnchorSat.AnchorsZero t)
    (B : Specie.Machines.DefBridge.Built t)
    (E : Specie.Machines.ColBuilder.Env t.main t.pp)
    (hG : Specie.Machines.HoldSat.HoldGuards t) :
    SatAllModP t Specie.Gen.LiftAnyDel.gates := by
  intro g hg
  simp only [Specie.Gen.LiftAnyDel.gates, Specie.Gen.LiftAnyDel.gates0,
             List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact owed
  · exact Specie.Machines.AnchorSat.sat_AnyDel_ogc2 hA
  · exact Specie.Machines.HoldSat.sat_AnyDel_ogc3 B hG
  · exact Specie.Machines.DefBridge.sat_AnyDel_ogc4 B E

end Specie.Block.LedgerProbe
