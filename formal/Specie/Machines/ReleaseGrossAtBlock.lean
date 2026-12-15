import Specie.Machines.WitnessSel
import Specie.Machines.ReleaseGrossWitness
import Specie.Machines.LayoutJoint

namespace Specie.Machines.ReleaseGrossAtBlock

open Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.ConstructProbe
open Specie.Machines.WitnessOf Specie.Lift

theorem gates {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig)
    (ss : List Specie.Protocol.ExecLink.OpSpec) (T segs h n pl ld sel : Nat)
    (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) (pub : ColBuilder.Row)
    (hh : 2 ≤ h) (positive : 0 < segs*h) :
    SatAllModP (traceOfFree T (frOf (witOf (selDataOfBlock' H b h ss pl ld sel rest)) wired)
      (LayoutJoint.ppAll segs h n) pub)
      [Specie.Extracted.ReleaseFeeAccum.ogc5, Specie.Extracted.ReleaseFeeAccum.ogc6] := by
  apply ReleaseGrossWitness.off_gates _ _ _ _ _ _ _ (LayoutJoint.layout_ppAll _ _ _ hh) positive
    (fun j => decide ((ss[j]?.map (·.op)) = some 4))
  · intro r; rfl
  · intro j off i _
    change (if releaseGrossBits ss h (j*h) i then (1 : Int) else 0) = 0
    have div : j*h/h = j := Nat.mul_div_left j (by omega)
    simp only [decide_eq_false_iff_not] at off
    unfold releaseGrossBits
    cases ha : ss[j]? with
    | none => simp [div, ha]
    | some a =>
      have other : a.op ≠ 4 := by simpa [ha] using off
      simp [div, ha, other]

end Specie.Machines.ReleaseGrossAtBlock
