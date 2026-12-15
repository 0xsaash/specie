import Specie.Gen.ExtractedBlockLoad
import Specie.Machines.KoalaLift

/-!
The block load reaches its public input.

The block circuit asserts, on its last row, that the BLOAD column equals the block-load public
input. This module reads that single extracted gate (ogc0) as the statement it is: once both
cells are canonical field values, the public input equals the proven block's load.
The gate is named by identity, pinned to its exact expression by an identity table, not by its
position among the extracted gates. The canonicity hypotheses are required: a congruence mod p
alone would constrain the public input only up to a multiple of p.
-/

namespace Specie.Block.BlockLoadWeld

open Specie.Trace Specie.Lift

/-- On the last row, the BLOAD cell equals the block-load public input, given canonical cells. -/
theorem bload_eq_pub (t : Trace) (r : Nat) (hr : r < t.T) (hlast : r + 1 = t.T)
    (h : SatModP t Specie.Extracted.BlockLoad.ogc0)
    (hm0 : 0 ≤ t.main r 5028) (hm1 : t.main r 5028 < 2130706433)
    (hp0 : 0 ≤ t.pub_ 159) (hp1 : t.pub_ 159 < 2130706433) :
    t.main r 5028 = t.pub_ 159 := by
  have hs := h r hr
  have hl : last t.T r = 1 := by simp [last, hlast]
  simp only [Specie.Extracted.BlockLoad.ogc0, hl, one_mul] at hs
  omega

/-- The all-zero trace of height 1 satisfies the gate, so the weld theorem is not vacuous. -/
theorem ogc0_satisfiable :
    SatModP { T := 1, main := fun _ _ => 0, pp := fun _ _ => 0, pub_ := fun _ => 0 }
      Specie.Extracted.BlockLoad.ogc0 := by
  intro r _
  simp [Specie.Extracted.BlockLoad.ogc0]

end Specie.Block.BlockLoadWeld
