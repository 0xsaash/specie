import Specie.Machines.GateLedger
import Specie.Machines.HbOf
import Specie.Machines.EnvOf
import Specie.Machines.ConstructProbe

/-!
Gates that hold by the column builder's own definitions, so no further argument is needed.
`BlockLoad.ogc0` (`LAST * (c5028 - pub_159)`): the load accumulator's last row is the public block
load and that is its only constraint, so the builder defines the column as `pub 159`.
`AcbBind.ogc2` and `ogc3` (`pp7 * (ACB - (pp6 + SCB2) * INO)`, low and high limb): `pp7`
marks row 0, and the accumulator's row-0 case is exactly `(pp 0 6 + SCB2) * INO`.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.SmallSat

open Specie.Machines.ColBuilder (col)

theorem block_load_sat {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.GateLedger.residual_block_load := by
  intro g hg
  simp only [Specie.Machines.GateLedger.residual_block_load, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl
  intro r hr
  have h5028 : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r 5028 = pub 159 := rfl
  simp only [Specie.Extracted.BlockLoad.ogc0, h5028]
  show (_ * (pub 159 - pub 159)) % 2130706433 = 0
  simp

theorem acb_bind_sat {T : Nat} (fr : Nat → Specie.Machines.ColBuilder.Row) (segs h n : Nat) (pub : Specie.Machines.ColBuilder.Row)
    (h4608 : ∀ r, col 4608 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = fr r 4608) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.GateLedger.residual_acb_bind_gates := by
  intro g hg
  simp only [Specie.Machines.GateLedger.residual_acb_bind_gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · intro r hr
    show (Specie.Machines.LayoutJoint.ppAll segs h n r 7 * _) % 2130706433 = 0
    rw [Specie.Machines.EnvOf.pp_7]
    by_cases h0 : r = 0
    · subst h0
      show (1 * (col 531 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0 - (Specie.Machines.LayoutJoint.ppAll segs h n 0 6 + col 4608 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0)
        * col 0 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0)) % 2130706433 = 0
      have e531 : col 531 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0 = (Specie.Machines.LayoutJoint.ppAll segs h n 0 6 + fr 0 4608) * fr 0 0 := rfl
      rw [e531, h4608]
      have e0 : col 0 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0 = fr 0 0 := rfl
      rw [e0]; simp
    · simp [h0]
  · intro r hr
    show (Specie.Machines.LayoutJoint.ppAll segs h n r 7 * _) % 2130706433 = 0
    rw [Specie.Machines.EnvOf.pp_7]
    by_cases h0 : r = 0
    · subst h0
      show (1 * (col 532 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0 - (Specie.Machines.LayoutJoint.ppAll segs h n 0 6 + col 4608 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0)
        * col 1 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0)) % 2130706433 = 0
      have e532 : col 532 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0 = (Specie.Machines.LayoutJoint.ppAll segs h n 0 6 + fr 0 4608) * fr 0 1 := rfl
      rw [e532, h4608]
      have e1 : col 1 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub 0 = fr 0 1 := rfl
      rw [e1]; simp
    · simp [h0]

theorem col_unb4608 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4608 fr pp pub r = fr r 4608 := Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)

end Specie.Block.SmallSat
