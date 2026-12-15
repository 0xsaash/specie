import Specie.Machines.EnvOf
import Mathlib.Tactic

/-!
The two state-rail load guards are disjoint.
The AIR loads columns 48..59 under two guards: `pp 0` at a segment start and `pp 2 * (1 - pp 3)`
on interior fold rows. `pp 0` is `r % h = 0` and `pp 2` is `2 <= r % h`, so they never both fire,
and their sum is a 0/1 selector that equals 1 whenever either original guard fires.
This is the layout fact a merged-guard column definition would need; nothing consumes it yet.
-/

set_option linter.unusedVariables false

namespace Specie.Block.RailGuardDisjoint

/-- The segment-start guard pp 0 and the fold guard pp 2 never fire on the same row. -/
theorem pp0_pp2_disjoint (segs h n r : Nat) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 0 * Specie.Machines.LayoutJoint.ppAll segs h n r 2 = 0 := by
  rw [Specie.Machines.EnvOf.pp_0, Specie.Machines.EnvOf.pp_2]
  split_ifs with h1 h2 <;> simp_all <;> omega

/-- The merged load guard is a 0/1 selector. -/
theorem merged_guard_01 (segs h n r : Nat) :
    (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 3) * Specie.Machines.LayoutJoint.ppAll segs h n r 2
        + Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 0
  ∨ (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 3) * Specie.Machines.LayoutJoint.ppAll segs h n r 2
        + Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1 := by
  have hd := pp0_pp2_disjoint segs h n r
  rw [Specie.Machines.EnvOf.pp_0, Specie.Machines.EnvOf.pp_2, Specie.Machines.EnvOf.pp_3] at *
  split_ifs at * <;> simp_all <;> omega

/-- Where pp 0 fires, the merged guard equals 1. -/
theorem sum_eq_one_of_pp0 (segs h n r : Nat)
    (h0 : Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1) :
    (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 3) * Specie.Machines.LayoutJoint.ppAll segs h n r 2
        + Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1 := by
  have hd := pp0_pp2_disjoint segs h n r
  rw [h0, one_mul] at hd
  rw [hd, h0]
  ring

/-- On a fold row (pp 2 = 1, pp 3 = 0), the merged guard equals 1. -/
theorem sum_eq_one_of_fold (segs h n r : Nat)
    (h2 : Specie.Machines.LayoutJoint.ppAll segs h n r 2 = 1)
    (h3 : Specie.Machines.LayoutJoint.ppAll segs h n r 3 = 0) :
    (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 3) * Specie.Machines.LayoutJoint.ppAll segs h n r 2
        + Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1 := by
  have hd := pp0_pp2_disjoint segs h n r
  rw [h2, mul_one] at hd
  rw [h2, h3, hd]
  ring

end Specie.Block.RailGuardDisjoint
