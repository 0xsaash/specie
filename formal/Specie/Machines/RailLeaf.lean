import Specie.Machines.RailSeg

/-!
The leaf latches at the first fold row of a segment.

Row 1 of a segment hashes the coin's commitment. The old-path latch c48..c59 and the new-path
latch c60..c71 are loaded on that row from its perm output c263..c274, gated by the op flags:
the old leaf is DEL * ISACT * out and the new leaf is (INS - pp32 - SCB2 + MAT) * ISACT * out.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.RailLeaf

open Specie.Machines.ColBuilder (col)

theorem row1_pp (segs h n j : Nat) (hh : 4 ≤ h) (hjs : j < segs) :
    Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 1) 0 = 0 ∧ Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 1) 1 = 1
    ∧ Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 1) 2 = 0 ∧ Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 1) 3 = 0 := by
  have hm : (j * h + 1) % h = 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hlt : j * h + 1 < segs * h := by
    have : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjs
    rw [Nat.add_mul] at this; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Specie.Machines.EnvOf.pp_0]; simp [hm]
  · rw [Specie.Machines.EnvOf.pp_1]; simp [hm, hlt]
  · rw [Specie.Machines.EnvOf.pp_2]; simp [hm]
  · rw [Specie.Machines.EnvOf.pp_3]; simp [hm]; omega

/-- The old-path latch after row 1 equals DEL * ISACT * out. -/
theorem base_old (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r l : Nat) (hl : l < 12)
    (p0 : pp r 0 = 0) (p1 : pp r 1 = 1) (p2 : pp r 2 = 0) (p3 : pp r 3 = 0) :
    col (48 + l) fr pp pub (r + 1) = fr r 2954 * fr r 2953 * fr r (263 + l) := by
  interval_cases l <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c48, Specie.Machines.ColBuilder.c49, Specie.Machines.ColBuilder.c50, Specie.Machines.ColBuilder.c51, Specie.Machines.ColBuilder.c52, Specie.Machines.ColBuilder.c53, Specie.Machines.ColBuilder.c54, Specie.Machines.ColBuilder.c55, Specie.Machines.ColBuilder.c56, Specie.Machines.ColBuilder.c57, Specie.Machines.ColBuilder.c58, Specie.Machines.ColBuilder.c59, Specie.Machines.ColBuilder.c2957, p0, p1, p2, p3]

/-- The new-path latch after row 1 equals (INS - pp32 - SCB2 + MAT) * ISACT * out. -/
theorem base_new (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r l : Nat) (hl : l < 12)
    (p0 : pp r 0 = 0) (p1 : pp r 1 = 1) (p2 : pp r 2 = 0) (p3 : pp r 3 = 0) :
    col (60 + l) fr pp pub (r + 1) = (fr r 2955 - pp r 32 - fr r 4608 + fr r 2969) * fr r 2953 * fr r (263 + l) := by
  interval_cases l <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c60, Specie.Machines.ColBuilder.c61, Specie.Machines.ColBuilder.c62, Specie.Machines.ColBuilder.c63, Specie.Machines.ColBuilder.c64, Specie.Machines.ColBuilder.c65, Specie.Machines.ColBuilder.c66, Specie.Machines.ColBuilder.c67, Specie.Machines.ColBuilder.c68, Specie.Machines.ColBuilder.c69, Specie.Machines.ColBuilder.c70, Specie.Machines.ColBuilder.c71, Specie.Machines.ColBuilder.c2958, Specie.Machines.ColBuilder.c4824, Specie.Machines.ColBuilder.c2970, p0, p1, p2, p3] <;> ring

end Specie.Machines.RailLeaf
