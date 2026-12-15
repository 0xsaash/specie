import Specie.Machines.LaneSat
import Specie.Machines.EnvOf

/-!
Shows `LaneSat.LaneX` holds for the class layout.
The lane selectors pp33 and pp34 are bits, and a shift row is never followed by the load row:
pp33 is group row 2 and pp34 covers group rows 2..17 (needs `19 <= h`), so the row after a
shift row (rows 3..18) is never row 2.
-/

set_option linter.unusedVariables false

namespace Specie.Block.LaneXOf

/-- Closed form of the pp33 selector: 1 on group row 2 of a segment when 19 <= h. -/
theorem pp33_eq (segs h n r : Nat) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 33 = if 19 ≤ h ∧ r < segs * h ∧ r % h = 2 then 1 else 0 := rfl

/-- The class layout satisfies `LaneSat.LaneX`. -/
theorem laneX (segs h n : Nat) : Specie.Machines.LaneSat.LaneX (Specie.Machines.LayoutJoint.ppAll segs h n) where
  b33 := by intro r; rw [pp33_eq]; split_ifs <;> simp
  b34 := by intro r; rw [Specie.Machines.EnvOf.pp_34]; split_ifs <;> simp
  b0 := by intro r; rw [Specie.Machines.EnvOf.pp_0]; split_ifs <;> simp
  b3 := by intro r; rw [Specie.Machines.EnvOf.pp_3]; split_ifs <;> simp
  x33 := by
    intro r
    rw [Specie.Machines.EnvOf.pp_34, pp33_eq]
    by_cases h1 : 19 ≤ h ∧ r < segs * h ∧ 2 ≤ r % h ∧ r % h < 18
    · by_cases h2 : 19 ≤ h ∧ r + 1 < segs * h ∧ (r + 1) % h = 2
      · exfalso
        obtain ⟨a, b, c, d⟩ := h1
        obtain ⟨a', b', c'⟩ := h2
        have hm : (r + 1) % h = r % h + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < h by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        omega
      · simp [h2]
    · simp [h1]
end Specie.Block.LaneXOf
