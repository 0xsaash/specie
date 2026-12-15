import Specie.Machines.ColBuilder

/-!
Probe: a derived column reads `free` only at non-derived columns. For the exhibited trace, the
main half is `col · fr`, so `Built` needs `cN fr = cN (col · fr)` for each derived column N.
That holds because each `cN` reads `free` only at columns the builder does not derive, where
`col k fr = fr r k`, and reaches other derived columns by name. Two shapes are checked: a
recurrence column (`c51`, `c50`, by induction on the row) and a point-defined column (`c2`).
Hypotheses are agreement at the specific columns read, not a blanket agreement, which would be
false of `col · fr`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.CongrProbe

open Specie.Machines.ColBuilder

variable {pp : Nat → Row} {pub : Row}

/-- Recurrence column `c51` agrees on two assignments that agree at the columns it reads. -/
theorem c51_congr {X Y : Nat → Row} (h266 : ∀ r, X r 266 = Y r 266) (h2953 : ∀ r, X r 2953 = Y r 2953)
    (h2957 : ∀ r, c2957 X pp pub r = c2957 Y pp pub r) :
    ∀ r, c51 X pp pub r = c51 Y pp pub r := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih => simp only [c51, ih, h266 r, h2953 r, h2957 r]

/-- Recurrence column `c50` has the same congruence shape as `c51`. -/
theorem c50_congr {X Y : Nat → Row} (h : ∀ r, X r 265 = Y r 265) (h2953 : ∀ r, X r 2953 = Y r 2953)
    (h2957 : ∀ r, c2957 X pp pub r = c2957 Y pp pub r) :
    ∀ r, c50 X pp pub r = c50 Y pp pub r := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih => simp only [c50, ih, h r, h2953 r, h2957 r]

/-- Point-defined column `c2` agrees given agreement at its free columns and derived inputs. -/
theorem c2_congr {X Y : Nat → Row}
    (h514 : ∀ r, X r 514 = Y r 514) (h504 : ∀ r, X r 504 = Y r 504)
    (h4376 : ∀ r, X r 4376 = Y r 4376)
    (h50 : ∀ r, c50 X pp pub r = c50 Y pp pub r) (h14 : ∀ r, c14 X pp pub r = c14 Y pp pub r) :
    ∀ r, c2 X pp pub r = c2 Y pp pub r := by
  intro r
  simp only [c2, h514 r, h504 r, h4376 r, h50 r, h14 r]

/-- On the construction, agreement at non-derived columns holds by `rfl`. -/
theorem agree_at_free (fr : Nat → Row) (r : Nat) :
    (fun r c => col c fr pp pub r) r 266 = fr r 266
    ∧ (fun r c => col c fr pp pub r) r 265 = fr r 265
    ∧ (fun r c => col c fr pp pub r) r 514 = fr r 514
    ∧ (fun r c => col c fr pp pub r) r 504 = fr r 504 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `c51` takes the same value on the construction as on the free assignment, as `Built` requires. -/
theorem built_at_c51 (fr : Nat → Row) (r : Nat) :
    c51 (fun r c => col c fr pp pub r) pp pub r = c51 fr pp pub r :=
  c51_congr (X := fun r c => col c fr pp pub r) (Y := fr) (pp := pp) (pub := pub) (fun r => rfl) (fun r => rfl) (fun r => rfl) r

end Specie.Block.CongrProbe
