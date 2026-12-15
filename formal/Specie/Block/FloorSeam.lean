
import Specie.Block.Conservation

/-!
Machine-checked arithmetization of the dust floor check.
The node requires every output of a transaction with at least two outputs to be at least FLOOR;
a one-output transaction is exempt (the consolidation carve-out). In the block circuit this is a
two-limb borrow comparison `amount - FLOOR = d` with 16-bit limbs of `d`, an intermediate borrow
`CB1` and a final borrow `CB2` that is pinned to 0.
This module proves `CB2 == 0` implies `amount >= FLOOR` on canonical limbs, and a vacuity control
showing the pin is load-bearing: without it the same relation admits `amount < FLOOR`.
FLOOR is kept abstract (its limbs `flo`, `fhi`), so no consensus constant is typed here.
-/

set_option linter.unusedVariables false

namespace Specie

/-- With the final borrow pinned to 0, the borrow subtraction on 16-bit limbs implies amount >= FLOOR. -/
theorem floor_compare_faithful
    (amt_lo amt_hi flo fhi d_lo d_hi cb1 : Nat)
    (hdlo : d_lo < 65536) (hdhi : d_hi < 65536) (hcb1 : cb1 ≤ 1)
    (elo : d_lo + flo = amt_lo + cb1 * 65536)
    (ehi : d_hi + fhi + cb1 = amt_hi) :
    val32 flo fhi ≤ val32 amt_lo amt_hi := by
  unfold val32
  omega

/-- The node's rule: with two or more outputs, every output is at least the floor. -/
def nodeFloorOk (floorVal : Nat) (outs : List Nat) : Prop :=
  outs.length ≥ 2 → ∀ a ∈ outs, a ≥ floorVal

/-- Without the final-borrow pin, the borrow relation admits an amount below FLOOR. -/
theorem floor_without_cb2_admits_subfloor :
    ∃ (amt_lo amt_hi flo fhi d_lo d_hi cb1 cb2 : Nat),
      d_lo < 65536 ∧ d_hi < 65536 ∧ cb1 ≤ 1 ∧ cb2 ≤ 1
      ∧ (d_lo + flo = amt_lo + cb1 * 65536)
      ∧ (d_hi + fhi + cb1 = amt_hi + cb2 * 65536)
      ∧ val32 amt_lo amt_hi < val32 flo fhi := by
  refine ⟨5, 0, 10, 0, 65531, 65535, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Specie
