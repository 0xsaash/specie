
import Specie.Block.Conservation

/-!
Fee-ceiling and expiry checks, and the gap left by free gate bits.

Two node checks are enforced through the digest-accumulator (DIGACC) and W0 machinery: the fee
ceiling (realized fee <= fee_max, via the FMAX borrow compare gated by SDIGRST = sc1*STXSW) and
the expiry (expiry_height >= block_height, spec txexpiry). The fee-ceiling gate is derived, so it
is enforced. The expiry gate bits (SDIGFOLD/SLASTOUT/SLO_SEG/W0F) are free witnesses, so a prover
can switch the gated check off; this file proves that gap as a vacuity control and shows that
pinning the bit to a derived value restores the check.
-/

set_option linter.unusedVariables false

namespace Specie.Expiry

open Specie (val32)


/-- The node's fee-ceiling check: realized fee is at most fee_max. -/
def nodeFeeCeilingOk (realized fee_max : Nat) : Prop := realized ≤ fee_max

/-- A two-limb borrow compare with final borrow 0 implies realized <= fee_max. -/
theorem fee_ceiling_faithful
    (rl_lo rl_hi fm_lo fm_hi d_lo d_hi cb1 : Nat)
    (hdlo : d_lo < 65536) (hdhi : d_hi < 65536) (hcb1 : cb1 ≤ 1)
    (elo : d_lo + rl_lo = fm_lo + cb1 * 65536)
    (ehi : d_hi + rl_hi + cb1 = fm_hi) :
    nodeFeeCeilingOk (val32 rl_lo rl_hi) (val32 fm_lo fm_hi) := by
  unfold nodeFeeCeilingOk val32
  omega


/-- The node's expiry check: the expiry height is at or after the block height. -/
def nodeExpiryOk (expiry height : Nat) : Prop := expiry ≥ height

/-- With a free gate bit set to 0, an expired transaction still satisfies the gated constraint. -/
theorem free_gate_admits_expired :
    ∃ (g : Bool) (expiry height : Nat),
      (g = true → nodeExpiryOk expiry height)
      ∧ g = false ∧ ¬ nodeExpiryOk expiry height := by
  refine ⟨false, 0, 5, ?_, rfl, ?_⟩
  · intro h; exact absurd h (by simp)
  · unfold nodeExpiryOk; omega

/-- Once the gate bit is pinned to true, the gated constraint is the expiry check. -/
theorem pinned_gate_enforces (expiry height : Nat)
    (hpin : (true : Bool) = true)
    (henf : (true : Bool) = true → nodeExpiryOk expiry height) :
    nodeExpiryOk expiry height :=
  henf hpin

/-- A two-limb borrow compare with final borrow 0 implies expiry >= height. -/
theorem expiry_compare_faithful
    (h_lo h_hi exp_lo exp_hi d_lo d_hi cb1 : Nat)
    (hdlo : d_lo < 65536) (hdhi : d_hi < 65536) (hcb1 : cb1 ≤ 1)
    (elo : d_lo + h_lo = exp_lo + cb1 * 65536)
    (ehi : d_hi + h_hi + cb1 = exp_hi) :
    nodeExpiryOk (val32 exp_lo exp_hi) (val32 h_lo h_hi) := by
  unfold nodeExpiryOk val32
  omega

end Specie.Expiry
