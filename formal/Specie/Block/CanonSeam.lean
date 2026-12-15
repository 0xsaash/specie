
import Specie.Block.Conservation

/-!
Amount canonicity: a coin amount must be at most A_MAX = 2^32 - 1 (the node's amount-overflow
rule). In circuit, the `recon()` gadget bit-decomposes each amount limb to 16 bits, so both limbs
are canonical (< 2^16) and the amount is at most A_MAX.

This range check underpins the conservation and fee seam: `Specie.Block.Conservation` reasons over
`Nat` (`val32`) while the circuit's equations live in the KoalaBear field, which is faithful only
if no operand wraps mod p. The range check guarantees that (amount operands < 2^32, far below p).
This module proves canonical limbs imply amount <= A_MAX, and a control showing the range check
is load-bearing: a non-canonical limb overflows A_MAX.
-/

set_option linter.unusedVariables false

namespace Specie

/-- The maximum coin amount, 2^32 - 1. -/
def A_MAX : Nat := 4294967295

/-- Both 16-bit amount limbs are below 2^16, as forced by the circuit's bit decomposition. -/
def canonicalLimbs (lo hi : Nat) : Prop := lo < 65536 ∧ hi < 65536

/-- Canonical limbs imply the amount is at most A_MAX. -/
theorem canonical_amount_le_amax (lo hi : Nat) (h : canonicalLimbs lo hi) :
    val32 lo hi ≤ A_MAX := by
  unfold val32 A_MAX
  obtain ⟨hlo, hhi⟩ := h
  omega

/-- The node's amount-overflow check: the amount is at most A_MAX. -/
def nodeAmountOk (amt : Nat) : Prop := amt ≤ A_MAX

/-- The in-circuit range check discharges the node's amount-overflow check. -/
theorem provable_amount_seam (lo hi : Nat) (h : canonicalLimbs lo hi) :
    nodeAmountOk (val32 lo hi) :=
  canonical_amount_le_amax lo hi h

/-- Without the range check, a non-canonical limb can push the amount past A_MAX. -/
theorem uncanonical_limb_overflows :
    ∃ lo hi : Nat, ¬ canonicalLimbs lo hi ∧ val32 lo hi > A_MAX := by
  refine ⟨0, 65536, ?_, ?_⟩
  · unfold canonicalLimbs; omega
  · unfold val32 A_MAX; omega

end Specie
