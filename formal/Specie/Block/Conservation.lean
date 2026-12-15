/-!
Faithfulness of the per-transaction conservation constraint in the block circuit.
On a transaction's last row the circuit subtracts the output-amount accumulator `OSUM` from
the input-amount accumulator `IAMT` in two 16-bit limbs with a borrow `b1`, giving the
surplus `(dlo, dhi)`:
    dlo = IAMT_lo - OSUM_lo + b1*2^16
    dhi = IAMT_hi - OSUM_hi - b1
The theorems show this implies exact integer conservation `IAMT = OSUM + surplus` with
`surplus < 2^32`: inputs cover outputs and the surplus is the fee. Every operand is below
`3*2^16`, far under the field modulus, so the field equations equal these integer ones.
The accumulator limbs being 16-bit is a separate obligation; here limbs are assumed ranged.
-/

set_option linter.unusedVariables false

namespace Specie

/-- The 32-bit value of two 16-bit limbs. -/
def val32 (lo hi : Nat) : Nat := lo + hi * 65536

/-- The borrow subtraction gives IAMT = OSUM + surplus over the integers, so no value is minted. -/
theorem conservation_faithful
    (iamt_lo iamt_hi osum_lo osum_hi dlo dhi b1 : Nat)
    (hdlo : dlo < 65536) (hdhi : dhi < 65536)
    (elo : dlo + osum_lo = iamt_lo + b1 * 65536)
    (ehi : dhi + osum_hi + b1 = iamt_hi) :
    val32 iamt_lo iamt_hi = val32 osum_lo osum_hi + val32 dlo dhi
    ∧ val32 dlo dhi < 4294967296
    ∧ val32 osum_lo osum_hi ≤ val32 iamt_lo iamt_hi := by
  unfold val32
  omega

/-- Once the surplus is bound to the fee limbs, the fee is exactly IAMT - OSUM. -/
theorem surplus_is_fee
    (iamt_lo iamt_hi osum_lo osum_hi dlo dhi b1 rfee_lo rfee_hi : Nat)
    (hdlo : dlo < 65536) (hdhi : dhi < 65536)
    (elo : dlo + osum_lo = iamt_lo + b1 * 65536)
    (ehi : dhi + osum_hi + b1 = iamt_hi)
    (frlo : dlo = rfee_lo) (frhi : dhi = rfee_hi) :
    val32 iamt_lo iamt_hi = val32 osum_lo osum_hi + val32 rfee_lo rfee_hi := by
  unfold val32
  omega

end Specie
