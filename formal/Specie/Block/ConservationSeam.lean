
import Specie.Block.Conservation

/-!
The value-conservation seam of `provable => node valid`.
This file connects the circuit's borrow subtraction (`Specie.Block.Conservation`) to the node's
`BadConservation` check, `sin - sout == realized + sec`.
The fee is not computed in the circuit: `realized = floor(base_fee*vsize / VSIZE_REF)` is
derived by the verifier and folded into the fee digest, and the circuit only binds
`surplus == PI_FEE`. So completeness for value rests on an explicit premise, the fee-digest
weld `surplus = realized + sec`, discharged by the verifier's native re-derivation.
The theorems show that given this premise the node conserves value, and that without it
the implication is false. Amount binding and the weld's soundness stay premises.
The security fee is zero before the epoch where its rate becomes nonzero.
-/

set_option linter.unusedVariables false

namespace Specie


/-- The reference transaction size used to scale the congestion fee. -/
def VSIZE_REF : Nat := 7527

/-- The realized congestion fee, floor(base_fee * vsize / VSIZE_REF). -/
def realizedFee (baseFee vsz : Nat) : Nat := baseFee * vsz / VSIZE_REF

/-- The security fee, floor(bps * gross input / 10000). -/
def secFeeUnits (bps sin : Nat) : Nat := bps * sin / 10000

/-- The node's conservation predicate: inputs equal outputs plus realized fee plus security fee. -/
def nodeConservationOk (sin sout realized sec : Nat) : Prop :=
  sin = sout + realized + sec


/-- The borrow subtraction plus amount bindings and the fee-digest weld imply node conservation. -/
theorem provable_conservation_seam
    (iamt_lo iamt_hi osum_lo osum_hi dlo dhi b1 : Nat)
    (hdlo : dlo < 65536) (hdhi : dhi < 65536)
    (elo : dlo + osum_lo = iamt_lo + b1 * 65536)
    (ehi : dhi + osum_hi + b1 = iamt_hi)
    (sin sout realized sec : Nat)
    (hIn  : sin  = val32 iamt_lo iamt_hi)
    (hOut : sout = val32 osum_lo osum_hi)
    (hFee : val32 dlo dhi = realized + sec)
    : nodeConservationOk sin sout realized sec := by
  have hc := (conservation_faithful iamt_lo iamt_hi osum_lo osum_hi dlo dhi b1 hdlo hdhi elo ehi).1
  unfold nodeConservationOk
  omega

/-- With a positive fee, node conservation forces outputs strictly below inputs. -/
theorem no_inflation (sin sout realized sec : Nat)
    (h : nodeConservationOk sin sout realized sec) (hfee : 0 < realized + sec) : sout < sin := by
  unfold nodeConservationOk at h; omega


/-- Without the fee-digest weld a block can satisfy circuit conservation yet fail the node's check. -/
theorem conservation_seam_vacuity :
    ∃ (sin sout surplus baseFee vsz sec : Nat),
      sin = sout + surplus
      ∧ ¬ nodeConservationOk sin sout (realizedFee baseFee vsz) sec := by
  refine ⟨100, 0, 100, 0, 0, 0, rfl, ?_⟩
  unfold nodeConservationOk realizedFee
  decide

end Specie
