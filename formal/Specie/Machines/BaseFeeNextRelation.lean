import Mathlib.Tactic

/-!
Base-fee update rule and the witness relation of its in-circuit encoding.
Defines the native rule (baseFeeNext, mirroring state_machine::base_fee_next) and the abstract
witness relation of the block_tx24 base-fee fragment (selector, divmod, branch mux, floor), and
proves that the relation determines next = baseFeeNext.
The rule is total on the consensus domain: next lies in [fFee, bMax], where the ceiling
bMax = 2^32 - 1 is part of the rule; the circuit realizes it with a carry-out bit.
The extracted-gate proof builds a WitnessRelation from the machine-extracted gates and closes
with base_fee_next_covered, so this file is the arithmetic core of that discharge.
-/

namespace Specie.BaseFeeNext

/-- Consensus constants of the base-fee rule: divisor, congestion targets, floor and ceiling. -/
structure Params where
  denom : Nat
  tPayload : Nat
  tLoad : Nat
  fFee : Nat
  bMax : Nat

/-- Native base-fee update: a step of at least 1 toward the congestion target, clamped to [fFee, bMax]. -/
def baseFeeNext (p : Params) (b payloadLen load : Nat) : Nat :=
  let used := if payloadLen * p.tLoad ≥ load * p.tPayload then payloadLen else load
  let tau  := if payloadLen * p.tLoad ≥ load * p.tPayload then p.tPayload else p.tLoad
  min (max (if used = tau then b
            else if used > tau then b + max (b * (used - tau) / (tau * p.denom)) 1
            else b - max (b * (tau - used) / (tau * p.denom)) 1) p.fFee) p.bMax

/-- Constraints the in-circuit fragment enforces on its selector, divmod witnesses and next. -/
structure WitnessRelation (p : Params) (b payloadLen load next : Nat) where
  sel : Bool
  delta : Nat
  rem : Nat
  used : Nat
  tau : Nat
  sel_def : sel = decide (payloadLen * p.tLoad ≥ load * p.tPayload)
  used_def : used = (if sel then payloadLen else load)
  tau_def : tau = (if sel then p.tPayload else p.tLoad)
  divmod : delta * (tau * p.denom) + rem = b * (if used ≥ tau then used - tau else tau - used)
  rem_lt : rem < tau * p.denom
  next_def : next = min (max (if used = tau then b
                              else if used > tau then b + max delta 1
                              else b - max delta 1) p.fFee) p.bMax

/-- The witness relation determines next to be exactly baseFeeNext. -/
def obligation_statement (p : Params) (b payloadLen load next : Nat) : Prop :=
  WitnessRelation p b payloadLen load next → next = baseFeeNext p b payloadLen load

/-- Any witness relation pins next to the native baseFeeNext. -/
theorem base_fee_next_covered (p : Params) (b payloadLen load next : Nat)
    (h : WitnessRelation p b payloadLen load next) :
    next = baseFeeNext p b payloadLen load := by
  obtain ⟨sel, delta, rem, used, tau, sel_def, used_def, tau_def, divmod, rem_lt, next_def⟩ := h
  have hd : 0 < tau * p.denom := by
    rcases Nat.eq_zero_or_pos (tau * p.denom) with h0 | h0
    · simp [h0] at rem_lt
    · exact h0
  have hdelta : delta = b * (if used ≥ tau then used - tau else tau - used) / (tau * p.denom) := by
    rw [← divmod, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt rem_lt, Nat.zero_add]
  have huse : used = if payloadLen * p.tLoad ≥ load * p.tPayload then payloadLen else load := by
    rw [used_def, sel_def]; simp
  have htau : tau = if payloadLen * p.tLoad ≥ load * p.tPayload then p.tPayload else p.tLoad := by
    rw [tau_def, sel_def]; simp
  rw [next_def]
  simp only [baseFeeNext, ← huse, ← htau]
  rcases Nat.lt_trichotomy used tau with hlt | heq | hgt
  · rw [hdelta]
    simp only [if_neg (by omega : ¬ used = tau), if_neg (by omega : ¬ used > tau),
               if_neg (by omega : ¬ used ≥ tau)]
  · simp only [if_pos heq]
  · rw [hdelta]
    simp only [if_neg (by omega : ¬ used = tau), if_pos (show used > tau by omega),
               if_pos (show used ≥ tau by omega)]

/-- obligation_statement holds. -/
theorem obligation_discharged (p : Params) (b payloadLen load next : Nat) :
    obligation_statement p b payloadLen load next :=
  base_fee_next_covered p b payloadLen load next

end Specie.BaseFeeNext
