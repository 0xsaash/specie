/-!
Input and output count caps (TooManyInputs / TooManyOutputs).
The node rejects a transaction with more than 32 real inputs or outputs. The circuit enforces
the same bound with a 6-bit borrow `NIN + ninc = 32` with `ninc >= 0`, so `NIN <= 32`.
Same shape as the FLOOR and fee-ceiling borrow seams: an in-circuit relation forces the bound,
and a vacuity control shows that dropping it admits an over-count.
-/
set_option linter.unusedVariables false

namespace Specie.TxCap

/-- The node's input-cap check: at most 32 real inputs. -/
def nodeInCapOk (nin : Nat) : Prop := nin ≤ 32
/-- The node's output-cap check: at most 32 outputs. -/
def nodeOutCapOk (nout : Nat) : Prop := nout ≤ 32

/-- The in-circuit input-count borrow implies the node's input cap. -/
theorem nin_cap_faithful (nin ninc : Nat) (hcap : nin + ninc = 32) : nodeInCapOk nin := by
  unfold nodeInCapOk; omega

/-- The in-circuit output-count borrow implies the node's output cap. -/
theorem nout_cap_faithful (nout noutc : Nat) (hcap : nout + noutc = 32) : nodeOutCapOk nout := by
  unfold nodeOutCapOk; omega

/-- Vacuity control: without the borrow, a 33-input count is admitted. -/
theorem free_cap_admits_overcount : ∃ nin : Nat, ¬ nodeInCapOk nin := by
  exact ⟨33, by unfold nodeInCapOk; omega⟩

end Specie.TxCap
