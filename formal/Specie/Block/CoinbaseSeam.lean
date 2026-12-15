/-!
Coinbase emission and salt checks: what the circuit binds versus what the node checks.

Two block-level checks: the coinbase sum equals the emission for the height, and each coinbase
salt equals the hash of height and output index. In the circuit, an accumulator equals the coinbase
sum and is bound to the emission public input, and the salt is bound to a derived salt.

Each seam shows the in-circuit bind implies the node check, with a control showing that dropping
the bind admits an over-mint or an arbitrary salt. The emission value and salt hash are abstract.
A further seam ties emission to the height schedule e0 >> (height / hi), so it cannot be a free
public input.
-/

set_option linter.unusedVariables false

namespace Specie.Coinbase


/-- The node's emission check: the coinbase output sum equals the block's emission. -/
def nodeEmissionOk (cbSum emission : Nat) : Prop := cbSum = emission

/-- If the accumulator equals the coinbase sum and the emission input, the node's emission check holds. -/
theorem provable_emission_seam (acb cbSum emission : Nat)
    (hacc : acb = cbSum)
    (hbind : acb = emission) :
    nodeEmissionOk cbSum emission := by
  unfold nodeEmissionOk; omega

/-- Without the emission bind the coinbase sum is unconstrained, so the bind is needed. -/
theorem free_emission_admits_overmint :
    ∃ (acb cbSum emission : Nat), acb = cbSum ∧ cbSum ≠ emission := by
  exact ⟨999, 999, 50, rfl, by omega⟩


/-- The emission schedule: initial emission shifted right by the halving era. -/
def emissionSchedule (e0 hi height : Nat) : Nat := e0 >>> (height / hi)

/-- With emission bound to the schedule, the coinbase sum equals the scheduled emission. -/
theorem provable_emission_seam_scheduled (acb cbSum em e0 hi height era : Nat)
    (hacc : acb = cbSum)
    (hbind : acb = em)
    (hera : era = height / hi)
    (hsched : em = e0 >>> era) :
    cbSum = emissionSchedule e0 hi height := by
  unfold emissionSchedule
  have h1 : cbSum = em := by omega
  rw [h1, hsched, hera]

/-- Without the schedule bind, emission can differ from the height schedule. -/
theorem free_em_admits_schedule_divergence :
    ∃ (acb cbSum em e0 hi height : Nat),
      acb = cbSum ∧ acb = em ∧ em ≠ emissionSchedule e0 hi height := by
  exact ⟨100, 100, 100, 50, 210000, 0, rfl, rfl, by decide⟩


/-- The node's coinbase-salt check: the witnessed salt equals the height-derived salt. -/
def nodeSaltOk (witSalt derivedSalt : Nat) : Prop := witSalt = derivedSalt

/-- Binding the witnessed salt to the derived salt gives the node's salt check. -/
theorem provable_salt_seam (witSalt derivedSalt : Nat) (hbind : witSalt = derivedSalt) :
    nodeSaltOk witSalt derivedSalt := hbind

/-- Without the salt bind the witnessed salt can differ from the derived salt. -/
theorem free_salt_admits_wrong :
    ∃ witSalt derivedSalt : Nat, witSalt ≠ derivedSalt :=
  ⟨7, 3, by omega⟩

end Specie.Coinbase
