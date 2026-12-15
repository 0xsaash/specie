import Specie.Block.WireSeam
import Specie.Block.WeldSeam
import Specie.Block.ExtractedActiveProof

/-!
Block-wide provable-implies-node-valid structure.

NodeBlockValid composes the transaction-value checks (Wire.NodeValid) with the block-structural
checks: coinbase salt, header base fee against the AIR fee public input, coinbase-maturity ring
seed, and the real-or-padding boolean of a group. Each field is discharged from an in-circuit
fact, so adding a block check breaks the build until a fact supplies it.
Class-VK selection is not an in-circuit field: the node enforces it by proof verification.
The base-fee update rule (header baseFee equals base_fee_next of the parent) is bound in the
block AIR and appears here as a parametric seam.
-/

namespace Specie.Block

open Specie.Wire Specie.Coinbase

/-- The full block predicate: tx-value checks plus the block-structural checks. -/
structure NodeBlockValid (c : Ctx) (b : WBlock)
    (witSalt derivedSalt headerBaseFee airBaseFee ringSeedNode maturedLeaf : Nat) (isReal : Int) : Prop where
  value          : NodeValid c b
  coinbase_salt  : nodeSaltOk witSalt derivedSalt
  basefee_bound  : headerBaseFee = airBaseFee
  ring_matured   : ringSeedNode = maturedLeaf
  class_capacity : isReal = 0 ∨ isReal = 1

/-- The in-circuit premises that discharge each field of NodeBlockValid. -/
structure BlockProvable (c : Ctx) (b : WBlock)
    (witSalt derivedSalt headerBaseFee airBaseFee ringSeedNode maturedLeaf : Nat) (isReal : Int) : Prop where
  value_pr      : Provable c b
  salt_bind     : witSalt = derivedSalt
  basefee_weld  : headerBaseFee = airBaseFee
  ring_seed     : ringSeedNode = maturedLeaf
  capacity_bool : isReal = 0 ∨ isReal = 1

/-- Block-structural premises plus value premises imply NodeBlockValid. -/
theorem block_provable_implies_node_valid (c : Ctx) (b : WBlock)
    (witSalt derivedSalt headerBaseFee airBaseFee ringSeedNode maturedLeaf : Nat) (isReal : Int)
    (h : BlockProvable c b witSalt derivedSalt headerBaseFee airBaseFee ringSeedNode maturedLeaf isReal) :
    NodeBlockValid c b witSalt derivedSalt headerBaseFee airBaseFee ringSeedNode maturedLeaf isReal where
  value          := provable_implies_node_valid c b h.value_pr
  coinbase_salt  := provable_salt_seam witSalt derivedSalt h.salt_bind
  basefee_bound  := h.basefee_weld
  ring_matured   := h.ring_seed
  class_capacity := h.capacity_bool

/-- Without the fee-digest weld, header and AIR base fees can differ. -/
theorem free_basefee_admits_divergence :
    ¬ ∀ (hb ab : Nat), hb = ab := by
  intro hall
  have : (9 : Nat) = 3 := hall 9 3
  omega


/-- The header base fee equals the base-fee rule applied to the parent's fee, length, load. -/
def nodeBaseFeeOk (baseFeeNext : Nat → Nat → Nat → Nat) (headerBF parentBF pl load : Nat) : Prop :=
  headerBF = baseFeeNext parentBF pl load

/-- The AIR bind of the header base fee to the parent triple gives the node's rule check. -/
theorem provable_basefee_rule_seam (baseFeeNext : Nat → Nat → Nat → Nat)
    (headerBF parentBF pl load : Nat)
    (hbind : headerBF = baseFeeNext parentBF pl load) :
    nodeBaseFeeOk baseFeeNext headerBF parentBF pl load := by
  unfold nodeBaseFeeOk; exact hbind

/-- Without the rule bind, a header base fee can differ from the rule's output. -/
theorem free_basefee_admits_rule_divergence :
    ∃ (baseFeeNext : Nat → Nat → Nat → Nat) (headerBF parentBF pl load : Nat),
      headerBF ≠ baseFeeNext parentBF pl load := by
  exact ⟨fun _ _ _ => 2, 0, 0, 0, 0, by decide⟩

end Specie.Block
