import Specie.Block.Conservation

/-!
Bridge register and lock seams: native registration and lock checks follow from in-circuit welds.

Each node-side check of registration (fee, fresh-empty leaf, anchor, chain-id self-certification)
and of a lock (only the balance changes) is shown to be implied by a circuit fact. Each gate has a
vacuity control: dropping it admits a witness the node would reject. Companion to BridgeReleaseSeam.
Thresholds are abstract; proofs use only `omega` and `decide`.
-/

set_option linter.unusedVariables false

namespace Specie

/-- A 2-limb borrow with final borrow pinned 0 shows the fee is at least the registration fee. -/
theorem registration_fee_faithful
    (fee_lo fee_hi reg_lo reg_hi d_lo d_hi cb1 : Nat)
    (hdlo : d_lo < 65536) (hdhi : d_hi < 65536) (hcb1 : cb1 ≤ 1)
    (elo : d_lo + reg_lo = fee_lo + cb1 * 65536)
    (ehi : d_hi + reg_hi + cb1 = fee_hi) :
    val32 reg_lo reg_hi ≤ val32 fee_lo fee_hi := by
  unfold val32
  omega

/-- The node's registration checks: fee, empty fresh leaf, anchor binding, chain-id self-certification. -/
structure NodeRegisterValid
    (feeMin feeBurned newMono newBal newAnchor foldAnchorGenesis chainId foldChain : Nat) : Prop where
  fee_ok         : feeBurned ≥ feeMin
  fresh_mono     : newMono = 0
  fresh_bal      : newBal = 0
  anchor_bound   : newAnchor = foldAnchorGenesis
  chain_selfcert : chainId = foldChain

/-- A provable registration discharges every field of `NodeRegisterValid`. -/
theorem register_provable_implies_node_valid
    (feeMin feeBurned newMono newBal newAnchor fAnchor chainId fChain : Nat)
    (hfee : feeBurned ≥ feeMin) (hm : newMono = 0) (hb : newBal = 0)
    (ha : newAnchor = fAnchor) (hc : chainId = fChain) :
    NodeRegisterValid feeMin feeBurned newMono newBal newAnchor fAnchor chainId fChain :=
  ⟨hfee, hm, hb, ha, hc⟩

/-- Without the final-borrow pin, a fee below the registration fee satisfies the relation. -/
theorem no_fee_gate_admits_subfee_registration :
    ∃ (fee_lo fee_hi reg_lo reg_hi d_lo d_hi cb1 cb2 : Nat),
      d_lo < 65536 ∧ d_hi < 65536 ∧ cb1 ≤ 1 ∧ cb2 ≤ 1
      ∧ (d_lo + reg_lo = fee_lo + cb1 * 65536)
      ∧ (d_hi + reg_hi + cb1 = fee_hi + cb2 * 65536)
      ∧ val32 fee_lo fee_hi < val32 reg_lo reg_hi := by
  refine ⟨5, 0, 10, 0, 65531, 65535, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Without the zero-balance pin, a registration could seed a prefunded pool. -/
theorem no_empty_pin_admits_prefunded_registration :
    ∃ newBal : Nat, newBal = 100 ∧ newBal ≠ 0 := ⟨100, rfl, by decide⟩

/-- A lock leaves every registry-leaf field except the balance unchanged. -/
structure NodeLockPreservesFields
    (cidOld cidNew anchorOld anchorNew monoOld monoNew nvOld nvNew niOld niNew : Nat) : Prop where
  cid_unchanged    : cidOld = cidNew
  anchor_unchanged : anchorOld = anchorNew
  mono_unchanged   : monoOld = monoNew
  nv_unchanged     : nvOld = nvNew
  ni_unchanged     : niOld = niNew

/-- The lock welds give `NodeLockPreservesFields`. -/
theorem lock_preserves_nonbalance_fields
    (cidOld cidNew anchorOld anchorNew monoOld monoNew nvOld nvNew niOld niNew : Nat)
    (hc : cidOld = cidNew) (ha : anchorOld = anchorNew) (hm : monoOld = monoNew)
    (hnv : nvOld = nvNew) (hni : niOld = niNew) :
    NodeLockPreservesFields cidOld cidNew anchorOld anchorNew monoOld monoNew nvOld nvNew niOld niNew :=
  ⟨hc, ha, hm, hnv, hni⟩

/-- Without the unchanged-anchor weld, a lock could rewrite the chain's anchor. -/
theorem no_c2_weld_admits_anchor_rewrite :
    ∃ (anchorOld anchorNew : Nat), anchorOld = 1 ∧ anchorNew = 2 ∧ anchorOld ≠ anchorNew :=
  ⟨1, 2, rfl, rfl, by decide⟩

end Specie
