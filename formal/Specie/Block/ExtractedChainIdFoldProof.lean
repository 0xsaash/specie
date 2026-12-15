import Specie.Gen.ExtractedChainIdFold

/-!
The chain_id output weld forces chain_id to equal the computed fold of its parameters.

Specie.Gen.ExtractedChainIdFold is generated from ChainIdFold24Air::eval. Its 12 gates ogc0..ogc11
weld each chain_id public-input limb to the last Poseidon2 block's output column, the fold of the
7 chain parameters (release_vk_desc, anchor_vk_desc, burn_contract, anchor_genesis, recovery_rule,
release_vk_commit, cfg). The Poseidon2 permutations are external consumers.
With Poseidon2 collision resistance, chain_id determines its parameters, so a chain cannot swap
its committed release verifier without changing its chain_id. The Rust twin is
make_real_chain_id_fold_proof24.
-/

set_option linter.unusedVariables false
namespace Specie.Extracted.ChainId

/-- Limb 0 of chain_id equals the last-block output column 1051. -/
theorem chain_id_forced_limb0
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (h : foldOutputIsChainId l n lp np pub_ FIRST LAST TRANS = 0) :
    pub_ 60 = l 1051 := by
  rw [foldOutputIsChainId_eq] at h
  omega

/-- All 12 chain_id limbs equal the corresponding fold output columns. -/
theorem chain_id_forced_to_fold_output
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (h0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0) (h1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (h2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0) (h3 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0)
    (h4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0) (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0)
    (h6 : ogc6 l n lp np pub_ FIRST LAST TRANS = 0) (h7 : ogc7 l n lp np pub_ FIRST LAST TRANS = 0)
    (h8 : ogc8 l n lp np pub_ FIRST LAST TRANS = 0) (h9 : ogc9 l n lp np pub_ FIRST LAST TRANS = 0)
    (h10 : ogc10 l n lp np pub_ FIRST LAST TRANS = 0) (h11 : ogc11 l n lp np pub_ FIRST LAST TRANS = 0) :
    pub_ 60 = l 1051 ∧ pub_ 61 = l 1052 ∧ pub_ 62 = l 1053 ∧ pub_ 63 = l 1054 ∧
    pub_ 64 = l 1055 ∧ pub_ 65 = l 1056 ∧ pub_ 66 = l 1057 ∧ pub_ 67 = l 1058 ∧
    pub_ 68 = l 1059 ∧ pub_ 69 = l 1060 ∧ pub_ 70 = l 1061 ∧ pub_ 71 = l 1062 := by
  unfold ogc0 ogc1 ogc2 ogc3 ogc4 ogc5 ogc6 ogc7 ogc8 ogc9 ogc10 ogc11 at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Specie.Extracted.ChainId
