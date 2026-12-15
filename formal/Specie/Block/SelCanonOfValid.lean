import Specie.Machines.SelCanon
import Specie.Machines.SelCanon
import Specie.Block.NativeReconstructed
import Specie.Machines.GetDLemmas
import Mathlib.Tactic

/-!
Derives the canonical-selection hypotheses of a block from transaction validity.
The range facts about decoded transactions (input and output counts, amounts, expiry) are
projections of ValidTx. The signature well-formedness facts (every listed witness is well formed
with a leaf index below 2^16, also for class-padding rows) follow because ValidTx says each
listed signature verifies. The signature-soundness binder states that verification implies both
the reconstructed predicate and well-formedness; the native verifier satisfies it.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.SelCanonOfValid

open Specie.Protocol Specie.Machines.LockAuth Specie.Protocol.SigVerifyInst Specie.Machines.SigLanes

/-- Every transaction of a valid block satisfies the transaction range record TxCn. -/
theorem txCn_of_valid {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {height bf : Int} {st : State} {run : Nat → State} {b : Body Sig}
    (hvt : ∀ k, ∀ tx ∈ b.txs[k]?, ValidTx Q H SigVerify height bf st (run k) tx)
    (hamax : Q.A_MAX = 4294967295) (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) :
    Specie.Machines.SelCanon.BlockRecord.TxCn b := by
  refine ⟨fun tx htx => ?_⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 htx
  have V := hvt k tx (by rw [hk]; rfl)
  obtain ⟨hin0, hin1⟩ := V.n_in
  obtain ⟨-, -, hf0, hf1, hx1⟩ := V.amounts
  have hex := V.expiry.1
  have hout : tx.outputs.length ≤ 32 := by
    have h := V.n_out
    cases hkind : tx.kind <;> simp only [hkind] at h <;> omega
  exact ⟨by omega, hout, hf0, by omega, by omega, by omega⟩

/-- Every transaction's expiry of a valid block fits in 32 bits. -/
theorem hu32_of_valid {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {height bf : Int} {st : State} {run : Nat → State} {b : Body Sig}
    (hvt : ∀ k, ∀ tx ∈ b.txs[k]?, ValidTx Q H SigVerify height bf st (run k) tx)
    (hamax : Q.A_MAX = 4294967295) :
    ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → tx.expiry ≤ 4294967295 := by
  intro k tx hk
  have V := hvt k tx (by rw [hk]; rfl)
  have := V.amounts.2.2.2.2
  omega

/-- Signature verification implies the reconstructed predicate and a well-formed witness. -/
def SigSound {Sig : Type} (SigVerify : Word → Word → Sig → Prop) (sw : Sig → SigWitness) : Prop :=
  ∀ owner m sig, SigVerify owner m sig →
    VerifyReconstructed Specie.Poseidon2.PZ owner m (sw sig) ∧ WellFormed (sw sig)

/-- The native verifier satisfies SigSound. -/
theorem sigSound_native {Sig : Type} (sw : Sig → SigWitness) :
    SigSound (fun owner m sig => Specie.Block.NativeBlock.NativeVerifyAtMsg Specie.Poseidon2.PZ Specie.Machines.ExpandLiftRaw.EZ owner m (sw sig)) sw := by
  intro owner m sig hv
  refine ⟨Specie.Block.NativeReconstructed.reconstructed_of_native hv, ?_⟩
  obtain ⟨seed, -, hwf, -⟩ := hv
  exact hwf

/-- Valid transactions make every listed signature witness well formed (SigCn). -/
theorem sigCn_of_valid {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Word → Word → Sig → Prop}
    {height bf : Int} {st : State} {run : Nat → State} {b : Body Sig} {sw : Sig → SigWitness}
    (hsw : SigSound SigVerify sw)
    (hvt : ∀ k, ∀ tx ∈ b.txs[k]?, ValidTx Q H SigVerify height bf st (run k) tx) :
    Specie.Machines.SelCanon.LayeredRest.SigCn (sigsOf sw b) := by
  intro s hs
  unfold sigsOf at hs
  obtain ⟨tx, htx, hs⟩ := List.mem_flatMap.1 hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 htx
  have V := hvt k tx (by rw [hk]; rfl)
  obtain ⟨hrec, hwf⟩ := hsw _ _ _ (V.authorized i hi)
  obtain ⟨-, -, -, -, ⟨hl0, hl1⟩, -⟩ := hrec
  exact ⟨hwf, hl0, by simpa using hl1⟩

/-- SigCn makes the signature at every row a listed one or the padding dummy. -/
theorem hleaf_of_sigCn {sigs : List SigWitness} (h : Specie.Machines.SelCanon.LayeredRest.SigCn sigs) :
    ∀ r, 0 ≤ (Specie.Machines.SigLanes.sigAt sigs r).leafIndex ∧ (Specie.Machines.SigLanes.sigAt sigs r).leafIndex < 2 ^ 16 := by
  intro r
  unfold Specie.Machines.SigLanes.sigAt
  by_cases hr : r / GROUP < sigs.length
  · have hmem : sigs.getD (r / GROUP) dummySig ∈ sigs := by
      rw [Specie.GetD.eq_getElem _ _ hr]; exact List.getElem_mem hr
    obtain ⟨-, h0, h1⟩ := h _ hmem
    exact ⟨h0, by simpa using h1⟩
  · rw [Specie.GetD.eq_default _ _ (by omega)]
    obtain ⟨-, h0, h1⟩ := Specie.Machines.SelCanon.LayeredRest.dummy_cn
    exact ⟨h0, by simpa using h1⟩

end Specie.Block.SelCanonOfValid
