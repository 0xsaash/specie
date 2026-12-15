import Specie.Block.FeeSem
import Specie.Block.ConsRows

/-!
Per-transaction conservation in the form the conservation gates use.
`ValidTx.conservation` (`sum in - sum out - tail = realized fee + security fee`) is unfolded
with `ProtocolFormulas` into the fee, the vsize and the security fee, and the registration
fee is pinned to its constant.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.ConsSem

open Specie.Protocol

theorem cons_of_valid {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word → Sig → Prop} {height bf : Int} {st run : State} {tx : Tx Sig}
    (hform : Specie.Block.BlockComposition.ProtocolFormulas H) (hregfee : Q.REGISTRATION_FEE = 210000) (hht : 0 ≤ height)
    (hv : ValidTx Q H SigVerify height bf st run tx) :
    (tx.inputs.map (fun x => x.coin.amount)).sum - (tx.outputs.map (fun x => x.coin.amount)).sum - Specie.Block.ConsRows.tailAmt tx.kind
      = bf * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527
        + (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight height / 10000 := by
  have hc := hv.conservation
  have hsum : 0 ≤ sumIn tx := by
    unfold sumIn
    apply List.sum_nonneg
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact (hv.amounts.1 i hi).1
  rw [hform.secFee_def height _ hht hsum, hform.realizedFee_def] at hc
  have hvs : (H.vsize tx.kind.version tx.inputs.length tx.outputs.length : Int)
      = 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int) := by
    cases hk : tx.kind <;> simp [Kind.version, hform.vsize_v1, hform.vsize_v2, hform.vsize_v3] <;> omega
  rw [hvs] at hc
  have ht : Specie.Block.ConsRows.tailAmt tx.kind = tail Q tx := by
    unfold tail Specie.Block.ConsRows.tailAmt
    cases tx.kind <;> simp [hregfee]
  rw [ht]
  unfold Specie.Machines.SecFee.secFeeOf at hc
  unfold sumIn sumOut at hc
  exact hc

theorem ceil_of_valid {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word → Sig → Prop} {height bf : Int} {st run : State} {tx : Tx Sig}
    (hform : Specie.Block.BlockComposition.ProtocolFormulas H) (hht : 0 ≤ height)
    (hv : ValidTx Q H SigVerify height bf st run tx) :
    bf * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527
      + (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight height / 10000 ≤ tx.feeMax := by
  have hc := hv.fee_ceiling
  have hsum : 0 ≤ sumIn tx := by
    unfold sumIn
    apply List.sum_nonneg
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact (hv.amounts.1 i hi).1
  rw [hform.secFee_def height _ hht hsum, hform.realizedFee_def] at hc
  have hvs : (H.vsize tx.kind.version tx.inputs.length tx.outputs.length : Int)
      = 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int) := by
    cases hk : tx.kind <;> simp [Kind.version, hform.vsize_v1, hform.vsize_v2, hform.vsize_v3] <;> omega
  rw [hvs] at hc
  unfold Specie.Machines.SecFee.secFeeOf at hc
  unfold sumIn at hc
  exact hc

theorem feemax_of_valid {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word → Sig → Prop} {height bf : Int} {st run : State} {tx : Tx Sig}
    (hamax : Q.A_MAX = 4294967295) (hv : ValidTx Q H SigVerify height bf st run tx) : 0 ≤ tx.feeMax ∧ tx.feeMax ≤ 4294967295 := by
  have := hv.amounts.2.2
  rw [hamax] at this
  exact ⟨this.1, this.2.1⟩

end Specie.Block.ConsSem
