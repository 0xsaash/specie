import Specie.Block.BlockComposition
import Specie.Machines.SecFee

/-!
Transaction-level fee bound needed by the fee-derivation gates: the realized fee
floor(baseFee * vsize / 7527) of a valid transaction is below 2^32.
ValidTx.fee_ceiling puts realized fee + security fee under the signed ceiling, the ceiling is
at most A_MAX = 2^32 - 1, and the security fee is non-negative. The vsize is the AIR's
19 + 156 * slktx + 200 * srgtx + 7300 * n_in + 104 * n_out once ProtocolFormulas unfolds
Prim.vsize.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.FeeSem

open Specie.Protocol

theorem bpsAt_nonneg (k : Int) : 0 ≤ Specie.Machines.SecFee.bpsAt k := by
  simp only [Specie.Machines.SecFee.bpsAt, Specie.Machines.SecFee.SEC_FEE_BPS_MAX]; split_ifs <;> omega

theorem secFee_nonneg (ht s : Int) (hs : 0 ≤ s) : 0 ≤ Specie.Machines.SecFee.secFeeOf ht s := by
  unfold Specie.Machines.SecFee.secFeeOf Specie.Machines.SecFee.bpsAtHeight
  exact Int.ediv_nonneg (mul_nonneg hs (bpsAt_nonneg _)) (by norm_num)

theorem fee_lt {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word → Sig → Prop} {height bf : Int} {st run : State} {tx : Tx Sig}
    (hform : Specie.Block.BlockComposition.ProtocolFormulas H) (hamax : Q.A_MAX = 4294967295) (hht : 0 ≤ height)
    (hv : ValidTx Q H SigVerify height bf st run tx) :
    bf * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
      + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527 < 4294967296 := by
  have hc := hv.fee_ceiling
  have hfm := hv.amounts.2.2.2.1
  have hsum : 0 ≤ sumIn tx := by
    unfold sumIn
    apply List.sum_nonneg
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact (hv.amounts.1 i hi).1
  rw [hform.secFee_def height _ hht hsum] at hc
  have hs := secFee_nonneg height _ hsum
  rw [hform.realizedFee_def] at hc
  have hvs : (H.vsize tx.kind.version tx.inputs.length tx.outputs.length : Int)
      = 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int) := by
    cases hk : tx.kind <;> simp [Kind.version, hform.vsize_v1, hform.vsize_v2, hform.vsize_v3] <;> omega
  rw [hvs] at hc
  omega

end Specie.Block.FeeSem
