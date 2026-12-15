import Specie.Block.ConsSem
import Specie.Block.AcbSat

/-!
Semantic inputs of the coinbase-accumulator (ACB) balance gates, derived from the validity record.
Proves that the coinbase total equals the emission plus the security fees plus the placed release
fees, restated in the closed form the gates check (security fee = floor(sum of inputs * bps / 10^4),
release fee = gross - net), and that a block whose every transaction spends at least one input
has at most as many transactions as inputs.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.AcbSem

open Specie.Protocol

theorem sumIn_nonneg {Sig : Type} {Q : Params} {H : Prim} {SigVerify : Specie.Machines.LockAuth.Word → Specie.Machines.LockAuth.Word → Sig → Prop} {height bf : Int} {st run : State} {tx : Tx Sig}
    (hv : ValidTx Q H SigVerify height bf st run tx) : 0 ≤ sumIn tx := by
  unfold sumIn
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact (hv.amounts.1 i hi).1

/-- The coinbase emission equation of a valid block, in the closed form the ACB gates use. -/
theorem emission_closed {Sig : Type} {Q : Params} {H : Prim} (hform : Specie.Block.BlockComposition.ProtocolFormulas H)
    (height : Int) (hht : 0 ≤ height) (txs : List (Tx Sig)) (hs : ∀ tx ∈ txs, 0 ≤ sumIn tx) (cb : List Int) (rel : List Release)
    (net : ∀ a ∈ rel, a.net = a.gross-releaseFee Q H height a.gross)
    (hc : cb.sum = H.emission height + (txs.map (fun tx => H.secFee height (sumIn tx))).sum + (rel.map (fun a => releaseFee Q H height a.gross)).sum) :
    cb.sum = H.emission height + (txs.map (fun tx => (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight height / 10000)).sum + (rel.map (fun a => a.gross-a.net)).sum := by
  have releases : rel.map (fun a => releaseFee Q H height a.gross) = rel.map (fun a => a.gross-a.net) :=
    List.map_congr_left (fun a mem => by have := net a mem; omega)
  rw [releases] at hc
  have e : txs.map (fun tx => H.secFee height (sumIn tx))
      = txs.map (fun tx => (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight height / 10000) :=
    List.map_congr_left (fun tx htx => by
      rw [hform.secFee_def height _ hht (hs tx htx)]
      unfold Specie.Machines.SecFee.secFeeOf sumIn
      rfl)
  rw [e] at hc
  exact hc

/-- If every transaction has an input, the transaction count is at most the total input count. -/
theorem ntx_le {Sig : Type} (txs : List (Tx Sig)) (hsh : ∀ tx ∈ txs, 1 ≤ tx.inputs.length) :
    txs.length ≤ (txs.map (fun tx => tx.inputs.length)).sum := by
  induction txs with
  | nil => simp
  | cons tx l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := hsh tx (List.mem_cons_self ..)
    have := ih (fun t ht => hsh t (List.mem_cons_of_mem _ ht))
    omega

end Specie.Block.AcbSem
