import Specie.Block.PubCanonProof
import Specie.Block.AcbRows3
import Specie.Block.BlockComposition

/-!
Counting and range lemmas behind the public-values canonicity result (`pcanon`).
They bound how many amounts, inputs, outputs and releases a block can contain given its segment
count, and from that bound the payload length and the emission.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.PubCanonAll

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Block.TxCounts Specie.Block.AcbRows3 Specie.Block.PubCanonProof Specie.Gen.PubOfBlock

variable {Sig : Type} {H : Prim} {b : Body Sig}

/-- Tx segment counts total at most twice the block's segments; releases at most its segments. -/
theorem count_bound (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (N : Nat) (hL : (segSpecsOf H b).length ≤ N) :
    (b.txs.map (fun tx => tx.inputs.length + tx.outputs.length + 1)).sum ≤ 2 * N ∧ b.releases.length ≤ N := by
  have hrel : b.releases.length ≤ N := by
    rw [segSpecs_eq] at hL; simp only [List.length_append, List.length_map] at hL; omega
  refine ⟨?_, hrel⟩
  have hle : startOf H b b.txs.length ≤ (segSpecsOf H b).length := by
    rw [segSpecs_eq]; simp [startOf]
  have claim : ∀ m, m ≤ b.txs.length →
      ((b.txs.take m).map (fun tx => tx.inputs.length + tx.outputs.length + 1)).sum + 2 * startOf H b 0 ≤ 2 * startOf H b m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨tx, htx⟩ : ∃ tx, b.txs[m]? = some tx := ⟨b.txs[m], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨h1, h2⟩ := hsh tx (List.mem_of_getElem? htx)
      have hlen : tx.inputs.length + tx.outputs.length ≤ (blk H b m).length := by rw [blk_parts H b m tx htx]; simp
      have := ih (by omega)
      rw [List.take_succ, htx, startOf_succ]
      simp only [Option.toList, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  have := claim b.txs.length le_rfl
  rw [List.take_length] at this
  omega

theorem emission_range (F : Specie.Block.BlockComposition.ProtocolFormulas H) (ht : Int) (h0 : 0 ≤ ht) :
    0 ≤ H.emission ht ∧ H.emission ht < 65536 * 2130706433 := by
  rw [F.emission_def ht h0]
  have h1 : (0 : Int) < 2 ^ (ht / 210000).toNat := by positivity
  constructor
  · exact Int.ediv_nonneg (by norm_num) h1.le
  · have := Int.ediv_le_self (2 ^ (ht / 210000).toNat) (show (0 : Int) ≤ 50000000 by norm_num)
    omega

theorem payload_range
    (hpay : H.payloadLen b.words = 13 + (1 + (if 2 ≤ b.coinbase.length then 1 else 0)) * 56
      + (b.txs.map (fun tx => 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
          + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int))).sum + 152 * (b.releases.length : Int))
    (hcnt : (b.txs.map (fun tx => tx.inputs.length + tx.outputs.length + 1)).sum ≤ 16382) (hrel : b.releases.length ≤ 8191) :
    H.payloadLen b.words < 2130706433 := by
  have hs := sum_map_le (fun tx : Tx Sig => 19 + 156 * (if tx.kind.version = 2 then (1 : Int) else 0) + 200 * (if tx.kind.version = 3 then (1 : Int) else 0)
          + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int))
    (fun tx => tx.inputs.length + tx.outputs.length + 1) 7675 (by norm_num) b.txs (fun tx _ => by
      have a := (Nat.cast_nonneg tx.inputs.length : (0 : Int) ≤ tx.inputs.length)
      have c := (Nat.cast_nonneg tx.outputs.length : (0 : Int) ≤ tx.outputs.length)
      push_cast
      constructor <;> split_ifs <;> omega)
  have h2 : (((b.txs.map (fun tx => tx.inputs.length + tx.outputs.length + 1)).sum : Nat) : Int) ≤ 16382 := by exact_mod_cast hcnt
  have h3 : (b.releases.length : Int) ≤ 8191 := by exact_mod_cast hrel
  rw [hpay]
  have h4 : (if 2 ≤ b.coinbase.length then (1 : Int) else 0) ≤ 1 := by split_ifs <;> norm_num
  nlinarith [hs.1, hs.2, h2, h3, h4]

end Specie.Block.PubCanonAll
