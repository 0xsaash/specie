import Specie.Block.Assembly
import Specie.Machines.BundlesFromProofs
import Specie.Block.MatRest

/-!
The six maturation gates (MatGatesRest) on the block's trace.

Assembles the results of the MatRest gate, weld and latch sections into the full set of
maturation gates for the trace built from a block, given the digest premises and the shape
bounds on the coinbase, transactions and matured list.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.MatRestAll

open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.CompletenessAtBlock Specie.Machines.DigestSpend Specie.Block.Assembly

/-- The block's public inputs carry its first two matured commitments and has2_mat. -/
theorem matPub_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) : Specie.Block.MatRest.WeldGates.MatPub b (pubB H parent hdr b A) where
  p0 := fun i hi => by
    show Specie.Gen.PubOfBlock.pubOf _ (106 + i) = _
    unfold Specie.Gen.PubOfBlock.pubOf
    rw [if_neg (show ¬ (106 + i < 12) by omega), if_neg (show ¬ (106 + i < 24) by omega), if_neg (show ¬ (106 + i = 24) by omega), if_neg (show ¬ (106 + i = 25) by omega), if_neg (show ¬ (106 + i < 38) by omega), if_neg (show ¬ (106 + i = 38) by omega), if_neg (show ¬ (106 + i = 39) by omega), if_neg (show ¬ (106 + i = 40) by omega), if_neg (show ¬ (106 + i = 41) by omega), if_neg (show ¬ (106 + i < 54) by omega), if_neg (show ¬ (106 + i < 66) by omega), if_neg (show ¬ (106 + i < 78) by omega), if_neg (show ¬ (106 + i < 90) by omega), if_neg (show ¬ (106 + i < 94) by omega), if_neg (show ¬ (106 + i < 106) by omega), if_pos (show 106 + i < 118 by omega)]
    rw [Nat.add_sub_cancel_left]; rfl
  p1 := fun i hi => by
    show Specie.Gen.PubOfBlock.pubOf _ (145 + i) = _
    unfold Specie.Gen.PubOfBlock.pubOf
    rw [if_neg (show ¬ (145 + i < 12) by omega), if_neg (show ¬ (145 + i < 24) by omega), if_neg (show ¬ (145 + i = 24) by omega), if_neg (show ¬ (145 + i = 25) by omega), if_neg (show ¬ (145 + i < 38) by omega), if_neg (show ¬ (145 + i = 38) by omega), if_neg (show ¬ (145 + i = 39) by omega), if_neg (show ¬ (145 + i = 40) by omega), if_neg (show ¬ (145 + i = 41) by omega), if_neg (show ¬ (145 + i < 54) by omega), if_neg (show ¬ (145 + i < 66) by omega), if_neg (show ¬ (145 + i < 78) by omega), if_neg (show ¬ (145 + i < 90) by omega), if_neg (show ¬ (145 + i < 94) by omega), if_neg (show ¬ (145 + i < 106) by omega), if_neg (show ¬ (145 + i < 118) by omega), if_neg (show ¬ (145 + i = 118) by omega), if_neg (show ¬ (145 + i = 119) by omega), if_neg (show ¬ (145 + i < 132) by omega), if_neg (show ¬ (145 + i < 144) by omega), if_neg (show ¬ (145 + i = 144) by omega), if_pos (show 145 + i < 157 by omega)]
    rw [Nat.add_sub_cancel_left]; rfl
  p2 := rfl

theorem matRest_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hT : segs * h < T) (hm2 : b.matured.length ≤ 2) :
    Specie.Machines.BundlesFromProofs.MatGatesRest (tB T segs h n H parent hdr b A pl ld sel rest wired) := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hP := matPub_B H parent hdr b A
  exact ⟨Specie.Block.MatRest.WeldGates.sat_has2mat_last F hP hm2 T hT, Specie.Block.MatRest.Gates.sat_has2mat_bool (hP.p2 ▸ (by split_ifs <;> simp)) T,
    Specie.Block.MatRest.WeldGates.sat_first F hP T, Specie.Block.MatRest.WeldGates.sat_second F hP hm2 T, Specie.Block.MatRest.WeldGates.sat_none F hP T hT,
    Specie.Block.MatRest.Gates.sat_amt_tail (by have := F.hh; omega) T⟩

end Specie.Block.MatRestAll
