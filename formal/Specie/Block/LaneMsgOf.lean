import Specie.Block.Assembly
import Specie.Machines.BlockPermLift
import Specie.Block.LaneMsg

/-!
Derives the message-lane fidelity statement from a block's own record.
At every lane segment TXMSG on row s+18 equals tx_message of DIGACC on row s+2, using the digest
and change-word permutation blocks together with the instantiation pins.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.LaneMsgOf

open Specie.Machines.CompletenessAtBlock Specie.Machines.WitnessSel Specie.Protocol

theorem col_3192 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r k : Nat) (hk : k < 12) :
    Specie.Machines.ColBuilder.col (3192 + k) fr pp pub r = fr r (3192 + k) := by
  interval_cases k <;> rfl

/-- At every lane segment TXMSG on row s+18 is tx_message(DIGACC) on row s+2. -/
theorem lane_msg_of_block {Sig : Type} (H : Prim) (parent hdr : Header) (b : Body Sig) (A : Specie.Gen.PubOfBlock.PubAux)
    (T segs h n pl ld sel : Nat) (rest : Specie.Gen.WitnessBool.SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : Specie.Block.Assembly.DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hT : segs * h < T)
    (Cc : Specie.Machines.LiftCore.CanonCells (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (B : Specie.Machines.BlockPermLift.BlockPermBlocks (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (Q : Params) (height : Int) (hdom : Q.DOM_DIGEST = 1397773400)
    (hnet0 : pubB H parent hdr b A 164 = lo16 Q.netId) (hnet1 : pubB H parent hdr b A 165 = hi16 Q.netId)
    (hfork : Q.forkIdAt height = 0) (hlot : lastOutTag Q = Specie.Machines.LockAuth.lastOutW)
    (same : H.txMessage = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ)
    (hmsg : rest.dMSG = Specie.Machines.SigLanes.msgLaneTx Q height H b (segSpecsOf H b) h) :
    ∀ s, s % h = 0 → s + h ≤ segs * h →
      (frB H b h pl ld sel rest wired) (s + 2) 3458 = 1 →
      Specie.Machines.LockAuth.word (tB T segs h n H parent hdr b A pl ld sel rest wired) (s + 18) 3948
        = Specie.Machines.MsgLane.txMessage Specie.Machines.ExpandLiftRaw.EZ Specie.Poseidon2.PZ
            (Specie.Machines.LockAuth.word (tB T segs h n H parent hdr b A pl ld sel rest wired) (s + 2) 2989) := by
  intro s hs hsh hf
  obtain ⟨q, rfl⟩ : ∃ q, s = q * h := ⟨s / h, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hs)).symm⟩
  have F := Specie.Block.Assembly.recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have PR := placeRec_at_block H b h pl ld sel rest hcb (by have := F.hh; omega) htx hbr hcb2
  have D : Specie.Block.DigWords.IsDig.DigHyp H b T segs h n (selB H b h pl ld sel rest) wired (pubB H parent hdr b A) rest.dINO Q height :=
    { F := F
      hpl := PR
      hS2 := rfl
      hS3 := rfl
      hw0 := rfl
      hcp := rfl
      hsh := fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩
      hT := hT
      hcw := Specie.Machines.BlockPermLift.cw_perm_of_blocks Cc B
      hdig := fun r hr => by
        funext i
        have := Specie.Machines.BlockPermLift.dig_perm_of_blocks Cc B r hr
        have hi := congrFun this i
        simp only [Specie.Machines.LockAuth.word, Specie.Machines.ConstructProbe.traceOfFree, Specie.Machines.DigestSpend.main_col] at hi
        rw [col_3192 _ _ _ _ _ i.isLt] at hi
        exact hi
      hdom := hdom
      hnet0 := hnet0
      hnet1 := hnet1
      hfork := hfork
      hlot := hlot }
  exact Specie.Block.LaneMsg.Fidelity.lane_msg_at D hmsg same q hf

end Specie.Block.LaneMsgOf
