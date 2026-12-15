import Specie.Machines.CompletenessAtBlock
import Specie.Machines.DigestMR
import Specie.Machines.OpWeld
import Specie.Machines.BdWeld
import Specie.Block.OwnWeld
import Specie.Block.MsgWeld
import Specie.Block.OwnerEq
import Specie.Machines.GateLedger
import Specie.Block.LaneTxmsg
import Specie.Machines.CbWeld
import Specie.Block.RailGates
import Specie.Block.SlastOutSat
import Specie.Block.RpRail
import Specie.Block.SmallSat
import Specie.Block.AmountSat
import Specie.Block.CapSat
import Specie.Block.HeadSat
import Specie.Block.ExpirySat
import Specie.Block.EmissionSat
import Specie.Block.SecSat
import Specie.Block.FeeGlue
import Specie.Block.EmissionPub
import Specie.Block.ConsSat
import Specie.Block.ConsRows
import Specie.Block.AcbSat
import Specie.Block.BridgeWeldRows
import Specie.Block.FeeCeilRows
import Specie.Block.FloorRows
import Specie.Block.LockFloorRows

/-!
Assembles the digest welds and the remaining gate families at the block's own trace.

RecFacts, the premises the digest lemmas share, holds of the block's record selB: op predicates,
placement lanes, INO cells and nullifier lanes are the record's own definitions, and the segment
grammar, coinbase count and decoder slot ranges come from the block. The honest wiring of the two
perm blocks the digest lemmas read (72 and 2443) is what the terminal theorem obtains from
honest_wired. Each *_B theorem then states that one family of AIR gates is satisfied on the
block's constructed trace; digest_residuals packages the three digest-weld residual lists.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.Assembly

open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.CompletenessAtBlock Specie.Machines.DigestSpend

theorem recFacts_B {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) (T segs h n pl ld sel : Nat) (rest : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row)
    (hh32 : h = 32) (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (hB : Specie.Machines.DecodeRefinement.BodyRanges b)
    (hW : ∀ r, wired 72 r = Specie.Machines.PermWired.wired_72
        (fun r' c => Specie.Machines.ColBuilder.col c (frOf (witOf (selB H b h pl ld sel rest)) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (hW2443 : ∀ r, wired 2443 r = Specie.Machines.PermWired.wired_2443
        (fun r' c => Specie.Machines.ColBuilder.col c (frOf (witOf (selB H b h pl ld sel rest)) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (hmat : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      ∃ aw ow sl : Specie.Machines.LockAuth.Word, (∃ amt, aw = Specie.Protocol.amountWord amt) ∧ a.right = H.P (H.P aw ow) sl
        ∧ (∀ l, l < 24 → rest.dINO (j * h) l = if l < 12 then wlimb aw l else wlimb ow (l - 12))
        ∧ (∀ l, l < 24 → rest.dINO (j * h + 1) l = if l < 12 then wlimb (H.P aw ow) l else wlimb sl (l - 12))) :
    RecFacts H b T segs h n (selB H b h pl ld sel rest) wired pub rest.dINO := by
  have h19 : 19 ≤ h := by omega
  have hbrx := hbr
  have PR := placeRec_at_block H b h pl ld sel rest hcb h19 htx hbr hcb2
  refine ⟨opPreds_at_block H b h pl ld sel rest, h19, hcb, hcb2, hseg, rfl, ?_, PR.loW, PR.hiW, fun _ _ _ => rfl, hHP, hW,
    htx, hW2443, ?_, hmat, hB, hh32, rfl⟩
  · intro r hr
    change (if hasBlockSlot (segSpecsOf H b) h r then slotBit (segSpecsOf H b) h r else rest.pBIT r) = slotBit (segSpecsOf H b) h r
    simp [hr]
  · intro j nf hj i hi l
    show nfOf H b h rest.dNF (j * h + i) l = wlimb nf l
    simp [nfOf, Specie.Machines.SlotBits.seg_div h j i hi, hj]

open Specie.Trace Specie.Machines.LockAuth in
/-- The four perm-faithfulness facts the digest welds read, from the perm blocks and canonical cells. -/
theorem faith_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : Specie.Machines.BlockPermLift.BlockPermBlocks2 t) :
    Specie.Machines.OpDigest.OpPermFaithful t Specie.Poseidon2.PZ ∧ Specie.Machines.BridgeOpFold.BdPermFaithful t Specie.Poseidon2.PZ
    ∧ (∀ r, r < t.T → word t r 1496 = Specie.Poseidon2.PZ (word t r 1293) (word t r 12))
    ∧ (∀ r, r < t.T → word t r 1735 = Specie.Poseidon2.PZ (word t r 1532) (word t r 1520)) :=
  ⟨Specie.Machines.BlockPermLift.op_perm_of_blocks C B, Specie.Machines.BlockPermLift.bd_perm_of_blocks C B,
   fun r hr => by simpa using Specie.Machines.PermFaithful.block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.owner r hr)),
   fun r hr => by simpa using Specie.Machines.PermFaithful.block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.msg r hr))⟩

section welds

open Specie.Gen.PubOfBlock Specie.Machines.LockAuth Specie.Machines.ConstructProbe

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

open Specie.Extracted in
theorem weld_bridge_gates (F : RecFacts H b T segs h n s wired pub rest) (hT : segs * h < T) (hL : (segSpecsOf H b).length ≤ segs)
    (FO : Specie.Machines.OpDigest.OpPermFaithful (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Poseidon2.PZ)
    (FB : Specie.Machines.BridgeOpFold.BdPermFaithful (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Poseidon2.PZ)
    (hpub : ∀ i : Fin 12, pub (120 + i.val) = lb ((Specie.Machines.BdWeld.bdLeaves H b).foldl Specie.Poseidon2.PZ ZERO) i.val) :
    Specie.Lift.SatAllModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [BridgeOpDigest.ogc12, BridgeOpDigest.ogc13, BridgeOpDigest.ogc14, BridgeOpDigest.ogc15, BridgeOpDigest.ogc16, BridgeOpDigest.ogc17, BridgeOpDigest.ogc18, BridgeOpDigest.ogc19, BridgeOpDigest.ogc20, BridgeOpDigest.ogc21, BridgeOpDigest.ogc22, BridgeOpDigest.ogc23] := by
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 0 (by omega)
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 1 (by omega)
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 2 (by omega)
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 3 (by omega)
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 4 (by omega)
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 5 (by omega)
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 6 (by omega)
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 7 (by omega)
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 8 (by omega)
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 9 (by omega)
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 10 (by omega)
  · exact Specie.Machines.BdWeld.weld_bridge F hT hL FO FB hpub 11 (by omega)

open Specie.Extracted in
theorem weld_owner_gates (F : RecFacts H b T segs h n s wired pub rest) (hT : segs * h < T) (hL : (segSpecsOf H b).length ≤ segs)
    (FOw : ∀ r, r < T → word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1496
      = Specie.Poseidon2.PZ (word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1293)
          (word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 12))
    (hpub : ∀ i : Fin 12, pub (54 + i.val) = lb ((Specie.Block.OwnWeld.ownerLeaves H b).foldl Specie.Poseidon2.PZ ZERO) i.val) :
    Specie.Lift.SatAllModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [AuthSeam.ogc60, AuthSeam.ogc61, AuthSeam.ogc62, AuthSeam.ogc63, AuthSeam.ogc64, AuthSeam.ogc65, AuthSeam.ogc66, AuthSeam.ogc67, AuthSeam.ogc68, AuthSeam.ogc69, AuthSeam.ogc70, AuthSeam.ogc71] := by
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 0 (by omega)
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 1 (by omega)
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 2 (by omega)
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 3 (by omega)
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 4 (by omega)
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 5 (by omega)
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 6 (by omega)
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 7 (by omega)
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 8 (by omega)
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 9 (by omega)
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 10 (by omega)
  · exact Specie.Block.OwnWeld.weld_owner F hT hL FOw hpub 11 (by omega)

open Specie.Extracted in
theorem weld_msg_gates (F : RecFacts H b T segs h n s wired pub rest) (hT : segs * h < T) (hL : (segSpecsOf H b).length ≤ segs)
    (FM : ∀ r, r < T → word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1735
      = Specie.Poseidon2.PZ (word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1532)
          (word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) r 1520))
    (hpub : ∀ i : Fin 12, pub (78 + i.val) = lb ((Specie.Block.MsgWeld.msgLeaves s.dMSG (segSpecsOf H b) h).foldl Specie.Poseidon2.PZ ZERO) i.val) :
    Specie.Lift.SatAllModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [AuthSeam.ogc72, AuthSeam.ogc73, AuthSeam.ogc74, AuthSeam.ogc75, AuthSeam.ogc76, AuthSeam.ogc77, AuthSeam.ogc78, AuthSeam.ogc79, AuthSeam.ogc80, AuthSeam.ogc81, AuthSeam.ogc82, AuthSeam.ogc83] := by
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 0 (by omega)
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 1 (by omega)
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 2 (by omega)
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 3 (by omega)
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 4 (by omega)
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 5 (by omega)
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 6 (by omega)
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 7 (by omega)
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 8 (by omega)
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 9 (by omega)
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 10 (by omega)
  · exact Specie.Block.MsgWeld.weld_msg F hT hL FM hpub 11 (by omega)

end welds

section pubcells

open Specie.Gen.PubOfBlock

theorem pub_op_lane (V : PubVals) (i : Fin 12) : pubOf V (42 + i.val) = lb V.opDigest i.val := by
  fin_cases i <;> rfl
theorem pub_own_lane (V : PubVals) (i : Fin 12) : pubOf V (54 + i.val) = lb V.ownerDigest i.val := by
  fin_cases i <;> rfl
theorem pub_msg_lane (V : PubVals) (i : Fin 12) : pubOf V (78 + i.val) = lb V.msgDigest i.val := by
  fin_cases i <;> rfl
theorem pub_ccb_lane (V : PubVals) (i : Fin 12) : pubOf V (26 + i.val) = lb V.ccb i.val := by
  fin_cases i <;> rfl
theorem pub_ccb1_lane (V : PubVals) (i : Fin 12) : pubOf V (132 + i.val) = lb V.ccb1 i.val := by
  fin_cases i <;> rfl
theorem pub_bd_lane (V : PubVals) (i : Fin 12) : pubOf V (120 + i.val) = lb V.bridgeOpDigest i.val := by
  fin_cases i <;> rfl

end pubcells

open Specie.Extracted in
/-- The four digest welds (op, bridge-op, two auth-seam) hold at the block's trace. -/
theorem digest_welds_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (hh32 : h = 32) (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hT : segs * h < T)
    (hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y)
    (hB : Specie.Machines.DecodeRefinement.BodyRanges b)
    (hW : ∀ r, wired 72 r = Specie.Machines.PermWired.wired_72
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hW2443 : ∀ r, wired 2443 r = Specie.Machines.PermWired.wired_2443
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hmat : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      ∃ aw ow sl : Specie.Machines.LockAuth.Word, (∃ amt, aw = Specie.Protocol.amountWord amt) ∧ a.right = H.P (H.P aw ow) sl
        ∧ (∀ l, l < 24 → rest.dINO (j * h) l = if l < 12 then wlimb aw l else wlimb ow (l - 12))
        ∧ (∀ l, l < 24 → rest.dINO (j * h + 1) l = if l < 12 then wlimb (H.P aw ow) l else wlimb sl (l - 12)))
    (C : Specie.Machines.LiftCore.CanonCells (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (B2 : Specie.Machines.BlockPermLift.BlockPermBlocks2 (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (hAm : A.msgDigest = ((Specie.Block.MsgWeld.msgLeaves (selB H b h pl ld sel rest).dMSG (segSpecsOf H b) h).foldl Specie.Poseidon2.PZ Specie.Machines.LockAuth.ZERO))
    (hAb : A.bridgeOpDigest = ((Specie.Machines.BdWeld.bdLeaves H b).foldl Specie.Poseidon2.PZ Specie.Machines.LockAuth.ZERO)) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired)
        [Specie.Extracted.OpDigest.ogc12, Specie.Extracted.OpDigest.ogc13, Specie.Extracted.OpDigest.ogc14, Specie.Extracted.OpDigest.ogc15, Specie.Extracted.OpDigest.ogc16, Specie.Extracted.OpDigest.ogc17, Specie.Extracted.OpDigest.ogc18, Specie.Extracted.OpDigest.ogc19,
         Specie.Extracted.OpDigest.ogc20, Specie.Extracted.OpDigest.ogc21, Specie.Extracted.OpDigest.ogc22, Specie.Extracted.OpDigest.ogc23]
    ∧ Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired)
        [BridgeOpDigest.ogc12, BridgeOpDigest.ogc13, BridgeOpDigest.ogc14, BridgeOpDigest.ogc15, BridgeOpDigest.ogc16, BridgeOpDigest.ogc17,
         BridgeOpDigest.ogc18, BridgeOpDigest.ogc19, BridgeOpDigest.ogc20, BridgeOpDigest.ogc21, BridgeOpDigest.ogc22, BridgeOpDigest.ogc23]
    ∧ Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired)
        [AuthSeam.ogc60, AuthSeam.ogc61, AuthSeam.ogc62, AuthSeam.ogc63, AuthSeam.ogc64, AuthSeam.ogc65, AuthSeam.ogc66, AuthSeam.ogc67,
         AuthSeam.ogc68, AuthSeam.ogc69, AuthSeam.ogc70, AuthSeam.ogc71]
    ∧ Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired)
        [AuthSeam.ogc72, AuthSeam.ogc73, AuthSeam.ogc74, AuthSeam.ogc75, AuthSeam.ogc76, AuthSeam.ogc77, AuthSeam.ogc78, AuthSeam.ogc79,
         AuthSeam.ogc80, AuthSeam.ogc81, AuthSeam.ogc82, AuthSeam.ogc83] := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) hh32 hcb hcb2 htx hbr hseg hHP hB hW hW2443 hmat
  obtain ⟨FO, FB, FOw, FM⟩ := faith_of_blocks C B2
  have hP : H.P = Specie.Poseidon2.PZ := funext fun x => funext fun y => hHP x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Specie.Machines.OpWeld.weld_gates F hT hseg FO (fun i => ?_)
    show Specie.Gen.PubOfBlock.pubOf (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) (42 + i.val) = _
    rw [pub_op_lane]
    show Specie.Gen.PubOfBlock.lb ((Specie.Protocol.opTable H b).foldl H.P Specie.Machines.LockAuth.ZERO) i.val = _
    rw [hP]
  · refine weld_bridge_gates F hT hseg FO FB (fun i => ?_)
    show Specie.Gen.PubOfBlock.pubOf (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) (120 + i.val) = _
    rw [pub_bd_lane]
    show Specie.Gen.PubOfBlock.lb A.bridgeOpDigest i.val = _
    rw [hAb]
  · refine weld_owner_gates F hT hseg FOw (fun i => ?_)
    show Specie.Gen.PubOfBlock.pubOf (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) (54 + i.val) = _
    rw [pub_own_lane]
    show Specie.Gen.PubOfBlock.lb ((Specie.Gen.PubOfBlock.deleteOwners b).foldl H.P Specie.Machines.LockAuth.ZERO) i.val = _
    rw [hP, Specie.Block.OwnerEq.ownerLeaves_eq]
  · refine weld_msg_gates F hT hseg FM (fun i => ?_)
    show Specie.Gen.PubOfBlock.pubOf (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) (78 + i.val) = _
    rw [pub_msg_lane]
    show Specie.Gen.PubOfBlock.lb A.msgDigest i.val = _
    rw [hAm]

theorem hwOf_pubB {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) :
    Specie.Machines.CbWeld.hwOf (pubB H parent hdr b A) = (fun i : Fin 12 => if i.val = 0 then hdr.height else 0) := by
  funext i
  unfold Specie.Machines.CbWeld.hwOf
  by_cases h0 : i.val = 0
  · simp only [h0, if_true]
    have e1 : pubB H parent hdr b A 118 = Specie.Protocol.lo16 hdr.height :=
      (Specie.Gen.PubOfBlock.pub_118 (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A)).trans rfl
    have e2 : pubB H parent hdr b A 119 = Specie.Protocol.hi16 hdr.height :=
      (Specie.Gen.PubOfBlock.pub_119 (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A)).trans rfl
    rw [e1, e2]
    simp only [Specie.Protocol.lo16, Specie.Protocol.hi16]
    exact Int.emod_add_mul_ediv hdr.height 65536
  · simp [h0]

/-- The salt perms' wiring and formulas follow from honest wiring and the instantiation pin. -/
theorem cbPremises_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (hCS : ∀ (ht : Int) (k : Nat), H.coinbaseSalt ht k = Specie.Poseidon2.PZ (fun i => if i.val = 0 then ht else 0) (Specie.Machines.BlockPermLift.indexW k))
    (hs0 : ∀ c ∈ b.coinbase[0]?, c.salt = H.coinbaseSalt hdr.height 0)
    (hs1 : ∀ c ∈ b.coinbase[1]?, c.salt = H.coinbaseSalt hdr.height 1)
    (hW4158 : ∀ r, wired 4158 r = Specie.Machines.PermWired.wired_4158
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (hW4609 : ∀ r, wired 4609 r = Specie.Machines.PermWired.wired_4609
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r) :
    Specie.Machines.CbWeld.CbPremises H b segs h n (selB H b h pl ld sel rest) wired (pubB H parent hdr b A) := by
  refine ⟨hW4158, hW4609, fun c hc => ?_, fun c hc => ?_⟩
  · have hi0 : Specie.Machines.BlockPermLift.indexW 0 = Specie.Machines.LockAuth.ZERO := by
      funext i; simp [Specie.Machines.BlockPermLift.indexW, Specie.Machines.LockAuth.ZERO]
    rw [hs0 c hc, hCS, hwOf_pubB, hi0]
  · rw [hs1 c hc, hCS, hwOf_pubB]

/-- Premises the digest welds add to the terminal theorem: Poseidon2 compression, wiring, digests. -/
structure DigestPremises {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) : Prop where
  hh32 : h = 32
  hHP : ∀ x y, H.P x y = Specie.Poseidon2.PZ x y
  hB : Specie.Machines.DecodeRefinement.BodyRanges b
  hW : ∀ r, wired 72 r = Specie.Machines.PermWired.wired_72
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r
  hW2443 : ∀ r, wired 2443 r = Specie.Machines.PermWired.wired_2443
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r
  hmat : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      ∃ aw ow sl : Specie.Machines.LockAuth.Word, (∃ amt, aw = Specie.Protocol.amountWord amt) ∧ a.right = H.P (H.P aw ow) sl
        ∧ (∀ l, l < 24 → rest.dINO (j * h) l = if l < 12 then wlimb aw l else wlimb ow (l - 12))
        ∧ (∀ l, l < 24 → rest.dINO (j * h + 1) l = if l < 12 then wlimb (H.P aw ow) l else wlimb sl (l - 12))
  hAm : A.msgDigest = ((Specie.Block.MsgWeld.msgLeaves (selB H b h pl ld sel rest).dMSG (segSpecsOf H b) h).foldl Specie.Poseidon2.PZ Specie.Machines.LockAuth.ZERO)
  hAb : A.bridgeOpDigest = ((Specie.Machines.BdWeld.bdLeaves H b).foldl Specie.Poseidon2.PZ Specie.Machines.LockAuth.ZERO)
  cb : Specie.Machines.CbWeld.CbPremises H b segs h n (selB H b h pl ld sel rest) wired (pubB H parent hdr b A)
  hW1774 : ∀ r, wired 1774 r = Specie.Machines.PermWired.wired_1774
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r
  hW2001 : ∀ r, wired 2001 r = Specie.Machines.PermWired.wired_2001
        (fun r' c => Specie.Machines.ColBuilder.col c (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r')
        (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r

open Specie.Extracted in
/-- The completeness-direction rail gates (row-1 seam, coinbase commitment) hold. -/
theorem rail_extra_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hT : segs * h < T)
    (st0 : Specie.Protocol.State) (fs : Nat → Nat)
    (RI : Specie.Block.RailGates.RailIn H b segs h n (selB H b h pl ld sel rest) wired (pubB H parent hdr b A) st0 fs) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.completeness_extra_state_rail := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  obtain ⟨c0, hc0⟩ : ∃ c, b.coinbase[0]? = some c := by
    cases hb : b.coinbase with
    | nil => rw [hb] at hcb; simp at hcb
    | cons c cs => exact ⟨c, by simp [hb]⟩
  have hp0 : ∀ i, i < 12 → pubB H parent hdr b A (26 + i) = Specie.Gen.PubOfBlock.lb (Specie.Protocol.commit H c0) i := by
    intro i hi
    have := pub_ccb_lane (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) ⟨i, hi⟩
    simp only at this
    show Specie.Gen.PubOfBlock.pubOf (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) (26 + i) = _
    rw [this]
    have : (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A).ccb = Specie.Protocol.commit H c0 := by
      show (match b.coinbase with | c :: _ => Specie.Protocol.commit H c | [] => Specie.Machines.LockAuth.ZERO) = _
      cases hb : b.coinbase with
      | nil => rw [hb] at hcb; simp at hcb
      | cons c cs => rw [hb] at hc0; simp at hc0; rw [hc0]
    rw [this]
  have rr := Specie.Machines.RailRow1.rail_row1_gates F hT
  have rg := Specie.Block.RailGates.rail_gates_sat F RI.hW287 st0 fs RI.RR RI.hnd RI.hdel RI.hins RI.hfs RI.hslot RI.hpub
  have cb1_case : ∀ i, i < 12 → Specie.Lift.SatModP (tB T segs h n H parent hdr b A pl ld sel rest wired)
      (fun l n lp np pub_ FIRST LAST TRANS => (l 4824) * ((l (263 + i)) - (pub_ (132 + i)))) := by
    intro i hi
    by_cases h2 : 2 ≤ b.coinbase.length
    · obtain ⟨c1, hc1⟩ : ∃ c, b.coinbase[1]? = some c := by
        cases hb : b.coinbase with
        | nil => rw [hb] at h2; simp at h2
        | cons c cs => cases cs with
          | nil => rw [hb] at h2; simp at h2
          | cons d ds => exact ⟨d, by simp [hb]⟩
      have hp1 : ∀ i, i < 12 → pubB H parent hdr b A (132 + i) = Specie.Gen.PubOfBlock.lb (Specie.Protocol.commit H c1) i := by
        intro i hi
        have := pub_ccb1_lane (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) ⟨i, hi⟩
        simp only at this
        show Specie.Gen.PubOfBlock.pubOf (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A) (132 + i) = _
        rw [this]
        have : (Specie.Gen.PubOfBlock.pubValsOf H parent hdr b A).ccb1 = Specie.Protocol.commit H c1 := by
          show (match b.coinbase with | _ :: c :: _ => Specie.Protocol.commit H c | _ => Specie.Machines.LockAuth.ZERO) = _
          cases hb : b.coinbase with
          | nil => rw [hb] at h2; simp at h2
          | cons c cs => cases cs with
            | nil => rw [hb] at h2; simp at h2
            | cons d ds => rw [hb] at hc1; simp at hc1; rw [hc1]
        rw [this]
      exact Specie.Machines.CbWeld.cb1_weld F DP.cb hT c1 hc1 hp1 i hi
    · exact Specie.Machines.CbWeld.cb1_weld_none F h2 i
  intro g hg
  simp only [Specie.Machines.GateLedger.completeness_extra_state_rail, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rr.1
  · exact rr.2
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 0 (by omega)
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 1 (by omega)
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 2 (by omega)
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 3 (by omega)
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 4 (by omega)
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 5 (by omega)
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 6 (by omega)
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 7 (by omega)
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 8 (by omega)
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 9 (by omega)
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 10 (by omega)
  · exact Specie.Machines.CbWeld.cb0_weld F DP.cb hT c0 hc0 hp0 11 (by omega)
  · exact cb1_case 0 (by omega)
  · exact cb1_case 1 (by omega)
  · exact cb1_case 2 (by omega)
  · exact cb1_case 3 (by omega)
  · exact cb1_case 4 (by omega)
  · exact cb1_case 5 (by omega)
  · exact cb1_case 6 (by omega)
  · exact cb1_case 7 (by omega)
  · exact cb1_case 8 (by omega)
  · exact cb1_case 9 (by omega)
  · exact cb1_case 10 (by omega)
  · exact cb1_case 11 (by omega)
  · exact rg.1.1
  · exact rg.1.2.1
  · exact rg.1.2.2.1
  · exact rg.1.2.2.2.1
  · exact rg.1.2.2.2.2.1
  · exact rg.1.2.2.2.2.2.1
  · exact rg.1.2.2.2.2.2.2.1
  · exact rg.1.2.2.2.2.2.2.2.1
  · exact rg.1.2.2.2.2.2.2.2.2.1
  · exact rg.1.2.2.2.2.2.2.2.2.2.1
  · exact rg.1.2.2.2.2.2.2.2.2.2.2.1
  · exact rg.1.2.2.2.2.2.2.2.2.2.2.2

open Specie.Extracted in
/-- The two witnessed INO lanes of the rail mux are (1 - bit) * latch + bit * sib on a fold row. -/
theorem rail_mux_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hT : segs * h < T)
    (st0 : Specie.Protocol.State) (fs : Nat → Nat)
    (RI : Specie.Block.RailGates.RailIn H b segs h n (selB H b h pl ld sel rest) wired (pubB H parent hdr b A) st0 fs) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_state_rail_mux := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have rg := Specie.Block.RailGates.rail_gates_sat F RI.hW287 st0 fs RI.RR RI.hnd RI.hdel RI.hins RI.hfs RI.hslot RI.hpub
  intro g hg
  simp only [Specie.Machines.GateLedger.residual_state_rail_mux, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact rg.2.1
  · exact rg.2.2

open Specie.Extracted in
/-- The 24 slastout gates hold: last-output accumulators are A * ((1 - s) * out + s * alt). -/
theorem slastout_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_slastout := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  exact Specie.Block.SlastOutSat.slastout_sat F (fun r => by
    show Specie.Block.SlastOutSat.Bit (if hasNextAt (segSpecsOf H b) h r then (1 : Int) else 0)
    exact Specie.Block.SlastOutSat.ite_bit _)

open Specie.Extracted in
/-- The 12 op_structure gates hold: on a flagged last fold row the rail output is the parent root. -/
theorem op_structure_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (st0 : Specie.Protocol.State) (fs : Nat → Nat)
    (RI : Specie.Block.RailGates.RailIn H b segs h n (selB H b h pl ld sel rest) wired (pubB H parent hdr b A) st0 fs) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_op_structure := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  exact Specie.Block.RpRail.op_structure_sat F RI

theorem block_load_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_block_load :=
  Specie.Block.SmallSat.block_load_sat _ _ _

theorem acb_bind_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_acb_bind_gates :=
  Specie.Block.SmallSat.acb_bind_sat (T := T) _ segs h n _ (fun r => Specie.Block.SmallSat.col_unb4608 _ _ _ r)

/-- The two Amount gates hold: INO amount limbs at non-register segment starts are 16-bit. -/
theorem amount_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (hcbA : ∀ c ∈ b.coinbase, 0 ≤ c.amount ∧ c.amount ≤ 4294967295)
    (htxA : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (hrelA : ∀ r ∈ b.releases, 0 ≤ (Specie.Protocol.releaseCoin H r).amount ∧ (Specie.Protocol.releaseCoin H r).amount ≤ 4294967295)
    (hmatR : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      0 ≤ rest.dINO (j * h) 0 ∧ rest.dINO (j * h) 0 < 65536 ∧ 0 ≤ rest.dINO (j * h) 1 ∧ rest.dINO (j * h) 1 < 65536) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_amount_gates := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  exact Specie.Block.AmountSat.amount_sat F (Specie.Block.AmountSat.amtR_all H b hcbA htxA hrelA) hmatR

/-- The two Cap gates hold: input and output counts are at most 32. -/
theorem cap_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : (selB H b h pl ld sel rest).dSTXEW = stxewAt (segSpecsOf H b) h) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_cap_gates := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  exact Specie.Block.CapSat.cap_sat F (fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩) hbound hstx

/-- The two HeadCounts gates hold: end-window counters equal the head's n_in and n_out. -/
theorem head_counts_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (hstx : (selB H b h pl ld sel rest).dSTXEW = stxewAt (segSpecsOf H b) h) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_head_counts := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  exact Specie.Block.HeadSat.head_counts_sat F (fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩) hstx rfl

/-- The three ExpiryFull gates hold: at a transaction start expiry >= height. -/
theorem expiry_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (hpos : 0 ≤ hdr.height)
    (hexp : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx → hdr.height ≤ tx.expiry ∧ tx.expiry ≤ 4294967295) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_expiry := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  exact Specie.Block.ExpirySat.expiry_sat F rfl hdr.height hpos ⟨rfl, rfl⟩ hexp

/-- The emission and security-fee division gates hold. -/
theorem emission_all_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (hpos : 0 ≤ hdr.height) (hmax : hdr.height ≤ 4294967295)
    (hEm : H.emission hdr.height = 50000000 / 2 ^ (hdr.height / 210000).toNat)
    (hcbA : ∀ c ∈ b.coinbase, 0 ≤ c.amount ∧ c.amount ≤ 4294967295)
    (htxA : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (hrelA : ∀ r ∈ b.releases, 0 ≤ (Specie.Protocol.releaseCoin H r).amount ∧ (Specie.Protocol.releaseCoin H r).amount ≤ 4294967295)
    (hmatR : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
      0 ≤ rest.dINO (j * h) 0 ∧ rest.dINO (j * h) 0 < 65536 ∧ 0 ≤ rest.dINO (j * h) 1 ∧ rest.dINO (j * h) 1 < 65536)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : (selB H b h pl ld sel rest).dSTXEW = stxewAt (segSpecsOf H b) h) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_emission_gates
    ∧ Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_emission_cmp
    ∧ Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_sec_div := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hs := Specie.Block.EmissionSat.emission_height_sat (T := T) (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf (selB H b h pl ld sel rest)) wired)
    (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) hdr.height hpos hmax ⟨rfl, rfl⟩
  have hv := Specie.Block.SecSat.sec_sat F (Specie.Block.AmountSat.amtR_all H b hcbA htxA hrelA) hmatR (fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩) hbound hstx
    hdr.height hpos ⟨rfl, rfl⟩
  have hpw := Specie.Block.EmissionPub.emission_pub_sat (T := T) (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf (selB H b h pl ld sel rest)) wired)
    (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) hdr.height hpos (by show hdr.height % 65536 + 65536 * (hdr.height / 65536) = hdr.height; omega)
    (by show Specie.Protocol.lo16 (H.emission hdr.height) = _; rw [hEm]; rfl)
    (by show Specie.Protocol.hi16 (H.emission hdr.height) = _; rw [hEm]; rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [Specie.Machines.GateLedger.residual_emission_gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hs _ (by simp)
    · exact hs _ (by simp)
    · exact hs _ (by simp)
    · exact hpw _ (by simp)
    · exact hpw _ (by simp)
  · intro g hg
    simp only [Specie.Machines.GateLedger.residual_emission_cmp, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hs _ (by simp)
    · exact hv _ (by simp)
    · exact hv _ (by simp)
    · exact hs _ (by simp)
    · exact hs _ (by simp)
  · intro g hg
    simp only [Specie.Machines.GateLedger.residual_sec_div, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl
    exact hv _ (by simp)

/-- The seven FeeDeriv gates hold: the schoolbook product behind fee = floor(baseFee * vsize / 7527). -/
theorem fee_deriv_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : (selB H b h pl ld sel rest).dSTXEW = stxewAt (segSpecsOf H b) h)
    (hbf0 : 0 ≤ hdr.baseFee) (hbf1 : hdr.baseFee ≤ 4294967295)
    (hfeeTx : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      hdr.baseFee * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527 < 4294967296) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.completeness_extra_fee_deriv_gates := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hs := Specie.Block.FeeGlue.fee_sat F (fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩) hbound hstx rfl rfl hdr.baseFee hbf0 hbf1 ⟨rfl, rfl⟩ hfeeTx
  intro g hg
  apply hs g
  simp only [Specie.Machines.GateLedger.completeness_extra_fee_deriv_gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg ⊢
  tauto

/-- The two conservation gates hold. -/
theorem cons_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : (selB H b h pl ld sel rest).dSTXEW = stxewAt (segSpecsOf H b) h)
    (hpos : 0 ≤ hdr.height) (hbf0 : 0 ≤ hdr.baseFee) (hbf1 : hdr.baseFee ≤ 4294967295)
    (htxA : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (hfeeTx : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      hdr.baseFee * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527 < 4294967296)
    (hcons : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      (tx.inputs.map (fun x => x.coin.amount)).sum - (tx.outputs.map (fun x => x.coin.amount)).sum - Specie.Block.ConsRows.tailAmt tx.kind
        = hdr.baseFee * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
          + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527
          + (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight hdr.height / 10000) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_cons_gates := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hs := Specie.Block.ConsRows.cons_sat F (fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩) hbound hstx
    (Specie.Machines.CompletenessAtBlock.opPreds_at_block H b h pl ld sel rest) rfl rfl htxA hdr.height hpos ⟨rfl, rfl⟩ hdr.baseFee hbf0 hbf1 ⟨rfl, rfl⟩ hfeeTx hcons
  intro g hg
  apply hs g
  simpa [Specie.Machines.GateLedger.residual_cons_gates] using hg

/-- The two ACB balance gates hold: coinbase sums, emission and fees cancel at the last row. -/
theorem acb_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hseg2 : 2 ≤ segs)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : (selB H b h pl ld sel rest).dSTXEW = stxewAt (segSpecsOf H b) h)
    (hpos : 0 ≤ hdr.height)
    (hIA : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx → ∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295)
    (hce : (b.coinbase.map (fun c => c.amount)).sum
      = H.emission hdr.height + (b.txs.map (fun tx => (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight hdr.height / 10000)).sum
        + (b.releases.map (fun a => a.gross-a.net)).sum)
    (hntx : b.txs.length ≤ 1024) (hrel : b.releases.length ≤ 32)
    (feeBound : ∀ a ∈ b.releases, 0 ≤ a.gross-a.net ∧ a.gross-a.net < 4294967296) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_acb_cmp := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hs := Specie.Block.AcbSat.acb_sat F (fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩) hbound hstx hseg2 hIA hdr.height hpos
    (by show hdr.height % 65536 + 65536 * (hdr.height / 65536) = hdr.height; omega) (H.emission hdr.height) ⟨rfl, rfl⟩ hce hntx hrel rfl feeBound
  intro g hg
  apply hs g
  simpa [Specie.Machines.GateLedger.residual_acb_cmp] using hg

/-- The bridge last-weld gates hold: tx-side and lock-segment digest registers agree. -/
theorem bridge_welds_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (hpl : PlaceRec (segSpecsOf H b) h (selB H b h pl ld sel rest)) (hT : segs * h < T) (hT1 : 1 ≤ T) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_bridge_welds := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hw := Specie.Block.BridgeWeldRows.lkd_eq_lk2d F hpl (fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩) DP.hh32 hT rfl rfl DP.hW1774 DP.hW2001
  have hs := Specie.Block.BridgeWeldAlg.weld_alg (T := T) _ _ _ hT1
    ⟨hw 0 (by norm_num), hw 1 (by norm_num), hw 2 (by norm_num), hw 3 (by norm_num), hw 4 (by norm_num), hw 5 (by norm_num),
     hw 6 (by norm_num), hw 7 (by norm_num), hw 8 (by norm_num), hw 9 (by norm_num), hw 10 (by norm_num), hw 11 (by norm_num)⟩
  intro g hg
  apply hs g
  simpa [Specie.Machines.GateLedger.residual_bridge_welds] using hg

/-- The fee-ceiling gates hold. -/
theorem fee_ceil_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (hstx : (selB H b h pl ld sel rest).dSTXEW = stxewAt (segSpecsOf H b) h)
    (hpos : 0 ≤ hdr.height) (hbf0 : 0 ≤ hdr.baseFee) (hbf1 : hdr.baseFee ≤ 4294967295)
    (htxA : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (hfeeTx : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      hdr.baseFee * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527 < 4294967296)
    (hfm : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx → 0 ≤ tx.feeMax ∧ tx.feeMax ≤ 4294967295)
    (hceil : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      hdr.baseFee * (19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
        + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int)) / 7527
        + (tx.inputs.map (fun x => x.coin.amount)).sum * Specie.Machines.SecFee.bpsAtHeight hdr.height / 10000 ≤ tx.feeMax) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_fee_ceiling
    ∧ Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_fee_ceiling_unlifted := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hs := Specie.Block.FeeCeilRows.fee_ceil_sat F (fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩) hbound hstx
    (Specie.Machines.CompletenessAtBlock.opPreds_at_block H b h pl ld sel rest) rfl rfl rfl htxA hdr.height hpos ⟨rfl, rfl⟩ hdr.baseFee hbf0 hbf1 ⟨rfl, rfl⟩ hfeeTx hfm hceil
  refine ⟨?_, ?_⟩
  · intro g hg
    apply hs g
    simp only [Specie.Machines.GateLedger.residual_fee_ceiling, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg ⊢
    tauto
  · intro g hg
    apply hs g
    simp only [Specie.Machines.GateLedger.residual_fee_ceiling_unlifted, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg ⊢
    tauto

/-- The output-floor gates hold. -/
theorem floor_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (hpl : PlaceRec (segSpecsOf H b) h (selB H b h pl ld sel rest))
    (htxA : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (hfl : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx → (2 ≤ tx.outputs.length ∨ tx.kind.version = 2) → ∀ o ∈ tx.outputs, 21000 ≤ o.coin.amount)
    (relBounds : ∀ a ∈ b.releases, 21000 ≤ a.net ∧ a.net ≤ 4294967295) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_floor_cmp
    ∧ Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_floor_gates := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hs := Specie.Block.FloorRows.floor_sat F (fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩)
    (Specie.Machines.CompletenessAtBlock.opPreds_at_block H b h pl ld sel rest) hpl htxA hfl relBounds rfl
  refine ⟨?_, ?_⟩
  · intro g hg
    apply hs g
    simp only [Specie.Machines.GateLedger.residual_floor_cmp, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg ⊢
    tauto
  · intro g hg
    apply hs g
    simp only [Specie.Machines.GateLedger.residual_floor_gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg ⊢
    tauto

/-- The lock-floor gates hold: a_lock >= F_FEE + FLOOR. -/
theorem lock_floor_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs)
    (htxA : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (hlf : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx → ∀ a o mc, tx.kind = .lock a o mc → Specie.Protocol.MIN_LOCK_AMOUNT ≤ a) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_lock_floor_cmp
    ∧ Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_lock_floor_gates := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hs := Specie.Block.LockFloorRows.lock_floor_sat F (fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩)
    (Specie.Machines.CompletenessAtBlock.opPreds_at_block H b h pl ld sel rest) htxA hlf
  refine ⟨?_, ?_⟩
  · intro g hg
    apply hs g
    simp only [Specie.Machines.GateLedger.residual_lock_floor_cmp, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg ⊢
    tauto
  · intro g hg
    apply hs g
    simp only [Specie.Machines.GateLedger.residual_lock_floor_gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg ⊢
    tauto

/-- The three residual gate lists of the digest welds are discharged. -/
theorem digest_residuals {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hT : segs * h < T)
    (C : Specie.Machines.LiftCore.CanonCells (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (B2 : Specie.Machines.BlockPermLift.BlockPermBlocks2 (tB T segs h n H parent hdr b A pl ld sel rest wired))
    (hRD : Specie.Block.LaneTxmsg.TxRunData h segs (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n)) :
    Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_opdigest_gates
    ∧ Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_bridge_opdigest_gates
    ∧ Specie.Lift.SatAllModP (tB T segs h n H parent hdr b A pl ld sel rest wired) Specie.Machines.GateLedger.residual_auth_seam := by
  obtain ⟨hop, hbd, hown, hmsg⟩ := digest_welds_B H parent hdr b A T segs h n pl ld sel rest wired DP.hh32 hcb hcb2 htx hbr hseg hT DP.hHP DP.hB
    DP.hW DP.hW2443 DP.hmat C B2 DP.hAm DP.hAb
  refine ⟨hop, hbd, ?_⟩
  intro g hg
  simp only [Specie.Machines.GateLedger.residual_auth_seam, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Specie.Block.LaneTxmsg.lane_ogc32 T h segs _ _ _ hRD
  · exact Specie.Block.LaneTxmsg.lane_ogc33 T h segs _ _ _ hRD
  · exact Specie.Block.LaneTxmsg.lane_ogc34 T h segs _ _ _ hRD
  · exact Specie.Block.LaneTxmsg.lane_ogc35 T h segs _ _ _ hRD
  · exact Specie.Block.LaneTxmsg.lane_ogc36 T h segs _ _ _ hRD
  · exact Specie.Block.LaneTxmsg.lane_ogc37 T h segs _ _ _ hRD
  · exact Specie.Block.LaneTxmsg.lane_ogc38 T h segs _ _ _ hRD
  · exact Specie.Block.LaneTxmsg.lane_ogc39 T h segs _ _ _ hRD
  · exact Specie.Block.LaneTxmsg.lane_ogc40 T h segs _ _ _ hRD
  · exact Specie.Block.LaneTxmsg.lane_ogc41 T h segs _ _ _ hRD
  · exact Specie.Block.LaneTxmsg.lane_ogc42 T h segs _ _ _ hRD
  · exact Specie.Block.LaneTxmsg.lane_ogc43 T h segs _ _ _ hRD
  · exact hown _ (by simp)
  · exact hown _ (by simp)
  · exact hown _ (by simp)
  · exact hown _ (by simp)
  · exact hown _ (by simp)
  · exact hown _ (by simp)
  · exact hown _ (by simp)
  · exact hown _ (by simp)
  · exact hown _ (by simp)
  · exact hown _ (by simp)
  · exact hown _ (by simp)
  · exact hown _ (by simp)
  · exact hmsg _ (by simp)
  · exact hmsg _ (by simp)
  · exact hmsg _ (by simp)
  · exact hmsg _ (by simp)
  · exact hmsg _ (by simp)
  · exact hmsg _ (by simp)
  · exact hmsg _ (by simp)
  · exact hmsg _ (by simp)
  · exact hmsg _ (by simp)
  · exact hmsg _ (by simp)
  · exact hmsg _ (by simp)
  · exact hmsg _ (by simp)

end Specie.Block.Assembly
