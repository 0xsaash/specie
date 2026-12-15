import Specie.Block.Assembly
import Specie.Machines.BundlesFromProofs
import Specie.Block.DerivRest
import Specie.Block.BaseFeeRows

/-!
Assembles `DerivGatesRest` on the block's trace.

`derivRest_B` combines the per-family proofs from `DerivRest` (structural, bit reconstruction,
borrow pins, tx-end set, first-delete count) and `BaseFeeAlg` into the 24 gates of the bundle,
under the block-shape, range and base-fee hypotheses of the digest premises.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.DerivRestAll

open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.CompletenessAtBlock Specie.Machines.DigestSpend Specie.Block.Assembly

theorem derivRest_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hseg2 : 2 ≤ segs) (hT : segs * h < T)
    (hpl : PlaceRec (segSpecsOf H b) h (selB H b h pl ld sel rest))
    (hbound : ∀ tx ∈ b.txs, tx.inputs.length ≤ 32 ∧ tx.outputs.length ≤ 32)
    (htxA : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (hfm : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx → 0 ≤ tx.feeMax ∧ tx.feeMax ≤ 4294967295)
    (hexp : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), b.txs[k]? = some tx → 0 ≤ tx.expiry ∧ tx.expiry ≤ 4294967295)
    (hpos : 0 ≤ hdr.height) (hhmax : hdr.height ≤ 4294967295)
    (hpb : 2 ≤ parent.baseFee) (hpl0 : 0 ≤ A.parentPayloadLen) (hld0 : 0 ≤ A.parentLoad)
    (hbfv : hdr.baseFee = min (max (Specie.Block.BaseFeeAlg.bfE parent.baseFee A.parentPayloadLen A.parentLoad) 2) 4294967295) :
    Specie.Machines.BundlesFromProofs.DerivGatesRest (tB T segs h n H parent hdr b A pl ld sel rest wired) := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length := fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩
  have hstx : (selB H b h pl ld sel rest).dSTXEW = stxewAt (segSpecsOf H b) h := hpl.stxew
  have hp := opPreds_at_block H b h pl ld sel rest
  have hrec := Specie.Block.DerivRest.BitReconTrace.recon_sats F hsh hstx rfl rfl rfl hfm hexp hdr.height hpos hhmax ⟨rfl, rfl⟩ T
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hrec
  have hB : pubB H parent hdr b A 160 + 65536 * pubB H parent hdr b A 161 = parent.baseFee := by
    show Specie.Protocol.lo16 parent.baseFee + 65536 * Specie.Protocol.hi16 parent.baseFee = parent.baseFee
    unfold Specie.Protocol.lo16 Specie.Protocol.hi16; omega
  have hp8 : ∀ r, Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 0 ∨ Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 1 := fun r => by
    rw [Specie.Machines.EnvOf.pp_8]; split_ifs <;> simp
  have hbf1 : 2 ≤ pubB H parent hdr b A 160 + 65536 * pubB H parent hdr b A 161 := by rw [hB]; exact hpb
  have hbf2 : hdr.baseFee = min (max (Specie.Block.BaseFeeAlg.bfE (pubB H parent hdr b A 160 + 65536 * pubB H parent hdr b A 161)
      (pubB H parent hdr b A 162) (pubB H parent hdr b A 163)) 2) 4294967295 := by
    rw [hB]; exact hbfv
  exact ⟨Specie.Block.DerivRest.Structural.sat_bit T, Specie.Block.DerivRest.Structural.sat_excl rfl rfl T, Specie.Block.DerivRest.Structural.sat_cb_ins F T,
    Specie.Block.DerivRest.Structural.sat_scb2_ins F T, Specie.Block.DerivRest.Structural.sat_rel_ins F T,
    Specie.Block.DerivRest.StxeSet.sat_stxe_set F hpl hstx hT, Specie.Block.DerivRest.Structural.sat_stxe_off F hstx T, Specie.Block.DerivRest.Structural.sat_stxe_last F hstx T,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10,
    Specie.Block.DerivRest.Structural.sat_nin0 T,
    Specie.Block.BaseFeeAlg.sat_bf_lo _ _ _ hp8 hbf1 hpl0 hld0 hdr.baseFee ⟨rfl, rfl⟩ hbf2,
    Specie.Block.BaseFeeAlg.sat_bf_hi _ _ _ hp8 hbf1 hpl0 hld0 hdr.baseFee ⟨rfl, rfl⟩ hbf2,
    Specie.Block.DerivRest.Structural.sat_slktx_next F hsh hstx rfl hp.2.2.2.1 hT,
    Specie.Block.DerivRest.BorrowPins.fdlo_sat F hsh hbound hstx rfl rfl htxA T,
    Specie.Block.DerivRest.FirstDeleteCount.sat_txend_weld F hsh hstx hseg2 T⟩

end Specie.Block.DerivRestAll
