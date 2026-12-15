import Specie.Machines.BridgeShape
import Specie.Machines.ReleaseBody
import Specie.Machines.SecFeeSum
import Specie.Block.BlockComposition
import Mathlib.Tactic

/-!
The body half of the security-fee sum: the segment sum equals the sum of the per-transaction
security fee over body.txs, for any body.
SecFeeSum proves the trace side and the reindexing; this file supplies the ordered covering
enumeration of transaction-end segments it needs. Transaction kinds never enter: two end
segments carrying the same TXIDX coincide (stxe_end_unique), so releases, locks and
registrations are covered like spends.
-/

set_option linter.unusedVariables false

namespace Specie.Block.SecFeeBody
open Specie.Trace Specie.Machines.LockAuth Specie.Layout Specie.AuthModP Specie.Protocol Specie.Block.BlockComposition

variable {Sig Ring Bridge : Type}
variable {t : Trace} {segs h n : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word} {bhdr : Premises.Header}
  (Q : Params) (H : Prim) (SigVerify : Word → Word → Sig → Prop) (sigAt : Nat → Sig)
  (headerId : Header → Word)
  (decode : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
  (PoWValid : Header → Prop) (ringPop : Ring → Int → List Word) (RingStep : Ring → Int → List Word → Ring → Prop)
  (ringRoot : Ring → Word) (BridgeStep : Bridge → List (Tx Sig) → List Release → Bridge → Prop)
  (bridgeRoot : Bridge → Word) (ReleaseAccepted : Bridge → Release → Prop)
  (ctx : Context Sig Ring Bridge) (st : State) (hdr : Header) (body : Body Sig) (bridge' : Bridge)
include Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge'

/-- The segment fee sum equals the sum of secFee over body.txs, for any body. -/
theorem hsecsum_body (C : ComponentProofs t segs h n E P bhdr hdr ctx.parent.stateRoot)
    (K : StructAssumptions (hgt := hdr.height) t segs h E P Q H SigVerify sigAt body st)
    (N : NativeChecks Q H SigVerify headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx hdr body)
    (U : SlotFacts body)
    (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q)
    (F : ProtocolFormulas H) (hsegs : 0 < segs) (hamax : Q.A_MAX = 4294967295)
    (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) (hfloor : Q.FLOOR = 21000) (hregfee : Q.REGISTRATION_FEE = 210000) :
    Specie.Machines.SecFeeSum.feeTotal t h segs
      = (body.txs.map (fun tx => H.secFee hdr.height (sumIn tx))).sum := by
  classical
  have h19 := C.block.h19
  have hpad := C.block.hpad
  have hlink := exec_eq Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N (Specie.Machines.TxWindows.segs_pos_of_M C.block)
  have hz0 := Specie.Machines.DigestStructural.stxe_zero_at_seg0 C.block hsegs
  have hrh : Specie.CV1.rawHeight t = hdr.height := by
    have hw := C.stateWelds.height_weld
    simp only [Specie.CV1.rawHeight]; omega
  have hnn : 0 ≤ hdr.height := by rw [← hrh]; exact Specie.CV1.rawHeight_nonneg C.block.canon
  have hend : ∀ k, ∀ _ : k < body.txs.length,
      ∃ je, (je + 1) * h ≤ segs * h ∧ t.main ((je + 1) * h - 1) 2963 = 1
        ∧ Specie.Machines.SecFee.iamtOf (t.main ((je + 1) * h - 1)) = sumIn body.txs[k]
        ∧ t.main (je * h + 1) 4373 = ((k : Nat) : Int) + 1
        ∧ 0 ≤ sumIn body.txs[k] := by
    intro k hk
    have htx : body.txs[k]? = some body.txs[k] := List.getElem?_eq_getElem hk
    have hec := tx_econ_derived (hlast := hlast) (hda := hda) Q H SigVerify sigAt headerId decode PoWValid ringPop RingStep ringRoot BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body bridge' C K N U hdom F hsegs hamax hmaxio hfloor hregfee k body.txs[k] htx
    obtain ⟨je, h1, h2, h3, h4⟩ := hec.2.2.2.2.2.2.2.2
    refine ⟨je, h1, h2, h3, h4, ?_⟩
    simp only [sumIn]
    refine List.sum_nonneg ?_
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact (hec.2.2.2.1.1 i hi).1
  choose! e he1 he2 he3 he4 he5 using hend
  have hfacts : ∀ k, ∀ hk : k < body.txs.length,
      1 ≤ e k ∧ t.main (e k * h + h - 1) 2963 = 1
      ∧ (∃ q, q < (Specie.Protocol.ExecLink.txSpecs H (k + 1) body.txs[k]).length
          ∧ (Specie.Machines.StateSeq.opSegs t h (e k)).length = Specie.Machines.DigestStructural.txBase H body k + q)
      ∧ Specie.Machines.OpDigest.opGate t (e k * h + 1) ≠ 0 := by
    intro k hk
    have hrw : (e k + 1) * h - 1 = e k * h + h - 1 := by rw [Nat.succ_mul]
    have hs := he2 k hk
    rw [hrw] at hs
    have hj1 : 1 ≤ e k := by
      rcases Nat.eq_zero_or_pos (e k) with hzz | hp
      · exfalso; rw [hzz] at hs; simp only [Nat.zero_mul, Nat.zero_add] at hs; omega
      · exact hp
    obtain ⟨k1, tx1, htx1, hn1, ⟨q, hq, hp1⟩, hg⟩ :=
      Specie.Machines.DigestStructural.stxe_segment_names_tx C.block H K.same_hash body hlink K.no_leaf_collision
        (e k) (he1 k hk) hj1 hs
    have hkk : k1 = k := by have := he4 k hk; omega
    have htt : tx1 = body.txs[k] := by
      have h1 : body.txs[k]? = some tx1 := by rw [← hkk]; exact htx1
      rw [List.getElem?_eq_getElem hk] at h1; exact (Option.some.inj h1).symm
    rw [hkk, htt] at hq
    rw [hkk] at hp1
    exact ⟨hj1, hs, ⟨q, hq, hp1⟩, hg⟩
  refine Specie.Machines.SecFeeSum.feeTotal_eq_tx_sum (fun tx => H.secFee hdr.height (sumIn tx)) body.txs e ?_ ?_ ?_ ?_
  · intro k hk
    have hb := he1 k hk
    have hle : e k + 1 ≤ segs := Nat.le_of_mul_le_mul_right hb (by omega)
    omega
  · intro k k' hkk' hk'
    obtain ⟨_, _, ⟨q, hq, hp⟩, hg⟩ := hfacts k (by omega)
    obtain ⟨_, _, ⟨q', _, hp'⟩, hg'⟩ := hfacts k' hk'
    exact Specie.Machines.DigestStructural.seg_order_of_block H body (e k) (e k') hg hg' k k' hkk'
      body.txs[k] (List.getElem?_eq_getElem (by omega)) q q' hq hp hp'
  · intro k hk
    obtain ⟨_, hs, _, _⟩ := hfacts k hk
    simp only [Specie.Machines.SecFeeSum.segFee, hs, one_mul]
    have hrw : (e k + 1) * h - 1 = e k * h + h - 1 := by rw [Nat.succ_mul]
    have hi := he3 k hk
    rw [hrw] at hi
    rw [hi, hrh, F.secFee_def hdr.height (sumIn body.txs[k]) hnn (he5 k hk)]
  · intro j hj hnz
    have hrT : j * h + h - 1 < t.T := by
      have hb : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h (by omega)
      have hsm : (j + 1) * h = j * h + h := Nat.succ_mul j h
      omega
    have hs : t.main (j * h + h - 1) 2963 = 1 := by
      rcases (AuthModP.dranges C.block).b01 2963 (by decide) (j * h + h - 1) hrT with ez | eo
      · exfalso; simp only [Specie.Machines.SecFeeSum.segFee, ez, zero_mul] at hnz; exact hnz rfl
      · exact eo
    have hjb : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h (by omega)
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with hzz | hp
      · exfalso; rw [hzz] at hs; simp only [Nat.zero_mul, Nat.zero_add] at hs; omega
      · exact hp
    obtain ⟨k, tx, htx, hn, _, _⟩ :=
      Specie.Machines.DigestStructural.stxe_segment_names_tx C.block H K.same_hash body hlink K.no_leaf_collision
        j hjb hj1 hs
    have hk : k < body.txs.length := by
      rcases Nat.lt_or_ge k body.txs.length with hx | hx
      · exact hx
      · exfalso; rw [List.getElem?_eq_none hx] at htx; cases htx
    refine ⟨k, hk, ?_⟩
    obtain ⟨hj1', hs', _, _⟩ := hfacts k hk
    exact Specie.Machines.DigestStructural.stxe_end_unique C.block (Specie.Machines.RailsLift.txidx_of_M C.block) j (e k)
      hjb hj1 hs (he1 k hk) hj1' hs' (by have := he4 k hk; omega)

end Specie.Block.SecFeeBody
