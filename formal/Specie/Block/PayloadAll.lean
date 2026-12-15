import Specie.Machines.CanonFree
import Specie.Block.PubCanonAll
import Specie.Block.Assembly
import Specie.Machines.BundlesFromProofs
import Specie.Block.PayloadRows

/-!
Payload-length weld on the block's trace.

Shows that the payload-length accumulator gates (`AccGatesRest`) hold on the block trace when the
declared payload length equals the length formula for the body: 13 bytes, 56 per coinbase output,
a per-transaction size by version, and 152 per release. It also bounds the running payload-size
column (c5025) to the canonical range of the field.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.PayloadAll

open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.CompletenessAtBlock Specie.Machines.DigestSpend Specie.Block.Assembly

/-- The payload-length accumulator gates hold on the block trace given the length formula. -/
theorem accRest_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hseg2 : 2 ≤ segs) (hT : segs * h < T)
    (hpay : H.payloadLen b.words = 13 + (1 + (if 2 ≤ b.coinbase.length then 1 else 0)) * 56
      + (b.txs.map (fun tx => 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0)
          + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int))).sum + 152 * (b.releases.length : Int)) :
    Specie.Machines.BundlesFromProofs.AccGatesRest (tB T segs h n H parent hdr b A pl ld sel rest wired) := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length := fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩
  have hp := opPreds_at_block H b h pl ld sel rest
  exact ⟨Specie.Block.PayloadRows.sat_payload F hsh rfl rfl rfl hseg2 hpay T hT⟩

/-- Transaction virtual sizes total at most 7300 times their segment counts. -/
theorem vsz_sum_le {Sig : Type} (l : List (Specie.Protocol.Tx Sig)) :
    (l.map Specie.Block.PayloadRows.vsz).sum ≤ 7300 * ((l.map (fun tx => tx.inputs.length + tx.outputs.length + 1)).sum : Nat) := by
  induction l with
  | nil => simp
  | cons tx l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_ofNat]
    have h1 : Specie.Block.PayloadRows.vsz tx ≤ 7300 * ((tx.inputs.length + tx.outputs.length + 1 : Nat) : Int) := by
      unfold Specie.Block.PayloadRows.vsz
      have a := Int.natCast_nonneg tx.inputs.length
      have b := Int.natCast_nonneg tx.outputs.length
      split_ifs <;> push_cast <;> omega
    omega

/-- The payload-size accumulator column stays within [0, 2^31 - 2^24 + 1) on every row. -/
theorem c5025_range {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hseg2 : 2 ≤ segs) (hsegN : segs ≤ 8191)
    (S : Specie.Machines.CanonFree.SelCanon (selB H b h pl ld sel rest))
    (h4827 : ∀ r, 0 ≤ Specie.Machines.ColBuilder.c4827 (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r)
    (h4828 : ∀ r, 0 ≤ Specie.Machines.ColBuilder.c4828 (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r) :
    ∀ r, 0 ≤ Specie.Machines.ColBuilder.c5025 (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r ∧
      Specie.Machines.ColBuilder.c5025 (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r < 2130706433 := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  have hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length := fun tx ht => ⟨(htx tx ht).1, (htx tx ht).2.1⟩
  have hh := F.hh
  have hA : ∀ r, Specie.Machines.ColBuilder.c5025 (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) (r + 1) =
      Specie.Machines.ColBuilder.c5025 (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r +
      (Specie.Machines.LayoutJoint.ppAll segs h n) r 3 * Specie.Block.PayloadRows.Vr (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r := by
    intro r
    simp only [Specie.Machines.ColBuilder.c5025, Specie.Block.PayloadRows.Vr]; ring
  have hVr : ∀ r, 0 ≤ Specie.Block.PayloadRows.Vr (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r := by
    intro r
    unfold Specie.Block.PayloadRows.Vr
    have a : 0 ≤ frB H b h pl ld sel rest wired r 2963 := (Specie.Machines.CanonFree.frOf_canon S wired r 2963).1
    have b1 : 0 ≤ frB H b h pl ld sel rest wired r 4378 := (Specie.Machines.CanonFree.frOf_canon S wired r 4378).1
    have b2 : 0 ≤ frB H b h pl ld sel rest wired r 4380 := (Specie.Machines.CanonFree.frOf_canon S wired r 4380).1
    have c1 := h4827 r
    have c2 := h4828 r
    exact Int.mul_nonneg a (by omega)
  have hp3 : ∀ r, 0 ≤ (Specie.Machines.LayoutJoint.ppAll segs h n) r 3 := by
    intro r; rw [Specie.Machines.EnvOf.pp_3]; split_ifs <;> omega
  have hmono : ∀ r, Specie.Machines.ColBuilder.c5025 (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r ≤
      Specie.Machines.ColBuilder.c5025 (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) (r + 1) := by
    intro r; rw [hA]; have := Int.mul_nonneg (hp3 r) (hVr r); omega
  have hnn : ∀ r, 0 ≤ Specie.Machines.ColBuilder.c5025 (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r := by
    intro r
    induction r with
    | zero => simp [Specie.Machines.ColBuilder.c5025]
    | succ r ih => exact le_trans ih (hmono r)
  have hle : ∀ r k, r ≤ k → Specie.Machines.ColBuilder.c5025 (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) r ≤
      Specie.Machines.ColBuilder.c5025 (frB H b h pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll segs h n) (pubB H parent hdr b A) k := by
    intro r k hrk
    induction k, hrk using Nat.le_induction with
    | base => exact le_refl _
    | succ k hk ih => exact le_trans ih (hmono k)
  intro r
  refine ⟨hnn r, ?_⟩
  have htot := Specie.Block.PayloadRows.vsacc_total F hsh rfl rfl rfl hseg hseg2 (max r (segs * h)) (le_max_right _ _)
  have hcnt := Specie.Block.PubCanonAll.count_bound (H := H) (b := b) hsh segs hseg
  have hsum := vsz_sum_le b.txs
  have h1 := hle r (max r (segs * h)) (le_max_left _ _)
  have h2 : (((b.txs.map (fun tx => tx.inputs.length + tx.outputs.length + 1)).sum : Nat) : Int) ≤ 2 * (segs : Int) := by exact_mod_cast hcnt.1
  rw [htot] at h1
  omega

end Specie.Block.PayloadAll
