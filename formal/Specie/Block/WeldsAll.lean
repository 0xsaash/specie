import Specie.Block.Assembly
import Specie.Block.WeldsSplit
import Specie.Block.StateWeld
import Specie.Block.RailGates

/-!
The block trace's welds between circuit columns and public inputs.

Collects the four TxSums welds (txsums_B) and the old-root and new-root state welds (state_B) on
the assembled block trace. Also shows that the header's state root equals the Merkle root of the
state produced by the block's operations (hfin_of), which discharges the new-root premise.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.WeldsAll

open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.CompletenessAtBlock Specie.Machines.DigestSpend Specie.Block.Assembly

theorem txsums_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hseg2 : 2 ≤ segs) :
    let t := tB T segs h n H parent hdr b A pl ld sel rest wired
    (∀ r, t.pp r 8 = 1 → t.main r 527 = t.pub_ 38) ∧ (∀ r, t.pp r 8 = 1 → t.main r 528 = t.pub_ 39)
    ∧ (∀ r, t.pp r 8 = 1 → t.main r 529 = t.pub_ 40) ∧ (∀ r, t.pp r 8 = 1 → t.main r 530 = t.pub_ 41) := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  exact Specie.Block.TxSumsWeld.txsums_welds F hseg2 rfl rfl rfl rfl

theorem state_B {Sig : Type} (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (T segs h n pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (DP : DigestPremises H parent hdr b A T segs h n pl ld sel rest wired)
    (hcb : 1 ≤ b.coinbase.length) (hcb2 : b.coinbase.length ≤ 2)
    (htx : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx)
    (hbr : Specie.Protocol.BridgeTxSuffix b.txs)
    (hseg : (segSpecsOf H b).length ≤ segs) (hseg2 : 2 ≤ segs)
    (st0 : Specie.Protocol.State) (fs : Nat → Nat)
    (RI : Specie.Block.RailGates.RailIn H b segs h n (selB H b h pl ld sel rest) wired (pubB H parent hdr b A) st0 fs)
    (hfin : ∀ l, l < 12 → Specie.Gen.PubOfBlock.lb hdr.stateRoot l
      = Specie.Gen.PubOfBlock.lb (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ (h - 2) (Specie.Machines.WitnessFold.liveBefore H b st0 segs)) l) :
    let t := tB T segs h n H parent hdr b A pl ld sel rest wired
    (∀ l, l < 12 → ∀ r, t.pp r 7 = 1 → t.main r (515 + l) = t.pub_ l)
    ∧ (∀ l, l < 12 → ∀ r, t.pp r 8 = 1 → t.main r (478 + l) = t.pub_ (12 + l)) := by
  have F := recFacts_B H b T segs h n pl ld sel rest wired (pubB H parent hdr b A) DP.hh32 hcb hcb2 htx hbr hseg DP.hHP DP.hB DP.hW DP.hW2443 DP.hmat
  refine ⟨fun l hl r hr => Specie.Block.StateWeld.old_root l hl r hr, fun l hl r hr => ?_⟩
  have hp : ∀ l, l < 12 → pubB H parent hdr b A (12 + l) = Specie.Gen.PubOfBlock.lb hdr.stateRoot l := by
    intro l hl; interval_cases l <;> rfl
  exact Specie.Block.StateWeld.new_root F hseg2 RI.hW287 st0 fs RI.RR RI.hnd RI.hdel RI.hins RI.hfs RI.hslot RI.hpub
    (fun l hl => (hp l hl).trans (hfin l hl)) l hl r hr

/-- The header's state root is the Merkle root of the state the block's ops produce. -/
theorem hfin_of {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) (st st' : Specie.Protocol.State) (segs h : Nat)
    (hh : h = 32) (hL : (segSpecsOf H b).length ≤ segs)
    (hcons : ∀ m ∈ b.matured, m.2 ∉ Specie.Protocol.consumedSlots b) (hnodup : (Specie.Protocol.writtenSlots b).Nodup)
    (hnext : st' = Specie.Protocol.ExecLink.nextState H st b) (root : Specie.Machines.LockAuth.Word) (hroot : root = H.treeRoot st')
    (htree : ∀ s : Specie.Protocol.State, H.treeRoot s = Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ 30 s) (l : Nat) :
    Specie.Gen.PubOfBlock.lb root l
      = Specie.Gen.PubOfBlock.lb (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ (h - 2) (Specie.Machines.WitnessFold.liveBefore H b st segs)) l := by
  have hlen : (Specie.Protocol.ExecLink.opSpecs H b).length ≤ segs - b.coinbase.length := by
    have : (segSpecsOf H b).length = b.coinbase.length + (Specie.Protocol.ExecLink.opSpecs H b).length := by
      simp [segSpecsOf]
    omega
  have hlive : Specie.Machines.WitnessFold.liveBefore H b st segs = st' := by
    unfold Specie.Machines.WitnessFold.liveBefore
    rw [List.take_of_length_le hlen, Specie.Protocol.ExecLink.opSpecs_fold, Specie.Protocol.ExecLink.nextStateTraceOrder_eq_nextState H st b hcons hnodup, hnext]
  rw [hlive, hroot, htree, hh]

end Specie.Block.WeldsAll
