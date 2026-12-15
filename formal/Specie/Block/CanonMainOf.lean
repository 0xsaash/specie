import Specie.Block.CanonMain
import Specie.Block.CanonEnvOf
import Specie.Machines.CompletenessAtBlock
import Specie.Block.ClassShape
import Specie.Machines.SelCanon

/-!
Proves `canon_main` for the constructed trace: every cell of the trace is a field element,
derived from the canonical record (`SelCanon`), the block's coinbase shape and the public inputs.
One explicit obligation remains, for the built columns that `canon_certify.py` cannot yet bound
(`Specie.Block.CanonMain.failCols`); it is carried as a hypothesis.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.CanonMainOf

open Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.CanonFree Specie.Machines.CanonRange Specie.Block.CanonMain Specie.Machines.CompletenessAtBlock Specie.Machines.ColBuilder

/-- The first segment is a coinbase segment, so every row below `h` has op type 1. -/
theorem hfirst_of {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) (h : Nat) (hcb : 1 ≤ b.coinbase.length) :
    ∀ r, r < h → otOf (segSpecsOf H b) h r = some 1 := by
  intro r hr
  unfold otOf segSpecsOf
  rw [Nat.div_eq_of_lt hr]
  obtain ⟨c, cs, hc⟩ : ∃ c cs, b.coinbase = c :: cs := by
    cases hb : b.coinbase with
    | nil => rw [hb] at hcb; simp at hcb
    | cons c cs => exact ⟨c, cs, rfl⟩
  rw [hc]; simp

/-- `SCB2` fires only on the second coinbase segment, at or after row `h`, with op type 1. -/
theorem hscb_of {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) (h pl ld sel : Nat) (rest : SelData) (hh : 0 < h) :
    ∀ r, (selB H b h pl ld sel rest).pSCB2 r = true → h ≤ r ∧ otOf (segSpecsOf H b) h r = some 1 := by
  intro r hr
  have hdef : (selB H b h pl ld sel rest).pSCB2 = fun r => decide (r / h = 1 ∧ 2 ≤ b.coinbase.length) := rfl
  rw [hdef] at hr
  simp only [decide_eq_true_eq] at hr
  obtain ⟨h1, hL⟩ := hr
  refine ⟨?_, ?_⟩
  · have := Nat.div_mul_le_self r h
    rw [h1] at this
    omega
  · have := ot1_segSpecsOf H b h hh hL
    unfold otOf at this ⊢
    rw [h1]; rwa [Nat.div_self hh] at this

/-- The `CanonEnv` of the block's trace at its class. -/
theorem canonEnv_at {Sig : Type} (C : Nat) (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (S : SelCanon (selB H b Specie.Block.ClassShape.classH pl ld sel rest)) (hcb : 1 ≤ b.coinbase.length) (hC : C ≤ 1024) (BC : Specie.Machines.SelCanon.CommitRows.BodyCanon H b)
    (hpub : ∀ k, 0 ≤ pubB H parent hdr b A k ∧ pubB H parent hdr b A k < 2130706433) :
    CanonEnv (frB H b Specie.Block.ClassShape.classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (Specie.Block.ClassShape.classSegs C) Specie.Block.ClassShape.classH C) (pubB H parent hdr b A) := by
  have hh0 : 0 < Specie.Block.ClassShape.classH := by unfold Specie.Block.ClassShape.classH; omega
  have hh32 : Specie.Block.ClassShape.classH ≤ 32 := by unfold Specie.Block.ClassShape.classH; omega
  have hh2 : 2 ≤ Specie.Block.ClassShape.classH := by unfold Specie.Block.ClassShape.classH; omega
  have hh4 : 4 ≤ Specie.Block.ClassShape.classH := by unfold Specie.Block.ClassShape.classH; omega
  have hh3 : 3 ≤ Specie.Block.ClassShape.classH := by unfold Specie.Block.ClassShape.classH; omega
  have hsegs : Specie.Block.ClassShape.classSegs C ≤ 8191 := by unfold Specie.Block.ClassShape.classSegs; omega
  exact Specie.Block.CanonEnvOf.canonEnv_of S (opPreds_at_block H b Specie.Block.ClassShape.classH pl ld sel rest) wired (Specie.Block.ClassShape.classSegs C)
    Specie.Block.ClassShape.classH C hh0 hh32 hh2 hh4 hh3 hsegs (fun r hr hop => let k := Specie.Machines.SelCanon.AmountLanes.ino01_lt BC Specie.Block.ClassShape.classH rest.dINO r; ⟨(k 0 hr (by omega) hop).1, (k 0 hr (by omega) hop).2, (k 1 hr (by omega) hop).1, (k 1 hr (by omega) hop).2⟩) (hfirst_of H b Specie.Block.ClassShape.classH hcb) (hscb_of H b Specie.Block.ClassShape.classH pl ld sel rest hh0) (pubB H parent hdr b A) hpub

/-- `canon_main` at the block's class, given the one obligation `hfail` on uncovered built columns. -/
theorem canon_main_at {Sig : Type} (C : Nat) (H : Specie.Protocol.Prim) (parent hdr : Specie.Protocol.Header) (b : Specie.Protocol.Body Sig)
    (A : Specie.Gen.PubOfBlock.PubAux) (pl ld sel : Nat) (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St)
    (S : SelCanon (selB H b Specie.Block.ClassShape.classH pl ld sel rest)) (hcb : 1 ≤ b.coinbase.length) (hC : C ≤ 1024) (BC : Specie.Machines.SelCanon.CommitRows.BodyCanon H b)
    (hpub : ∀ k, 0 ≤ pubB H parent hdr b A k ∧ pubB H parent hdr b A k < 2130706433)
    (hfail : ∀ c ∈ failCols, ∀ r, 0 ≤ col c (frB H b Specie.Block.ClassShape.classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (Specie.Block.ClassShape.classSegs C) Specie.Block.ClassShape.classH C) (pubB H parent hdr b A) r
      ∧ col c (frB H b Specie.Block.ClassShape.classH pl ld sel rest wired) (Specie.Machines.LayoutJoint.ppAll (Specie.Block.ClassShape.classSegs C) Specie.Block.ClassShape.classH C) (pubB H parent hdr b A) r < 2130706433) :
    ∀ r c, 0 ≤ (tB (Specie.Block.ClassShape.classT C) (Specie.Block.ClassShape.classSegs C) Specie.Block.ClassShape.classH C H parent hdr b A pl ld sel rest wired).main r c ∧
      (tB (Specie.Block.ClassShape.classT C) (Specie.Block.ClassShape.classSegs C) Specie.Block.ClassShape.classH C H parent hdr b A pl ld sel rest wired).main r c < Specie.Machines.LiftCore.P := by
  intro r c
  exact canon_col (canonEnv_at C H parent hdr b A pl ld sel rest wired S hcb hC BC hpub) hfail c r

end Specie.Block.CanonMainOf
