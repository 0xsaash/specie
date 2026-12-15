import Specie.Machines.DigestStructural
import Specie.Machines.TxToState
import Specie.Block.LaneSelection
import Specie.Machines.RailsLift
import Mathlib.Tactic

/-!
Derives, from the trace, which body transaction a transaction window belongs to.

For a window whose start row carries TXIDX, the op word on the trace equals the spec word of an
entry of the executed op list (the exec link). Entries of op class 0 are exactly the inputs of a
body transaction, and their txi slot is that transaction's index plus one, so the index is read
off the trace instead of being assumed. The window's version selectors then fix the transaction's
kind (spend, lock or register), and the lock and register windows' words equal the body words.

Premises: the component premises, the exec link opList = opTable H b, and the collision
exclusions for leaves, signature folds, lock folds, output commits and lock/register rights.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace Specie.Block.TxIndexLink

open Specie.Trace Specie.Protocol Specie.AuthModP Specie.Machines.LockAuth Specie.Machines.SigState

variable {t : Trace} {P : Word → Word → Word} {E : Word → Specie.Machines.MsgLane.Lanes} {segs h n : Nat} {Sig : Type}
variable {Q : Protocol.Params}


/-- Entries of a transaction's specs with op class 0 carry txi equal to its index. -/
theorem txSpec_zero_txi (H : Prim) (m : Nat) (tx : Tx Sig) (s : Specie.Protocol.ExecLink.OpSpec)
    (hs : s ∈ Specie.Protocol.ExecLink.txSpecs H m tx) (h0 : s.op = 0) : s.txi = m := by
  simp only [Specie.Protocol.ExecLink.txSpecs, List.mem_append] at hs
  rcases hs with (hs | hs) | hs
  · obtain ⟨i, -, he⟩ := List.mem_map.mp hs
    rw [← he]
  · obtain ⟨o, -, he⟩ := List.mem_map.mp hs
    rw [← he] at h0; exact absurd h0 (by norm_num)
  · rcases hk : tx.kind with _ | ⟨a, o, mc⟩ | ⟨cid, p⟩ <;> rw [hk] at hs <;> simp at hs
    · rw [hs] at h0; exact absurd h0 (by norm_num)
    · rw [hs] at h0; exact absurd h0 (by norm_num)

/-- An opSpecs entry with op class 0 is a body-transaction input; txi is its index plus one. -/
theorem delete_spec_classify (H : Prim) (b : Body Sig) (s : Specie.Protocol.ExecLink.OpSpec)
    (hs : s ∈ Specie.Protocol.ExecLink.opSpecs H b) (h0 : s.op = 0) :
    ∃ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx ∧ s.txi = k + 1 := by
  simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append] at hs
  rcases hs with (hs | hs) | hs
  · obtain ⟨m, -, he⟩ := List.mem_map.mp hs
    rw [← he] at h0; exact absurd h0 (by norm_num)
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hs
    rcases hb : b.txs[k]? with _ | tx
    · rw [hb] at hk; simp at hk
    · rw [hb] at hk
      exact ⟨k, tx, hb, txSpec_zero_txi H (k + 1) tx s hk h0⟩
  · obtain ⟨r, -, he⟩ := List.mem_map.mp hs
    rw [← he] at h0; exact absurd h0 (by norm_num)


/-- Equal op and spec words equate the TXIDX slot with txi, and the op-class slots. -/
theorem slots_of_word_eq {op txi lo hi : Int} {s : Specie.Protocol.ExecLink.OpSpec}
    (he : Specie.Machines.TxToState.opW op txi lo hi = Specie.Protocol.ExecLink.specWord s) :
    op = (s.op : Int) ∧ txi = (s.txi : Int) := by
  constructor
  · have := congrFun he ⟨0, by norm_num⟩
    simpa [Specie.Machines.TxToState.opW, Specie.Protocol.ExecLink.specWord, Protocol.w] using this
  · have := congrFun he ⟨1, by norm_num⟩
    simpa [Specie.Machines.TxToState.opW, Specie.Protocol.ExecLink.specWord, Protocol.w] using this


/-- A v1 window's start-row TXIDX is k + 1 for a transaction k the body has. -/
theorem txidx_names_a_tx (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t)
    (hA : ApSat t) (BL : BatchLayout t n) (AL : AuthLayout t n)
    (FRs : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (FA : ApPermFaithful t P)
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t))
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = Protocol.opTable H b)
    (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    ∃ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx ∧ t.main (j0 * h) 4373 = k + 1 := by
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hj : (j0 + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ je + 1)) hje
  obtain ⟨-, -, -, -, -, hg, -, hopw, -, -, -⟩ :=
    Specie.Machines.TxToState.v1_delete_to_state M h3 R FR Od FO Pl Gr FB hS hM hA BL AL FRs FM FA hnc Sh hje j0
      le_rfl Sh.j0_le
  obtain ⟨hi, hword, -⟩ := Specie.Machines.DigestStructural.spec_at_segment M H hP b hlink hncl j0 hj hg
  rw [hopw] at hword
  obtain ⟨hop, htxi⟩ := slots_of_word_eq hword
  obtain ⟨k, tx, htx, hk⟩ :=
    delete_spec_classify H b _ (List.getElem_mem hi) (by exact_mod_cast hop.symm)
  exact ⟨k, tx, htx, by rw [htxi, hk]; push_cast; ring⟩


/-- A lock window's start-row TXIDX names a body transaction. -/
theorem txidx_names_a_tx_lock (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t)
    (hA : ApSat t) (BL : BatchLayout t n) (AL : AuthLayout t n)
    (FRs : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (FA : ApPermFaithful t P)
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hnlf : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = Protocol.opTable H b)
    (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    ∃ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx ∧ t.main (j0 * h) 4373 = k + 1 := by
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hj : (j0 + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ js + 1)) hjs
  obtain ⟨j0', jd', Sh', hall⟩ :=
    Specie.Machines.TxToState.lock_delete_to_state M h3 R FR Od FO Pl Gr FB hS hM hA BL AL FRs FM FA hnc hnlf js hjs
      (by omega) Sh.lock
  obtain ⟨e0, ed⟩ := Specie.Machines.TxWindows.shape_unique Sh Sh'
  subst e0; subst ed
  obtain ⟨-, -, -, -, -, hg, -, hopw, -, -, -⟩ := hall j0 le_rfl Sh.j0_le
  obtain ⟨hi, hword, -⟩ := Specie.Machines.DigestStructural.spec_at_segment M H hP b hlink hncl j0 hj hg
  rw [hopw] at hword
  obtain ⟨hop, htxi⟩ := slots_of_word_eq hword
  obtain ⟨k, tx, htx, hk⟩ :=
    delete_spec_classify H b _ (List.getElem_mem hi) (by exact_mod_cast hop.symm)
  exact ⟨k, tx, htx, by rw [htxi, hk]; push_cast; ring⟩

/-- A register window's start-row TXIDX names a body transaction. -/
theorem txidx_names_a_tx_reg (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t)
    (hA : ApSat t) (BL : BatchLayout t n) (AL : AuthLayout t n)
    (FRs : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (FA : ApPermFaithful t P)
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hnlf : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = Protocol.opTable H b)
    (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    ∃ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx ∧ t.main (j0 * h) 4373 = k + 1 := by
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hj : (j0 + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ js + 1)) hjs
  obtain ⟨j0', jd', Sh', hall⟩ :=
    Specie.Machines.TxToState.register_delete_to_state M h3 R FR Od FO Pl Gr FB hS hM hA BL AL FRs FM FA hnc hnlf js
      hjs (by omega) Sh.reg
  obtain ⟨e0, ed⟩ := Specie.Machines.TxWindows.shape_unique_v3 Sh Sh'
  subst e0; subst ed
  obtain ⟨-, -, -, -, -, hg, -, hopw, -, -, -⟩ := hall j0 le_rfl Sh.j0_le
  obtain ⟨hi, hword, -⟩ := Specie.Machines.DigestStructural.spec_at_segment M H hP b hlink hncl j0 hj hg
  rw [hopw] at hword
  obtain ⟨hop, htxi⟩ := slots_of_word_eq hword
  obtain ⟨k, tx, htx, hk⟩ :=
    delete_spec_classify H b _ (List.getElem_mem hi) (by exact_mod_cast hop.symm)
  exact ⟨k, tx, htx, by rw [htxi, hk]; push_cast; ring⟩


/-- Leaf identity on a bridge window's delete and output segments. -/
theorem lock_rb (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t)
    (hA : ApSat t) (BL : BatchLayout t n) (AL : AuthLayout t n)
    (FRs : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (FA : ApPermFaithful t P)
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hnlf : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    ∀ j, j0 ≤ j → j ≤ js - 1 → word t (j * h + 1) 1018 = Specie.Machines.BridgeFields.leafC t P h j := by
  have h2 := M.layout.two_le
  have h19 := M.h19
  have hTs := hT M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  obtain ⟨j0', jd', Sh', hall⟩ :=
    Specie.Machines.TxToState.lock_delete_to_state M h3 R FR Od FO Pl Gr FB hS hM hA BL AL FRs FM FA hnc hnlf js hjs
      (by omega) Sh.lock
  obtain ⟨e0, ed⟩ := Specie.Machines.TxWindows.shape_unique Sh Sh'
  subst e0; subst ed
  intro j hb1 hb2
  have hj : (j + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs
  rcases Nat.lt_or_ge jd j with hlt | hge
  ·
    have hout0 : t.main (j * h) 2959 = 1 := (Sh.out j hlt (by omega)).2
    have hwin : ∀ j', j0 < j' → j' ≤ j → t.main (j' * h) 2962 = 0 := by
      intro j' hq1 hq2
      have hjh : (j' + 1) * h ≤ segs * h :=
        le_trans (Nat.mul_le_mul_right h (by omega : j' + 1 ≤ js + 1)) hjs
      have hsc := Specie.Block.LaneSelection.sc0_of_segment M.layout j' hjh
      have := (Specie.Machines.TxParse.no_start_in_window M.layout (parseSat M) Sh hjs hTs (j' * h)
        (by have : j0 * h + h ≤ j' * h := by
              have := Nat.mul_le_mul_right h (show j0 + 1 ≤ j' by omega)
              have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
              omega
            omega)
        (by have : (j' + 1) * h = j' * h + h := Nat.succ_mul j' h
            have : (js + 1) * h = js * h + h := Nat.succ_mul js h
            have : j' * h ≤ js * h := Nat.mul_le_mul_right h (by omega)
            omega)).1
      rw [hsc] at this; linarith
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hr, -⟩ :=
      Specie.Machines.TxToState.out_to_state_core M h3 R FR Od FO Pl Gr j0 j hj (by omega) hout0
        (Specie.Machines.TxToState.txidx_const_gen M Gr j0 j hj (by omega) hwin)
    exact hr
  ·
    obtain ⟨-, -, -, -, -, -, -, -, hr, -, -⟩ := hall j hb1 hge
    exact hr

/-- A lock window's segment words are the transaction's body words. -/
theorem lock_words (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t)
    (hA : ApSat t) (BL : BatchLayout t n) (AL : AuthLayout t n)
    (FRs : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (FA : ApPermFaithful t P)
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hnlf : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = Protocol.opTable H b)
    (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (hncr : ¬ Specie.Machines.DigestStructural.LockRightCollision t P H h segs b)
    (hncout : ¬ Specie.Protocol.ExecLink.OutCommitCollision t P H h segs b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc) (hin : tx.inputs ≠ [])
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hx0 : t.main (j0 * h) 4373 = k + 1)
    (hlast : Q.DOM_LAST_OUTPUT = 1279349588)
    :
    V1.segWords t h j0 (js - j0) = Specie.Machines.DigestStructural.bodyWords Q H tx
    ∧ word t (js * h) 0 = amountWord a ∧ word t (js * h) 12 = mc
    ∧ jd + 1 - j0 = tx.inputs.length ∧ js - 1 - jd = tx.outputs.length := by
  have h2 := M.layout.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjs1 : js - 1 + 1 = js := by omega
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hje' : (js - 1 + 1) * h ≤ segs * h := by rw [hjs1]; omega
  obtain ⟨hcin, hce, hrin, hrout, ha, hmc, -⟩ :=
    Specie.Machines.DigestStructural.lock_positions M Gr h3 Od H hP b hlink hncl hncr k tx htx a cid mc hk hin Sh hjs
      hx0
  have hauth := AuthModP.lock_authorized_modp M js hjs (by omega) Sh.lock
  rcases hauth with hauth | hcol
  · obtain ⟨j0', jd', Sh', -, hties0, -, -, -⟩ := hauth
    obtain ⟨e0, ed⟩ := Specie.Machines.TxWindows.shape_unique Sh Sh'
    subst e0; subst ed
    have hties : ∀ j, j0 ≤ j → j ≤ js - 1 →
        word t (j * h + 1) 3431
          = if j = js - 1 ∧ jd < j then Specie.Machines.BridgeFields.changeW t P h j else Specie.Machines.BridgeFields.leafC t P h j := by
      intro j hb1 hb2
      have := hties0 j hb1 (by omega)
      rw [this.1]
      congr 1
      simp only [eq_iff_iff, and_congr_left_iff]
      intro _; constructor <;> intro hh <;> omega
    have hrb := lock_rb M h3 R FR Od FO Pl Gr FB hS hM hA BL AL FRs FM FA hnc hnlf Sh hjs
    have hw := Specie.Machines.DigestStructural.window_words (hlasttag := hlast) M H hP b hncout k tx htx hje' Sh.j0_pos Sh.j0_le
      (by omega) hcin (by rw [hjs1]; omega) hties hrin hrout hrb
    rw [show js - 1 - j0 + 1 = js - j0 by omega] at hw
    exact ⟨hw, ha, hmc, hcin, by omega⟩
  · exact absurd hcol hnlf

/-- The register counterpart of lock_rb. -/
theorem reg_rb (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t)
    (hA : ApSat t) (BL : BatchLayout t n) (AL : AuthLayout t n)
    (FRs : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (FA : ApPermFaithful t P)
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hnlf : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    ∀ j, j0 ≤ j → j ≤ js - 1 → word t (j * h + 1) 1018 = Specie.Machines.BridgeFields.leafC t P h j := by
  have h2 := M.layout.two_le
  have h19 := M.h19
  have hTs := hT M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  obtain ⟨j0', jd', Sh', hall⟩ :=
    Specie.Machines.TxToState.register_delete_to_state M h3 R FR Od FO Pl Gr FB hS hM hA BL AL FRs FM FA hnc hnlf js
      hjs (by omega) Sh.reg
  obtain ⟨e0, ed⟩ := Specie.Machines.TxWindows.shape_unique_v3 Sh Sh'
  subst e0; subst ed
  intro j hb1 hb2
  have hj : (j + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs
  rcases Nat.lt_or_ge jd j with hlt | hge
  · have hout0 : t.main (j * h) 2959 = 1 := (Sh.out j hlt (by omega)).2
    have hwin : ∀ j', j0 < j' → j' ≤ j → t.main (j' * h) 2962 = 0 := by
      intro j' hq1 hq2
      have hjh : (j' + 1) * h ≤ segs * h :=
        le_trans (Nat.mul_le_mul_right h (by omega : j' + 1 ≤ js + 1)) hjs
      have hsc := Specie.Block.LaneSelection.sc0_of_segment M.layout j' hjh
      have := (V3.v3_no_start_in_window M.layout (parseSat M) Sh hjs hTs (j' * h)
        (by have : j0 * h + h ≤ j' * h := by
              have := Nat.mul_le_mul_right h (show j0 + 1 ≤ j' by omega)
              have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
              omega
            omega)
        (by have : (j' + 1) * h = j' * h + h := Nat.succ_mul j' h
            have : (js + 1) * h = js * h + h := Nat.succ_mul js h
            have : j' * h ≤ js * h := Nat.mul_le_mul_right h (by omega)
            omega)).1
      rw [hsc] at this; linarith
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hr, -⟩ :=
      Specie.Machines.TxToState.out_to_state_core M h3 R FR Od FO Pl Gr j0 j hj (by omega) hout0
        (Specie.Machines.TxToState.txidx_const_gen M Gr j0 j hj (by omega) hwin)
    exact hr
  · obtain ⟨-, -, -, -, -, -, -, -, hr, -, -⟩ := hall j hb1 hge
    exact hr

/-- A register window's segment words are the transaction's body words. -/
theorem register_words (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Od : Specie.Machines.OpDigest.OdSat t) (FO : Specie.Machines.OpDigest.OpPermFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t)
    (hA : ApSat t) (BL : BatchLayout t n) (AL : AuthLayout t n)
    (FRs : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (FA : ApPermFaithful t P)
    (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hnlf : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = Protocol.opTable H b)
    (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (hncr : ¬ Specie.Machines.DigestStructural.RegRightCollision t P H h segs b)
    (hncout : ¬ Specie.Protocol.ExecLink.OutCommitCollision t P H h segs b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (cid : Word) (pr : RegParams) (hk : tx.kind = .register cid pr) (hin : tx.inputs ≠ [])
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hx0 : t.main (j0 * h) 4373 = k + 1)
    (hlast : Q.DOM_LAST_OUTPUT = 1279349588)
    :
    V1.segWords t h j0 (js - j0) = Specie.Machines.DigestStructural.bodyWords Q H tx
    ∧ word t (js * h) 12 = cid
    ∧ jd + 1 - j0 = tx.inputs.length ∧ js - 1 - jd = tx.outputs.length := by
  have h2 := M.layout.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjs1 : js - 1 + 1 = js := by omega
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hje' : (js - 1 + 1) * h ≤ segs * h := by rw [hjs1]; omega
  obtain ⟨hcin, hce, hrin, hrout, hcid⟩ :=
    Specie.Machines.DigestStructural.register_positions M Gr h3 Od H hP b hlink hncl hncr k tx htx cid pr hk hin Sh
      hjs hx0
  have hauth := AuthModP.register_authorized_modp M js hjs (by omega) Sh.reg
  rcases hauth with hauth | hcol
  · obtain ⟨j0', jd', Sh', -, hties0, -, -, -⟩ := hauth
    obtain ⟨e0, ed⟩ := Specie.Machines.TxWindows.shape_unique_v3 Sh Sh'
    subst e0; subst ed
    have hties : ∀ j, j0 ≤ j → j ≤ js - 1 →
        word t (j * h + 1) 3431
          = if j = js - 1 ∧ jd < j then Specie.Machines.BridgeFields.changeW t P h j else Specie.Machines.BridgeFields.leafC t P h j := by
      intro j hb1 hb2
      have := hties0 j hb1 (by omega)
      rw [this.1]
      congr 1
      simp only [eq_iff_iff, and_congr_left_iff]
      intro _; constructor <;> intro hh <;> omega
    have hrb := reg_rb M h3 R FR Od FO Pl Gr FB hS hM hA BL AL FRs FM FA hnc hnlf Sh hjs
    have hw := Specie.Machines.DigestStructural.window_words (hlasttag := hlast) M H hP b hncout k tx htx hje' Sh.j0_pos Sh.j0_le
      (by omega) hcin (by rw [hjs1]; omega) hties hrin hrout hrb
    rw [show js - 1 - j0 + 1 = js - j0 by omega] at hw
    exact ⟨hw, hcid, hcin, by omega⟩
  · exact absurd hcol hnlf


/-- A spend window's start row carries STXSW = 1. -/
theorem start_of_shapeV1 (M : ModPremises t segs h E P)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    t.main (j0 * h) 2962 = 1 := by
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hj : (j0 + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ je + 1)) hje
  exact (Specie.Machines.TxWindows.start_iff M j0 hj Sh.j0_pos).2 ⟨Sh.del j0 le_rfl Sh.j0_le, Sh.prev_not_del⟩

/-- A lock window's start row carries STXSW = 1. -/
theorem start_of_shapeLock (M : ModPremises t segs h E P)
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    t.main (j0 * h) 2962 = 1 := by
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hj : (j0 + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ js + 1)) hjs
  exact (Specie.Machines.TxWindows.start_iff M j0 hj Sh.j0_pos).2 ⟨Sh.del j0 le_rfl Sh.j0_le, Sh.prev_not_del⟩

/-- A register window's start row carries STXSW = 1. -/
theorem start_of_shapeV3 (M : ModPremises t segs h E P)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    t.main (j0 * h) 2962 = 1 := by
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hj : (j0 + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ js + 1)) hjs
  exact (Specie.Machines.TxWindows.start_iff M j0 hj Sh.j0_pos).2 ⟨Sh.del j0 le_rfl Sh.j0_le, Sh.prev_not_del⟩

/-- Two transaction starts carrying the same TXIDX are the same segment. -/
theorem start_unique_of_txidx (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    {x y : Nat} (hx : (x + 1) * h ≤ segs * h) (hy : (y + 1) * h ≤ segs * h)
    (hsx : t.main (x * h) 2962 = 1) (hsy : t.main (y * h) 2962 = 1)
    (heq : t.main (x * h) 4373 = t.main (y * h) 4373) : x = y := by
  by_contra hne
  rcases Nat.lt_or_ge x y with hlt | hge
  · have := Specie.Machines.TxWindows.txidx_start_lt M Gr x y hlt hy hsy; omega
  · have hlt' : y < x := by omega
    have := Specie.Machines.TxWindows.txidx_start_lt M Gr y x hlt' hx hsx; omega

/-- If the chosen window is v1 and TXIDX names transaction k, then k is a spend. -/
theorem kind_spend_of_v1 (M : ModPremises t segs h E P) (hnlf : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = Protocol.opTable H b)
    (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (hx0 : t.main (j0 * h) 4373 = k + 1) : tx.kind = Protocol.Kind.spend := by
  have h2 := M.layout.two_le
  have h19 := M.h19
  have hTs := hT M
  have Gr := Specie.Machines.RailsLift.txidx_of_M M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjv : (j0 + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ je + 1)) hje
  have hjeT : (je + 1) * h < t.T := lt_of_le_of_lt hje M.hpad
  have hver := (V1.v1_version M.layout (parseSat M) (pinSat M) (v1Sat M)
    (SatAll.of_sub (sat_tx_version M) (by simp [Specie.Gen.LiftTxVersion.gates,
      Specie.Gen.LiftTxVersion.gates0])) Sh hje hTs hjeT).2
  have hj0b : j0 * h + 1 ≤ (je + 1) * h - 1 := by
    have hj0m : j0 * h ≤ je * h := Nat.mul_le_mul (by omega : j0 ≤ je) (le_refl h)
    have : (je + 1) * h = je * h + h := Nat.succ_mul je h
    omega
  obtain ⟨hlk0, hrg0⟩ := hver (j0 * h + 1) le_rfl hj0b
  rcases hk : tx.kind with _ | ⟨a, o, mc⟩ | ⟨cid, pr⟩
  · rfl
  ·
    exfalso
    obtain ⟨js, hjs, hpos, hlock, hall⟩ :=
      Specie.Machines.TxWindows.lock_window M Gr H hP b hlink hncl k tx htx a o mc hk
    obtain ⟨j0', jd', Sh', -, -, -, hslk, -, -, -, -, -, -, -, -, -⟩ :=
      SlfOwn.lock_authorized_of_lock' (premises M) hnlf (parseSat M) (pinSat M) (hostSat M) (v1Sat M).bridgeVersion js hjs
        hpos hlock
    have hx0' : t.main (j0' * h) 4373 = k + 1 := (hall j0' jd' Sh').1
    have _t1 := Sh'.j0_pos; have _t2 := Sh'.j0_le; have _t3 := Sh'.jd_lt
    have hjl : (j0' + 1) * h ≤ segs * h :=
      le_trans (Nat.mul_le_mul_right h (by omega : j0' + 1 ≤ js + 1)) hjs
    have heq : j0 = j0' :=
      start_unique_of_txidx M Gr hjv hjl (start_of_shapeV1 M Sh hje)
        (start_of_shapeLock M Sh' hjs) (by rw [hx0, hx0'])
    subst heq
    have hj0s : j0 * h + 1 ≤ js * h - 1 := by
      have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega)
      have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
      omega
    have := hslk (j0 * h + 1) le_rfl hj0s
    rw [hlk0] at this; exact zero_ne_one this
  ·
    exfalso
    obtain ⟨js, hjs, hpos, hreg, hall⟩ :=
      Specie.Machines.TxWindows.register_window M Gr H hP b hlink hncl k tx htx cid pr hk
    obtain ⟨j0', jd', Sh', -, -, -, hver', -, -, -⟩ :=
      V3.register_authorized_of_segment (premises M) hnlf (parseSat M) (pinSat M) (v1Sat M)
        (hostSat M) js hjs hpos hreg
    have hx0' : t.main (j0' * h) 4373 = k + 1 := (hall j0' jd' Sh').1
    have _t1 := Sh'.j0_pos; have _t2 := Sh'.j0_le; have _t3 := Sh'.jd_lt
    have hjl : (j0' + 1) * h ≤ segs * h :=
      le_trans (Nat.mul_le_mul_right h (by omega : j0' + 1 ≤ js + 1)) hjs
    have heq : j0 = j0' :=
      start_unique_of_txidx M Gr hjv hjl (start_of_shapeV1 M Sh hje)
        (start_of_shapeV3 M Sh' hjs) (by rw [hx0, hx0'])
    subst heq
    have hj0s : j0 * h + 1 ≤ js * h - 1 := by
      have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega)
      have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
      omega
    have := (hver' (j0 * h + 1) le_rfl hj0s).1
    rw [hrg0] at this; exact zero_ne_one this

/-- If the chosen window is v2 and TXIDX names transaction k, then k is a lock. -/
theorem kind_lock_of_v2 (M : ModPremises t segs h E P) (hnlf : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = Protocol.opTable H b)
    (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (hin : tx.inputs ≠ []) (hout : tx.kind = Protocol.Kind.spend → tx.outputs ≠ [])
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hx0 : t.main (j0 * h) 4373 = k + 1) : ∃ a o mc, tx.kind = .lock a o mc := by
  have h2 := M.layout.two_le
  have h19 := M.h19
  have hTs := hT M
  have Gr := Specie.Machines.RailsLift.txidx_of_M M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjv : (j0 + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ js + 1)) hjs
  have hj0s : j0 * h + 1 ≤ js * h - 1 := by
    have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega)
    have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
    omega
  obtain ⟨j0a, jda, Sha, -, -, -, hslk, -, -, -, -, -, -, -, -, -⟩ :=
    SlfOwn.lock_authorized_of_lock' (premises M) hnlf (parseSat M) (pinSat M) (hostSat M) (v1Sat M).bridgeVersion js hjs
      (by omega) Sh.lock
  obtain ⟨ea, eb⟩ := Specie.Machines.TxWindows.shape_unique Sh Sha
  subst ea; subst eb
  have hlk1 : t.main (j0 * h + 1) 4378 = 1 := hslk (j0 * h + 1) le_rfl hj0s
  rcases hk : tx.kind with _ | ⟨a, o, mc⟩ | ⟨cid, pr⟩
  · exfalso
    obtain ⟨j0', jd', je', Sh', hje', hx0', -, -⟩ :=
      Specie.Machines.TxWindows.spend_window M Gr H hP b hlink hncl k tx htx hk hin (hout hk)
    have _u1 := Sh'.j0_pos; have _u2 := Sh'.j0_le; have _u3 := Sh'.jd_lt
    have hjs' : (j0' + 1) * h ≤ segs * h :=
      le_trans (Nat.mul_le_mul_right h (by omega : j0' + 1 ≤ je' + 1)) hje'
    have heq : j0 = j0' :=
      start_unique_of_txidx M Gr hjv hjs' (start_of_shapeLock M Sh hjs)
        (start_of_shapeV1 M Sh' hje') (by rw [hx0, hx0'])
    subst heq
    have hjeT : (je' + 1) * h < t.T := lt_of_le_of_lt hje' M.hpad
    have hver := (V1.v1_version M.layout (parseSat M) (pinSat M) (v1Sat M)
      (SatAll.of_sub (sat_tx_version M) (by simp [Specie.Gen.LiftTxVersion.gates,
        Specie.Gen.LiftTxVersion.gates0])) Sh' hje' hTs hjeT).2
    have hj0b : j0 * h + 1 ≤ (je' + 1) * h - 1 := by
      have hj0m : j0 * h ≤ je' * h := Nat.mul_le_mul (by omega : j0 ≤ je') (le_refl h)
      have : (je' + 1) * h = je' * h + h := Nat.succ_mul je' h
      omega
    have := (hver (j0 * h + 1) le_rfl hj0b).1
    rw [hlk1] at this; exact one_ne_zero this
  · exact ⟨a, o, mc, rfl⟩
  · exfalso
    obtain ⟨js', hjs2, hpos', hreg', hall'⟩ :=
      Specie.Machines.TxWindows.register_window M Gr H hP b hlink hncl k tx htx cid pr hk
    obtain ⟨j0', jd', Sh', -, -, -, hver', -, -, -⟩ :=
      V3.register_authorized_of_segment (premises M) hnlf (parseSat M) (pinSat M) (v1Sat M)
        (hostSat M) js' hjs2 hpos' hreg'
    have hx0' : t.main (j0' * h) 4373 = k + 1 := (hall' j0' jd' Sh').1
    have _u1 := Sh'.j0_pos; have _u2 := Sh'.j0_le; have _u3 := Sh'.jd_lt
    have hjs3 : (j0' + 1) * h ≤ segs * h :=
      le_trans (Nat.mul_le_mul_right h (by omega : j0' + 1 ≤ js' + 1)) hjs2
    have heq : j0 = j0' :=
      start_unique_of_txidx M Gr hjv hjs3 (start_of_shapeLock M Sh hjs)
        (start_of_shapeV3 M Sh' hjs2) (by rw [hx0, hx0'])
    subst heq
    have hj0s' : j0 * h + 1 ≤ js' * h - 1 := by
      have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js' by omega)
      have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
      omega
    have hrg1 := (hver' (j0 * h + 1) le_rfl hj0s').1
    have htx104 : SatAll t [Specie.Extracted.TxVersion.ogc104] :=
      fun g hg => (premises M).sat_tx_version g (by simp at hg; simp [hg])
    have hex := Specie.Machines.TxVersion.exclusive _ _ _ _ _ _ _ _
      ((htx104 Specie.Extracted.TxVersion.ogc104 (by simp)).row (j0 * h + 1) (by
        have := M.hpad; have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega))
    rw [hlk1, hrg1] at hex; linarith

/-- If the chosen window is v3 and TXIDX names transaction k, then k is a register. -/
theorem kind_register_of_v3 (M : ModPremises t segs h E P) (hnlf : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = Protocol.opTable H b)
    (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (hin : tx.inputs ≠ []) (hout : tx.kind = Protocol.Kind.spend → tx.outputs ≠ [])
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hx0 : t.main (j0 * h) 4373 = k + 1) : ∃ cid pr, tx.kind = .register cid pr := by
  have h2 := M.layout.two_le
  have h19 := M.h19
  have hTs := hT M
  have Gr := Specie.Machines.RailsLift.txidx_of_M M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjv : (j0 + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ js + 1)) hjs
  have hj0s : j0 * h + 1 ≤ js * h - 1 := by
    have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega)
    have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
    omega
  obtain ⟨j0a, jda, Sha, -, -, -, hvera, -, -, -⟩ :=
    V3.register_authorized_of_segment (premises M) hnlf (parseSat M) (pinSat M) (v1Sat M)
      (hostSat M) js hjs (by omega) Sh.reg
  obtain ⟨ea, eb⟩ := Specie.Machines.TxWindows.shape_unique_v3 Sh Sha
  subst ea; subst eb
  have hrg1 : t.main (j0 * h + 1) 4380 = 1 := (hvera (j0 * h + 1) le_rfl hj0s).1
  rcases hk : tx.kind with _ | ⟨a, o, mc⟩ | ⟨cid, pr⟩
  · exfalso
    obtain ⟨j0', jd', je', Sh', hje', hx0', -, -⟩ :=
      Specie.Machines.TxWindows.spend_window M Gr H hP b hlink hncl k tx htx hk hin (hout hk)
    have _u1 := Sh'.j0_pos; have _u2 := Sh'.j0_le; have _u3 := Sh'.jd_lt
    have hjs' : (j0' + 1) * h ≤ segs * h :=
      le_trans (Nat.mul_le_mul_right h (by omega : j0' + 1 ≤ je' + 1)) hje'
    have heq : j0 = j0' :=
      start_unique_of_txidx M Gr hjv hjs' (start_of_shapeV3 M Sh hjs)
        (start_of_shapeV1 M Sh' hje') (by rw [hx0, hx0'])
    subst heq
    have hjeT : (je' + 1) * h < t.T := lt_of_le_of_lt hje' M.hpad
    have hver := (V1.v1_version M.layout (parseSat M) (pinSat M) (v1Sat M)
      (SatAll.of_sub (sat_tx_version M) (by simp [Specie.Gen.LiftTxVersion.gates,
        Specie.Gen.LiftTxVersion.gates0])) Sh' hje' hTs hjeT).2
    have hj0b : j0 * h + 1 ≤ (je' + 1) * h - 1 := by
      have hj0m : j0 * h ≤ je' * h := Nat.mul_le_mul (by omega : j0 ≤ je') (le_refl h)
      have : (je' + 1) * h = je' * h + h := Nat.succ_mul je' h
      omega
    have := (hver (j0 * h + 1) le_rfl hj0b).2
    rw [hrg1] at this; exact one_ne_zero this
  · exfalso
    obtain ⟨js', hjs2, hpos', hlock', hall'⟩ :=
      Specie.Machines.TxWindows.lock_window M Gr H hP b hlink hncl k tx htx a o mc hk
    obtain ⟨j0', jd', Sh', -, -, -, hslk', -, -, -, -, -, -, -, -, -⟩ :=
      SlfOwn.lock_authorized_of_lock' (premises M) hnlf (parseSat M) (pinSat M) (hostSat M) (v1Sat M).bridgeVersion js'
        hjs2 hpos' hlock'
    have hx0' : t.main (j0' * h) 4373 = k + 1 := (hall' j0' jd' Sh').1
    have _u1 := Sh'.j0_pos; have _u2 := Sh'.j0_le; have _u3 := Sh'.jd_lt
    have hjs3 : (j0' + 1) * h ≤ segs * h :=
      le_trans (Nat.mul_le_mul_right h (by omega : j0' + 1 ≤ js' + 1)) hjs2
    have heq : j0 = j0' :=
      start_unique_of_txidx M Gr hjv hjs3 (start_of_shapeV3 M Sh hjs)
        (start_of_shapeLock M Sh' hjs2) (by rw [hx0, hx0'])
    subst heq
    have hj0s' : j0 * h + 1 ≤ js' * h - 1 := by
      have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js' by omega)
      have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
      omega
    have hlk1 := hslk' (j0 * h + 1) le_rfl hj0s'
    have htx104 : SatAll t [Specie.Extracted.TxVersion.ogc104] :=
      fun g hg => (premises M).sat_tx_version g (by simp at hg; simp [hg])
    have hex := Specie.Machines.TxVersion.exclusive _ _ _ _ _ _ _ _
      ((htx104 Specie.Extracted.TxVersion.ogc104 (by simp)).row (j0 * h + 1) (by
        have := M.hpad; have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega))
    rw [hlk1, hrg1] at hex; linarith
  · exact ⟨cid, pr, rfl⟩


/-- The selected delete's owner cell is the owner of the spent input. -/
theorem owner_at_selected (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hncc : ¬ Specie.Protocol.ExecLink.CommitCollision t P H h segs b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    {j0 jd jsel : Nat} (hj0s : j0 ≤ jsel) (hjsd : jsel ≤ jd)
    (hnin : jd + 1 - j0 = tx.inputs.length)
    (hrin : ∀ p (hp : p < tx.inputs.length),
      word t ((j0 + p) * h + 1) 1018 = Protocol.commit H tx.inputs[p].coin)
    (hleaf : word t (jsel * h + 1) 1018 = Specie.Machines.BridgeFields.leafC t P h jsel)
    (hjs : (jsel + 1) * h ≤ segs * h) :
    ∃ inp : Input Sig, tx.inputs[jsel - j0]? = some inp ∧ jsel - j0 < tx.inputs.length
      ∧ word t (jsel * h) 12 = inp.coin.owner := by
  have hp : jsel - j0 < tx.inputs.length := by omega
  refine ⟨tx.inputs[jsel - j0], List.getElem?_eq_getElem hp, hp, ?_⟩
  have hj : j0 + (jsel - j0) = jsel := by omega
  have h1 := hrin (jsel - j0) hp
  rw [hj, hleaf] at h1
  simp only [Specie.Machines.BridgeFields.leafC] at h1
  exact Specie.Protocol.ExecLink.owner_of_commit H hP h segs b hncc jsel k hjs tx _ htx (List.getElem_mem hp) h1

end Specie.Block.TxIndexLink
