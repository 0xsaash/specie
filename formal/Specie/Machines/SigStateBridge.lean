import Specie.Gen.AirColumns
import Specie.Machines.SigState
import Specie.Machines.BatchMsgFold
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Signature to state for the bridge transaction versions: lock (v2) and register (v3).
These are the twins of `Specie.Machines.SigState.v1_input_authenticated`. The positional pairing
is the same for every version; what differs is the tx's signed message, which the lock and
register authorization lemmas establish (or exhibit a lock-fold collision), together with the
tx-window lemmas for each version.
The shared steps are factored here: `delete_position` gives an active delete's batch position
(root = the consumed leaf's owner limb, verified message = the delete's message), and
`delete_msg_is_start_msg` shows a delete's message equals the tx-start message.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.SigState

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Layout

variable {t : Trace} {P : Word → Word → Word} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {b : Nat} {sigMsg : Nat → Word}

/-- An active delete has a batch position whose root is its leaf owner and message is its MSG. -/
theorem delete_position (M : ModPremises t segs h E P)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (SL : SigLayout t b)
    (FR : RsdPermFaithful t P) (BM : BatchMsgs t P sigMsg) (hnc : ¬ SigFoldCollision t P sigMsg)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hdel : t.main (j * h) c_DEL = 1) :
    let dels := delRows t (t.T - 1); let groups := groupRows t t.T
    ∃ i, ∃ h1 : i < dels.length, ∃ h2 : i < groups.length,
      dels[i] = j * h ∧ rootAt t groups[i] = word t (j * h) 12 ∧ sigMsg groups[i] = word t (j * h) 1520 := by
  intro dels groups
  have hB : BlkSat t := blkSat M
  have hsd : Sat t Specie.Extracted.OpSelectors.ogc4 := sat_sdcm0 M
  have L := M.layout
  have hpad := M.hpad
  have h19 := M.h19
  have S := parseSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hjT : j * h < t.T - 1 := by omega
  have hsc0 : t.pp (j * h) 0 = 1 := by rw [L.sc0]; simp [Nat.mul_mod_left]; omega
  have hsd' : t.main (j * h) c_DCM0 = 1 := by
    have := hsd.row (j * h) (by omega); simp only [Specie.Extracted.OpSelectors.ogc4, hsc0, hdel] at this; linarith
  have hia : t.main (j * h) c_ISACT = 1 := by
    obtain ⟨ba, _⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h) (by omega)
    rcases ba with h0 | h1
    · have := (Specie.Machines.Grammar.one_hot S.bools S.partition (j * h) (by omega)).1 h0; rw [this.1] at hdel; exact absurd hdel (by norm_num)
    · exact h1
  have hg : dgate t (j * h) ≠ 0 := by simp [dgate, hsd', hia]
  have hmem : j * h ∈ dels := delRows_mem (j * h) hg (t.T - 1) hjT
  obtain ⟨i, h1, hi⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨hl, hpos⟩ := position_paired hB FB hS SL FR BM hnc (by omega)
  have h2 : i < groups.length := by rw [← hl]; exact h1
  obtain ⟨hroot, hmsg⟩ := hpos i h1 h2
  refine ⟨i, h1, h2, hi, ?_, ?_⟩
  · rw [hroot, hi]; rfl
  · rw [hmsg, hi]; rfl

/-- A delete's message equals the message latched at its tx start. -/
theorem delete_msg_is_start_msg (M : ModPremises t segs h E P) (j0 j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hj0 : j0 * h ≤ j * h) (hstart : t.main (j0 * h) c_STXSW = 1) (hsc0 : t.pp (j0 * h) 0 = 1)
    (hno : ∀ q, j0 * h < q → q ≤ j * h → t.main q c_STXSW * t.pp q 0 = 0) (hdel : t.main (j * h) c_DEL = 1) :
    word t (j * h) 1520 = word t (j0 * h) 1520 := by
  have hB : BlkSat t := blkSat M
  have hsd : Sat t Specie.Extracted.OpSelectors.ogc4 := sat_sdcm0 M
  have L := M.layout
  have hpad := M.hpad
  have h19 := M.h19
  have S := parseSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hsc0j : t.pp (j * h) 0 = 1 := by rw [L.sc0]; simp [Nat.mul_mod_left]; omega
  have hsd' : t.main (j * h) c_DCM0 = 1 := by
    have := hsd.row (j * h) (by omega); simp only [Specie.Extracted.OpSelectors.ogc4, hsc0j, hdel] at this; linarith
  have hia : t.main (j * h) c_ISACT = 1 := by
    obtain ⟨ba, _⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h) (by omega)
    rcases ba with h0 | h1
    · have := (Specie.Machines.Grammar.one_hot S.bools S.partition (j * h) (by omega)).1 h0; rw [this.1] at hdel; exact absurd hdel (by norm_num)
    · exact h1
  have hg : dgate t (j * h) ≠ 0 := by simp [dgate, hsd', hia]
  have sat_lane : SatAll t Specie.Machines.MsgLane.laneGates := (Specie.Machines.MsgLaneLift.lane_lift (premises M).prime (premises M).lane_canon (premises M).lane_mod).1
  have hc := Specie.Machines.MsgLane.txmsg_const sat_lane (j0 * h) (by omega) hstart hsc0 (j * h) hj0 (by omega) hno
  have hrep := delete_msg_is_txmsg hB (j * h) (by omega) hg
  rw [hrep, hc]

/-- No tx starts strictly inside the window from a tx's first segment to a given delete. -/
theorem no_start_upto (L : Layout segs h t.pp) (h19 : 19 ≤ h) (j0 j js : Nat) (hj0 : j0 ≤ j) (hjs : j < js)
    (hwin : ∀ q, j0 * h + 1 < q → q < (js + 1) * h → t.main q c_STXSW * t.pp q 0 = 0) :
    ∀ q, j0 * h < q → q ≤ j * h → t.main q c_STXSW * t.pp q 0 = 0 := by
  intro q hq1 hq2
  by_cases hqa : q = j0 * h + 1
  · subst hqa
    have : t.pp (j0 * h + 1) 0 = 0 := by
      rw [L.sc0]; rw [if_neg]; intro hc; have := hc.2; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at this; omega
    rw [this]; ring
  · have hjh : j * h < (js + 1) * h := by
      have := Nat.mul_le_mul_right h (show j + 1 ≤ js + 1 by omega); rw [Nat.succ_mul j h] at this; omega
    exact hwin q (by omega) (by omega)

/-- Each delete of a lock tx is signed over the lock digest under its leaf owner's root. -/
theorem lock_inputs_authenticated (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (SL : SigLayout t b)
    (FR : RsdPermFaithful t P) (BM : BatchMsgs t P sigMsg) (hnc : ¬ SigFoldCollision t P sigMsg) (hncl : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hlock : t.main (js * h) c_SLOCKW = 1) :
    let dels := delRows t (t.T - 1); let groups := groupRows t t.T
    ∃ j0 jd, Specie.Machines.TxParse.Shape t h j0 jd js ∧
      ∀ j, j0 ≤ j → j ≤ jd →
        ∃ i, ∃ h1 : i < dels.length, ∃ h2 : i < groups.length,
          dels[i] = j * h
          ∧ rootAt t groups[i] = word t (j * h) 12
          ∧ sigMsg groups[i] = Specie.Machines.MsgLane.txMessage E P
              ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12, word t (js * h + 1) 12, word t (js * h) 0]).foldl P
                (LockSeq.seedV2 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
          ∧ Specie.Machines.StateRail.leafOld t j h = (fun i : Fin 12 => t.main (j * h + 1) c_DCM1 * t.main (j * h + 1) c_ISACT
              * (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)) i) := by
  intro dels groups
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  rcases lock_authorized_modp M js hjs hpos hlock with ⟨j0, jd, Sh, hf⟩ | hcol
  · have hmsg := hf.1
    refine ⟨j0, jd, Sh, fun j hj0 hjd => ?_⟩
    have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
    have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs
    have hdel : t.main (j * h) c_DEL = 1 := Sh.del j hj0 hjd
    obtain ⟨i, h1, h2, hi, hroot, hsm⟩ := delete_position M FB hS SL FR BM hnc j hj hdel
    obtain ⟨hstart, hsc0⟩ := Specie.Machines.TxParse.tx_start L S Sh hjs hT
    have hno := no_start_upto L h19 j0 j js hj0 (by omega) (fun q hq1 hq2 => (Specie.Machines.TxParse.no_start_in_window L S Sh hjs hT q hq1 hq2).1)
    have hm := delete_msg_is_start_msg M j0 j hj (Nat.mul_le_mul_right h hj0) hstart hsc0 hno hdel
    have lc := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 j hj hT
    exact ⟨i, h1, h2, hi, hroot, by rw [hsm, hm]; exact hmsg, lc.2.2.2⟩
  · exact absurd hcol hncl

/-- As for lock, for a register tx and its register digest. -/
theorem register_inputs_authenticated (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (SL : SigLayout t b)
    (FR : RsdPermFaithful t P) (BM : BatchMsgs t P sigMsg) (hnc : ¬ SigFoldCollision t P sigMsg) (hncl : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hreg : t.main (js * h) c_SREGW = 1) :
    let dels := delRows t (t.T - 1); let groups := groupRows t t.T
    ∃ j0 jd, V3.ShapeV3 t h j0 jd js ∧
      ∀ j, j0 ≤ j → j ≤ jd →
        ∃ i, ∃ h1 : i < dels.length, ∃ h2 : i < groups.length,
          dels[i] = j * h
          ∧ rootAt t groups[i] = word t (j * h) 12
          ∧ sigMsg groups[i] = Specie.Machines.MsgLane.txMessage E P
              ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12]).foldl P (LockSeq.seedV3 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
          ∧ Specie.Machines.StateRail.leafOld t j h = (fun i : Fin 12 => t.main (j * h + 1) c_DCM1 * t.main (j * h + 1) c_ISACT
              * (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)) i) := by
  intro dels groups
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  rcases register_authorized_modp M js hjs hpos hreg with ⟨j0, jd, Sh, hf⟩ | hcol
  · have hmsg := hf.1
    refine ⟨j0, jd, Sh, fun j hj0 hjd => ?_⟩
    have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
    have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs
    have hdel : t.main (j * h) c_DEL = 1 := Sh.del j hj0 hjd
    obtain ⟨i, h1, h2, hi, hroot, hsm⟩ := delete_position M FB hS SL FR BM hnc j hj hdel
    obtain ⟨hstart, hsc0⟩ := V3.v3_tx_start L S Sh hjs hT
    have hno := no_start_upto L h19 j0 j js hj0 (by omega) (fun q hq1 hq2 => (V3.v3_no_start_in_window L S Sh hjs hT q hq1 hq2).1)
    have hm := delete_msg_is_start_msg M j0 j hj (Nat.mul_le_mul_right h hj0) hstart hsc0 hno hdel
    have lc := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 j hj hT
    exact ⟨i, h1, h2, hi, hroot, by rw [hsm, hm]; exact hmsg, lc.2.2.2⟩
  · exact absurd hcol hncl

theorem lock_inputs_authenticated_batch {n : Nat} (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t) (BL : BatchLayout t n)
    (FR : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hncl : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hlock : t.main (js * h) c_SLOCKW = 1) :
    let dels := delRows t (t.T - 1); let groups := groupRows t t.T
    ∃ j0 jd, Specie.Machines.TxParse.Shape t h j0 jd js ∧
      ∀ j, j0 ≤ j → j ≤ jd →
        ∃ i, ∃ h1 : i < dels.length, ∃ h2 : i < groups.length,
          dels[i] = j * h
          ∧ rootAt t groups[i] = word t (j * h) 12
          ∧ msgOfGroup t groups[i] = Specie.Machines.MsgLane.txMessage E P
              ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12, word t (js * h + 1) 12, word t (js * h) 0]).foldl P
                (LockSeq.seedV2 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
          ∧ Specie.Machines.StateRail.leafOld t j h = (fun i : Fin 12 => t.main (j * h + 1) c_DCM1 * t.main (j * h + 1) c_ISACT
              * (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)) i) :=
  lock_inputs_authenticated M h3 FB hS (sigLayout_derived hM BL) FR (batchMsgs_derived FM hM BL) hnc hncl js hjs hpos hlock

theorem register_inputs_authenticated_batch {n : Nat} (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (hM : MsdSat t) (BL : BatchLayout t n)
    (FR : RsdPermFaithful t P) (FM : MsdPermFaithful t P) (hnc : ¬ SigFoldCollision t P (msgOfGroup t)) (hncl : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hreg : t.main (js * h) c_SREGW = 1) :
    let dels := delRows t (t.T - 1); let groups := groupRows t t.T
    ∃ j0 jd, V3.ShapeV3 t h j0 jd js ∧
      ∀ j, j0 ≤ j → j ≤ jd →
        ∃ i, ∃ h1 : i < dels.length, ∃ h2 : i < groups.length,
          dels[i] = j * h
          ∧ rootAt t groups[i] = word t (j * h) 12
          ∧ msgOfGroup t groups[i] = Specie.Machines.MsgLane.txMessage E P
              ((V1.segWords t h j0 (js - j0) ++ [word t (js * h) 12]).foldl P (LockSeq.seedV3 (fun i => t.main (j0 * h + 1) (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main (j0 * h + 1) (Specie.Gen.AirColumns.FD_D + i))))
          ∧ Specie.Machines.StateRail.leafOld t j h = (fun i : Fin 12 => t.main (j * h + 1) c_DCM1 * t.main (j * h + 1) c_ISACT
              * (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)) i) :=
  register_inputs_authenticated M h3 FB hS (sigLayout_derived hM BL) FR (batchMsgs_derived FM hM BL) hnc hncl js hjs hpos hreg

end Specie.Machines.SigState
