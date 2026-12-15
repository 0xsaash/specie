import Specie.Gen.AirColumns
import Specie.Machines.LockSequence
import Specie.Machines.LiftCore
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Field-level authorization for lock (v2) and register (v3) bridge transactions.
The sequence theorems of `LockSequence` are composed with the state-rail and change-word ties,
so every ordinary segment word is expressed through the executed leaf's amount, owner and salt,
and with the signed head fields (counts, fee ceiling, expiry) at the tx's reset and end rows.
For a bridge tx the last segment before the bridge segment is the last output (its word is the
change word) when the tx has outputs, or the last delete of a 0-output lock (its word is the
executed leaf commitment). Every other segment's word is its executed leaf commitment.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.BridgeFields

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Layout Specie.Machines.TxParse Specie.Machines.LockAuth

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- The executed leaf commitment of segment `j`: `h2(h2(amount, owner), salt)` from its commit rows. -/
def leafC (t : Trace) (P : Word → Word → Word) (h j : Nat) : Word :=
  P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)

/-- The change word of segment `j`: `h2(h2(tag, owner), salt)` with the last-output domain tag. -/
def changeW (t : Trace) (P : Word → Word → Word) (h j : Nat) : Word :=
  P (P Specie.Machines.LockAuth.lastOutW (word t (j * h) 12)) (word t (j * h + 1) 12)

/-- On a bridge tx's commit-row-1 rows, the last-output flag is 1 only on the last output. -/
theorem bshape_slastout (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (V : V1.V1Sat t)
    (hT : segs * h ≤ t.T) (h5 : 5 ≤ h)
    {j0 jd js : Nat} (Sh : SlfOwn.BShape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hslf0 : ∀ j, j0 ≤ j → j < js → t.main (j * h + 1) c_SLF = 0)
    (j : Nat) (hj0 : j0 ≤ j) (hjlt : j < js) :
    t.main (j * h + 1) c_SDIGFOLD = 1 ∧
    t.main (j * h + 1) c_SLASTOUT = (if j + 1 = js ∧ jd < j then 1 else 0) := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjreal : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs
  have hhj : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hsc1 := V1.sc1_of L j hjreal
  have hdel := Specie.Machines.Grammar.del_const L (S.carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hjreal hT (j * h + 1) (by omega) (by omega)
  have hout := out_const L S Pn j hjreal hT (j * h + 1) (by omega) (by omega)
  have hslf := hslf0 j hj0 hjlt
  have hjT : (j + 1) * h < t.T := by have := Nat.mul_le_mul_right h (show j + 1 ≤ js by omega); omega
  have hhn := V1.hasnext_of L V hT j hjreal hjT (j * h + 1) (by omega) (by omega)
  have hf : t.main (j * h + 1) c_SDIGFOLD = 1 := by
    rw [sdigfold_def S.sdigfold _ (by omega), hsc1, hdel, hout, hslf]
    by_cases hjd : j ≤ jd
    · have hd1 := Sh.del j hj0 hjd
      obtain ⟨_, _, hdi⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition (j * h) (by omega)
      have hins0 : t.main (j * h) c_INS = 0 := by
        rcases mul_eq_zero.mp hdi with h | h
        · rw [hd1] at h; norm_num at h
        · exact h
      rw [hd1, Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def _ (by omega) hins0]; ring
    · obtain ⟨hd0, ho1⟩ := Sh.out j (by omega) hjlt
      have hany := Specie.Machines.Grammar.anydel_const L (S.carries Specie.Extracted.OpStructure.ogc308 (by simp)) j hjreal hT (j * h + 1) (by omega) (by omega)
      have hany1 : t.main (j * h) c_ANYDEL = 1 := SlfOwn.anydel_after L S hT j0 (Sh.del j0 le_rfl Sh.j0_le) j (by omega) hjreal
      rw [hd0, ho1, hany, hany1]; ring
  refine ⟨hf, ?_⟩
  have g := V.slastout_def.row (j * h + 1) (by omega)
  simp only [Specie.Extracted.SlastOut.ogc52] at g
  rw [hf, hslf, hout, hhn] at g
  by_cases hjd : j ≤ jd
  · have hd1 := Sh.del j hj0 hjd
    obtain ⟨_, _, hdi⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition (j * h) (by omega)
    have hins0 : t.main (j * h) c_INS = 0 := by
      rcases mul_eq_zero.mp hdi with h | h
      · rw [hd1] at h; norm_num at h
      · exact h
    rw [Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def _ (by omega) hins0] at g
    rw [if_neg (by omega)]; linarith
  · have ho := (Sh.out j (by omega) hjlt).2
    rw [ho] at g
    by_cases hlast : j + 1 = js
    · have hnb : t.main ((j + 1) * h) 2959 = 0 := by rw [hlast]; exact (SlfOwn.bridge_class S (js * h) (by omega) Sh.bridge).2
      rw [hnb] at g; rw [if_pos ⟨hlast, by omega⟩]; linarith
    · have := (Sh.out (j + 1) (by omega) (by omega)).2
      rw [this] at g; rw [if_neg (by intro hc; exact hlast hc.1)]; linarith

/-- The executed-field identity of every ordinary segment word of a bridge tx. -/
theorem bshape_words (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (V : V1.V1Sat t)
    (hT : segs * h ≤ t.T) (h5 : 5 ≤ h) (Cw : V1.CwPermFaithful t P) (hcw : SatAll t V1.cwGates)
    (Rf : Specie.Machines.StateRail.RailPermFaithful t P) (Rs : Specie.Machines.StateRail.RailSat t)
    {j0 jd js : Nat} (Sh : SlfOwn.BShape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hslf0 : ∀ j, j0 ≤ j → j < js → t.main (j * h + 1) c_SLF = 0)
    (j : Nat) (hj0 : j0 ≤ j) (hjlt : j < js) :
    word t (j * h + 1) 3431 = (if j + 1 = js ∧ jd < j then changeW t P h j else leafC t P h j)
    ∧ word t (j * h + 1) 263 = leafC t P h j := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjreal : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs
  have hhj : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  obtain ⟨hf, hsl⟩ := bshape_slastout H L S Pn V hT h5 Sh hjs hslf0 j hj0 hjlt
  have lc := Specie.Machines.StateRail.leaf_commitments L Rf Rs (by omega) j hjreal hT
  refine ⟨?_, lc.2.2.1⟩
  by_cases hc : j + 1 = js ∧ jd < j
  · rw [if_pos hc]; rw [if_pos hc] at hsl
    have hsc0 : t.pp (j * h) 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by omega, Nat.mul_mod_left j h⟩]
    rw [V1.tie_last_word V (j * h + 1) (by omega) hf (hslf0 j hj0 hjlt) hsl, Cw.outer (j * h + 1) (by omega), Cw.tag (j * h + 1) (by omega),
      V1.cwown_tie hcw (j * h) (by omega) hsc0]; rfl
  · rw [if_neg hc]; rw [if_neg hc] at hsl
    rw [V1.tie_nonlast_word V (j * h + 1) (by omega) hf (hslf0 j hj0 hjlt) hsl]; exact lc.2.2.1

/-- A lock tx's signed message, segment words and signed head match the executed rows. -/
theorem lock_authorized_fields (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P) (S : ParseSat t) (Pn : PinSat t) (V : V1.V1Sat t)
    (H : SlfOwn.HostSat t) (hw0 : SatAll t V1.w0Gates) (Cw : V1.CwPermFaithful t P) (hcw : SatAll t V1.cwGates)
    (Rf : Specie.Machines.StateRail.RailPermFaithful t P) (Rs : Specie.Machines.StateRail.RailSat t)
    (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t) (D : Specie.Machines.LiftCore.DRanges t)
    (hc : SatAll t Head.hcGates) (hf : SatAll t Head.fcCarryGates)
    (hm : Specie.Machines.LiftCore.SatAllModP t Specie.Machines.FeeCeilingSumLift.ceilGates)
    (hx : SatAll t Head.exGates) (hxb : SatAll t Head.edbGates)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hlock : t.main (js * h) c_SLOCKW = 1) :
    ∃ j0 jd, Shape t h j0 jd js ∧
      (let r0 := j0 * h; let a := j0 * h + 1; let s := js * h; let e := js * h - 1
       word t r0 1520 = Specie.Machines.MsgLane.txMessage E P
         ((V1.segWords t h j0 (js - j0) ++ [word t s 12, word t (s + 1) 12, word t s 0]).foldl P
           (LockSeq.seedV2 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i))))
       ∧ (∀ j, j0 ≤ j → j < js →
           word t (j * h + 1) 3431 = (if j + 1 = js ∧ jd < j then changeW t P h j else leafC t P h j)
           ∧ word t (j * h + 1) 263 = leafC t P h j)
       ∧ (t.main e c_FEEG = t.main a c_W0F ∧ t.main e c_NOUT = t.main a c_W0F_1)
       ∧ (t.main e c_FEE_LO + 65536 * t.main e c_FEE_HI) + (t.main e c_SEC_LO + 65536 * t.main e c_SEC_HI)
       ≤ t.main a c_W0F_2 + 65536 * t.main a c_W0F_3
       ∧ t.pub_ 118 + 65536 * t.pub_ 119 ≤ t.main a c_W0F_4 + 65536 * t.main a c_W0F_5) := by
  have L := Pm.layout; have hT := Pm.hT; have h19 := Pm.h19
  obtain ⟨j0, jd, Sh, hseq⟩ := LockSeq.lock_sequence Pm hnc S Pn H V hw0 js hjs hpos hlock
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hhq : js * h = (js - 1) * h + h := by have := Nat.succ_mul (js - 1) h; rw [Nat.succ_eq_add_one, show js - 1 + 1 = js by omega] at this; exact this
  have hj0s : j0 * h + h ≤ js * h := by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega); have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega
  have hslf0 : ∀ j, j0 ≤ j → j < js → t.main (j*h+1) c_SLF = 0 := by
    intro j _ hj
    have real := Nat.mul_le_mul_right h (show j+1 ≤ js+1 by omega)
    rw [Nat.succ_mul] at real
    by_contra active
    obtain ⟨_, _, pos⟩ := SlfOwn.slf_row H L _ (by omega) active
    rw [Nat.mul_comm j h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at pos
    omega
  refine ⟨j0, jd, Sh, hseq, fun j hj0 hjlt => bshape_words H L S Pn V hT (by omega) Cw hcw Rf Rs (SlfOwn.shapeToB Sh) hjs hslf0 j hj0 hjlt, ?_, ?_, ?_⟩
  all_goals
    obtain ⟨hrst, _⟩ := reset_row L S Pm.slf_bool Sh hjs hT
    have hl : t.pp (js * h - 1) 3 = 1 := by
      have := V1.smlast_of L (js - 1) (by rw [show js - 1 + 1 = js by omega]; omega)
      rw [show (js - 1 + 1) * h - 1 = js * h - 1 by rw [show js - 1 + 1 = js by omega]] at this; exact this
    have hend : t.main (js * h - 1) c_STXEW = 1 := by
      have g := (Pm.sat_tx_version Specie.Extracted.TxVersion.ogc74 (by simp)).interior (js * h - 1) (by omega)
      exact Specie.Machines.TxVersion.lock_predecessor _ _ _ _ _ _ _ _ rfl hl (by rw [show js * h - 1 + 1 = js * h by omega]; exact hlock) g
    have hnorst : ∀ q, j0 * h + 1 < q → q ≤ js * h - 1 → t.main q c_SDIGRST = 0 := fun q h1 h3 =>
      (no_start_in_window L S Sh hjs hT q h1 (by omega)).2
  · exact Head.signed_counts hc _ _ (by omega) (by omega) hrst hnorst hend
  · exact (Head.signed_fee_ceiling C B D hf hm _ _ (by omega) (by omega) hrst hnorst hend).2.2
  · exact Head.signed_expiry hx hxb _ (by omega) hrst

theorem register_authorized_fields (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P) (S : ParseSat t) (Pn : PinSat t) (V : V1.V1Sat t)
    (H : SlfOwn.HostSat t) (hw0 : SatAll t V1.w0Gates) (Cw : V1.CwPermFaithful t P) (hcw : SatAll t V1.cwGates)
    (Rf : Specie.Machines.StateRail.RailPermFaithful t P) (Rs : Specie.Machines.StateRail.RailSat t)
    (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t) (D : Specie.Machines.LiftCore.DRanges t)
    (hc : SatAll t Head.hcGates) (hf : SatAll t Head.fcCarryGates)
    (hm : Specie.Machines.LiftCore.SatAllModP t Specie.Machines.FeeCeilingSumLift.ceilGates)
    (hx : SatAll t Head.exGates) (hxb : SatAll t Head.edbGates)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hreg : t.main (js * h) c_SREGW = 1) :
    ∃ j0 jd, V3.ShapeV3 t h j0 jd js ∧
      (let r0 := j0 * h; let a := j0 * h + 1; let s := js * h; let e := js * h - 1
       word t r0 1520 = Specie.Machines.MsgLane.txMessage E P
         ((V1.segWords t h j0 (js - j0) ++ [word t s 12]).foldl P (LockSeq.seedV3 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i))))
       ∧ (∀ j, j0 ≤ j → j < js →
           word t (j * h + 1) 3431 = (if j + 1 = js ∧ jd < j then changeW t P h j else leafC t P h j)
           ∧ word t (j * h + 1) 263 = leafC t P h j)
       ∧ (t.main e c_FEEG = t.main a c_W0F ∧ t.main e c_NOUT = t.main a c_W0F_1)
       ∧ (t.main e c_FEE_LO + 65536 * t.main e c_FEE_HI) + (t.main e c_SEC_LO + 65536 * t.main e c_SEC_HI)
       ≤ t.main a c_W0F_2 + 65536 * t.main a c_W0F_3
       ∧ t.pub_ 118 + 65536 * t.pub_ 119 ≤ t.main a c_W0F_4 + 65536 * t.main a c_W0F_5) := by
  have L := Pm.layout; have hT := Pm.hT; have h19 := Pm.h19
  obtain ⟨j0, jd, Sh, hseq⟩ := LockSeq.register_sequence Pm hnc S Pn V H hw0 js hjs hpos hreg
  obtain ⟨_, _, _, hver, hend, _, _⟩ := V3.register_authorized Pm hnc S Pn V H Sh hjs
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hhq : js * h = (js - 1) * h + h := by have := Nat.succ_mul (js - 1) h; rw [Nat.succ_eq_add_one, show js - 1 + 1 = js by omega] at this; exact this
  have hj0s : j0 * h + h ≤ js * h := by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega); have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega
  have hrg : ∀ r, j0 * h + 1 ≤ r → r ≤ js * h - 1 → t.main r c_SRGTX = 1 := fun r h1 h3 => (hver r h1 h3).1
  have hslf0 : ∀ j, j0 ≤ j → j < js → t.main (j*h+1) c_SLF = 0 := by
    intro j _ hj
    have real := Nat.mul_le_mul_right h (show j+1 ≤ js+1 by omega)
    rw [Nat.succ_mul] at real
    by_contra active
    obtain ⟨_, _, pos⟩ := SlfOwn.slf_row H L _ (by omega) active
    rw [Nat.mul_comm j h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at pos
    omega
  refine ⟨j0, jd, Sh, hseq, fun j hj0 hjlt => bshape_words H L S Pn V hT (by omega) Cw hcw Rf Rs (V3.toB Sh) hjs hslf0 j hj0 hjlt, ?_, ?_, ?_⟩
  all_goals
    obtain ⟨hrst, _⟩ := V3.v3_reset_row L S Pm.slf_bool Sh hjs hT
    have hnorst : ∀ q, j0 * h + 1 < q → q ≤ js * h - 1 → t.main q c_SDIGRST = 0 := fun q h1 h3 =>
      (V3.v3_no_start_in_window L S Sh hjs hT q h1 (by omega)).2
  · exact Head.signed_counts hc _ _ (by omega) (by omega) hrst hnorst hend
  · exact (Head.signed_fee_ceiling C B D hf hm _ _ (by omega) (by omega) hrst hnorst hend).2.2
  · exact Head.signed_expiry hx hxb _ (by omega) hrst

end Specie.Machines.BridgeFields
