import Specie.Block.NativeVerifyWindow
import Specie.Machines.LockSequence
import Specie.Machines.RegisterAuthorization
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
The block side of the signature window, for all three transaction versions.

For each delete row it shows that the row's message equals the transaction message of a seed:
the message lane is constant from the window's reset row, and the delete row's message is that lane.
`block_side_generic` is the version-independent tail with every bound an explicit premise; the v1,
v2 and v3 theorems instantiate it, and the later theorems derive the per-row message identity from
one per-row coverage fact or from a lane selection, with no version-specific shape required.

It supplies only the block side. Tying each seed to the protocol digest is a separate per-version
step and is not assembled here.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.WindowSides

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Machines.SigState Specie.Layout

variable {t : Trace} {P : Word → Word → Word} {E : Word → Specie.Machines.MsgLane.Lanes} {segs h : Nat}

/-- Version-independent tail: a delete row's message is the window seed's transaction message. -/
theorem block_side_generic
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hB : BlkSat t)
    {j0 jsel : Nat} (sd : Word)
    (hj0T : j0 * h < t.T) (hjsT : jsel * h < t.T) (hmono : j0 * h ≤ jsel * h)
    (hstx : t.main (j0 * h) c_STXSW = 1) (hsc0 : t.pp (j0 * h) 0 = 1)
    (hno : ∀ q, j0 * h < q → q ≤ jsel * h → t.main q c_STXSW * t.pp q 0 = 0)
    (hdg : dgate t (jsel * h) ≠ 0)
    (hauth : word t (j0 * h) 1520 = Specie.Machines.MsgLane.txMessage E P sd) :
    msgAt t (jsel * h) = Specie.Machines.MsgLane.txMessage E P sd := by
  have sat_lane : SatAll t Specie.Machines.MsgLane.laneGates :=
    (Specie.Machines.MsgLaneLift.lane_lift Pm.prime Pm.lane_canon Pm.lane_mod).1
  have hseam := delete_msg_is_txmsg hB (jsel * h) hjsT hdg
  have hcr := Specie.Machines.MsgLane.txmsg_const sat_lane (j0 * h) hj0T hstx hsc0 (jsel * h) hmono hjsT hno
  simp only [msgAt]
  rw [hseam, hcr, hauth]

/-- The v1 instantiation; reproduces the existing window theorem's conclusion. -/
theorem block_side_v1
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (Sp : Specie.Machines.TxParse.ParseSat t) (Pn : Specie.Machines.TxParse.PinSat t)
    (Vs : V1.V1Sat t) (Hh : SlfOwn.HostSat t) (hB : BlkSat t)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je)
    (hje : (je + 1) * h ≤ segs * h) (hjeT : (je + 1) * h < t.T)
    (jsel : Nat) (hj0 : j0 ≤ jsel) (hjd : jsel ≤ jd) (hdg : dgate t (jsel * h) ≠ 0) :
    msgAt t (jsel * h) = Specie.Machines.MsgLane.txMessage E P (word t (je * h + 2) 2989) :=
  Specie.Block.NativeVerifyWindow.block_side_of_window Pm Sp Pn Vs Hh hB Sh hje hjeT jsel hj0 hjd hdg

/-- Block side for v2 (lock) transactions. -/
theorem block_side_v2
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (Sp : Specie.Machines.TxParse.ParseSat t) (hB : BlkSat t)
    {j0 jd js jsel : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js)
    (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hj0 : j0 ≤ jsel) (hjd : jsel ≤ jd) (hdg : dgate t (jsel * h) ≠ 0)
    (sd : Word) (hauth : word t (j0 * h) 1520 = Specie.Machines.MsgLane.txMessage E P sd) :
    msgAt t (jsel * h) = Specie.Machines.MsgLane.txMessage E P sd := by
  have h2 := Pm.layout.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hmono : jsel * h ≤ js * h := Nat.mul_le_mul_right h (by omega)
  have hj0m : j0 * h ≤ jsel * h := Nat.mul_le_mul_right h hj0
  obtain ⟨hstx, hsc0⟩ := Specie.Machines.TxParse.tx_start Pm.layout Sp Sh hjs hT
  refine block_side_generic Pm hB sd (by omega) (by omega) (by omega) hstx hsc0 ?_ hdg hauth
  intro q hq1 hq2
  rcases Nat.lt_or_ge (j0 * h + 1) q with hgt | hle
  · exact (Specie.Machines.TxParse.no_start_in_window Pm.layout Sp Sh hjs hT q hgt (by omega)).1
  · have hq : q = j0 * h + 1 := by omega
    have hmod : (j0 * h + 1) % h = 1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hz : t.pp (j0 * h + 1) 0 = 0 := by rw [Pm.layout.sc0, if_neg (by simp [hmod])]
    rw [hq, hz]; ring

/-- Block side for v3 (registration) transactions. -/
theorem block_side_v3
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (Sp : Specie.Machines.TxParse.ParseSat t) (hB : BlkSat t)
    {j0 jd js jsel : Nat} (Sh : V3.ShapeV3 t h j0 jd js)
    (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hj0 : j0 ≤ jsel) (hjd : jsel ≤ jd) (hdg : dgate t (jsel * h) ≠ 0)
    (sd : Word) (hauth : word t (j0 * h) 1520 = Specie.Machines.MsgLane.txMessage E P sd) :
    msgAt t (jsel * h) = Specie.Machines.MsgLane.txMessage E P sd := by
  have h2 := Pm.layout.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hmono : jsel * h ≤ js * h := Nat.mul_le_mul_right h (by omega)
  have hj0m : j0 * h ≤ jsel * h := Nat.mul_le_mul_right h hj0
  obtain ⟨hstx, hsc0⟩ := V3.v3_tx_start Pm.layout Sp Sh hjs hT
  refine block_side_generic Pm hB sd (by omega) (by omega) (by omega) hstx hsc0 ?_ hdg hauth
  intro q hq1 hq2
  rcases Nat.lt_or_ge (j0 * h + 1) q with hgt | hle
  · exact (V3.v3_no_start_in_window Pm.layout Sp Sh hjs hT q hgt (by omega)).1
  · have hq : q = j0 * h + 1 := by omega
    have hmod : (j0 * h + 1) % h = 1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hz : t.pp (j0 * h + 1) 0 = 0 := by rw [Pm.layout.sc0, if_neg (by simp [hmod])]
    rw [hq, hz]; ring


/-- Every delete row's message is some seed's transaction message, from one per-row fact. -/
theorem sides_of_resets
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hB : BlkSat t)
    (cov : ∀ q ∈ delRows t (t.T - 1), ∃ (sd : Word) (j0 jsel : Nat),
        q = jsel * h ∧ j0 * h < t.T ∧ jsel * h < t.T ∧ j0 * h ≤ jsel * h
        ∧ t.main (j0 * h) c_STXSW = 1 ∧ t.pp (j0 * h) 0 = 1
        ∧ (∀ r, j0 * h < r → r ≤ jsel * h → t.main r c_STXSW * t.pp r 0 = 0)
        ∧ word t (j0 * h) 1520 = Specie.Machines.MsgLane.txMessage E P sd) :
    ∀ q ∈ delRows t (t.T - 1), ∃ sd, msgAt t q = Specie.Machines.MsgLane.txMessage E P sd := by
  intro q hq
  obtain ⟨sd, j0, jsel, hqe, hj0T, hjsT, hmono, hstx, hsc0, hno, hauth⟩ := cov q hq
  have hdg : dgate t q ≠ 0 := (delRows_elem (t.T - 1) q hq).2
  refine ⟨sd, ?_⟩
  rw [hqe] at hdg ⊢
  exact block_side_generic Pm hB sd hj0T hjsT hmono hstx hsc0 hno hdg hauth


/-- Same, taking the message from the transaction's lane segment. -/
theorem sides_of_lane_segment
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hB : BlkSat t)
    (cov : ∀ q ∈ delRows t (t.T - 1), ∃ (j0 s jsel : Nat),
        q = jsel * h ∧ s % h = 0 ∧ s + h ≤ segs * h
        ∧ j0 * h < t.T ∧ j0 * h ≤ jsel * h ∧ j0 * h ≤ s + 18 ∧ jsel * h < t.T
        ∧ t.main (j0 * h) c_STXSW = 1 ∧ t.pp (j0 * h) 0 = 1
        ∧ (∀ r, j0 * h < r → r ≤ jsel * h → t.main r c_STXSW * t.pp r 0 = 0)
        ∧ (∀ r, j0 * h < r → r ≤ s + 18 → t.main r c_STXSW * t.pp r 0 = 0)
        ∧ (∀ j, j ≤ 16 → t.main (s + 2 + j) c_SLO_SEG = 1)) :
    ∀ q ∈ delRows t (t.T - 1), ∃ sd, msgAt t q = Specie.Machines.MsgLane.txMessage E P sd := by
  intro q hq
  obtain ⟨j0, s, jsel, hqe, hsh, hreal, hj0T, hm1, hm18, h1T, hstx, hsc0, hno1, hno18, hslo⟩ := cov q hq
  have hdg : dgate t q ≠ 0 := (delRows_elem (t.T - 1) q hq).2
  have h19 := Pm.h19
  have hT := Pm.hT
  have h18T : s + 18 < t.T := by omega
  have sat_lane : SatAll t Specie.Machines.MsgLane.laneGates :=
    (Specie.Machines.MsgLaneLift.lane_lift Pm.prime Pm.lane_canon Pm.lane_mod).1
  refine ⟨word t (s + 2) 2989, ?_⟩
  have hseam := delete_msg_is_txmsg hB q (by omega) hdg
  have hc1 := Specie.Machines.MsgLane.txmsg_const sat_lane (j0 * h) hj0T hstx hsc0 (jsel * h) hm1 h1T hno1
  have hc18 := Specie.Machines.MsgLane.txmsg_const sat_lane (j0 * h) hj0T hstx hsc0 (s + 18) hm18 h18T hno18
  have hgen := Specie.Machines.MsgLane.signed_message_is_tx_message Pm.layout Pm.perm_expand Pm.perm_mfold sat_lane h19
    s hsh hreal hT hslo
  rw [hqe] at hseam ⊢
  simp only [msgAt]
  rw [hseam, hc1, ← hc18, hgen]

/-- Same, indexed by batch position with the lane segment given by a function. -/
theorem sides_at_positions
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hB : BlkSat t) (lane : Nat → Nat)
    (cov : ∀ i (h2 : i < (groupRows t t.T).length) (hdi : i < (delRows t (t.T - 1)).length),
        ∃ (j0 jsel : Nat),
        (delRows t (t.T - 1))[i] = jsel * h ∧ (lane i) % h = 0 ∧ lane i + h ≤ segs * h
        ∧ j0 * h < t.T ∧ j0 * h ≤ jsel * h ∧ j0 * h ≤ lane i + 18 ∧ jsel * h < t.T
        ∧ t.main (j0 * h) c_STXSW = 1 ∧ t.pp (j0 * h) 0 = 1
        ∧ (∀ r, j0 * h < r → r ≤ jsel * h → t.main r c_STXSW * t.pp r 0 = 0)
        ∧ (∀ r, j0 * h < r → r ≤ lane i + 18 → t.main r c_STXSW * t.pp r 0 = 0)
        ∧ (∀ j, j ≤ 16 → t.main (lane i + 2 + j) c_SLO_SEG = 1)) :
    ∀ i (h2 : i < (groupRows t t.T).length) (hdi : i < (delRows t (t.T - 1)).length),
      msgAt t ((delRows t (t.T - 1))[i]) = Specie.Machines.MsgLane.txMessage E P (word t (lane i + 2) 2989) := by
  intro i h2 hdi
  obtain ⟨j0, jsel, hqe, hsh, hreal, hj0T, hm1, hm18, h1T, hstx, hsc0, hno1, hno18, hslo⟩ :=
    cov i h2 hdi
  have hdg : dgate t ((delRows t (t.T - 1))[i]) ≠ 0 :=
    (delRows_elem (t.T - 1) _ (List.getElem_mem hdi)).2
  have h19 := Pm.h19
  have hT := Pm.hT
  have h18T : lane i + 18 < t.T := by omega
  have sat_lane : SatAll t Specie.Machines.MsgLane.laneGates :=
    (Specie.Machines.MsgLaneLift.lane_lift Pm.prime Pm.lane_canon Pm.lane_mod).1
  rw [hqe] at hdg ⊢
  have hseam := delete_msg_is_txmsg hB (jsel * h) h1T hdg
  have hc1 := Specie.Machines.MsgLane.txmsg_const sat_lane (j0 * h) hj0T hstx hsc0 (jsel * h) hm1 h1T hno1
  have hc18 := Specie.Machines.MsgLane.txmsg_const sat_lane (j0 * h) hj0T hstx hsc0 (lane i + 18) hm18 h18T hno18
  have hgen := Specie.Machines.MsgLane.signed_message_is_tx_message Pm.layout Pm.perm_expand Pm.perm_mfold sat_lane h19
    (lane i) hsh hreal hT hslo
  simp only [msgAt]
  rw [hseam, hc1, ← hc18, hgen]


/-- A per-position lane selection together with the evidence it selects within this trace. -/
structure LaneSel (t : Trace) (segs h : Nat) where
  lane : Nat → Nat
  cov : ∀ i (h2 : i < (Specie.Machines.SigState.groupRows t t.T).length)
      (hdi : i < (Specie.Machines.SigState.delRows t (t.T - 1)).length),
      ∃ (j0 jsel : Nat),
      (Specie.Machines.SigState.delRows t (t.T - 1))[i] = jsel * h ∧ (lane i) % h = 0 ∧ lane i + h ≤ segs * h
      ∧ j0 * h < t.T ∧ j0 * h ≤ jsel * h ∧ j0 * h ≤ lane i + 18 ∧ jsel * h < t.T
      ∧ t.main (j0 * h) c_STXSW = 1 ∧ t.pp (j0 * h) 0 = 1
      ∧ (∀ r, j0 * h < r → r ≤ jsel * h → t.main r c_STXSW * t.pp r 0 = 0)
      ∧ (∀ r, j0 * h < r → r ≤ lane i + 18 → t.main r c_STXSW * t.pp r 0 = 0)
      ∧ (∀ j, j ≤ 16 → t.main (lane i + 2 + j) c_SLO_SEG = 1)

/-- A selected lane segment lies inside the trace. -/
theorem LaneSel.inTrace {segs h : Nat} (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P)
    (LS : LaneSel t segs h) (i : Nat) (h2 : i < (Specie.Machines.SigState.groupRows t t.T).length)
    (hdi : i < (Specie.Machines.SigState.delRows t (t.T - 1)).length) : LS.lane i + 18 < t.T := by
  obtain ⟨j0, jsel, _, _, hreal, _, _, _, _, _, _, _, _, _⟩ := LS.cov i h2 hdi
  have h19 := Pm.h19
  have hT := Pm.hT
  omega

/-- Derives the per-position message identity from a LaneSel. -/
theorem sides_of_selection {segs h : Nat}
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hB : BlkSat t) (LS : LaneSel t segs h) :
    ∀ i (h2 : i < (Specie.Machines.SigState.groupRows t t.T).length)
      (hdi : i < (Specie.Machines.SigState.delRows t (t.T - 1)).length),
      msgAt t ((Specie.Machines.SigState.delRows t (t.T - 1))[i])
        = Specie.Machines.MsgLane.txMessage E P (word t (LS.lane i + 2) 2989) :=
  sides_at_positions Pm hB LS.lane LS.cov

end Specie.Block.WindowSides
