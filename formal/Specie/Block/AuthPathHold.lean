import Specie.Block.AuthPathIdx
import Specie.Machines.GateLedger

/-!
Shows that the auth-path hold gates (AuthPath.ogc26 and ogc39..ogc43) hold on the constructed trace.

The XMSS index lanes come from the signatures (xmGidx, xmPidx, xmKpx). Across two consecutive auth
rows of one group, the shifted index entering the next row is the parent index of this one
(GIDX(r + 1) = idx >> (k + 1) = PIDX(r)) and the tree seed is held. On the last auth row the
parent index is idx >> 16 = 0, because a leaf index is below 2^16.
-/

set_option maxRecDepth 100000

set_option linter.unusedVariables false

namespace Specie.Block.AuthPathHold

open Specie.AirCol Specie.Trace Specie.Machines.SigLanes Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Machines.ConstructProbe

/-- The index-lane and tree-seed hold gates of the auth path are satisfied. -/
theorem authpath_hold (sigs : List Specie.Protocol.SigVerifyInst.SigWitness) (s : SelData)
    (hg : s.dXM_GIDX = xmGidx sigs) (hp : s.dXM_PIDX = xmPidx sigs) (hk : s.dXM_KPX = xmKpx sigs)
    (hleaf : ∀ r, 0 ≤ (sigAt sigs r).leafIndex ∧ (sigAt sigs r).leafIndex < 2 ^ 16)
    (segs h n : Nat) (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row) :
    Specie.Lift.SatAllModP
      (traceOfFree (256 * n) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [Specie.Extracted.AuthPath.ogc26, Specie.Extracted.AuthPath.ogc39, Specie.Extracted.AuthPath.ogc40,
       Specie.Extracted.AuthPath.ogc41, Specie.Extracted.AuthPath.ogc42, Specie.Extracted.AuthPath.ogc43] := by
  have gidxAt : ∀ r, (traceOfFree (256 * n) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c_XM_GIDX = xmGidx sigs r :=
    fun r => by show s.dXM_GIDX r = _; rw [hg]
  have pidxAt : ∀ r, (traceOfFree (256 * n) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c_XM_PIDX = xmPidx sigs r :=
    fun r => by show s.dXM_PIDX r = _; rw [hp]
  have mk : ∀ r i, i < 4 → (traceOfFree (256 * n) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (c_XM_KPX + i) = xmKpx sigs r i :=
    fun r i hi => by
      interval_cases i
      · show s.dXM_KPX r 0 = _; rw [hk]
      · show s.dXM_KPX r 1 = _; rw [hk]
      · show s.dXM_KPX r 2 = _; rw [hk]
      · show s.dXM_KPX r 3 = _; rw [hk]
  have step : ∀ r, r < 256 * n → 133 ≤ r % 256 → r % 256 < 148 →
      Specie.Trace.nextRow (256 * n) r = r + 1 ∧ isAuth r = true ∧ isAuth (r + 1) = true ∧ sigAt sigs (r + 1) = sigAt sigs r ∧ level (r + 1) = level r + 1 := by
    intro r h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold Specie.Trace.nextRow; apply Nat.mod_eq_of_lt; omega
    · simp [isAuth, GROUP, CHAINS, XH] <;> first | omega | (apply decide_eq_true; omega)
    · simp [isAuth, GROUP, CHAINS, XH] <;> first | omega | (apply decide_eq_true; omega)
    · unfold sigAt; congr 1; simp [GROUP]; omega
    · unfold level; simp [GROUP, CHAINS]; omega
  have e58 : ∀ r, (traceOfFree (256 * n) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 58 = if r < n * 256 ∧ r % 256 = 148 then 1 else 0 := fun r => Specie.Machines.EnvOf.pp_58 segs h n r
  have e59 : ∀ r, (traceOfFree (256 * n) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 59 = if r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 < 148 then 1 else 0 := fun r => Specie.Machines.EnvOf.pp_59 segs h n r
  intro g hg'
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg'
  rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl
  · intro r hr
    simp only [Specie.Extracted.AuthPath.ogc26, pidxAt, e58]
    by_cases hc : r < n * 256 ∧ r % 256 = 148
    · have hl := hleaf r
      have ha : isAuth r = true := by simp [isAuth, GROUP, CHAINS, XH] <;> first | omega | (apply decide_eq_true; omega)
      have hlv : level r = 15 := by unfold level; simp [GROUP, CHAINS]; omega
      simp only [if_pos hc, xmPidx, ha, if_true, hlv]
      have : (sigAt sigs r).leafIndex / 2 ^ (15 + 1) = 0 := Int.ediv_eq_zero_of_lt hl.1 (by norm_num; omega)
      rw [this]; simp
    · simp [if_neg hc]
  all_goals
    intro r hr
    simp only [Specie.Extracted.AuthPath.ogc39, Specie.Extracted.AuthPath.ogc40, Specie.Extracted.AuthPath.ogc41,
      Specie.Extracted.AuthPath.ogc42, Specie.Extracted.AuthPath.ogc43, e59]
    by_cases hc : r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 < 148
    · obtain ⟨hn, ha, ha1, hs, hl⟩ := step r (by have := hc.1; omega) hc.2.1 hc.2.2
      simp only [if_pos hc]
      show _ * ((traceOfFree (256 * n) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main (Specie.Trace.nextRow (256 * n) r) _ - _) % _ = 0
      rw [hn]
      first
        | (rw [gidxAt, pidxAt]; simp only [xmGidx, xmPidx, ha, ha1, hs, hl, if_true]; simp [pow_succ])
        | (have e1 := mk (r + 1) 0 (by omega); have e2 := mk r 0 (by omega); simp only [Nat.add_zero] at e1 e2; rw [e1, e2]; simp only [xmKpx, ha, ha1, hs, if_true]; simp)
        | (have e1 := mk (r + 1) 1 (by omega); have e2 := mk r 1 (by omega); rw [e1, e2]; simp only [xmKpx, ha, ha1, hs, if_true]; simp)
        | (have e1 := mk (r + 1) 2 (by omega); have e2 := mk r 2 (by omega); rw [e1, e2]; simp only [xmKpx, ha, ha1, hs, if_true]; simp)
        | (have e1 := mk (r + 1) 3 (by omega); have e2 := mk r 3 (by omega); rw [e1, e2]; simp only [xmKpx, ha, ha1, hs, if_true]; simp)
    · simp [if_neg hc]


/-- BatchMsg.ogc48: the real-group flag is held across a group's rows. -/
theorem batchmsg_hold (sigs : List Specie.Protocol.SigVerifyInst.SigWitness) (s : SelData)
    (hm : s.pMB_IS_REAL = isReal sigs)
    (segs h n : Nat) (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row) :
    Specie.Lift.SatAllModP
      (traceOfFree (256 * n) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [Specie.Extracted.BatchMsg.ogc48] := by
  have realAt : ∀ r, (traceOfFree (256 * n) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c_MB_IS_REAL = if isReal sigs r then 1 else 0 :=
    fun r => by show (if s.pMB_IS_REAL r then (1 : Int) else 0) = _; rw [hm]
  have e55 : ∀ r, (traceOfFree (256 * n) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 55 = if r < n * 256 ∧ r % 256 ≠ 255 then 1 else 0 := fun r => rfl
  intro g hg'
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg'
  rcases hg' with rfl
  intro r hr
  simp only [Specie.Extracted.BatchMsg.ogc48, e55, Specie.Trace.trans]
  by_cases hc : r < n * 256 ∧ r % 256 ≠ 255
  · have hn : Specie.Trace.nextRow (256 * n) r = r + 1 := by unfold Specie.Trace.nextRow; apply Nat.mod_eq_of_lt; omega
    have hsame : isReal sigs (r + 1) = isReal sigs r := by
      unfold isReal; simp only [GROUP]; have : (r + 1) / 256 = r / 256 := by omega
      simp only [this]; try rfl
    simp only [if_pos hc]
    show _ * (1 * ((traceOfFree (256 * n) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main (Specie.Trace.nextRow (256 * n) r) c_MB_IS_REAL - _)) % _ = 0
    rw [hn, realAt, realAt, hsame]; simp <;> first | rfl | exact decide_eq_decide.2 Iff.rfl | (congr 1)
  · simp [if_neg hc] <;> first | rfl | exact decide_eq_decide.2 Iff.rfl | (congr 1)

end Specie.Block.AuthPathHold
