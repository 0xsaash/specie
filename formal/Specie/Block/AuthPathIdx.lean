import Specie.Machines.SigLanes
import Specie.Machines.KoalaLift
import Specie.Machines.ConstructProbe
import Specie.Machines.WitnessOf
import Specie.Machines.EnvOf

/-!
Index gate of the authentication path (`AuthPath.ogc1`) on the constructed trace.
The gate `pp 56 * (GIDX - (2 * PIDX + BIT))` ties three cells of the signature's leaf index at one
level: `GIDX = idx >> k`, `PIDX = idx >> (k + 1)` and `BIT = (idx >> k) mod 2`. Euclidean division
by two splits an integer into its half and its parity, so the identity holds over the integers and
hence modulo the field prime. The gate fires only on `pp 56` rows, which are auth rows (group
offsets 133..148), so the lane values read there are the auth-row ones.
-/

set_option maxRecDepth 100000

set_option linter.unusedVariables false

namespace Specie.Block.AuthPathIdx

open Specie.AirCol Specie.Trace Specie.Machines.SigLanes Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Machines.ConstructProbe

/-- Nested Euclidean division: dividing by m*2 equals dividing by m and then by 2, for m > 0. -/
theorem ediv_mul_two (a m : Int) (hm : 0 < m) : a / (m * 2) = a / m / 2 := by
  have h1 := Int.emod_add_mul_ediv a m
  have h2 := Int.emod_add_mul_ediv (a / m) 2
  have h3 := Int.emod_nonneg a hm.ne'
  have h4 := Int.emod_lt_of_pos a hm
  have h5 : 0 ≤ a / m % 2 := Int.emod_nonneg _ (by norm_num)
  have h6 : a / m % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  have h7 : m * (a / m % 2 + 2 * (a / m / 2)) = m * (a / m) := by rw [h2]
  have h8 : 0 ≤ m * (a / m % 2) := mul_nonneg hm.le h5
  have h9 : m * (a / m % 2) ≤ m * 1 := mul_le_mul_of_nonneg_left (by omega) hm.le
  have key := (Int.ediv_emod_unique (a := a) (b := m * 2) (q := a / m / 2) (r := a % m + m * (a / m % 2))
    (by positivity)).2 ⟨by nlinarith, by nlinarith, by nlinarith⟩
  exact key.1

theorem half_split (a : Int) (k : Nat) : a / 2 ^ k = 2 * (a / 2 ^ (k + 1)) + (a / 2 ^ k) % 2 := by
  have h : a / 2 ^ (k + 1) = (a / 2 ^ k) / 2 := by
    rw [pow_succ, ediv_mul_two a _ (by positivity)]
  omega

/-- The index gate `AuthPath.ogc1` holds on the constructed trace for signature index lanes. -/
theorem authpath_ogc1 (sigs : List Specie.Protocol.SigVerifyInst.SigWitness) (s : SelData)
    (hg : s.dXM_GIDX = xmGidx sigs) (hp : s.dXM_PIDX = xmPidx sigs) (hb : s.pXM_BIT = xmBit sigs)
    (T segs h n : Nat) (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row) :
    Specie.Lift.SatModP
      (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      Specie.Extracted.AuthPath.ogc1 := by
  intro r hr
  have e1 : (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c_XM_GIDX
      = xmGidx sigs r := by show s.dXM_GIDX r = _; rw [hg]
  have e2 : (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c_XM_PIDX
      = xmPidx sigs r := by show s.dXM_PIDX r = _; rw [hp]
  have e3 : (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c_XM_BIT
      = if xmBit sigs r then 1 else 0 := by show (if s.pXM_BIT r then (1:Int) else 0) = _; rw [hb]
  have e4 : (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 56
      = if r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 ≤ 148 then 1 else 0 := Specie.Machines.EnvOf.pp_56 segs h n r
  simp only [Specie.Extracted.AuthPath.ogc1, e1, e2, e3, e4]
  by_cases hc : r < n * 256 ∧ 133 ≤ r % 256 ∧ r % 256 ≤ 148
  · have ha : isAuth r = true := by simp [isAuth, GROUP, CHAINS, XH] <;> first | omega | (apply decide_eq_true; omega)
    have hs := half_split ((sigAt sigs r).leafIndex) (level r)
    simp only [if_pos hc, xmGidx, xmPidx, xmBit, ha, if_true, Bool.true_and]
    by_cases hb : ((sigAt sigs r).leafIndex / 2 ^ level r) % 2 = 1
    · simp [hb]; omega
    · simp [hb]; omega
  · simp [if_neg hc]

end Specie.Block.AuthPathIdx
