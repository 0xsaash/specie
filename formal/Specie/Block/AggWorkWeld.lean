import Specie.Block.AggDescent
import Specie.Machines.WorkWeld
import Specie.Block.WorkFieldLift

/-!
Connects the aggregate's verified work component to the extracted work24 theorems.
The 16-bit range of the work-group public inputs and the equality of those groups with the
header's work (`floor(2^256 / (target + 1))` for the decoded target) are derived from the
extracted gate theorems about work24, so the aggregate consumes the extraction.
The supplied trusted boundary is `WorkFieldTraceOf`: a verifying work24 wrap's public inputs are
those of a trace with canonical field cells that satisfies the gates modulo p. The step from field
to integer satisfaction is the proved `workSatZ_of_field`. Conditional on the circuit-model
correspondence for the fold side; the work24 side is the extractor's output.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Specie.Block.AggWorkWeld

open Specie.Block.AggInterface
open Specie.Trace
open Specie.Machines.WorkGates
open Specie.Machines.WorkLift
open Specie.Machines.WorkScan
open Specie.Machines.WorkUnique
open Specie.Extracted.WorkIndex
open Specie.Block.NBitsGadget (beValue)


theorem pre_shift (f : Nat → Int) :
    ∀ n, pre f (n + 1) = f 0 * 2 ^ n + pre (fun s => f (s + 1)) n := by
  intro n
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    have e : pre f (n + 1 + 1) = 2 * pre f (n + 1) + f (n + 1) := rfl
    rw [e, ih]
    have e2 : pre (fun s => f (s + 1)) (n + 1) = 2 * pre (fun s => f (s + 1)) n + f (n + 1) := rfl
    rw [e2]
    ring

/-- The prefix value depends only on the first n entries. -/
theorem beValue_eq_pre : ∀ (bs : List Nat),
    (beValue bs : Int) = pre (fun s => (bs.getD s 0 : Int)) bs.length := by
  intro bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hlen : (b :: bs).length = bs.length + 1 := rfl
    rw [hlen, pre_shift]
    have hb : ((b :: bs).getD 0 0 : Int) = (b : Int) := by simp
    have htl : ∀ s, ((b :: bs).getD (s + 1) 0 : Int) = (bs.getD s 0 : Int) := by
      intro s; simp
    have hfun : (fun s => ((b :: bs).getD (s + 1) 0 : Int)) = fun s => (bs.getD s 0 : Int) := by
      funext s; exact htl s
    rw [hb, hfun, ← ih]
    show ((b * 2 ^ bs.length + beValue bs : Nat) : Int) = (b : Int) * 2 ^ bs.length + (beValue bs : Int)
    push_cast
    ring

theorem groupVal_shift (f : Nat → Int) :
    ∀ n, groupVal f (n + 1) = f 0 + 65536 * groupVal (fun g => f (g + 1)) n := by
  intro n
  induction n with
  | zero => simp [groupVal]
  | succ n ih =>
    have e : groupVal f (n + 1 + 1) = groupVal f (n + 1) + f (n + 1) * 65536 ^ (n + 1) := rfl
    rw [e, ih]
    have e2 : groupVal (fun g => f (g + 1)) (n + 1)
        = groupVal (fun g => f (g + 1)) n + f (n + 1) * 65536 ^ n := rfl
    rw [e2]
    ring

theorem ofGroups_eq_groupVal : ∀ (l : List Nat),
    (Specie.Machines.WorkSpec.ofGroups l : Int) = groupVal (fun g => (l.getD g 0 : Int)) l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    rw [hlen, groupVal_shift]
    have hx : ((x :: xs).getD 0 0 : Int) = (x : Int) := by simp
    have hfun : (fun g => ((x :: xs).getD (g + 1) 0 : Int)) = fun g => (xs.getD g 0 : Int) := by
      funext g; simp
    rw [hx, hfun, ← ih]
    show ((x + Specie.Machines.WorkSpec.groupBase * Specie.Machines.WorkSpec.ofGroups xs : Nat) : Int)
      = (x : Int) + 65536 * (Specie.Machines.WorkSpec.ofGroups xs : Int)
    unfold Specie.Machines.WorkSpec.groupBase
    push_cast
    ring

/-- `groupVal` reads only the first n entries, so agreement on them fixes the value. -/
theorem groupVal_congr {f g : Nat → Int} : ∀ n, (∀ i, i < n → f i = g i) → groupVal f n = groupVal g n
  | 0, _ => rfl
  | n + 1, h => by
    have e1 : groupVal f (n + 1) = groupVal f n + f n * 65536 ^ n := rfl
    have e2 : groupVal g (n + 1) = groupVal g n + g n * 65536 ^ n := rfl
    rw [e1, e2, groupVal_congr n (fun i hi => h i (by omega)), h n (by omega)]


private theorem pb0 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 0) ∧ t.pub_ (256 + 0) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb1 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 1) ∧ t.pub_ (256 + 1) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb2 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 2) ∧ t.pub_ (256 + 2) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb3 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 3) ∧ t.pub_ (256 + 3) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb4 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 4) ∧ t.pub_ (256 + 4) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb5 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 5) ∧ t.pub_ (256 + 5) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb6 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 6) ∧ t.pub_ (256 + 6) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb7 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 7) ∧ t.pub_ (256 + 7) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb8 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 8) ∧ t.pub_ (256 + 8) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb9 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 9) ∧ t.pub_ (256 + 9) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb10 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 10) ∧ t.pub_ (256 + 10) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb11 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 11) ∧ t.pub_ (256 + 11) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb12 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 12) ∧ t.pub_ (256 + 12) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb13 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 13) ∧ t.pub_ (256 + 13) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb14 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 14) ∧ t.pub_ (256 + 14) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

private theorem pb15 {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ (256 + 15) ∧ t.pub_ (256 + 15) ≤ 65535 := by
  refine workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr ?_
  intro j hj
  interval_cases j <;> exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr

theorem workPi_bits_all {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    ∀ g, g < 16 → 0 ≤ t.pub_ (256 + g) ∧ t.pub_ (256 + g) ≤ 65535 := by
  intro g hg
  interval_cases g
  · exact pb0 h hr
  · exact pb1 h hr
  · exact pb2 h hr
  · exact pb3 h hr
  · exact pb4 h hr
  · exact pb5 h hr
  · exact pb6 h hr
  · exact pb7 h hr
  · exact pb8 h hr
  · exact pb9 h hr
  · exact pb10 h hr
  · exact pb11 h hr
  · exact pb12 h hr
  · exact pb13 h hr
  · exact pb14 h hr
  · exact pb15 h hr


/-- Supplied: a verifying work wrap's public inputs are those of a canonical satisfying trace. -/
structure WorkFieldTraceOf (V : ProofSystem) (cfg : Config) : Prop where
  trace_of_verified : ∀ (w : StepWitness V), WorkComponents V cfg w →
    ∃ t : Trace, Specie.Block.WorkFieldLift.CanonW t ∧ Specie.Lift.SatAllModP t allGates ∧ 0 < t.T
      ∧ (∀ s, s < 256 → t.pub_ s = (w.targetBits.getD s 0 : Int))
      ∧ (∀ g, g < 16 → t.pub_ (256 + g) = (w.workGroups.getD g 0 : Int))

/-- Intermediate interface: integer gate satisfaction plus the public-input identifications. -/
structure WorkTraceOf (V : ProofSystem) (cfg : Config) : Prop where
  trace_of_verified : ∀ (w : StepWitness V), WorkComponents V cfg w →
    ∃ t : Trace, WorkSatZ t ∧ 0 < t.T
      ∧ (∀ s, s < 256 → t.pub_ s = (w.targetBits.getD s 0 : Int))
      ∧ (∀ g, g < 16 → t.pub_ (256 + g) = (w.workGroups.getD g 0 : Int))

/-- The field trace gives the integer trace via the proved field-to-integer lift. -/
theorem workTraceOf_of_field {V : ProofSystem} {cfg : Config} (WF : WorkFieldTraceOf V cfg) :
    WorkTraceOf V cfg := by
  refine ⟨fun w SW => ?_⟩
  obtain ⟨t, hcanon, hmodp, hT, htb, hpi⟩ := WF.trace_of_verified w SW
  exact ⟨t, Specie.Block.WorkFieldLift.workSatZ_of_field hcanon hmodp, hT, htb, hpi⟩

/-- The work-group public inputs are in range, from work24's booleanity gates. -/
theorem work24Range_of_trace {V : ProofSystem} {cfg : Config} (WT : WorkTraceOf V cfg) :
    Work24Range V cfg := by
  refine ⟨fun w SW g hg => ?_⟩
  obtain ⟨t, hsat, hT, -, hpi⟩ := WT.trace_of_verified w SW
  have hb := workPi_bits_all hsat hT g hg
  rw [hpi g hg] at hb
  unfold Specie.Machines.WorkSpec.groupBase
  omega

/-- The work groups recompose to floor(2^256/(target+1)) for the proof's target. -/
theorem work_value_of_trace {V : ProofSystem} {cfg : Config} (WT : WorkTraceOf V cfg)
    {w : StepWitness V} (SW : WorkComponents V cfg w) (htlen : w.targetBits.length = 256) :
    0 < beValue w.targetBits
      ∧ Specie.Machines.WorkSpec.ofGroups w.workGroups = Specie.Machines.WorkSpec.workFromTarget (beValue w.targetBits) := by
  obtain ⟨t, hsat, hT, htb, hpi⟩ := WT.trace_of_verified w SW
  obtain ⟨hpos, hq⟩ := workPi_is_workFromTarget_of_nonempty hsat hT
  have htint : tInt t.pub_ = (beValue w.targetBits : Int) := by
    rw [← pre_tbit_eq_tInt, beValue_eq_pre, htlen]
    exact Specie.Machines.WorkWeld.pre_congr 256 (fun s hs => htb s hs)
  have hwint : workPiInt t.pub_ = (Specie.Machines.WorkSpec.ofGroups w.workGroups : Int) := by
    rw [ofGroups_eq_groupVal, work_groups_len_of_components SW, workPiInt]
    exact groupVal_congr 16 (fun i hi => hpi i hi)
  rw [htint] at hpos hq
  rw [hwint] at hq
  refine ⟨by omega, ?_⟩
  rw [Int.toNat_natCast, Int.toNat_natCast] at hq
  exact hq

/-- A step's work groups are the work of the target its header nBits decodes to. -/
theorem work_weld {V : ProofSystem} {cfg : Config} (WT : WorkTraceOf V cfg)
    {w : StepWitness V} (SW : WorkComponents V cfg w) (N : NBitsComponents V w)
    {T : Nat} (hdec : Specie.Machines.PowSpec.targetOfNBits (w.nbitsLo + 65536 * w.nbitsHi) = some T) :
    0 < T ∧ Specie.Machines.WorkSpec.ofGroups w.workGroups = Specie.Machines.WorkSpec.workFromTarget T := by
  have hgad := step_target_bits_decode N
  have htlen : w.targetBits.length = 256 := by
    rw [← N.target_welded]; exact N.constraints.pi_len
  have hT : T = beValue w.targetBits := by
    rw [hdec] at hgad
    exact Option.some_inj.mp hgad
  obtain ⟨hpos, hval⟩ := work_value_of_trace WT SW htlen
  rw [hT]
  exact ⟨hpos, hval⟩

/-- At the base step the exiting cumulative work is the work of its declared difficulty. -/
theorem base_cum_is_header_work {V : ProofSystem} {cfg : Config}
    (WT : WorkTraceOf V cfg) {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (SW : WorkComponents V cfg w) (N : NBitsComponents V w)
    (hc : w.cond = 0) {T : Nat}
    (hdec : Specie.Machines.PowSpec.targetOfNBits (w.nbitsLo + 65536 * w.nbitsHi) = some T) :
    Specie.Machines.WorkSpec.ofGroups cur.cum = Specie.Machines.WorkSpec.workFromTarget T := by
  obtain ⟨-, hval⟩ := work_weld WT SW N hdec
  rw [cum_advance_base SC SW ((work24Range_of_trace WT).work_groups_bounded w SW) hc, hval]


theorem work24Range_of_field {V : ProofSystem} {cfg : Config} (WF : WorkFieldTraceOf V cfg) :
    Work24Range V cfg :=
  work24Range_of_trace (workTraceOf_of_field WF)

theorem work_weld_of_field {V : ProofSystem} {cfg : Config} (WF : WorkFieldTraceOf V cfg)
    {w : StepWitness V} (SW : WorkComponents V cfg w) (N : NBitsComponents V w)
    {T : Nat} (hdec : Specie.Machines.PowSpec.targetOfNBits (w.nbitsLo + 65536 * w.nbitsHi) = some T) :
    0 < T ∧ Specie.Machines.WorkSpec.ofGroups w.workGroups = Specie.Machines.WorkSpec.workFromTarget T :=
  work_weld (workTraceOf_of_field WF) SW N hdec

/-- Splits the work conjuncts across one named trace instead of collapsing it. -/
theorem work_split_of_field {V : ProofSystem} {cfg : Config} (WF : WorkFieldTraceOf V cfg)
    {w : StepWitness V} (SW : WorkComponents V cfg w) (N : NBitsComponents V w)
    {T : Nat} (hdec : Specie.Machines.PowSpec.targetOfNBits (w.nbitsLo + 65536 * w.nbitsHi) = some T) :
    ∃ t : Trace,
      (workPiInt t.pub_).toNat = Specie.Machines.WorkSpec.workFromTarget T
      ∧ Specie.Machines.WorkSpec.ofGroups w.workGroups = (workPiInt t.pub_).toNat := by
  have hgad := step_target_bits_decode N
  have htlen : w.targetBits.length = 256 := by
    rw [← N.target_welded]; exact N.constraints.pi_len
  have hT : T = beValue w.targetBits := by
    rw [hdec] at hgad
    exact Option.some_inj.mp hgad
  obtain ⟨t, hsat, hTpos, htb, hpi⟩ := (workTraceOf_of_field WF).trace_of_verified w SW
  obtain ⟨-, hq⟩ := workPi_is_workFromTarget_of_nonempty hsat hTpos
  have htint : tInt t.pub_ = (beValue w.targetBits : Int) := by
    rw [← pre_tbit_eq_tInt, beValue_eq_pre, htlen]
    exact Specie.Machines.WorkWeld.pre_congr 256 (fun s hs => htb s hs)
  have hwint : workPiInt t.pub_ = (Specie.Machines.WorkSpec.ofGroups w.workGroups : Int) := by
    rw [ofGroups_eq_groupVal, work_groups_len_of_components SW, workPiInt]
    exact groupVal_congr 16 (fun i hi => hpi i hi)
  rw [htint, Int.toNat_natCast] at hq
  exact ⟨t, by rw [hT]; exact hq, by rw [hwint, Int.toNat_natCast]⟩

theorem base_cum_is_header_work_of_field {V : ProofSystem} {cfg : Config}
    (WF : WorkFieldTraceOf V cfg) {cur : AggPIs} {w : StepWitness V}
    (SC : StepConstraints V cfg cur w) (SW : WorkComponents V cfg w) (N : NBitsComponents V w)
    (hc : w.cond = 0) {T : Nat}
    (hdec : Specie.Machines.PowSpec.targetOfNBits (w.nbitsLo + 65536 * w.nbitsHi) = some T) :
    Specie.Machines.WorkSpec.ofGroups cur.cum = Specie.Machines.WorkSpec.workFromTarget T :=
  base_cum_is_header_work (workTraceOf_of_field WF) SC SW N hc hdec


theorem control_beValue_msb_first : beValue [1, 0, 0, 0] = 8 := by decide

theorem control_pre_msb_first : pre (fun s => (([1, 0, 0, 0] : List Nat).getD s 0 : Int)) 4 = 8 := by
  simp only [pre]
  norm_num

theorem control_ofGroups_little_endian : Specie.Machines.WorkSpec.ofGroups [1, 0] = 1 := by
  simp [Specie.Machines.WorkSpec.ofGroups, Specie.Machines.WorkSpec.groupBase]

theorem control_groupVal_little_endian :
    groupVal (fun g => (([1, 0] : List Nat).getD g 0 : Int)) 2 = 1 := by
  simp only [groupVal]
  norm_num


namespace ModelRefutation

open Specie.Block.AggDescent.Usable

theorem model_work_groups_zero : Specie.Machines.WorkSpec.ofGroups (wit 1 1 0).workGroups = 0 := by
  show Specie.Machines.WorkSpec.ofGroups (List.replicate 16 0) = 0
  induction (16 : Nat) with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; simp [Specie.Machines.WorkSpec.ofGroups, ih]

theorem model_target_is_two_pow_232 :
    beValue (wit 1 1 0).targetBits = 2 ^ 232 := by
  show beValue Specie.Block.NBitsGadget.Usable.witA.piBits = 2 ^ 232
  rw [Specie.Block.NBitsGadget.Usable.target_A,
    show (256 : Nat) = 2 ^ 8 from by norm_num, ← pow_mul]

/-- `WorkFieldTraceOf` is false over the usability model. -/
theorem workFieldTraceOf_false : WorkFieldTraceOf V cfg → False := by
  intro WF
  have hdec := step_target_bits_decode (mk_sn 1 1 0)
  obtain ⟨-, hval⟩ := work_weld_of_field WF (mk_sw 1 1 0) (mk_sn 1 1 0) hdec
  rw [model_work_groups_zero, model_target_is_two_pow_232,
    Specie.Machines.WorkSpec.workFromTarget_maxTarget] at hval
  exact absurd hval (by norm_num)

/-- Anything conditional on `WorkFieldTraceOf` over the model is vacuous. -/
theorem anything_over_the_model_is_vacuous (P : Prop) : WorkFieldTraceOf V cfg → P := by
  intro WF
  exact absurd WF (fun h => workFieldTraceOf_false h)

/-- `Work24Range` still holds over the model, directly from its verification relation. -/
theorem work24Range_still_exhibited : Work24Range V cfg := work24_range

end ModelRefutation


end Specie.Block.AggWorkWeld
