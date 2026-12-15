import Specie.Machines.WitnessSel
import Specie.Machines.ConstructProbe
import Specie.Machines.EnvOf
import Specie.Machines.DefBridge
import Specie.Gen.ExtractedOpStructure
import Specie.Gen.ExtractedPaddingTail
import Specie.Gen.ExtractedOpSelectors
import Specie.Gen.ExtractedTxVersion
import Specie.Gen.ExtractedSlastOut
import Specie.Gen.ExtractedLockContent
import Mathlib.Tactic

/-!
Selector-structure gates proved from the block's own record.

Fifteen gates constrain only the witness's op-selector columns and the segment layout: the op
selectors sum to the active flag, each selector is constant within a segment, the row after the
real prefix is padding, nothing is active on the last row, and version-2 and version-3
transactions are disjoint. Each is a computation on a SelData whose op predicates are the row's
op type, over the layout; the remaining premises are shape facts (0 < h, the real segments fit
the class, and segs * h < T). Gates reading STXEW, MB_IS_REAL or XM_PIDX are not covered, since
those columns come from the unconstrained remainder of the record.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace Specie.Machines.SelDataSat

open Specie.Trace Specie.Lift Specie.AuthModP Specie.Machines.ConstructProbe Specie.Machines.DefBridge
open Specie.Machines.WitnessInput Specie.Machines.WitnessCond Specie.Gen.WitnessBool Specie.Machines.WitnessSel

/-- Away from a segment's last row, the next row lies in the same segment. -/
theorem div_succ_same (h r : Nat) (hh : 0 < h) (hm : r % h ≠ h - 1) : (r + 1) / h = r / h := by
  have hlt : r % h < h := Nat.mod_lt r hh
  have hsum : r / h * h + r % h = r := Nat.div_add_mod' r h
  apply Nat.div_eq_of_lt_le
  · have := Nat.div_mul_le_self r h; omega
  · rw [Nat.add_mul, Nat.one_mul]; omega

/-- The op type is constant within a segment and none past the real prefix. -/
theorem ot_step (segSpecs : List Specie.Protocol.ExecLink.OpSpec) (segs h r : Nat) (hh : 0 < h)
    (hlen : segSpecs.length ≤ segs) (hn : ¬ (r < segs * h ∧ r % h = h - 1)) :
    otOf segSpecs h (r + 1) = otOf segSpecs h r := by
  unfold otOf
  by_cases hr : r < segs * h
  · have hm : r % h ≠ h - 1 := fun hc => hn ⟨hr, hc⟩
    rw [div_succ_same h r hh hm]
  · have hge : segs * h ≤ r := Nat.le_of_not_lt hr
    have k1 : segSpecs.length ≤ r / h :=
      le_trans hlen ((Nat.le_div_iff_mul_le hh).2 hge)
    have k2 : segSpecs.length ≤ (r + 1) / h :=
      le_trans hlen ((Nat.le_div_iff_mul_le hh).2 (Nat.le_succ_of_le hge))
    simp [List.getElem?_eq_none k1, List.getElem?_eq_none k2]

/-- The witness column indices these gates read. -/
def witCols : List Nat := [2953, 2954, 2955, 2969, 4374, 4375, 4376, 4378, 4380,
  514, 4608, 5389, 5390, 5391, 5392, 5422, 2963, 2966, 3458]

/-- A trace whose witness columns are the record's and whose preprocessed half is the layout. -/
structure IsRec (t : Trace) (segs h n : Nat) (s : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St) : Prop where
  main : ∀ r c, c ∈ witCols → t.main r c = Specie.Machines.WitnessOf.frOf (witOf s) wired r c
  pp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k

/-- A gate vanishing off the transition rows needs only its transition-row case. -/
theorem sat_of_trans {t : Trace} {g : Gate}
    (h0 : ∀ r, r < t.T → ¬ r + 1 < t.T → g (t.main r) (t.main (nextRow t.T r)) (t.pp r)
        (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) 0 % 2130706433 = 0)
    (h1 : ∀ r, r < t.T → r + 1 < t.T → g (t.main r) (t.main (r + 1)) (t.pp r) (t.pp (r + 1)) t.pub_
        (first r) (last t.T r) 1 % 2130706433 = 0) : SatModP t g := by
  intro r hr
  by_cases hT : r + 1 < t.T
  · have hnr : nextRow t.T r = r + 1 := nextRow_succ hT
    have := h1 r hr hT
    rw [hnr]
    simpa [Specie.Trace.trans, if_pos hT] using this
  · have h0' := h0 r hr hT
    have : Specie.Trace.trans t.T r = 0 := by unfold Specie.Trace.trans; rw [if_neg hT]
    rw [this]; exact h0'

/-- Within a segment, a record field is held by the transition gate. -/
theorem hold_seg {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (c : Nat) (F : Nat → Int) (hcw : c ∈ witCols)
    (hmain : ∀ r, Specie.Machines.WitnessOf.frOf (witOf s) wired r c = F r)
    (hF : ∀ r, ¬ (r < segs * h ∧ r % h = h - 1) → F (r + 1) = F r) :
    SatModP t (fun l n lp np pub_ FIRST LAST TRANS => TRANS * (((1) - (lp 3)) * ((n c) - (l c)))) := by
  refine sat_of_trans (fun r _ _ => by simp) (fun r _ hT => ?_)
  show (1 : Int) * ((1 - t.pp r 3) * (t.main (r + 1) c - t.main r c)) % 2130706433 = 0
  rw [R.pp, R.main r c hcw, R.main (r + 1) c hcw, hmain, hmain, Specie.Machines.EnvOf.pp_3]
  by_cases hc : r < segs * h ∧ r % h = h - 1
  · simp [hc]
  · simp [hc, hF r hc]

/-- Rows past the real prefix have no op. -/
theorem ot_none (ss : List Specie.Protocol.ExecLink.OpSpec) (segs h r : Nat) (hh : 0 < h)
    (hlen : ss.length ≤ segs) (hr : segs * h ≤ r) : otOf ss h r = none := by
  unfold otOf
  have : ss.length ≤ r / h := le_trans hlen ((Nat.le_div_iff_mul_le hh).2 hr)
  simp [List.getElem?_eq_none this]

/-- All seven op fields are constant when the op type is. -/
theorem op_step {ss : List Specie.Protocol.ExecLink.OpSpec} {h : Nat} {s : SelData}
    (hop : opPreds (otOf ss h) s) (r : Nat) (hot : otOf ss h (r + 1) = otOf ss h r) :
    (witOf s).ISACT (r + 1) = (witOf s).ISACT r ∧ (witOf s).DEL (r + 1) = (witOf s).DEL r
    ∧ (witOf s).INS (r + 1) = (witOf s).INS r ∧ (witOf s).MAT (r + 1) = (witOf s).MAT r
    ∧ (witOf s).SLOCKW (r + 1) = (witOf s).SLOCKW r ∧ (witOf s).SRELW (r + 1) = (witOf s).SRELW r
    ∧ (witOf s).SREGW (r + 1) = (witOf s).SREGW r := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  simp [witOf, hD, hI, hM, hL, hG, hR, hA, hot]

/-- With no op, nothing is active and nothing is deleted. -/
theorem op_none {ss : List Specie.Protocol.ExecLink.OpSpec} {h : Nat} {s : SelData}
    (hop : opPreds (otOf ss h) s) (r : Nat) (hot : otOf ss h r = none) :
    (witOf s).ISACT r = 0 ∧ (witOf s).DEL r = 0 := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  simp [witOf, hD, hA, hot]

section gates
variable {t : Trace} {segs h n : Nat} {ss : List Specie.Protocol.ExecLink.OpSpec} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St}

theorem g304 (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) : SatModP t Specie.Extracted.OpStructure.ogc304 :=
  hold_seg R 2953 (fun r => (witOf s).ISACT r) (by simp [witCols]) (fun r => rfl)
    (fun r hc => (op_step hop r (ot_step ss segs h r hh hlen hc)).1)

theorem g305 (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) : SatModP t Specie.Extracted.OpStructure.ogc305 :=
  hold_seg R 2954 (fun r => (witOf s).DEL r) (by simp [witCols]) (fun r => rfl)
    (fun r hc => (op_step hop r (ot_step ss segs h r hh hlen hc)).2.1)

theorem g306 (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) : SatModP t Specie.Extracted.OpStructure.ogc306 :=
  hold_seg R 2955 (fun r => (witOf s).INS r) (by simp [witCols]) (fun r => rfl)
    (fun r hc => (op_step hop r (ot_step ss segs h r hh hlen hc)).2.2.1)

theorem g310 (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) : SatModP t Specie.Extracted.OpStructure.ogc310 :=
  hold_seg R 2969 (fun r => (witOf s).MAT r) (by simp [witCols]) (fun r => rfl)
    (fun r hc => (op_step hop r (ot_step ss segs h r hh hlen hc)).2.2.2.1)

theorem g311 (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) : SatModP t Specie.Extracted.OpStructure.ogc311 :=
  hold_seg R 4374 (fun r => (witOf s).SLOCKW r) (by simp [witCols]) (fun r => rfl)
    (fun r hc => (op_step hop r (ot_step ss segs h r hh hlen hc)).2.2.2.2.1)

theorem g312 (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) : SatModP t Specie.Extracted.OpStructure.ogc312 :=
  hold_seg R 4375 (fun r => (witOf s).SRELW r) (by simp [witCols]) (fun r => rfl)
    (fun r hc => (op_step hop r (ot_step ss segs h r hh hlen hc)).2.2.2.2.2.1)

theorem g313 (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) : SatModP t Specie.Extracted.OpStructure.ogc313 :=
  hold_seg R 4376 (fun r => (witOf s).SREGW r) (by simp [witCols]) (fun r => rfl)
    (fun r hc => (op_step hop r (ot_step ss segs h r hh hlen hc)).2.2.2.2.2.2)

theorem gpad64 (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) : SatModP t Specie.Extracted.PaddingTail.ogc64 :=
  hold_seg R 2953 (fun r => (witOf s).ISACT r) (by simp [witCols]) (fun r => rfl)
    (fun r hc => (op_step hop r (ot_step ss segs h r hh hlen hc)).1)

/-- The op selectors sum to the active flag (three copies of the gate). -/
theorem gpart (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) :
    SatModP t (fun l n lp np pub_ FIRST LAST TRANS =>
      (((((l 2954) + (l 2955)) + (l 4374)) + (l 4376)) + (l 2969)) - (l 2953)) := by
  intro r _
  have := (opFacts_of_selData (otOf ss h) s hop).partition r
  show ((t.main r 2954 + t.main r 2955 + t.main r 4374 + t.main r 4376 + t.main r 2969)
    - t.main r 2953) % _ = 0
  rw [R.main r 2954 (by simp [witCols]), R.main r 2955 (by simp [witCols]),
    R.main r 4374 (by simp [witCols]), R.main r 4376 (by simp [witCols]),
    R.main r 2969 (by simp [witCols]), R.main r 2953 (by simp [witCols])]
  show ((witOf s).DEL r + (witOf s).INS r + (witOf s).SLOCKW r + (witOf s).SREGW r + (witOf s).MAT r
    - (witOf s).ISACT r) % _ = 0
  rw [this]; simp

/-- At the end of the real prefix the next row is padding. -/
theorem gpad (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) :
    SatModP t (fun l n lp np pub_ FIRST LAST TRANS => TRANS * ((lp 8) * (n 2953))) := by
  refine sat_of_trans (fun r _ _ => by simp) (fun r _ hT => ?_)
  show (1 : Int) * (t.pp r 8 * t.main (r + 1) 2953) % 2130706433 = 0
  rw [R.pp, R.main (r + 1) 2953 (by simp [witCols]), Specie.Machines.EnvOf.pp_8]
  by_cases hc : r + 1 = segs * h
  · have hn := ot_none ss segs h (r + 1) hh hlen (le_of_eq hc.symm)
    have := (op_none hop (r + 1) hn).1
    show (1 : Int) * ((if r + 1 = segs * h then 1 else 0) * (witOf s).ISACT (r + 1)) % _ = 0
    rw [this]; simp
  · simp [hc]

/-- On the last row nothing is active, since it lies past the real prefix. -/
theorem glast (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) (hpadT : segs * h < t.T) :
    SatModP t Specie.Extracted.OpSelectors.ogc1 := by
  intro r hr
  show (last t.T r * (t.main r 2953 * t.main r 2954)) % 2130706433 = 0
  by_cases hl : r + 1 = t.T
  · have hn := ot_none ss segs h r hh hlen (by omega)
    have := (op_none hop r hn).1
    rw [R.main r 2953 (by simp [witCols]), R.main r 2954 (by simp [witCols])]
    show (last t.T r * ((witOf s).ISACT r * (witOf s).DEL r)) % _ = 0
    rw [this]; simp
  · have : last t.T r = 0 := by unfold last; rw [if_neg hl]
    rw [this]; simp

/-- A version-2 and a version-3 transaction are disjoint. -/
theorem gver (R : IsRec t segs h n s wired) (v : Nat → Option Nat)
    (h2 : s.pSLKTX = fun r => decide (v r = some 2))
    (h3 : s.pSRGTX = fun r => decide (v r = some 3)) :
    SatModP t Specie.Extracted.TxVersion.ogc104 := by
  intro r _
  show (t.main r 4378 * t.main r 4380) % 2130706433 = 0
  rw [R.main r 4378 (by simp [witCols]), R.main r 4380 (by simp [witCols])]
  show ((witOf s).SLKTX r * (witOf s).SRGTX r) % _ = 0
  simp only [witOf, h2, h3]
  rcases hv : v r with _ | k <;> simp [hv]
  by_cases a : k = 2 <;> by_cases b : k = 3 <;> simp [a, b] <;> omega

end gates

/-- Away from a segment's last row, the next row's offset is this row's plus one. -/
theorem mod_succ (h r : Nat) (hh : 0 < h) (hm : r % h ≠ h - 1) : (r + 1) % h = r % h + 1 := by
  have h1 := div_succ_same h r hh hm
  have a := Nat.div_add_mod' r h
  have b := Nat.div_add_mod' (r + 1) h
  rw [h1] at b
  generalize r / h * h = X at a b
  omega

theorem bridgeG_01 {t : Trace} {segs h n : Nat} {ss : List Specie.Protocol.ExecLink.OpSpec} {s : SelData}
    {wired : Nat → Nat → Specie.Poseidon2.St} (R : IsRec t segs h n s wired)
    (hop : opPreds (otOf ss h) s) (hh : 4 ≤ h) (r : Nat) :
    ((t.main r 4374) * (((t.pp r 0) + (t.pp r 1)) + (t.pp (r + 1) 3))) + ((t.main r 4376) * (t.pp r 0)) = 0
    ∨ ((t.main r 4374) * (((t.pp r 0) + (t.pp r 1)) + (t.pp (r + 1) 3))) + ((t.main r 4376) * (t.pp r 0)) = 1 := by
  rw [R.main r 4374 (by simp [witCols]), R.main r 4376 (by simp [witCols]), R.pp r 0, R.pp r 1,
    R.pp (r + 1) 3, Specie.Machines.EnvOf.pp_0, Specie.Machines.EnvOf.pp_1, Specie.Machines.EnvOf.pp_3]
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  have c4374 : Specie.Machines.WitnessOf.frOf (witOf s) wired r 4374 = (witOf s).SLOCKW r := rfl
  have c4376 : Specie.Machines.WitnessOf.frOf (witOf s) wired r 4376 = (witOf s).SREGW r := rfl
  rw [c4374, c4376]
  simp only [witOf, hL, hG]
  have hlast : (r + 1) % h = h - 1 → r % h ≠ 0 ∧ r % h ≠ 1 := by
    intro hl
    by_cases hm : r % h = h - 1
    · have : r % h < h := Nat.mod_lt r (by omega)
      omega
    · have := mod_succ h r (by omega) hm
      omega
  by_cases e3 : otOf ss h r = some 3 <;> by_cases e5 : otOf ss h r = some 5
  · rw [e3] at e5; simp at e5
  · simp [e3, e5]
    split_ifs <;> first | omega | simp_all
  · simp [e3, e5]
    tauto
  · simp [e3, e5]

/-- The next row's segment-end selector and this row's segment-start selector are disjoint. -/
theorem ppnext3_pp0 (segs h n r : Nat) (hh : 3 ≤ h) :
    Specie.Machines.LayoutJoint.ppAll segs h n (r + 1) 3 * Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 0 := by
  rw [Specie.Machines.EnvOf.pp_3, Specie.Machines.EnvOf.pp_0]
  by_cases a : r + 1 < segs * h ∧ (r + 1) % h = h - 1
  · by_cases b : r < segs * h ∧ r % h = 0
    · exfalso
      have := mod_succ h r (by omega) (by omega)
      omega
    · simp [b]
  · simp [a]

theorem ppnext3_pp1 (segs h n r : Nat) (hh : 4 ≤ h) :
    Specie.Machines.LayoutJoint.ppAll segs h n (r + 1) 3 * Specie.Machines.LayoutJoint.ppAll segs h n r 1 = 0 := by
  rw [Specie.Machines.EnvOf.pp_3, Specie.Machines.EnvOf.pp_1]
  by_cases a : r + 1 < segs * h ∧ (r + 1) % h = h - 1
  · by_cases b : r < segs * h ∧ r % h = 1
    · exfalso
      have := mod_succ h r (by omega) (by omega)
      omega
    · simp [b]
  · simp [a]

/-- The first row of a segment follows the last row of one. -/
theorem ppnext0_lp3 (segs h n r : Nat) (hh : 0 < h) :
    Specie.Machines.LayoutJoint.ppAll segs h n (r + 1) 0 * (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 3) = 0 := by
  rw [Specie.Machines.EnvOf.pp_0, Specie.Machines.EnvOf.pp_3]
  by_cases a : r + 1 < segs * h ∧ (r + 1) % h = 0
  · have h3 : r < segs * h ∧ r % h = h - 1 := by
      refine ⟨by omega, ?_⟩
      by_contra hn
      have := mod_succ h r hh hn
      omega
    simp [a, h3]
  · simp [a]

theorem pp0_pp2 (segs h n r : Nat) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 0 * Specie.Machines.LayoutJoint.ppAll segs h n r 2 = 0 := by
  rw [Specie.Machines.EnvOf.pp_0, Specie.Machines.EnvOf.pp_2]
  by_cases a : r < segs * h ∧ r % h = 0
  · by_cases b : r < segs * h ∧ 2 ≤ r % h
    · exfalso; omega
    · simp [b]
  · simp [a]

theorem pp1_pp2 (segs h n r : Nat) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 1 * Specie.Machines.LayoutJoint.ppAll segs h n r 2 = 0 := by
  rw [Specie.Machines.EnvOf.pp_1, Specie.Machines.EnvOf.pp_2]
  by_cases a : r < segs * h ∧ r % h = 1
  · by_cases b : r < segs * h ∧ 2 ≤ r % h
    · exfalso; omega
    · simp [b]
  · simp [a]

theorem lockload {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (hh : 4 ≤ h) (K S C D : Nat) (hK : K = 0 ∨ K = 1)
    (hC : ∀ r, ∃ X : Int, t.main r C = (t.main r 4374 * t.pp (r + 1) 3) * X)
    (hDz : ∀ r, t.pp r K * t.main r S * t.main r D = 0) :
    SatModP t (fun l n lp np pub_ FIRST LAST TRANS => ((lp K) * (l S)) * ((l C) - (l D))) := by
  intro r hr
  obtain ⟨X, hX⟩ := hC r
  show (t.pp r K * t.main r S * (t.main r C - t.main r D)) % 2130706433 = 0
  have a : t.pp (r + 1) 3 * t.pp r K = 0 := by
    rw [R.pp, R.pp]
    rcases hK with rfl | rfl
    · exact ppnext3_pp0 segs h n r (by omega)
    · exact ppnext3_pp1 segs h n r hh
  have e : t.pp r K * t.main r S * (t.main r C - t.main r D)
      = (t.pp (r + 1) 3 * t.pp r K) * (t.main r S * t.main r 4374 * X)
        - (t.pp r K * t.main r S * t.main r D) := by rw [hX]; ring
  rw [e, a, hDz r]; simp

theorem lwin_form_0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5396 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5408 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c12 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c12 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5396; ring

theorem lwin_form_1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5397 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5409 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c13 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c13 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5397; ring

theorem lwin_form_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5398 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5410 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c14 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c14 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5398; ring

theorem lwin_form_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5399 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5411 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c15 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c15 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5399; ring

theorem lwin_form_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5400 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5412 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c16 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c16 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5400; ring

theorem lwin_form_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5401 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5413 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c17 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c17 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5401; ring

theorem lwin_form_6 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5402 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5414 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c18 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c18 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5402; ring

theorem lwin_form_7 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5403 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5415 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c19 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c19 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5403; ring

theorem lwin_form_8 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5404 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5416 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c20 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c20 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5404; ring

theorem lwin_form_9 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5405 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5417 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c21 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c21 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5405; ring

theorem lwin_form_10 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5406 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5418 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c22 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c22 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5406; ring

theorem lwin_form_11 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c5407 fr pp pub r = ((fr r 4374) * pp (r + 1) 3) * Specie.Machines.ColBuilder.c5419 fr pp pub r
      + pp r 0 * (((fr r 4374) + (fr r 4376)) * Specie.Machines.ColBuilder.c23 fr pp pub r)
      + pp r 1 * ((fr r 4374) * Specie.Machines.ColBuilder.c23 fr pp pub r) := by
  unfold Specie.Machines.ColBuilder.c5407; ring

/-- A guard that vanishes alone also vanishes against the loaded column. -/
theorem lockload0 {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (hh : 4 ≤ h) (K S C D : Nat) (hK : K = 0 ∨ K = 1)
    (hC : ∀ r, ∃ X : Int, t.main r C = (t.main r 4374 * t.pp (r + 1) 3) * X)
    (hDz : ∀ r, t.pp r K * t.main r D = 0) :
    SatModP t (fun l n lp np pub_ FIRST LAST TRANS => ((lp K) * (l S)) * ((l C) - (l D))) :=
  lockload R hh K S C D hK hC (fun r => by rw [mul_right_comm, hDz r, zero_mul])

/-- A lock selector is off wherever the first-segment selector is on. -/
theorem slock_pp6 {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    {ss : List Specie.Protocol.ExecLink.OpSpec} (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s)
    (PR : PlaceRec ss h s) (r : Nat) : t.main r 4374 * t.pp r 6 = 0 := by
  rw [R.main r 4374 (by simp [witCols]), R.pp, Specie.Machines.EnvOf.pp_6]
  by_cases hr : r < h
  · have o : otOf ss h r = some 1 := by
      have := PR.ot0
      unfold otOf at this ⊢
      rwa [Nat.div_eq_of_lt hr, Nat.zero_div] at *
    obtain ⟨_, _, _, hL, _⟩ := hop
    show (witOf s).SLOCKW r * _ = 0
    simp [witOf, hL, o, hr]
  · simp [hr]

theorem slock_scb2 {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    {ss : List Specie.Protocol.ExecLink.OpSpec} (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s)
    (PR : PlaceRec ss h s) (hh : 0 < h) (r : Nat) : t.main r 4374 * t.main r 4608 = 0 := by
  rw [R.main r 4374 (by simp [witCols]), R.main r 4608 (by simp [witCols])]
  by_cases hs : s.pSCB2 r = true
  · obtain ⟨L, hsc, hot⟩ := PR.scb2
    have hs' := hs
    rw [hsc] at hs'
    simp only [decide_eq_true_eq] at hs'
    obtain ⟨hd, hl⟩ := hs'
    have o : otOf ss h r = some 1 := by
      have := hot hl
      unfold otOf at this ⊢
      rw [Nat.div_self hh] at this
      rwa [hd]
    obtain ⟨_, _, _, hL, _⟩ := hop
    show (witOf s).SLOCKW r * (witOf s).SCB2 r = 0
    simp [witOf, hL, o]
  · have : s.pSCB2 r = false := by simpa using hs
    show (witOf s).SLOCKW r * (witOf s).SCB2 r = 0
    simp [witOf, this]

theorem k1zero2 (p1 s p2 p6 m y c z q : Int) (e1 : p1 * p2 = 0) (e2 : s * p6 = 0) (hc : c = p1 * q)
    (e3 : s * q = 0) : p1 * s * ((p2 * m + (p1 * p6) * y) + c * z) = 0 := by
  subst hc
  linear_combination (s * m) * e1 + (p1 * p1 * y) * e2 + (p1 * p1 * z) * e3

theorem k1zero (p1 s p2 p6 m y : Int) (e1 : p1 * p2 = 0) (e2 : s * p6 = 0) :
    p1 * s * (p2 * m + (p1 * p6) * y) = 0 := by
  linear_combination (s * m) * e1 + (p1 * p1 * y) * e2

theorem lockhold {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (hh : 0 < h) (C : Nat)
    (hstep : ∀ r, ∃ (s E : Int), t.main (r + 1) C
        = (s * t.pp (r + 1) 0) * E + (1 - s * t.pp (r + 1) 0) * t.main r C) :
    SatModP t (fun l n lp np pub_ FIRST LAST TRANS => TRANS * (((1) - (lp 3)) * ((n C) - (l C)))) := by
  refine sat_of_trans (fun r _ _ => by simp) (fun r _ hT => ?_)
  obtain ⟨sv, E, hs⟩ := hstep r
  show (1 : Int) * ((1 - t.pp r 3) * (t.main (r + 1) C - t.main r C)) % 2130706433 = 0
  have a : t.pp (r + 1) 0 * (1 - t.pp r 3) = 0 := by
    rw [R.pp, R.pp]; exact ppnext0_lp3 segs h n r hh
  have e : (1 - t.pp r 3) * (t.main (r + 1) C - t.main r C)
      = (t.pp (r + 1) 0 * (1 - t.pp r 3)) * (sv * (E - t.main r C)) := by rw [hs]; ring
  rw [one_mul, e, a, zero_mul]; simp

theorem tpp0_pp2 {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (r : Nat) : t.pp r 0 * t.pp r 2 = 0 := by
  rw [R.pp, R.pp]; exact pp0_pp2 segs h n r

theorem tpp0_pp1 {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (r : Nat) : t.pp r 0 * t.pp r 1 = 0 := by
  rw [R.pp, R.pp, Specie.Machines.EnvOf.pp_0, Specie.Machines.EnvOf.pp_1]
  by_cases h0 : r < segs * h ∧ r % h = 0
  · have : ¬ (r < segs * h ∧ r % h = 1) := fun hc => by omega
    simp [if_neg this]
  · simp [h0]

theorem tpp0_c4824 {t : Trace} {fr : Nat → Specie.Machines.ColBuilder.Row} {segs h n : Nat} {s : SelData}
    {wired : Nat → Nat → Specie.Poseidon2.St} (R : IsRec t segs h n s wired) (r : Nat) :
    t.pp r 0 * Specie.Machines.ColBuilder.c4824 fr t.pp t.pub_ r = 0 := by
  simp only [Specie.Machines.ColBuilder.c4824]
  rw [← mul_assoc, tpp0_pp1 R r, zero_mul]

theorem tpp1_pp2 {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (r : Nat) : t.pp r 1 * t.pp r 2 = 0 := by
  rw [R.pp, R.pp]; exact pp1_pp2 segs h n r

theorem lockchain2 {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (hh : 4 ≤ h) (C D : Nat)
    (hC : ∀ r, ∃ Y Z : Int, t.main r C = (t.main r 4374 * t.pp (r + 1) 3) * t.main r D + t.pp r 0 * Y + t.pp r 1 * Z) :
    SatModP t (fun l n lp np pub_ FIRST LAST TRANS => ((np 3) * (l 4374)) * ((l C) - (l D))) := by
  intro r hr
  show (t.pp (nextRow t.T r) 3 * t.main r 4374 * (t.main r C - t.main r D)) % 2130706433 = 0
  have b4 : t.main r 4374 = 0 ∨ t.main r 4374 = 1 := by
    rw [R.main r 4374 (by simp [witCols])]
    show (witOf s).SLOCKW r = 0 ∨ (witOf s).SLOCKW r = 1
    simp only [witOf]; split_ifs <;> simp
  by_cases hT : r + 1 < t.T
  · obtain ⟨Y, Z, hY⟩ := hC r
    have e1 : t.pp (r + 1) 3 * t.pp r 0 = 0 := by rw [R.pp, R.pp]; exact ppnext3_pp0 segs h n r (by omega)
    have e2 : t.pp (r + 1) 3 * t.pp r 1 = 0 := by rw [R.pp, R.pp]; exact ppnext3_pp1 segs h n r hh
    rw [nextRow_succ hT, hY]
    have b3 : t.pp (r + 1) 3 = 0 ∨ t.pp (r + 1) 3 = 1 := by
      rw [R.pp, Specie.Machines.EnvOf.pp_3]; split_ifs <;> simp
    have : t.pp (r + 1) 3 * t.main r 4374 * (t.main r 4374 * t.pp (r + 1) 3 * t.main r D + t.pp r 0 * Y + t.pp r 1 * Z - t.main r D)
        = t.pp (r + 1) 3 * t.main r 4374 * (t.main r 4374 * t.pp (r + 1) 3 * t.main r D - t.main r D)
          + (t.main r 4374 * Y) * (t.pp (r + 1) 3 * t.pp r 0) + (t.main r 4374 * Z) * (t.pp (r + 1) 3 * t.pp r 1) := by ring
    rw [this, e1, e2]
    rcases b3 with h3 | h3 <;> rcases b4 with h4 | h4 <;> simp [h3, h4]
  · have hn : nextRow t.T r = 0 := by
      unfold nextRow
      have : r + 1 = t.T := by omega
      rw [this]; simp
    rw [hn, R.pp, Specie.Machines.EnvOf.pp_3]
    have : ¬ (0 < segs * h ∧ 0 % h = h - 1) := by
      intro hc; rw [Nat.zero_mod] at hc; omega
    rw [if_neg this]; simp

structure SelRec (fr : Nat → Specie.Machines.ColBuilder.Row) (t : Trace) : Prop where
  ex : ∃ (T segs h n : Nat) (ss : List Specie.Protocol.ExecLink.OpSpec) (s : SelData)
      (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row) (v : Nat → Option Nat),
    fr = Specie.Machines.WitnessOf.frOf (witOf s) wired
    ∧ t = traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub
    ∧ opPreds (otOf ss h) s ∧ 4 ≤ h ∧ ss.length ≤ segs ∧ segs * h < T
    ∧ s.pSLKTX = (fun r => decide (v r = some 2)) ∧ s.pSRGTX = (fun r => decide (v r = some 3))
    ∧ PlaceRec ss h s ∧ PubHas2 pub s h

theorem SelRec.unpack {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace} (SR : SelRec fr t) :
    ∃ (segs h n : Nat) (ss : List Specie.Protocol.ExecLink.OpSpec) (s : SelData)
      (wired : Nat → Nat → Specie.Poseidon2.St) (v : Nat → Option Nat),
    IsRec t segs h n s wired ∧ opPreds (otOf ss h) s ∧ 4 ≤ h ∧ ss.length ≤ segs ∧ segs * h < t.T
    ∧ s.pSLKTX = (fun r => decide (v r = some 2)) ∧ s.pSRGTX = (fun r => decide (v r = some 3))
    ∧ PlaceRec ss h s ∧ PubHas2 t.pub_ s h := by
  obtain ⟨T, segs, h, n, ss, s, wired, pub, v, hfr, ht, hop, hh, hlen, hpad, h2, h3, PR, PH⟩ := SR.ex
  subst ht
  have key : ∀ r c, c ∈ witCols → (traceOfFree T fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = fr r c := by
    intro r c hc
    simp only [witCols, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨segs, h, n, ss, s, wired, v,
    ⟨fun r c hc => by rw [key r c hc, hfr], fun r k => rfl⟩, hop, hh, hlen, hpad, h2, h3, PR, PH⟩

theorem bridgeG_01_sr {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace} (SR : SelRec fr t) (r : Nat) :
    ((t.main r 4374) * (((t.pp r 0) + (t.pp r 1)) + (t.pp (r + 1) 3))) + ((t.main r 4376) * (t.pp r 0)) = 0
    ∨ ((t.main r 4374) * (((t.pp r 0) + (t.pp r 1)) + (t.pp (r + 1) 3))) + ((t.main r 4376) * (t.pp r 0)) = 1 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact bridgeG_01 R hop hh r

variable {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace}

theorem sat_OpStructure_ogc304 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc304 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, hlen, -⟩ := SR.unpack; exact g304 R hop (by omega) hlen
theorem sat_OpStructure_ogc305 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc305 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, hlen, -⟩ := SR.unpack; exact g305 R hop (by omega) hlen
theorem sat_OpStructure_ogc306 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc306 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, hlen, -⟩ := SR.unpack; exact g306 R hop (by omega) hlen
theorem sat_OpStructure_ogc310 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc310 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, hlen, -⟩ := SR.unpack; exact g310 R hop (by omega) hlen
theorem sat_OpStructure_ogc311 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc311 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, hlen, -⟩ := SR.unpack; exact g311 R hop (by omega) hlen
theorem sat_OpStructure_ogc312 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc312 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, hlen, -⟩ := SR.unpack; exact g312 R hop (by omega) hlen
theorem sat_OpStructure_ogc313 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc313 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, hlen, -⟩ := SR.unpack; exact g313 R hop (by omega) hlen
theorem sat_PaddingTail_ogc64 (SR : SelRec fr t) : SatModP t Specie.Extracted.PaddingTail.ogc64 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, hlen, -⟩ := SR.unpack; exact gpad64 R hop (by omega) hlen

theorem sat_OpStructure_ogc0 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc0 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, -⟩ := SR.unpack; exact gpart R hop
theorem sat_PaddingTail_ogc0 (SR : SelRec fr t) : SatModP t Specie.Extracted.PaddingTail.ogc0 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, -⟩ := SR.unpack; exact gpart R hop
theorem sat_SlastOut_ogc0 (SR : SelRec fr t) : SatModP t Specie.Extracted.SlastOut.ogc0 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, -⟩ := SR.unpack; exact gpart R hop

theorem sat_OpStructure_ogc412 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc412 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, hlen, -⟩ := SR.unpack; exact gpad R hop (by omega) hlen
theorem sat_PaddingTail_ogc127 (SR : SelRec fr t) : SatModP t Specie.Extracted.PaddingTail.ogc127 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, hlen, -⟩ := SR.unpack; exact gpad R hop (by omega) hlen

theorem sat_OpSelectors_ogc1 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpSelectors.ogc1 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, hlen, hpad, -⟩ := SR.unpack; exact glast R hop (by omega) hlen hpad

theorem sat_TxVersion_ogc104 (SR : SelRec fr t) : SatModP t Specie.Extracted.TxVersion.ogc104 := by
  obtain ⟨_, _, _, _, _, _, v, R, -, -, -, -, h2, h3, -⟩ := SR.unpack; exact gver R v h2 h3


theorem flag_mul_comp {a : Int} (h : a = 0 ∨ a = 1) : a * (1 - a) = 0 := by rcases h with h | h <;> simp [h]

theorem main_bit4374 {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (r : Nat) : t.main r 4374 = 0 ∨ t.main r 4374 = 1 := by
  rw [R.main r 4374 (by simp [witCols])]
  show (if s.pSLOCKW r = true then (1 : Int) else 0) = 0 ∨ (if s.pSLOCKW r = true then (1 : Int) else 0) = 1
  split_ifs <;> simp

theorem main_bit4376 {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (r : Nat) : t.main r 4376 = 0 ∨ t.main r 4376 = 1 := by
  rw [R.main r 4376 (by simp [witCols])]
  show (if s.pSREGW r = true then (1 : Int) else 0) = 0 ∨ (if s.pSREGW r = true then (1 : Int) else 0) = 1
  split_ifs <;> simp

theorem lockload1 {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (hh : 4 ≤ h) (S C D : Nat)
    (hC : ∀ r, ∃ X Y : Int, t.main r C = (t.main r 4374 * t.pp (r + 1) 3) * X + t.pp r 0 * Y + t.pp r 1 * (t.main r 4374 * t.main r D))
    (hS : S = 4374) :
    SatModP t (fun l n lp np pub_ FIRST LAST TRANS => ((lp 1) * (l S)) * ((l C) - (l D))) := by
  intro r hr
  obtain ⟨X, Y, hX⟩ := hC r
  show (t.pp r 1 * t.main r S * (t.main r C - t.main r D)) % 2130706433 = 0
  have a : t.pp (r + 1) 3 * t.pp r 1 = 0 := by
    rw [R.pp, R.pp]; exact ppnext3_pp1 segs h n r hh
  have b : t.pp r 0 * t.pp r 1 = 0 := tpp0_pp1 R r
  subst hS
  have hp1 : t.pp r 1 * (1 - t.pp r 1) = 0 := by
    rw [R.pp, Specie.Machines.EnvOf.pp_1]; split_ifs <;> simp
  have ha := flag_mul_comp (main_bit4374 R r)
  have e : t.pp r 1 * t.main r 4374 * (t.main r C - t.main r D)
      = (t.pp (r + 1) 3 * t.pp r 1) * (t.main r 4374 * t.main r 4374 * X)
        + (t.pp r 0 * t.pp r 1) * (t.main r 4374 * Y)
        + (t.main r 4374 * t.main r 4374 * t.main r D) * (t.pp r 1 * t.pp r 1 - t.pp r 1)
        + (t.pp r 1 * t.main r D) * (t.main r 4374 * t.main r 4374 - t.main r 4374) := by rw [hX]; ring
  rw [e, a, b]
  have h1 : t.main r 4374 * t.main r 4374 - t.main r 4374 = 0 := by linarith [ha]
  have h2 : t.pp r 1 * t.pp r 1 - t.pp r 1 = 0 := by linarith [hp1]
  rw [h1, h2]; simp

theorem tpp0_bool {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    (R : IsRec t segs h n s wired) (r : Nat) : t.pp r 0 * (1 - t.pp r 0) = 0 := by
  rw [R.pp, Specie.Machines.EnvOf.pp_0]; split_ifs <;> simp

theorem slock_sreg {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    {ss : List Specie.Protocol.ExecLink.OpSpec} (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (r : Nat) :
    t.main r 4374 * t.main r 4376 = 0 := by
  rw [R.main r 4374 (by simp [witCols]), R.main r 4376 (by simp [witCols])]
  obtain ⟨-, -, -, hL, hG, -, -⟩ := hop
  show (if s.pSLOCKW r = true then (1 : Int) else 0) * (if s.pSREGW r = true then (1 : Int) else 0) = 0
  rw [hL, hG]
  by_cases h3 : otOf ss h r = some 3 <;> simp [h3]

theorem lockeq0a {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    {ss : List Specie.Protocol.ExecLink.OpSpec} (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 4 ≤ h) (C D : Nat)
    (hC : ∀ r, ∃ X : Int, t.main r C = (t.main r 4374 * t.pp (r + 1) 3) * X
      + t.pp r 0 * ((t.main r 4374 + t.main r 4376) * t.main r D) + t.pp r 1 * (t.main r 4374 * t.main r D)) :
    SatModP t (fun l n lp np pub_ FIRST LAST TRANS => ((lp 0) * (l 4374)) * ((l C) - (l D))) := by
  intro r hr
  obtain ⟨X, hX⟩ := hC r
  show (t.pp r 0 * t.main r 4374 * (t.main r C - t.main r D)) % 2130706433 = 0
  have e1 : t.pp (r + 1) 3 * t.pp r 0 = 0 := by rw [R.pp, R.pp]; exact ppnext3_pp0 segs h n r (by omega)
  have ha := flag_mul_comp (main_bit4374 R r)
  have hp := tpp0_bool R r
  have hag := slock_sreg R hop r
  have e01 := tpp0_pp1 R r
  rw [hX]
  have : t.pp r 0 * t.main r 4374 * (t.main r 4374 * t.pp (r + 1) 3 * X + t.pp r 0 * ((t.main r 4374 + t.main r 4376) * t.main r D) + t.pp r 1 * (t.main r 4374 * t.main r D) - t.main r D) = 0 := by
    linear_combination (t.main r 4374 * t.main r 4374 * X) * e1 + (t.pp r 0 * t.pp r 0 * t.main r D) * hag
      + (-(t.pp r 0 * t.pp r 0 * t.main r D)) * ha + (-(t.main r 4374 * t.main r D)) * hp
      + (t.main r 4374 * t.main r 4374 * t.main r D) * e01
  rw [this]; simp

theorem lockeq0g {t : Trace} {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St}
    {ss : List Specie.Protocol.ExecLink.OpSpec} (R : IsRec t segs h n s wired) (hop : opPreds (otOf ss h) s) (hh : 4 ≤ h) (C D : Nat)
    (hC : ∀ r, ∃ X : Int, t.main r C = (t.main r 4374 * t.pp (r + 1) 3) * X
      + t.pp r 0 * ((t.main r 4374 + t.main r 4376) * t.main r D) + t.pp r 1 * (t.main r 4374 * t.main r D)) :
    SatModP t (fun l n lp np pub_ FIRST LAST TRANS => ((lp 0) * (l 4376)) * ((l C) - (l D))) := by
  intro r hr
  obtain ⟨X, hX⟩ := hC r
  show (t.pp r 0 * t.main r 4376 * (t.main r C - t.main r D)) % 2130706433 = 0
  have hg := flag_mul_comp (main_bit4376 R r)
  have hp := tpp0_bool R r
  have hag := slock_sreg R hop r
  have e01 := tpp0_pp1 R r
  rw [hX]
  have : t.pp r 0 * t.main r 4376 * (t.main r 4374 * t.pp (r + 1) 3 * X + t.pp r 0 * ((t.main r 4374 + t.main r 4376) * t.main r D) + t.pp r 1 * (t.main r 4374 * t.main r D) - t.main r D) = 0 := by
    linear_combination (t.pp r 0 * t.pp (r + 1) 3 * X + t.pp r 0 * t.pp r 0 * t.main r D) * hag
      + (-(t.pp r 0 * t.pp r 0 * t.main r D)) * hg + (-(t.main r 4376 * t.main r D)) * hp
      + (t.main r 4376 * t.main r 4374 * t.main r D) * e01
  rw [this]; simp

theorem ihz_k0a (p0 p1 p2 p6 a g u c Y F1 F2 x : Int) (e02 : p0 * p2 = 0) (e01 : p0 * p1 = 0) (e0c : p0 * c = 0) (ha : a * (1 - a) = 0) :
    p0 * a * (((((p2 * Y) + ((p1 * p6) * F1)) + (c * F2)) + ((p0 * (1 - a) * (1 - g)) * x)) + ((p1 * (1 - p6) * (1 - u) * (1 - a) * (1 - g)) * x)) = 0 := by
  linear_combination (a * Y) * e02 + (a * p6 * F1) * e01 + (a * F2) * e0c + (p0 * p0 * (1 - g) * x) * ha + (a * (1 - p6) * (1 - u) * (1 - a) * (1 - g) * x) * e01

theorem ihz_k0g (p0 p1 p2 p6 a g u c Y F1 F2 x : Int) (e02 : p0 * p2 = 0) (e01 : p0 * p1 = 0) (e0c : p0 * c = 0) (hg : g * (1 - g) = 0) :
    p0 * g * (((((p2 * Y) + ((p1 * p6) * F1)) + (c * F2)) + ((p0 * (1 - a) * (1 - g)) * x)) + ((p1 * (1 - p6) * (1 - u) * (1 - a) * (1 - g)) * x)) = 0 := by
  linear_combination (g * Y) * e02 + (g * p6 * F1) * e01 + (g * F2) * e0c + (p0 * p0 * (1 - a) * x) * hg + (g * (1 - p6) * (1 - u) * (1 - a) * (1 - g) * x) * e01

theorem ihz_k1a (p0 p1 p2 p6 a g u c q Y F1 F2 x : Int) (e12 : p1 * p2 = 0) (ea6 : a * p6 = 0) (hc : c = p1 * q) (eaq : a * q = 0) (e01 : p0 * p1 = 0)
    (ha : a * (1 - a) = 0) :
    p1 * a * (((((p2 * Y) + ((p1 * p6) * F1)) + (c * F2)) + ((p0) * x)) + ((p1 * (1 - p6) * (1 - u) * (1 - a) * (1 - g)) * x)) = 0 := by
  subst hc
  linear_combination (a * Y) * e12 + (p1 * p1 * F1) * ea6 + (p1 * p1 * F2) * eaq + (a * x) * e01 + (p1 * p1 * (1 - p6) * (1 - u) * (1 - g) * x) * ha

theorem sat_LockContent_ogc0 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc0 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5396 12
    (fun r => ⟨Specie.Machines.ColBuilder.c5408 fr t.pp t.pub_ r, by rw [B 5396 r, B 4374 r, B 4376 r, B 12 r]; exact lwin_form_0 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc1 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc1 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5397 13
    (fun r => ⟨Specie.Machines.ColBuilder.c5409 fr t.pp t.pub_ r, by rw [B 5397 r, B 4374 r, B 4376 r, B 13 r]; exact lwin_form_1 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc2 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc2 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5398 14
    (fun r => ⟨Specie.Machines.ColBuilder.c5410 fr t.pp t.pub_ r, by rw [B 5398 r, B 4374 r, B 4376 r, B 14 r]; exact lwin_form_2 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc3 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc3 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5399 15
    (fun r => ⟨Specie.Machines.ColBuilder.c5411 fr t.pp t.pub_ r, by rw [B 5399 r, B 4374 r, B 4376 r, B 15 r]; exact lwin_form_3 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc4 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc4 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5400 16
    (fun r => ⟨Specie.Machines.ColBuilder.c5412 fr t.pp t.pub_ r, by rw [B 5400 r, B 4374 r, B 4376 r, B 16 r]; exact lwin_form_4 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc5 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc5 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5401 17
    (fun r => ⟨Specie.Machines.ColBuilder.c5413 fr t.pp t.pub_ r, by rw [B 5401 r, B 4374 r, B 4376 r, B 17 r]; exact lwin_form_5 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc6 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc6 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5402 18
    (fun r => ⟨Specie.Machines.ColBuilder.c5414 fr t.pp t.pub_ r, by rw [B 5402 r, B 4374 r, B 4376 r, B 18 r]; exact lwin_form_6 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc7 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc7 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5403 19
    (fun r => ⟨Specie.Machines.ColBuilder.c5415 fr t.pp t.pub_ r, by rw [B 5403 r, B 4374 r, B 4376 r, B 19 r]; exact lwin_form_7 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc8 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc8 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5404 20
    (fun r => ⟨Specie.Machines.ColBuilder.c5416 fr t.pp t.pub_ r, by rw [B 5404 r, B 4374 r, B 4376 r, B 20 r]; exact lwin_form_8 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc9 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc9 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5405 21
    (fun r => ⟨Specie.Machines.ColBuilder.c5417 fr t.pp t.pub_ r, by rw [B 5405 r, B 4374 r, B 4376 r, B 21 r]; exact lwin_form_9 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc10 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc10 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5406 22
    (fun r => ⟨Specie.Machines.ColBuilder.c5418 fr t.pp t.pub_ r, by rw [B 5406 r, B 4374 r, B 4376 r, B 22 r]; exact lwin_form_10 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc11 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc11 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0a R hop hh 5407 23
    (fun r => ⟨Specie.Machines.ColBuilder.c5419 fr t.pp t.pub_ r, by rw [B 5407 r, B 4374 r, B 4376 r, B 23 r]; exact lwin_form_11 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc25 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc25 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5397 13
    (fun r => ⟨Specie.Machines.ColBuilder.c5409 fr t.pp t.pub_ r, by rw [B 5397 r, B 4374 r, B 4376 r, B 13 r]; exact lwin_form_1 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc26 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc26 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5398 14
    (fun r => ⟨Specie.Machines.ColBuilder.c5410 fr t.pp t.pub_ r, by rw [B 5398 r, B 4374 r, B 4376 r, B 14 r]; exact lwin_form_2 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc27 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc27 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5399 15
    (fun r => ⟨Specie.Machines.ColBuilder.c5411 fr t.pp t.pub_ r, by rw [B 5399 r, B 4374 r, B 4376 r, B 15 r]; exact lwin_form_3 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc28 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc28 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5400 16
    (fun r => ⟨Specie.Machines.ColBuilder.c5412 fr t.pp t.pub_ r, by rw [B 5400 r, B 4374 r, B 4376 r, B 16 r]; exact lwin_form_4 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc29 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc29 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5401 17
    (fun r => ⟨Specie.Machines.ColBuilder.c5413 fr t.pp t.pub_ r, by rw [B 5401 r, B 4374 r, B 4376 r, B 17 r]; exact lwin_form_5 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc30 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc30 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5402 18
    (fun r => ⟨Specie.Machines.ColBuilder.c5414 fr t.pp t.pub_ r, by rw [B 5402 r, B 4374 r, B 4376 r, B 18 r]; exact lwin_form_6 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc31 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc31 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5403 19
    (fun r => ⟨Specie.Machines.ColBuilder.c5415 fr t.pp t.pub_ r, by rw [B 5403 r, B 4374 r, B 4376 r, B 19 r]; exact lwin_form_7 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc32 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc32 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5404 20
    (fun r => ⟨Specie.Machines.ColBuilder.c5416 fr t.pp t.pub_ r, by rw [B 5404 r, B 4374 r, B 4376 r, B 20 r]; exact lwin_form_8 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc33 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc33 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5405 21
    (fun r => ⟨Specie.Machines.ColBuilder.c5417 fr t.pp t.pub_ r, by rw [B 5405 r, B 4374 r, B 4376 r, B 21 r]; exact lwin_form_9 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc34 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc34 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5406 22
    (fun r => ⟨Specie.Machines.ColBuilder.c5418 fr t.pp t.pub_ r, by rw [B 5406 r, B 4374 r, B 4376 r, B 22 r]; exact lwin_form_10 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc35 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc35 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5407 23
    (fun r => ⟨Specie.Machines.ColBuilder.c5419 fr t.pp t.pub_ r, by rw [B 5407 r, B 4374 r, B 4376 r, B 23 r]; exact lwin_form_11 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc36 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc36 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5396 12
    (fun r => ⟨Specie.Machines.ColBuilder.c5408 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c12 fr t.pp t.pub_ r, by rw [B 5396 r, B 4374 r, B 12 r]; exact lwin_form_0 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc37 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc37 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5397 13
    (fun r => ⟨Specie.Machines.ColBuilder.c5409 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c13 fr t.pp t.pub_ r, by rw [B 5397 r, B 4374 r, B 13 r]; exact lwin_form_1 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc38 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc38 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5398 14
    (fun r => ⟨Specie.Machines.ColBuilder.c5410 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c14 fr t.pp t.pub_ r, by rw [B 5398 r, B 4374 r, B 14 r]; exact lwin_form_2 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc39 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc39 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5399 15
    (fun r => ⟨Specie.Machines.ColBuilder.c5411 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c15 fr t.pp t.pub_ r, by rw [B 5399 r, B 4374 r, B 15 r]; exact lwin_form_3 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc40 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc40 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5400 16
    (fun r => ⟨Specie.Machines.ColBuilder.c5412 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c16 fr t.pp t.pub_ r, by rw [B 5400 r, B 4374 r, B 16 r]; exact lwin_form_4 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc41 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc41 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5401 17
    (fun r => ⟨Specie.Machines.ColBuilder.c5413 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c17 fr t.pp t.pub_ r, by rw [B 5401 r, B 4374 r, B 17 r]; exact lwin_form_5 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc42 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc42 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5402 18
    (fun r => ⟨Specie.Machines.ColBuilder.c5414 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c18 fr t.pp t.pub_ r, by rw [B 5402 r, B 4374 r, B 18 r]; exact lwin_form_6 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc43 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc43 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5403 19
    (fun r => ⟨Specie.Machines.ColBuilder.c5415 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c19 fr t.pp t.pub_ r, by rw [B 5403 r, B 4374 r, B 19 r]; exact lwin_form_7 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc44 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc44 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5404 20
    (fun r => ⟨Specie.Machines.ColBuilder.c5416 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c20 fr t.pp t.pub_ r, by rw [B 5404 r, B 4374 r, B 20 r]; exact lwin_form_8 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc45 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc45 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5405 21
    (fun r => ⟨Specie.Machines.ColBuilder.c5417 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c21 fr t.pp t.pub_ r, by rw [B 5405 r, B 4374 r, B 21 r]; exact lwin_form_9 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc46 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc46 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5406 22
    (fun r => ⟨Specie.Machines.ColBuilder.c5418 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c22 fr t.pp t.pub_ r, by rw [B 5406 r, B 4374 r, B 22 r]; exact lwin_form_10 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc47 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc47 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -, -, -, -, PR, -⟩ := SR.unpack
  exact lockload1 R hh 4374 5407 23
    (fun r => ⟨Specie.Machines.ColBuilder.c5419 fr t.pp t.pub_ r, (fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c23 fr t.pp t.pub_ r, by rw [B 5407 r, B 4374 r, B 23 r]; exact lwin_form_11 fr t.pp t.pub_ r⟩)
    rfl

theorem sat_LockContent_ogc60 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc60 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5408 (fun r => ⟨_, _, by rw [B 5408 (r + 1), B 5408 r]; rfl⟩)

theorem sat_LockContent_ogc61 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc61 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5409 (fun r => ⟨_, _, by rw [B 5409 (r + 1), B 5409 r]; rfl⟩)

theorem sat_LockContent_ogc62 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc62 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5410 (fun r => ⟨_, _, by rw [B 5410 (r + 1), B 5410 r]; rfl⟩)

theorem sat_LockContent_ogc63 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc63 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5411 (fun r => ⟨_, _, by rw [B 5411 (r + 1), B 5411 r]; rfl⟩)

theorem sat_LockContent_ogc64 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc64 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5412 (fun r => ⟨_, _, by rw [B 5412 (r + 1), B 5412 r]; rfl⟩)

theorem sat_LockContent_ogc65 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc65 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5413 (fun r => ⟨_, _, by rw [B 5413 (r + 1), B 5413 r]; rfl⟩)

theorem sat_LockContent_ogc66 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc66 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5414 (fun r => ⟨_, _, by rw [B 5414 (r + 1), B 5414 r]; rfl⟩)

theorem sat_LockContent_ogc67 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc67 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5415 (fun r => ⟨_, _, by rw [B 5415 (r + 1), B 5415 r]; rfl⟩)

theorem sat_LockContent_ogc68 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc68 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5416 (fun r => ⟨_, _, by rw [B 5416 (r + 1), B 5416 r]; rfl⟩)

theorem sat_LockContent_ogc69 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc69 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5417 (fun r => ⟨_, _, by rw [B 5417 (r + 1), B 5417 r]; rfl⟩)

theorem sat_LockContent_ogc70 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc70 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5418 (fun r => ⟨_, _, by rw [B 5418 (r + 1), B 5418 r]; rfl⟩)

theorem sat_LockContent_ogc71 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc71 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockhold R (by omega) 5419 (fun r => ⟨_, _, by rw [B 5419 (r + 1), B 5419 r]; rfl⟩)

theorem sat_LockContent_ogc48 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc48 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5396 5408 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c12 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c12 fr t.pp t.pub_ r, by rw [B 5396 r, B 5408 r, B 4374 r]; exact lwin_form_0 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc49 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc49 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5397 5409 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c13 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c13 fr t.pp t.pub_ r, by rw [B 5397 r, B 5409 r, B 4374 r]; exact lwin_form_1 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc50 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc50 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5398 5410 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c14 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c14 fr t.pp t.pub_ r, by rw [B 5398 r, B 5410 r, B 4374 r]; exact lwin_form_2 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc51 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc51 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5399 5411 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c15 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c15 fr t.pp t.pub_ r, by rw [B 5399 r, B 5411 r, B 4374 r]; exact lwin_form_3 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc52 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc52 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5400 5412 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c16 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c16 fr t.pp t.pub_ r, by rw [B 5400 r, B 5412 r, B 4374 r]; exact lwin_form_4 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc53 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc53 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5401 5413 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c17 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c17 fr t.pp t.pub_ r, by rw [B 5401 r, B 5413 r, B 4374 r]; exact lwin_form_5 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc54 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc54 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5402 5414 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c18 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c18 fr t.pp t.pub_ r, by rw [B 5402 r, B 5414 r, B 4374 r]; exact lwin_form_6 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc55 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc55 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5403 5415 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c19 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c19 fr t.pp t.pub_ r, by rw [B 5403 r, B 5415 r, B 4374 r]; exact lwin_form_7 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc56 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc56 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5404 5416 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c20 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c20 fr t.pp t.pub_ r, by rw [B 5404 r, B 5416 r, B 4374 r]; exact lwin_form_8 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc57 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc57 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5405 5417 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c21 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c21 fr t.pp t.pub_ r, by rw [B 5405 r, B 5417 r, B 4374 r]; exact lwin_form_9 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc58 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc58 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5406 5418 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c22 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c22 fr t.pp t.pub_ r, by rw [B 5406 r, B 5418 r, B 4374 r]; exact lwin_form_10 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc59 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc59 := by
  obtain ⟨_, _, _, _, _, _, _, R, -, hh, -⟩ := SR.unpack
  exact lockchain2 R (by omega) 5407 5419 (fun r => ⟨(fr r 4374 + fr r 4376) * Specie.Machines.ColBuilder.c23 fr t.pp t.pub_ r, fr r 4374 * Specie.Machines.ColBuilder.c23 fr t.pp t.pub_ r, by rw [B 5407 r, B 5419 r, B 4374 r]; exact lwin_form_11 fr t.pp t.pub_ r⟩)

theorem sat_LockContent_ogc24 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.LockContent.ogc24 := by
  obtain ⟨_, _, _, _, _, _, _, R, hop, hh, -⟩ := SR.unpack
  exact lockeq0g R hop hh 5396 12
    (fun r => ⟨Specie.Machines.ColBuilder.c5408 fr t.pp t.pub_ r, by rw [B 5396 r, B 4374 r, B 4376 r, B 12 r]; exact lwin_form_0 fr t.pp t.pub_ r⟩)

