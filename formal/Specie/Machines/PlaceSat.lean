import Specie.Machines.SelDataSat
import Mathlib.Tactic

/-!
Placement and host-flag gates, proved from the block's record.
The Placement gates (ogc0-11, 13, 14) and SlfHost gates (ogc0-2) constrain five segment-constant
witness columns: the two halves of the slot (low and high), their running prefixes, and the next
segment's lock-or-register flag. A causal recurrence cannot define these columns, so WitnessSel
defines them from the record's path bit and op predicates, and PlaceRec carries those definitions.
Each gate is then arithmetic on a bit-prefix sum over the segment's rows:
  * a running prefix gains BIT * 2^j per row and is 0 before the path starts;
  * at a segment's last row, prefix plus last bit is the slot half, gated in by SOPW, which is 0/1
    because the four flags it subtracts are one-hot-or-none (this needs the block's first coinbase);
  * the slot halves and the host flag are constant within a segment and 0 past the real prefix.
-/

set_option maxRecDepth 100000

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.PlaceSat

open Specie.Trace Specie.Lift Specie.AuthModP Specie.Machines.ConstructProbe Specie.Machines.DefBridge
open Specie.Machines.WitnessInput Specie.Machines.WitnessCond Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.SelDataSat

theorem endrow_div (h r : Nat) (hh : 0 < h) : (r / h * h + (h - 1)) / h = r / h := by
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]; omega

theorem endrow_mod (h r : Nat) (hh : 0 < h) : (r / h * h + (h - 1)) % h = h - 1 := by
  have := endrow_div h r hh
  have a := Nat.div_add_mod' (r / h * h + (h - 1)) h
  rw [this] at a
  omega

theorem ot_endrow (ss : List Specie.Protocol.ExecLink.OpSpec) (h r : Nat) (hh : 0 < h) :
    otOf ss h (r / h * h + (h - 1)) = otOf ss h r := by
  unfold otOf; rw [endrow_div h r hh]

theorem ot_next_seg (ss : List Specie.Protocol.ExecLink.OpSpec) (h r : Nat) (hh : 0 < h) (hm : r % h = h - 1) :
    otOf ss h (r + 1) = otOf ss h ((r / h + 1) * h) := by
  unfold otOf
  have a := Nat.div_add_mod' r h
  have e1 : (r + 1) / h = r / h + 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
  have e2 : (r / h + 1) * h / h = r / h + 1 := Nat.mul_div_cancel _ hh
  rw [e1, e2]

section flags
variable {ss : List Specie.Protocol.ExecLink.OpSpec} {h : Nat} {s : SelData}

theorem ot_lt (PR : PlaceRec ss h s) (hh : 0 < h) (r : Nat) (hr : r < h) : otOf ss h r = some 1 := by
  have := PR.ot0
  unfold otOf at this ⊢
  rwa [Nat.div_eq_of_lt hr, Nat.zero_div] at *

theorem scb2_ot (PR : PlaceRec ss h s) (hh : 0 < h) (r : Nat) (hs : s.pSCB2 r = true) :
    otOf ss h r = some 1 ∧ ¬ r < h := by
  obtain ⟨L, hL, hot⟩ := PR.scb2
  rw [hL] at hs
  simp only [decide_eq_true_eq] at hs
  obtain ⟨hd, hl⟩ := hs
  refine ⟨?_, fun hr => by rw [Nat.div_eq_of_lt hr] at hd; omega⟩
  have := hot hl
  unfold otOf at this ⊢
  rw [Nat.div_self hh] at this
  rwa [hd]

theorem flags01 (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (r : Nat) :
    ((if r < h then (1 : Int) else 0) + (if s.pSCB2 r then 1 else 0)
      + (if s.pSLOCKW r then 1 else 0) + (if s.pSREGW r then 1 else 0)) = 0
    ∨ ((if r < h then (1 : Int) else 0) + (if s.pSCB2 r then 1 else 0)
      + (if s.pSLOCKW r then 1 else 0) + (if s.pSREGW r then 1 else 0)) = 1 := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  have eL : s.pSLOCKW r = decide (otOf ss h r = some 3) := by rw [hL]
  have eG : s.pSREGW r = decide (otOf ss h r = some 5) := by rw [hG]
  by_cases h1 : r < h
  · have o := ot_lt PR hh r h1
    have hs : s.pSCB2 r = false := by
      by_contra hc
      exact (scb2_ot PR hh r (by simpa using hc)).2 h1
    simp [h1, hs, eL, eG, o]
  · by_cases h2 : s.pSCB2 r = true
    · have o := (scb2_ot PR hh r h2).1
      simp [h1, h2, eL, eG, o]
    · have h2' : s.pSCB2 r = false := by simpa using h2
      simp only [h1, h2', eL, eG]
      generalize otOf ss h r = o
      rcases o with _ | n
      · simp
      · by_cases a : n = 3
        · simp [a]
        · by_cases b : n = 5
          · simp [b]
          · simp [a, b]

end flags

theorem lo_low (s : SelData) (h r : Nat) (hr : r % h ≤ 2) : placeLo s h r = 0 := by
  unfold placeLo
  have : min (r % h - 2) 16 = 0 := by omega
  rw [this]; rfl

theorem hi_low (s : SelData) (h r : Nat) (hr : r % h ≤ 18) : placeHi s h r = 0 := by
  unfold placeHi
  have : r % h - 18 = 0 := by omega
  rw [this]; rfl

theorem lo_step (s : SelData) (h r : Nat) (hh : 4 ≤ h) (hj2 : 2 ≤ r % h) (hj : r % h + 1 < h) :
    placeLo s h (r + 1) - placeLo s h r
      = (if s.pBIT r then 1 else 0) * (if r % h < 18 then (2 : Int) ^ (r % h - 2) else 0) := by
  have hm : r % h ≠ h - 1 := by omega
  have e1 : (r + 1) / h = r / h := div_succ_same h r (by omega) hm
  have e2 : (r + 1) % h = r % h + 1 := mod_succ h r (by omega) hm
  have a := Nat.div_add_mod' r h
  unfold placeLo
  rw [e1, e2]
  by_cases hj18 : r % h < 18
  · have m1 : min (r % h - 2) 16 = r % h - 2 := by omega
    have m2 : min (r % h + 1 - 2) 16 = (r % h - 2) + 1 := by omega
    have st : r / h * h + 2 + (r % h - 2) = r := by omega
    rw [m1, m2, if_pos hj18]
    show ((accBits s.pBIT (r / h * h + 2) (r % h - 2) + bitN s.pBIT (r / h * h + 2 + (r % h - 2)) * 2 ^ (r % h - 2) : Nat) : Int) - _ = _
    rw [st]
    unfold bitN
    split_ifs <;> push_cast <;> ring
  · have m1 : min (r % h - 2) 16 = 16 := by omega
    have m2 : min (r % h + 1 - 2) 16 = 16 := by omega
    rw [m1, m2, if_neg hj18]; simp

theorem hi_step (s : SelData) (h r : Nat) (hh : 4 ≤ h) (hj : r % h + 1 < h) :
    placeHi s h (r + 1) - placeHi s h r
      = (if s.pBIT r then 1 else 0) * (if 18 ≤ r % h then (2 : Int) ^ (r % h - 18) else 0) := by
  have hm : r % h ≠ h - 1 := by omega
  have e1 : (r + 1) / h = r / h := div_succ_same h r (by omega) hm
  have e2 : (r + 1) % h = r % h + 1 := mod_succ h r (by omega) hm
  have a := Nat.div_add_mod' r h
  unfold placeHi
  rw [e1, e2]
  by_cases hj18 : 18 ≤ r % h
  · have m2 : r % h + 1 - 18 = (r % h - 18) + 1 := by omega
    have st : r / h * h + 18 + (r % h - 18) = r := by omega
    rw [m2, if_pos hj18]
    show ((accBits s.pBIT (r / h * h + 18) (r % h - 18) + bitN s.pBIT (r / h * h + 18 + (r % h - 18)) * 2 ^ (r % h - 18) : Nat) : Int) - _ = _
    rw [st]
    unfold bitN
    split_ifs <;> push_cast <;> ring
  · have m1 : r % h - 18 = 0 := by omega
    have m2 : r % h + 1 - 18 = 0 := by omega
    rw [m1, m2, if_neg hj18]; simp [accBits]

section sopw
variable {ss : List Specie.Protocol.ExecLink.OpSpec} {h : Nat} {s : SelData}

theorem sopw_end (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (r : Nat) :
    sopwAt s h (r / h * h + (h - 1))
      = (if s.pISACT r then 1 else 0) * (1 - ((if r < h then (1 : Int) else 0) + (if s.pSCB2 r then 1 else 0)
          + (if s.pSLOCKW r then 1 else 0) + (if s.pSREGW r then 1 else 0))) := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  obtain ⟨L, hsc, hot⟩ := PR.scb2
  have eo := ot_endrow ss h r hh
  have e_lt : (r / h * h + (h - 1) < h) ↔ r < h := by
    constructor
    · intro hc
      by_contra hn
      have : 1 ≤ r / h := (Nat.le_div_iff_mul_le hh).2 (by omega)
      have : h ≤ r / h * h := by nlinarith
      omega
    · intro hc
      rw [Nat.div_eq_of_lt hc]; omega
  have ed := endrow_div h r hh
  unfold sopwAt
  have a1 : s.pISACT (r / h * h + (h - 1)) = s.pISACT r := by rw [hA]; simp only [eo]
  have a2 : s.pSLOCKW (r / h * h + (h - 1)) = s.pSLOCKW r := by rw [hL]; simp only [eo]
  have a3 : s.pSREGW (r / h * h + (h - 1)) = s.pSREGW r := by rw [hG]; simp only [eo]
  have a4 : s.pSCB2 (r / h * h + (h - 1)) = s.pSCB2 r := by rw [hsc]; simp only [ed]
  have a5 : (if r / h * h + (h - 1) < h then (1 : Int) else 0) = (if r < h then 1 else 0) := by
    by_cases hc : r < h
    · rw [if_pos (e_lt.2 hc), if_pos hc]
    · rw [if_neg (fun x => hc (e_lt.1 x)), if_neg hc]
  rw [a1, a2, a3, a4, a5]; ring

theorem sopw_01 (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (r : Nat) :
    sopwAt s h (r / h * h + (h - 1)) = 0 ∨ sopwAt s h (r / h * h + (h - 1)) = 1 := by
  rw [sopw_end hop PR hh r]
  rcases flags01 hop PR hh r with hf | hf <;> rw [hf] <;> by_cases hI : s.pISACT r <;> simp [hI]

end sopw

structure WCols (t : Trace) (s : SelData) : Prop where
  c514 : ∀ r, t.main r 514 = (if s.pBIT r then 1 else 0)
  c4608 : ∀ r, t.main r 4608 = (if s.pSCB2 r then 1 else 0)
  c2953 : ∀ r, t.main r 2953 = (if s.pISACT r then 1 else 0)
  c4374 : ∀ r, t.main r 4374 = (if s.pSLOCKW r then 1 else 0)
  c4376 : ∀ r, t.main r 4376 = (if s.pSREGW r then 1 else 0)
  c5389 : ∀ r, t.main r 5389 = s.dIDXLO_W r
  c5390 : ∀ r, t.main r 5390 = s.dIDXHI_W r
  c5391 : ∀ r, t.main r 5391 = s.dIDXLO r
  c5392 : ∀ r, t.main r 5392 = s.dIDXHI r
  c5422 : ∀ r, t.main r 5422 = (if s.pHOSTW r then 1 else 0)
  c2954 : ∀ r, t.main r 2954 = (if s.pDEL r then 1 else 0)
  c2955 : ∀ r, t.main r 2955 = (if s.pINS r then 1 else 0)
  c4375 : ∀ r, t.main r 4375 = (if s.pSRELW r then 1 else 0)
  c2969 : ∀ r, t.main r 2969 = (if s.pMAT r then 1 else 0)
  c4378 : ∀ r, t.main r 4378 = (if s.pSLKTX r then 1 else 0)
  c4380 : ∀ r, t.main r 4380 = (if s.pSRGTX r then 1 else 0)
  c2963 : ∀ r, t.main r 2963 = s.dSTXEW r
  c2966 : ∀ r, t.main r 2966 = s.dHASNEXT r
  c3458 : ∀ r, t.main r 3458 = (if s.pSLO_SEG r then 1 else 0)

section gates
variable {t : Trace} {segs h n : Nat} {ss : List Specie.Protocol.ExecLink.OpSpec} {s : SelData}

theorem pp37 (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 37
    = if r < segs * h ∧ 2 ≤ r % h ∧ r % h < 18 then (2 : Int) ^ (r % h - 2) else 0 := rfl
theorem pp38 (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 38
    = if r < segs * h ∧ 18 ≤ r % h then (2 : Int) ^ (r % h - 18) else 0 := rfl
theorem pp39 (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 39
    = if r < segs * h ∧ 2 ≤ r % h ∧ r % h + 1 < h then 1 else 0 := rfl

theorem hold_seg' (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (c : Nat) (F : Nat → Int)
    (hm : ∀ r, t.main r c = F r)
    (hF : ∀ r, ¬ (r < segs * h ∧ r % h = h - 1) → F (r + 1) = F r) :
    SatModP t (fun l n lp np pub_ FIRST LAST TRANS => TRANS * (((1) - (lp 3)) * ((n c) - (l c)))) := by
  refine sat_of_trans (fun r _ _ => by simp) (fun r _ hT => ?_)
  show (1 : Int) * ((1 - t.pp r 3) * (t.main (r + 1) c - t.main r c)) % 2130706433 = 0
  rw [hpp, hm, hm, Specie.Machines.EnvOf.pp_3]
  by_cases hc : r < segs * h ∧ r % h = h - 1
  · simp [hc]
  · simp [hc, hF r hc]

theorem loW_out (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) (r : Nat) (hr : segs * h ≤ r) :
    placeLoW s h r = 0 ∧ placeHiW s h r = 0 := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  have hn : otOf ss h r = none := ot_none ss segs h r hh hlen hr
  have hI0 : s.pISACT (r / h * h + (h - 1)) = false := by
    rw [hA]; simp only [ot_endrow ss h r hh, hn]; simp
  unfold placeLoW placeHiW sopwAt
  rw [hI0]; simp

theorem placeLoW_step (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h)
    (hlen : ss.length ≤ segs) (r : Nat) (hn : ¬ (r < segs * h ∧ r % h = h - 1)) :
    placeLoW s h (r + 1) = placeLoW s h r ∧ placeHiW s h (r + 1) = placeHiW s h r := by
  by_cases hr : r < segs * h
  · have hm : r % h ≠ h - 1 := fun hc => hn ⟨hr, hc⟩
    have e1 : (r + 1) / h = r / h := div_succ_same h r hh hm
    unfold placeLoW placeHiW
    rw [e1]; exact ⟨rfl, rfl⟩
  · have a := loW_out hop PR hh hlen r (by omega)
    have b := loW_out hop PR hh hlen (r + 1) (by omega)
    rw [a.1, b.1, a.2, b.2]; exact ⟨rfl, rfl⟩

theorem g_ogc6 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.Placement.ogc6 :=
  hold_seg' hpp 5389 (fun r => placeLoW s h r) (fun r => by rw [W.c5389, PR.loW])
    (fun r hn => (placeLoW_step hop PR hh hlen r hn).1)

theorem g_ogc7 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.Placement.ogc7 :=
  hold_seg' hpp 5390 (fun r => placeHiW s h r) (fun r => by rw [W.c5390, PR.hiW])
    (fun r hn => (placeLoW_step hop PR hh hlen r hn).2)

theorem mask0 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (r : Nat) (X : Int) :
    (t.pp r 6 + t.main r 4608 + t.main r 4374 + t.main r 4376)
      * (sopwAt s h (r / h * h + (h - 1)) * X) = 0 := by
  rw [hpp, W.c4608, W.c4374, W.c4376, Specie.Machines.EnvOf.pp_6, sopw_end hop PR hh r]
  rcases flags01 hop PR hh r with hf | hf <;> rw [hf] <;> ring

theorem mask2 (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) (W : WCols t s) (r : Nat) (X : Int) :
    (1 - t.main r 2953) * (sopwAt s h (r / h * h + (h - 1)) * X) = 0 := by
  rw [W.c2953, sopw_end hop PR hh r]
  by_cases hI : s.pISACT r <;> simp [hI]

theorem g_ogc0 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.Placement.ogc0 := by
  intro r _
  show ((t.pp r 6 + t.main r 4608 + t.main r 4374 + t.main r 4376) * t.main r 5389) % 2130706433 = 0
  rw [W.c5389, PR.loW]
  unfold placeLoW
  rw [mask0 hpp W hop PR hh r]; simp

theorem g_ogc1 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.Placement.ogc1 := by
  intro r _
  show ((t.pp r 6 + t.main r 4608 + t.main r 4374 + t.main r 4376) * t.main r 5390) % 2130706433 = 0
  rw [W.c5390, PR.hiW]
  unfold placeHiW
  rw [mask0 hpp W hop PR hh r]; simp

theorem g_ogc2 (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.Placement.ogc2 := by
  intro r _
  show (((1 : Int) - t.main r 2953) * t.main r 5389) % 2130706433 = 0
  rw [W.c5389, PR.loW]
  unfold placeLoW
  rw [mask2 hop PR hh W r]; simp

theorem g_ogc3 (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.Placement.ogc3 := by
  intro r _
  show (((1 : Int) - t.main r 2953) * t.main r 5390) % 2130706433 = 0
  rw [W.c5390, PR.hiW]
  unfold placeHiW
  rw [mask2 hop PR hh W r]; simp

end gates

section gates2
variable {t : Trace} {segs h n : Nat} {ss : List Specie.Protocol.ExecLink.OpSpec} {s : SelData}
  {fr : Nat → Specie.Machines.ColBuilder.Row}

theorem e5395 (B : BuiltF fr t) (r : Nat) :
    t.main r 5395 = t.main r 2953 * (1 - t.pp r 6 - t.main r 4608 - t.main r 4374 - t.main r 4376) := by
  rw [B 5395 r, B 2953 r, B 4608 r, B 4374 r, B 4376 r]; rfl

theorem e5393 (B : BuiltF fr t) (r : Nat) :
    t.main r 5393 = t.pp r 3 * (t.main r 5391 + t.main r 514 * t.pp r 37) := by
  rw [B 5393 r, B 5391 r, B 514 r]; rfl

theorem e5394 (B : BuiltF fr t) (r : Nat) :
    t.main r 5394 = t.pp r 3 * (t.main r 5392 + t.main r 514 * t.pp r 38) := by
  rw [B 5394 r, B 5392 r, B 514 r]; rfl

theorem g_ogc4 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.Placement.ogc4 := by
  intro r _
  show (t.pp r 3 * t.main r 5395 * (t.main r 5389 - t.main r 5393)) % 2130706433 = 0
  by_cases hc : r < segs * h ∧ r % h = h - 1
  · have hp3 : t.pp r 3 = 1 := by rw [hpp, Specie.Machines.EnvOf.pp_3, if_pos hc]
    have a := Nat.div_add_mod' r h
    have h19 := PR.h19
    have hend : r / h * h + (h - 1) = r := by omega
    have hp37 : t.pp r 37 = 0 := by
      rw [hpp, pp37]; exact if_neg (by omega)
    have lo16 : placeLo s h r = ((accBits s.pBIT (r / h * h + 2) 16 : Nat) : Int) := by
      unfold placeLo; rw [show min (r % h - 2) 16 = 16 by omega]
    have c93 : t.main r 5393 = ((accBits s.pBIT (r / h * h + 2) 16 : Nat) : Int) := by
      rw [e5393 B r, hp3, hp37, W.c5391, PR.lo, lo16]; ring
    have c95 : t.main r 5395 = sopwAt s h (r / h * h + (h - 1)) := by
      rw [hend]; unfold sopwAt
      rw [e5395 B r, W.c2953, W.c4608, W.c4374, W.c4376, hpp, Specie.Machines.EnvOf.pp_6]
      try ring
    rw [W.c5389, PR.loW]; unfold placeLoW
    rw [c95, c93, hp3]
    rcases sopw_01 hop PR hh r with hq | hq <;> rw [hq] <;> simp
  · have hp3 : t.pp r 3 = 0 := by rw [hpp, Specie.Machines.EnvOf.pp_3, if_neg hc]
    rw [hp3]; simp

theorem g_ogc5 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.Placement.ogc5 := by
  intro r _
  show (t.pp r 3 * t.main r 5395 * (t.main r 5390 - t.main r 5394)) % 2130706433 = 0
  by_cases hc : r < segs * h ∧ r % h = h - 1
  · have hp3 : t.pp r 3 = 1 := by rw [hpp, Specie.Machines.EnvOf.pp_3, if_pos hc]
    have a := Nat.div_add_mod' r h
    have h19 := PR.h19
    have hend : r / h * h + (h - 1) = r := by omega
    have c94 : t.main r 5394 = ((accBits s.pBIT (r / h * h + 18) (h - 18) : Nat) : Int) := by
      have hcond : r < segs * h ∧ 18 ≤ r % h := ⟨hc.1, by omega⟩
      rw [e5394 B r, hp3, W.c5392, PR.hi, W.c514, hpp r 38, pp38, if_pos hcond]
      unfold placeHi
      have m : r % h - 18 = h - 19 := by omega
      have m' : h - 18 = (h - 19) + 1 := by omega
      have st : r / h * h + 18 + (h - 19) = r := by omega
      rw [m, m']
      show _ = ((accBits s.pBIT (r / h * h + 18) (h - 19) + bitN s.pBIT (r / h * h + 18 + (h - 19)) * 2 ^ (h - 19) : Nat) : Int)
      rw [st]
      unfold bitN
      split_ifs <;> push_cast <;> ring
    have c95 : t.main r 5395 = sopwAt s h (r / h * h + (h - 1)) := by
      rw [hend]; unfold sopwAt
      rw [e5395 B r, W.c2953, W.c4608, W.c4374, W.c4376, hpp, Specie.Machines.EnvOf.pp_6]
      try ring
    rw [W.c5390, PR.hiW]; unfold placeHiW
    rw [c95, c94, hp3]
    rcases sopw_01 hop PR hh r with hq | hq <;> rw [hq] <;> simp
  · have hp3 : t.pp r 3 = 0 := by rw [hpp, Specie.Machines.EnvOf.pp_3, if_neg hc]
    rw [hp3]; simp

theorem g_ogc8 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) :
    SatModP t Specie.Extracted.Placement.ogc8 := by
  have h19 := PR.h19
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.Placement.ogc8]) (fun r _ hT => ?_)
  show (1 : Int) * ((t.pp r 0 + t.pp r 1) * (t.main (r + 1) 5391 - t.main r 5391)) % 2130706433 = 0
  by_cases hc : r % h ≤ 1
  · have a := lo_low s h r (by omega)
    have b : placeLo s h (r + 1) = 0 :=
      lo_low s h (r + 1) (by rw [mod_succ h r (by omega) (by omega)]; omega)
    rw [W.c5391, W.c5391, PR.lo, a, b]; simp
  · have z0 : t.pp r 0 = 0 := by
      rw [hpp, Specie.Machines.EnvOf.pp_0]; exact if_neg (by omega)
    have z1 : t.pp r 1 = 0 := by
      rw [hpp, Specie.Machines.EnvOf.pp_1]; exact if_neg (by omega)
    rw [z0, z1]; simp

theorem g_ogc9 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) :
    SatModP t Specie.Extracted.Placement.ogc9 := by
  have h19 := PR.h19
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.Placement.ogc9]) (fun r _ hT => ?_)
  show (1 : Int) * ((t.pp r 0 + t.pp r 1) * (t.main (r + 1) 5392 - t.main r 5392)) % 2130706433 = 0
  by_cases hc : r % h ≤ 1
  · have a := hi_low s h r (by omega)
    have b : placeHi s h (r + 1) = 0 :=
      hi_low s h (r + 1) (by rw [mod_succ h r (by omega) (by omega)]; omega)
    rw [W.c5392, W.c5392, PR.hi, a, b]; simp
  · have z0 : t.pp r 0 = 0 := by
      rw [hpp, Specie.Machines.EnvOf.pp_0]; exact if_neg (by omega)
    have z1 : t.pp r 1 = 0 := by
      rw [hpp, Specie.Machines.EnvOf.pp_1]; exact if_neg (by omega)
    rw [z0, z1]; simp

theorem g_ogc13 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) :
    SatModP t Specie.Extracted.Placement.ogc13 := by
  have h19 := PR.h19
  intro r _
  show (t.pp r 0 * t.main r 5391) % 2130706433 = 0
  by_cases hc : r % h = 0
  · rw [W.c5391, PR.lo, lo_low s h r (by omega)]; simp
  · have z0 : t.pp r 0 = 0 := by
      rw [hpp, Specie.Machines.EnvOf.pp_0]; exact if_neg (by omega)
    rw [z0]; simp

theorem g_ogc14 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) :
    SatModP t Specie.Extracted.Placement.ogc14 := by
  have h19 := PR.h19
  intro r _
  show (t.pp r 0 * t.main r 5392) % 2130706433 = 0
  by_cases hc : r % h = 0
  · rw [W.c5392, PR.hi, hi_low s h r (by omega)]; simp
  · have z0 : t.pp r 0 = 0 := by
      rw [hpp, Specie.Machines.EnvOf.pp_0]; exact if_neg (by omega)
    rw [z0]; simp

theorem g_ogc10 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) :
    SatModP t Specie.Extracted.Placement.ogc10 := by
  have h19 := PR.h19
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.Placement.ogc10]) (fun r _ hT => ?_)
  show (1 : Int) * (t.pp r 39 * ((t.main (r + 1) 5391 - t.main r 5391) - t.main r 514 * t.pp r 37)) % 2130706433 = 0
  rw [hpp r 39, pp39]
  by_cases hc : r < segs * h ∧ 2 ≤ r % h ∧ r % h + 1 < h
  · rw [if_pos hc]
    have st := lo_step s h r (by omega) hc.2.1 hc.2.2
    have e : t.main (r + 1) 5391 - t.main r 5391 = placeLo s h (r + 1) - placeLo s h r := by
      rw [W.c5391, W.c5391, PR.lo]
    have e37 : t.pp r 37 = if r % h < 18 then (2 : Int) ^ (r % h - 2) else 0 := by
      rw [hpp r 37, pp37]
      by_cases hj : r % h < 18
      · rw [if_pos hj, if_pos ⟨hc.1, hc.2.1, hj⟩]
      · rw [if_neg hj, if_neg (fun x => hj x.2.2)]
    rw [e, st, W.c514, e37]; (ring_nf <;> simp)
  · rw [if_neg hc]; simp

theorem g_ogc11 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) :
    SatModP t Specie.Extracted.Placement.ogc11 := by
  have h19 := PR.h19
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.Placement.ogc11]) (fun r _ hT => ?_)
  show (1 : Int) * (t.pp r 39 * ((t.main (r + 1) 5392 - t.main r 5392) - t.main r 514 * t.pp r 38)) % 2130706433 = 0
  rw [hpp r 39, pp39]
  by_cases hc : r < segs * h ∧ 2 ≤ r % h ∧ r % h + 1 < h
  · rw [if_pos hc]
    have st := hi_step s h r (by omega) hc.2.2
    have e : t.main (r + 1) 5392 - t.main r 5392 = placeHi s h (r + 1) - placeHi s h r := by
      rw [W.c5392, W.c5392, PR.hi]
    have e38 : t.pp r 38 = if 18 ≤ r % h then (2 : Int) ^ (r % h - 18) else 0 := by
      rw [hpp r 38, pp38]
      by_cases hj : 18 ≤ r % h
      · rw [if_pos hj, if_pos ⟨hc.1, hj⟩]
      · rw [if_neg hj, if_neg (fun x => hj x.2)]
    rw [e, st, W.c514, e38]; (ring_nf <;> simp)
  · rw [if_neg hc]; simp

theorem hostAt_out (hh : 0 < h) (hlen : ss.length ≤ segs) (r : Nat) (hr : segs * h ≤ r) :
    hostAt ss h r = false := by
  have h1 : segs ≤ r / h := (Nat.le_div_iff_mul_le hh).2 hr
  have h2 : segs * h ≤ (r / h + 1) * h := Nat.mul_le_mul_right h (by omega)
  have := ot_none ss segs h ((r / h + 1) * h) hh hlen h2
  unfold hostAt; rw [this]; simp

theorem g_slf0 (W : WCols t s) (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs)
    (hpadT : segs * h < t.T) : SatModP t Specie.Extracted.SlfHost.ogc0 := by
  intro r hr
  show (last t.T r * t.main r 5422) % 2130706433 = 0
  by_cases hl : r + 1 = t.T
  · rw [W.c5422, PR.host, hostAt_out hh hlen r (by omega)]; simp
  · have : last t.T r = 0 := by unfold last; rw [if_neg hl]
    rw [this]; simp

theorem g_slf1 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.SlfHost.ogc1 :=
  hold_seg' hpp 5422 (fun r => if s.pHOSTW r then 1 else 0) W.c5422 (fun r hn => by
    show (if s.pHOSTW (r + 1) then (1 : Int) else 0) = if s.pHOSTW r then 1 else 0
    rw [PR.host]
    by_cases hr : r < segs * h
    · have hm : r % h ≠ h - 1 := fun hc => hn ⟨hr, hc⟩
      have e1 : (r + 1) / h = r / h := div_succ_same h r hh hm
      unfold hostAt; rw [e1]
    · rw [hostAt_out hh hlen r (by omega), hostAt_out hh hlen (r + 1) (by omega)])

theorem g_slf2 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.SlfHost.ogc2 := by
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.SlfHost.ogc2]) (fun r _ hT => ?_)
  show (1 : Int) * (t.pp r 3 * ((t.main r 5422 - t.main (r + 1) 4374) - t.main (r + 1) 4376)) % 2130706433 = 0
  by_cases hc : r < segs * h ∧ r % h = h - 1
  · obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
    rw [hpp r 3, Specie.Machines.EnvOf.pp_3, if_pos hc, W.c5422, W.c4374, W.c4376, PR.host]
    simp only [hL, hG]
    unfold hostAt
    rw [ot_next_seg ss h r hh hc.2]
    generalize otOf ss h ((r / h + 1) * h) = o
    rcases o with _ | k
    · simp
    · by_cases a : k = 3
      · subst a; simp
      · by_cases b : k = 5
        · subst b; simp
        · simp [a, b]
  · rw [hpp r 3, Specie.Machines.EnvOf.pp_3, if_neg hc]; simp

end gates2


theorem _root_.Specie.Machines.SelDataSat.SelRec.place {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace} (SR : SelRec fr t) :
    ∃ (segs h n : Nat) (ss : List Specie.Protocol.ExecLink.OpSpec) (s : SelData),
      (∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) ∧ WCols t s
      ∧ opPreds (otOf ss h) s ∧ PlaceRec ss h s ∧ 0 < h ∧ ss.length ≤ segs ∧ segs * h < t.T
      ∧ PubHas2 t.pub_ s h := by
  obtain ⟨segs, h, n, ss, s, wired, v, R, hop, hh, hlen, hpad, h2, h3, PR, PH⟩ := SR.unpack
  refine ⟨segs, h, n, ss, s, R.pp, ?_, hop, PR, by omega, hlen, hpad, PH⟩
  exact ⟨fun r => by rw [R.main r 514 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 4608 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 2953 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 4374 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 4376 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 5389 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 5390 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 5391 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 5392 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 5422 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 2954 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 2955 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 4375 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 2969 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 4378 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 4380 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 2963 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 2966 (by simp [witCols])]; rfl,
    fun r => by rw [R.main r 3458 (by simp [witCols])]; rfl⟩

variable {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace}

theorem sat_Placement_ogc0 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc0 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_ogc0 hpp W hop PR hh
theorem sat_Placement_ogc1 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc1 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_ogc1 hpp W hop PR hh
theorem sat_Placement_ogc2 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc2 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_ogc2 W hop PR hh
theorem sat_Placement_ogc3 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc3 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_ogc3 W hop PR hh
theorem sat_Placement_ogc4 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.Placement.ogc4 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_ogc4 B hpp W hop PR hh
theorem sat_Placement_ogc5 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.Placement.ogc5 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_ogc5 B hpp W hop PR hh
theorem sat_Placement_ogc6 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc6 := by
  obtain ⟨_, _, _, ss, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place; exact g_ogc6 hpp W hop PR hh hlen
theorem sat_Placement_ogc7 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc7 := by
  obtain ⟨_, _, _, ss, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place; exact g_ogc7 hpp W hop PR hh hlen
theorem sat_Placement_ogc8 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc8 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, -⟩ := SR.place; exact g_ogc8 hpp W PR
theorem sat_Placement_ogc9 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc9 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, -⟩ := SR.place; exact g_ogc9 hpp W PR
theorem sat_Placement_ogc10 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc10 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, -⟩ := SR.place; exact g_ogc10 hpp W PR
theorem sat_Placement_ogc11 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc11 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, -⟩ := SR.place; exact g_ogc11 hpp W PR
theorem sat_Placement_ogc13 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc13 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, -⟩ := SR.place; exact g_ogc13 hpp W PR
theorem sat_Placement_ogc14 (SR : SelRec fr t) : SatModP t Specie.Extracted.Placement.ogc14 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, -⟩ := SR.place; exact g_ogc14 hpp W PR

theorem sat_SlfHost_ogc0 (SR : SelRec fr t) : SatModP t Specie.Extracted.SlfHost.ogc0 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, hpad, -⟩ := SR.place; exact g_slf0 W PR hh hlen hpad
theorem sat_SlfHost_ogc1 (SR : SelRec fr t) : SatModP t Specie.Extracted.SlfHost.ogc1 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place; exact g_slf1 hpp W PR hh hlen
theorem sat_SlfHost_ogc2 (SR : SelRec fr t) : SatModP t Specie.Extracted.SlfHost.ogc2 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_slf2 hpp W hop PR hh

section txseed
variable {t : Trace} {segs h n : Nat} {ss : List Specie.Protocol.ExecLink.OpSpec} {s : SelData}
  {fr : Nat → Specie.Machines.ColBuilder.Row}

theorem row0_facts (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    t.main 0 2954 = 0 ∧ t.main 0 2955 = 1 ∧ t.pp 0 6 = 1 ∧ t.main 0 4608 = 0 ∧ t.main 0 4374 = 0
      ∧ t.main 0 4375 = 0 := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
  have o := PR.ot0
  obtain ⟨L, hsc, _⟩ := PR.scb2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [W.c2954 0, hD]; simp [o]
  · rw [W.c2955 0, hI]; simp [o]
  · rw [hpp, Specie.Machines.EnvOf.pp_6]; simp [hh]
  · rw [W.c4608 0, hsc]; simp
  · rw [W.c4374 0, hL]; simp [o]
  · rw [W.c4375 0, hR]; simp [o]

theorem row0_gate (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (X : Nat → Int)
    (hX : X 0 = 0) (r : Nat) : (t.pp r 7 * X r) % 2130706433 = 0 := by
  rw [hpp, Specie.Machines.EnvOf.pp_7]
  by_cases hr : r = 0
  · subst hr; simp [hX]
  · simp [hr]

theorem seed0 (B : BuiltF fr t) (c : Nat) (hc : Specie.Machines.ColBuilder.col c fr t.pp t.pub_ 0 = 0) :
    t.main 0 c = 0 := by rw [B c 0]; exact hc

theorem fr_row0 (B : BuiltF fr t) (f0 : t.main 0 2954 = 0) (f1 : t.main 0 2955 = 1) (f3 : t.main 0 4608 = 0)
    (f4 : t.main 0 4374 = 0) (f5 : t.main 0 4375 = 0) :
    fr 0 2954 = 0 ∧ fr 0 2955 = 1 ∧ fr 0 4608 = 0 ∧ fr 0 4374 = 0 ∧ fr 0 4375 = 0 := by
  rw [B 2954 0] at f0; rw [B 2955 0] at f1; rw [B 4608 0] at f3; rw [B 4374 0] at f4; rw [B 4375 0] at f5
  exact ⟨f0, f1, f3, f4, f5⟩

theorem tx_seed_ctx (SR : SelRec fr t) :
    ∃ (segs h n : Nat) (ss : List Specie.Protocol.ExecLink.OpSpec) (s : SelData),
      (∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
      ∧ t.main 0 2954 = 0 ∧ t.main 0 2955 = 1 ∧ t.pp 0 6 = 1 ∧ t.main 0 4608 = 0 ∧ t.main 0 4374 = 0
      ∧ t.main 0 4375 = 0 := by
  obtain ⟨segs, h, n, ss, s, hpp, W, hop, PR, hh, -⟩ := SR.place
  exact ⟨segs, h, n, ss, s, hpp, row0_facts hpp W hop PR hh⟩

end txseed

section txprov
variable {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace}

theorem sat_TxSums_ogc14 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc14 := by
  obtain ⟨segs, h, n, ss, s, hpp, f0, f1, f2, f3, f4, f5⟩ := tx_seed_ctx SR
  intro r _
  exact row0_gate hpp (fun r => t.main r 4827 - t.main r 2954) (by
    have hc := seed0 B 4827 (by obtain ⟨g0, g1, g3, g4, g5⟩ := fr_row0 B f0 f1 f3 f4 f5; simp [Specie.Machines.ColBuilder.col_4827, Specie.Machines.ColBuilder.c4827, g0, g1, f2, g3, g4, g5])
    simp [hc, f0, f1, f2, f3, f4, f5]) r
theorem sat_TxSums_ogc15 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc15 := by
  obtain ⟨segs, h, n, ss, s, hpp, f0, f1, f2, f3, f4, f5⟩ := tx_seed_ctx SR
  intro r _
  exact row0_gate hpp (fun r => t.main r 4828 - (((t.main r 2955 - t.pp r 6) - t.main r 4608) - t.main r 4375)) (by
    have hc := seed0 B 4828 (by obtain ⟨g0, g1, g3, g4, g5⟩ := fr_row0 B f0 f1 f3 f4 f5; simp [Specie.Machines.ColBuilder.col_4828, Specie.Machines.ColBuilder.c4828, g0, g1, f2, g3, g4, g5])
    simp [hc, f0, f1, f2, f3, f4, f5]) r
theorem sat_TxSums_ogc16 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc16 := by
  obtain ⟨segs, h, n, ss, s, hpp, f0, f1, f2, f3, f4, f5⟩ := tx_seed_ctx SR
  intro r _
  exact row0_gate hpp (fun r => t.main r 527 - t.main r 2954 * t.main r 0) (by
    have hc := seed0 B 527 (by obtain ⟨g0, g1, g3, g4, g5⟩ := fr_row0 B f0 f1 f3 f4 f5; simp [Specie.Machines.ColBuilder.col_527, Specie.Machines.ColBuilder.c527, g0, g1, f2, g3, g4, g5])
    simp [hc, f0, f1, f2, f3, f4, f5]) r
theorem sat_TxSums_ogc17 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc17 := by
  obtain ⟨segs, h, n, ss, s, hpp, f0, f1, f2, f3, f4, f5⟩ := tx_seed_ctx SR
  intro r _
  exact row0_gate hpp (fun r => t.main r 528 - t.main r 2954 * t.main r 1) (by
    have hc := seed0 B 528 (by obtain ⟨g0, g1, g3, g4, g5⟩ := fr_row0 B f0 f1 f3 f4 f5; simp [Specie.Machines.ColBuilder.col_528, Specie.Machines.ColBuilder.c528, g0, g1, f2, g3, g4, g5])
    simp [hc, f0, f1, f2, f3, f4, f5]) r
theorem sat_TxSums_ogc18 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc18 := by
  obtain ⟨segs, h, n, ss, s, hpp, f0, f1, f2, f3, f4, f5⟩ := tx_seed_ctx SR
  intro r _
  exact row0_gate hpp (fun r => t.main r 529 - ((((t.main r 2955 - t.pp r 6) - t.main r 4608) + t.main r 4374) - t.main r 4375) * t.main r 0) (by
    have hc := seed0 B 529 (by obtain ⟨g0, g1, g3, g4, g5⟩ := fr_row0 B f0 f1 f3 f4 f5; simp [Specie.Machines.ColBuilder.col_529, Specie.Machines.ColBuilder.c529, g0, g1, f2, g3, g4, g5])
    simp [hc, f0, f1, f2, f3, f4, f5]) r
theorem sat_TxSums_ogc19 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc19 := by
  obtain ⟨segs, h, n, ss, s, hpp, f0, f1, f2, f3, f4, f5⟩ := tx_seed_ctx SR
  intro r _
  exact row0_gate hpp (fun r => t.main r 530 - ((((t.main r 2955 - t.pp r 6) - t.main r 4608) + t.main r 4374) - t.main r 4375) * t.main r 1) (by
    have hc := seed0 B 530 (by obtain ⟨g0, g1, g3, g4, g5⟩ := fr_row0 B f0 f1 f3 f4 f5; simp [Specie.Machines.ColBuilder.col_530, Specie.Machines.ColBuilder.c530, g0, g1, f2, g3, g4, g5])
    simp [hc, f0, f1, f2, f3, f4, f5]) r
theorem sat_TxSums_ogc20 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc20 := by
  obtain ⟨segs, h, n, ss, s, hpp, f0, f1, f2, f3, f4, f5⟩ := tx_seed_ctx SR
  intro r _
  exact row0_gate hpp (fun r => t.main r 538 - t.main r 2954 * t.main r 0) (by
    have hc := seed0 B 538 (by obtain ⟨g0, g1, g3, g4, g5⟩ := fr_row0 B f0 f1 f3 f4 f5; simp [Specie.Machines.ColBuilder.col_538, Specie.Machines.ColBuilder.c538, g0, g1, f2, g3, g4, g5])
    simp [hc, f0, f1, f2, f3, f4, f5]) r
theorem sat_TxSums_ogc21 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc21 := by
  obtain ⟨segs, h, n, ss, s, hpp, f0, f1, f2, f3, f4, f5⟩ := tx_seed_ctx SR
  intro r _
  exact row0_gate hpp (fun r => t.main r 539 - t.main r 2954 * t.main r 1) (by
    have hc := seed0 B 539 (by obtain ⟨g0, g1, g3, g4, g5⟩ := fr_row0 B f0 f1 f3 f4 f5; simp [Specie.Machines.ColBuilder.col_539, Specie.Machines.ColBuilder.c539, g0, g1, f2, g3, g4, g5])
    simp [hc, f0, f1, f2, f3, f4, f5]) r
theorem sat_TxSums_ogc22 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc22 := by
  obtain ⟨segs, h, n, ss, s, hpp, f0, f1, f2, f3, f4, f5⟩ := tx_seed_ctx SR
  intro r _
  exact row0_gate hpp (fun r => t.main r 540 - (((t.main r 2955 - t.pp r 6) - t.main r 4608) - t.main r 4375) * t.main r 0) (by
    have hc := seed0 B 540 (by obtain ⟨g0, g1, g3, g4, g5⟩ := fr_row0 B f0 f1 f3 f4 f5; simp [Specie.Machines.ColBuilder.col_540, Specie.Machines.ColBuilder.c540, g0, g1, f2, g3, g4, g5])
    simp [hc, f0, f1, f2, f3, f4, f5]) r
theorem sat_TxSums_ogc23 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.TxSums.ogc23 := by
  obtain ⟨segs, h, n, ss, s, hpp, f0, f1, f2, f3, f4, f5⟩ := tx_seed_ctx SR
  intro r _
  exact row0_gate hpp (fun r => t.main r 541 - (((t.main r 2955 - t.pp r 6) - t.main r 4608) - t.main r 4375) * t.main r 1) (by
    have hc := seed0 B 541 (by obtain ⟨g0, g1, g3, g4, g5⟩ := fr_row0 B f0 f1 f3 f4 f5; simp [Specie.Machines.ColBuilder.col_541, Specie.Machines.ColBuilder.c541, g0, g1, f2, g3, g4, g5])
    simp [hc, f0, f1, f2, f3, f4, f5]) r

end txprov

section opsel
variable {t : Trace} {segs h n : Nat} {ss : List Specie.Protocol.ExecLink.OpSpec} {s : SelData}
  {fr : Nat → Specie.Machines.ColBuilder.Row}

theorem len_of_ot1 (hh : 0 < h) (hL : otOf ss h h = some 1) : 2 ≤ ss.length := by
  unfold otOf at hL
  rw [Nat.div_self hh] at hL
  by_contra hc
  have : ss[1]? = none := List.getElem?_eq_none (by omega)
  rw [this] at hL
  simp at hL

theorem g_os479 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.OpStructure.ogc479 := by
  intro r _
  show (t.pp r 6 * (t.main r 4374 + t.main r 4376 + t.main r 4375 + t.main r 2969)) % 2130706433 = 0
  rw [hpp, Specie.Machines.EnvOf.pp_6]
  by_cases hr : r < h
  · have o := ot_lt PR hh r hr
    obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
    rw [W.c4374, W.c4376, W.c4375, W.c2969, hL, hG, hR, hM]
    simp [o]
  · simp [hr]

theorem g_os481 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.OpStructure.ogc481 := by
  intro r _
  show (t.pp r 6 * t.main r 2954) % 2130706433 = 0
  rw [hpp, Specie.Machines.EnvOf.pp_6]
  by_cases hr : r < h
  · have o := ot_lt PR hh r hr
    obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
    rw [W.c2954, hD]
    simp [o]
  · simp [hr]

theorem g_os473 (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.OpStructure.ogc473 := by
  intro r _
  show (t.main r 4608 * (t.main r 4375 + t.main r 2969 + t.main r 2954 + t.main r 4374 + t.main r 4376))
    % 2130706433 = 0
  by_cases hs : s.pSCB2 r = true
  · have o := (scb2_ot PR hh r hs).1
    obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
    rw [W.c4375, W.c2969, W.c2954, W.c4374, W.c4376, hR, hM, hD, hL, hG]
    simp [o]
  · have hs' : s.pSCB2 r = false := by simpa using hs
    rw [W.c4608, hs']; simp

theorem g_os314 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.OpStructure.ogc314 :=
  hold_seg' hpp 4608 (fun r => if s.pSCB2 r then 1 else 0) W.c4608 (fun r hn => by
    show (if s.pSCB2 (r + 1) then (1 : Int) else 0) = if s.pSCB2 r then 1 else 0
    obtain ⟨L, hsc, hot⟩ := PR.scb2
    rw [hsc]
    by_cases hr : r < segs * h
    · have hm : r % h ≠ h - 1 := fun hc => hn ⟨hr, hc⟩
      have e1 : (r + 1) / h = r / h := div_succ_same h r hh hm
      simp only [e1]
    · by_cases hL : 2 ≤ L
      · have h2 := len_of_ot1 hh (hot hL)
        have a : segs ≤ r / h := (Nat.le_div_iff_mul_le hh).2 (by omega)
        have e2 : (r + 1) / h ≥ r / h := Nat.div_le_div_right (by omega)
        have n1 : ¬ (r / h = 1) := by omega
        have n2 : ¬ ((r + 1) / h = 1) := by omega
        simp [n1, n2]
      · simp [hL])

theorem g_osel7 (B : BuiltF fr t) (W : WCols t s) :
    SatModP t Specie.Extracted.OpSelectors.ogc7 := by
  intro r _
  show (t.main r 2962 * (1 - t.main r 2954)) % 2130706433 = 0
  have e : t.main r 2962 = t.main r 2954 * (1 - t.main r 2960) := by
    rw [B 2962 r, B 2954 r, B 2960 r]; rfl
  rw [e, W.c2954]
  by_cases hd : s.pDEL r <;> simp [hd]

end opsel

section opselprov
variable {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace}

theorem sat_OpStructure_ogc479 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc479 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_os479 hpp W hop PR hh
theorem sat_OpStructure_ogc481 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc481 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_os481 hpp W hop PR hh
theorem sat_OpStructure_ogc473 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc473 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_os473 W hop PR hh
theorem sat_OpStructure_ogc314 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc314 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place; exact g_os314 hpp W PR hh hlen
theorem sat_OpSelectors_ogc7 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.OpSelectors.ogc7 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_osel7 B W

end opselprov

section verhold
variable {t : Trace} {segs h n : Nat} {ss : List Specie.Protocol.ExecLink.OpSpec} {s : SelData}

theorem ver_step (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) (r : Nat)
    (hn : ¬ (r < segs * h ∧ r % h = h - 1)) :
    s.pSLKTX (r + 1) = s.pSLKTX r ∧ s.pSRGTX (r + 1) = s.pSRGTX r := by
  by_cases hr : r < segs * h
  · have hm : r % h ≠ h - 1 := fun hc => hn ⟨hr, hc⟩
    exact PR.verConst (r + 1) r (div_succ_same h r hh hm)
  · have a : segs ≤ r / h := (Nat.le_div_iff_mul_le hh).2 (by omega)
    have b : r / h ≤ (r + 1) / h := Nat.div_le_div_right (by omega)
    have o1 := PR.verOut r (by omega)
    have o2 := PR.verOut (r + 1) (by omega)
    rw [o1.1, o2.1, o1.2, o2.2]; exact ⟨rfl, rfl⟩

theorem g_tv53 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.TxVersion.ogc53 :=
  hold_seg' hpp 4378 (fun r => if s.pSLKTX r then 1 else 0) W.c4378 (fun r hn => by
    show (if s.pSLKTX (r + 1) then (1 : Int) else 0) = if s.pSLKTX r then 1 else 0
    rw [(ver_step PR hh hlen r hn).1])

theorem g_tv54 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.TxVersion.ogc54 :=
  hold_seg' hpp 4380 (fun r => if s.pSRGTX r then 1 else 0) W.c4380 (fun r hn => by
    show (if s.pSRGTX (r + 1) then (1 : Int) else 0) = if s.pSRGTX r then 1 else 0
    rw [(ver_step PR hh hlen r hn).2])

end verhold

section verprov
variable {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace}

theorem sat_TxVersion_ogc53 (SR : SelRec fr t) : SatModP t Specie.Extracted.TxVersion.ogc53 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place; exact g_tv53 hpp W PR hh hlen
theorem sat_TxVersion_ogc54 (SR : SelRec fr t) : SatModP t Specie.Extracted.TxVersion.ogc54 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place; exact g_tv54 hpp W PR hh hlen

end verprov

theorem hscb_of {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace} (SR : SelRec fr t) (r : Nat) :
    t.pp r 6 * fr r 4608 = 0 := by
  obtain ⟨T, segs, h, n, ss, s, wired, pub, v, hfr, ht, hop, hh, hlen, hpad, h2, h3, PR, PH⟩ := SR.ex
  subst ht
  obtain ⟨L, hsc, hot⟩ := PR.scb2
  have e : fr r 4608 = (witOf s).SCB2 r := by rw [hfr]; rfl
  show Specie.Machines.LayoutJoint.ppAll segs h n r 6 * fr r 4608 = 0
  rw [Specie.Machines.EnvOf.pp_6, e]
  by_cases hr : r < h
  · have : s.pSCB2 r = false := by
      rw [hsc]; simp [Nat.div_eq_of_lt hr]
    simp [witOf, this]
  · simp [hr]

section has2
variable {t : Trace} {segs h n : Nat} {ss : List Specie.Protocol.ExecLink.OpSpec} {s : SelData}

theorem pp36 (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 36
    = if h ≤ r ∧ r < 2 * h ∧ r < segs * h then 1 else 0 := rfl

/-- At segment 1's first row the public second-coinbase flag equals the in-trace flag SCB2. -/
theorem g_os141 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PH : PubHas2 t.pub_ s h) (hh : 0 < h) :
    SatModP t Specie.Extracted.OpStructure.ogc141 := by
  intro r _
  show (t.pp r 36 * t.pp r 0 * (t.pub_ 144 - t.main r 4608)) % 2130706433 = 0
  rw [hpp r 36, hpp r 0, pp36, Specie.Machines.EnvOf.pp_0]
  by_cases hc : (h ≤ r ∧ r < 2 * h ∧ r < segs * h) ∧ (r < segs * h ∧ r % h = 0)
  · obtain ⟨⟨h1, h2, h3⟩, -, h5⟩ := hc
    have e : r % h = r - h := by
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    have hr : r = h := by omega
    obtain ⟨L, hL, hp⟩ := PH
    have hs : s.pSCB2 r = decide (r / h = 1 ∧ 2 ≤ L) := by rw [hL]
    rw [W.c4608 r, hs, hp, hr, Nat.div_self hh]
    by_cases hl : 2 ≤ L <;> simp [hl]
  · have : (if h ≤ r ∧ r < 2 * h ∧ r < segs * h then (1 : Int) else 0) * (if r < segs * h ∧ r % h = 0 then 1 else 0) = 0 := by
      by_cases a : h ≤ r ∧ r < 2 * h ∧ r < segs * h
      · have b : ¬ (r < segs * h ∧ r % h = 0) := fun b => hc ⟨a, b⟩
        simp [b]
      · simp [a]
    rw [this]; simp
end has2

section has2prov
variable {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace}

theorem sat_OpStructure_ogc141 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc141 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, hpad, PH⟩ := SR.place; exact g_os141 hpp W PH hh

end has2prov

section stxew
variable {t : Trace} {segs h n : Nat} {ss : List Specie.Protocol.ExecLink.OpSpec} {s : SelData}
  {fr : Nat → Specie.Machines.ColBuilder.Row}

theorem stxew_support (PR : PlaceRec ss h s) (r : Nat) (hne : s.dSTXEW r ≠ 0) :
    r % h = h - 1 ∧ ∃ a, ss[r / h]? = some a ∧ 1 ≤ a.txi ∧ (a.op = 0 ∨ a.op = 1) := by
  rw [PR.stxew] at hne
  unfold stxewAt at hne
  by_cases hc : r % h = h - 1 ∧ lastNonTail ss (r / h) = true
  · refine ⟨hc.1, ?_⟩
    have h2 := hc.2
    unfold lastNonTail at h2
    cases hk : ss[r / h]? with
    | none => rw [hk] at h2; simp at h2
    | some a =>
      rw [hk] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨a, rfl, h2.1.1, h2.1.2⟩
  · rw [if_neg hc] at hne; exact absurd rfl hne

theorem pp3_of_stxew (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (PR : PlaceRec ss h s)
    (hh : 0 < h) (hlen : ss.length ≤ segs) (r : Nat) (hne : s.dSTXEW r ≠ 0) : t.pp r 3 = 1 := by
  obtain ⟨hm, a, ha, -⟩ := stxew_support PR r hne
  have hk : r / h < ss.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at ha
    exact absurd ha (by simp)
  have a1 := Nat.div_add_mod' r h
  have a2 : (r / h + 1) * h ≤ segs * h := Nat.mul_le_mul_right h (by omega)
  have a3 : r < segs * h := by rw [Nat.add_mul, Nat.one_mul] at a2; omega
  rw [hpp, Specie.Machines.EnvOf.pp_3, if_pos ⟨a3, hm⟩]

theorem g_os193 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.OpStructure.ogc193 := by
  intro r _
  show (last t.T r * ((1 - t.pp r 3) * t.main r 2963)) % 2130706433 = 0
  by_cases hz : s.dSTXEW r = 0
  · rw [W.c2963, hz]; simp
  · rw [pp3_of_stxew hpp PR hh hlen r hz]; simp

theorem g_os315 (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k) (W : WCols t s)
    (PR : PlaceRec ss h s) (hh : 0 < h) (hlen : ss.length ≤ segs) :
    SatModP t Specie.Extracted.OpStructure.ogc315 := by
  refine sat_of_trans (fun r _ _ => by simp [Specie.Extracted.OpStructure.ogc315]) (fun r _ hT => ?_)
  show (1 : Int) * ((1 - t.pp r 3) * t.main r 2963) % 2130706433 = 0
  by_cases hz : s.dSTXEW r = 0
  · rw [W.c2963, hz]; simp
  · rw [pp3_of_stxew hpp PR hh hlen r hz]; simp

theorem e2959 (B : BuiltF fr t) (r : Nat) :
    t.main r 2959 = t.main r 2955 * (((1 - t.pp r 6) - t.main r 4608) - t.main r 4375) := by
  rw [B 2959 r, B 2955 r, B 4608 r, B 4375 r]; rfl

theorem g_os445 (B : BuiltF fr t) (hpp : ∀ r k, t.pp r k = Specie.Machines.LayoutJoint.ppAll segs h n r k)
    (W : WCols t s) (hop : opPreds (otOf ss h) s) (PR : PlaceRec ss h s) (hh : 0 < h) :
    SatModP t Specie.Extracted.OpStructure.ogc445 := by
  intro r _
  show (t.main r 2963 * ((1 - t.main r 2959) - t.main r 2954)) % 2130706433 = 0
  by_cases hz : s.dSTXEW r = 0
  · rw [W.c2963, hz]; simp
  · obtain ⟨-, a, ha, htxi, hop01⟩ := stxew_support PR r hz
    obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hop
    have o : otOf ss h r = some a.op := by unfold otOf; rw [ha]; rfl
    rw [e2959 B r, W.c2954, W.c2955, W.c4608, W.c4375, hD, hI, hR]
    rcases hop01 with h0 | h1
    · simp [o, h0]
    · have npp6 : ¬ r < h := by
        intro hr
        have hq : r / h = 0 := Nat.div_eq_of_lt hr
        rw [hq] at ha
        have := PR.cb0txi a ha; omega
      have nsc : s.pSCB2 r = false := by
        by_contra hc
        have hc' : s.pSCB2 r = true := by simpa using hc
        have := PR.cb1txi r hc' a ha; omega
      have p6 : t.pp r 6 = 0 := by rw [hpp r 6, Specie.Machines.EnvOf.pp_6, if_neg npp6]
      rw [p6]
      simp [o, h1, nsc]
end stxew

section stxewprov
variable {fr : Nat → Specie.Machines.ColBuilder.Row} {t : Trace}

theorem sat_OpStructure_ogc193 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc193 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place; exact g_os193 hpp W PR hh hlen
theorem sat_OpStructure_ogc315 (SR : SelRec fr t) : SatModP t Specie.Extracted.OpStructure.ogc315 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, hlen, -⟩ := SR.place; exact g_os315 hpp W PR hh hlen
theorem sat_OpStructure_ogc445 (B : Specie.Machines.DefBridge.BuiltF fr t) (SR : SelRec fr t) :
    SatModP t Specie.Extracted.OpStructure.ogc445 := by
  obtain ⟨_, _, _, _, _, hpp, W, hop, PR, hh, -⟩ := SR.place; exact g_os445 B hpp W hop PR hh

end stxewprov

end Specie.Machines.PlaceSat
