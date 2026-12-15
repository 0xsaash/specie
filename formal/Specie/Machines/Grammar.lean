import Specie.Gen.ExtractedOpStructure
import Specie.Machines.TraceSemantics
import Specie.Machines.LemmasCore
import Specie.Machines.CanonicalLayout
import Specie.Machines.TxVersion
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Row-level trace interpretation: op-class witnesses form a segment-level op sequence.
From the machine-extracted `op_structure` gates under `Sat` + `Layout`, this file shows:
- every op-class witness (ISACT, DEL, INS, MAT, SLOCKW, SRELW, SREGW) and carry (PREVDEL,
  ANYDEL, PREVOUT) is constant across each real segment;
- the op classes partition ISACT, so an active segment has exactly one class; OUT <= INS;
- the carries equal the previous segment's values and are 0 on the first segment;
- STXSW = DEL*(1 - PREVDEL), and `Continues` holds exactly at a delete continuation or output;
- STXEW lives on segment-end rows; an inactive segment is followed by an inactive one, and a
  delete segment is never followed by an inactive one.
The `ogcN` gate names are pinned by exact expression, not by position.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.Grammar

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol Specie.Machines.LemmasCore
open Specie.Trace Specie.Layout Specie.Extracted.OpStructure

variable {t : Trace} {segs h : Nat}

/-- A hold gate TRANS*((1-smlast)*(next.c - c)) keeps column c constant inside a segment. -/
theorem const_on_segment (c : Nat) (g : Gate)
    (hshape : ∀ l n lp np pub_ F L T, g l n lp np pub_ F L T = T * ((1 - lp 3) * (n c - l c)))
    (hs : Sat t g) (L : Layout segs h t.pp) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c = t.main (j * h) c := by
  have h2 := L.two_le
  intro r hjr hr
  induction r with
  | zero => have : j * h = 0 := by omega
            rw [this]
  | succ k ih =>
    by_cases hk : j * h ≤ k
    · have hnot : t.pp k 3 = 0 := by
        rw [L.smlast]; simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]; intro _
        have hd : k % h = k - j * h := by
          obtain ⟨d, hd⟩ : ∃ d, k = j * h + d := ⟨k - j * h, by omega⟩
          subst hd; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by nlinarith)]; omega
        have : k - j * h < h - 1 := by
          have : (j + 1) * h = j * h + h := by ring
          omega
        omega
      have hg := hs.interior k (by omega); rw [hshape] at hg; simp only [hnot] at hg
      have : t.main (k + 1) c = t.main k c := by linarith
      rw [this]; exact ih hk (by omega)
    · have : j * h = k + 1 := by omega
      rw [this]

theorem isact_const (L : Layout segs h t.pp) (hs : Sat t ogc304) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_ISACT = t.main (j * h) c_ISACT :=
  const_on_segment 2953 ogc304 (fun _ _ _ _ _ _ _ _ => rfl) hs L j hj hT
theorem del_const (L : Layout segs h t.pp) (hs : Sat t ogc305) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_DEL = t.main (j * h) c_DEL :=
  const_on_segment 2954 ogc305 (fun _ _ _ _ _ _ _ _ => rfl) hs L j hj hT
theorem ins_const (L : Layout segs h t.pp) (hs : Sat t ogc306) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_INS = t.main (j * h) c_INS :=
  const_on_segment 2955 ogc306 (fun _ _ _ _ _ _ _ _ => rfl) hs L j hj hT
theorem prevdel_const (L : Layout segs h t.pp) (hs : Sat t ogc307) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_PREVDEL = t.main (j * h) c_PREVDEL :=
  const_on_segment 2960 ogc307 (fun _ _ _ _ _ _ _ _ => rfl) hs L j hj hT
theorem anydel_const (L : Layout segs h t.pp) (hs : Sat t ogc308) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_ANYDEL = t.main (j * h) c_ANYDEL :=
  const_on_segment 2961 ogc308 (fun _ _ _ _ _ _ _ _ => rfl) hs L j hj hT
theorem prevout_const (L : Layout segs h t.pp) (hs : Sat t ogc309) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_PREVOUT = t.main (j * h) c_PREVOUT :=
  const_on_segment 2965 ogc309 (fun _ _ _ _ _ _ _ _ => rfl) hs L j hj hT
theorem mat_const (L : Layout segs h t.pp) (hs : Sat t ogc310) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_MAT = t.main (j * h) c_MAT :=
  const_on_segment 2969 ogc310 (fun _ _ _ _ _ _ _ _ => rfl) hs L j hj hT
theorem lock_const (L : Layout segs h t.pp) (hs : Sat t ogc311) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_SLOCKW = t.main (j * h) c_SLOCKW :=
  const_on_segment 4374 ogc311 (fun _ _ _ _ _ _ _ _ => rfl) hs L j hj hT
theorem rel_const (L : Layout segs h t.pp) (hs : Sat t ogc312) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_SRELW = t.main (j * h) c_SRELW :=
  const_on_segment 4375 ogc312 (fun _ _ _ _ _ _ _ _ => rfl) hs L j hj hT
theorem reg_const (L : Layout segs h t.pp) (hs : Sat t ogc313) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_SREGW = t.main (j * h) c_SREGW :=
  const_on_segment 4376 ogc313 (fun _ _ _ _ _ _ _ _ => rfl) hs L j hj hT

/-- The op-class witnesses and ISACT are boolean at row r. -/
theorem class_bools (hs : SatAll t [ogc435, ogc436, ogc437, ogc463, ogc467, ogc469, ogc471])
    (r : Nat) (hT : r < t.T) :
    (t.main r c_ISACT = 0 ∨ t.main r c_ISACT = 1) ∧ (t.main r c_DEL = 0 ∨ t.main r c_DEL = 1) ∧ (t.main r c_INS = 0 ∨ t.main r c_INS = 1)
    ∧ (t.main r c_MAT = 0 ∨ t.main r c_MAT = 1) ∧ (t.main r c_SLOCKW = 0 ∨ t.main r c_SLOCKW = 1) ∧ (t.main r c_SRELW = 0 ∨ t.main r c_SRELW = 1)
    ∧ (t.main r c_SREGW = 0 ∨ t.main r c_SREGW = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bool_of (by have := (hs ogc435 (by simp)).row r hT; simp only [ogc435] at this; linear_combination this)
  · exact bool_of (by have := (hs ogc436 (by simp)).row r hT; simp only [ogc436] at this; linear_combination this)
  · exact bool_of (by have := (hs ogc437 (by simp)).row r hT; simp only [ogc437] at this; linear_combination this)
  · exact bool_of (by have := (hs ogc463 (by simp)).row r hT; simp only [ogc463] at this; linear_combination this)
  · exact bool_of (by have := (hs ogc467 (by simp)).row r hT; simp only [ogc467] at this; linear_combination this)
  · exact bool_of (by have := (hs ogc469 (by simp)).row r hT; simp only [ogc469] at this; linear_combination this)
  · exact bool_of (by have := (hs ogc471 (by simp)).row r hT; simp only [ogc471] at this; linear_combination this)

/-- DEL + INS + SLOCKW + SREGW + MAT = ISACT (ogc0). -/
theorem partition (hs : Sat t ogc0) (r : Nat) (hT : r < t.T) :
    t.main r c_DEL + t.main r c_INS + t.main r c_SLOCKW + t.main r c_SREGW + t.main r c_MAT = t.main r c_ISACT := by
  have := hs.row r hT; simp only [ogc0] at this; linarith

/-- An active row has exactly one op class; an inactive row has none. -/
theorem one_hot (hb : SatAll t [ogc435, ogc436, ogc437, ogc463, ogc467, ogc469, ogc471])
    (hp : Sat t ogc0) (r : Nat) (hT : r < t.T) :
    (t.main r c_ISACT = 0 → t.main r c_DEL = 0 ∧ t.main r c_INS = 0 ∧ t.main r c_SLOCKW = 0 ∧ t.main r c_SREGW = 0 ∧ t.main r c_MAT = 0) ∧
    (t.main r c_ISACT = 1 → t.main r c_DEL + t.main r c_INS + t.main r c_SLOCKW + t.main r c_SREGW + t.main r c_MAT = 1) ∧
    t.main r c_DEL * t.main r c_INS = 0 := by
  obtain ⟨ba, bd, bi, bm, bl, _, br⟩ := class_bools hb r hT
  have hp := partition hp r hT
  refine ⟨fun h0 => ?_, fun h1 => by linarith, ?_⟩
  · rw [h0] at hp
    rcases bd with hd | hd <;> rcases bi with hi | hi <;> rcases bm with hm | hm <;> rcases bl with hl | hl <;> rcases br with hr | hr <;>
      first | (exact ⟨hd, hi, hl, hr, hm⟩) | (exfalso; linarith)
  · rcases ba with ha | ha <;> rcases bd with hd | hd <;> rcases bi with hi | hi <;> rcases bm with hm | hm <;> rcases bl with hl | hl <;> rcases br with hr | hr <;>
      first | (exfalso; linarith) | (rw [hd, hi]; norm_num)

/-- OUT = INS*(1 - SCB - SCB2 - SREL) (ogc441), so INS = 0 gives OUT = 0. -/
theorem out_def (hs : Sat t ogc441) (r : Nat) (hT : r < t.T) :
    t.main r c_OUT = t.main r c_INS * (1 - t.pp r 6 - t.main r c_SCB2 - t.main r c_SRELW) := by
  have := hs.row r hT; simp only [ogc441] at this; linarith
theorem out_zero_of_ins_zero (hs : Sat t ogc441) (r : Nat) (hT : r < t.T) (h : t.main r c_INS = 0) : t.main r c_OUT = 0 := by
  rw [out_def hs r hT, h]; ring

/-- STXSW = DEL*(1 - PREVDEL) (ogc444). -/
theorem stxsw_def (hs : Sat t ogc444) (r : Nat) (hT : r < t.T) :
    t.main r c_STXSW = t.main r c_DEL * (1 - t.main r c_PREVDEL) := by
  have := hs.row r hT; simp only [ogc444] at this; linarith

theorem prevdel_seed (hs : Sat t ogc166) (hT : 0 < t.T) : t.main 0 2960 = 0 := by
  have := hs.row 0 hT; simp only [ogc166, first_zero] at this; linarith
theorem anydel_seed (hs : Sat t ogc167) (hT : 0 < t.T) : t.main 0 2961 = 0 := by
  have := hs.row 0 hT; simp only [ogc167, first_zero] at this; linarith
theorem prevout_seed (hs : Sat t ogc168) (hT : 0 < t.T) : t.main 0 2965 = 0 := by
  have := hs.row 0 hT; simp only [ogc168, first_zero] at this; linarith

/-- At a segment end, PREVDEL, PREVOUT and ANYDEL advance to DEL, OUT and ANYDEL or DEL. -/
theorem prevdel_adv (hs : Sat t ogc408) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 3 = 1) :
    t.main (r + 1) c_PREVDEL = t.main r c_DEL := by
  have := hs.interior r hT; simp only [ogc408, hl] at this; linarith
theorem prevout_adv (hs : Sat t ogc410) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 3 = 1) :
    t.main (r + 1) c_PREVOUT = t.main r c_OUT := by
  have := hs.interior r hT; simp only [ogc410, hl] at this; linarith
theorem anydel_adv (hs : Sat t ogc409) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 3 = 1) :
    t.main (r + 1) c_ANYDEL = t.main r c_ANYDEL + t.main r c_DEL - t.main r c_ANYDEL * t.main r c_DEL := by
  have := hs.interior r hT; simp only [ogc409, hl] at this; linarith

/-- Segment j+1 reads the carries PREVDEL, PREVOUT, ANYDEL from segment j. -/
theorem carries_of_prev_segment (L : Layout segs h t.pp)
    (hs : SatAll t [ogc408, ogc410, ogc409, ogc305, ogc308])
    (j : Nat) (hj : (j + 2) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    t.main ((j + 1) * h) 2960 = t.main (j * h) c_DEL ∧
    t.main ((j + 1) * h) 2965 = t.main ((j + 1) * h - 1) 2959 ∧
    t.main ((j + 1) * h) 2961 = t.main (j * h) c_ANYDEL + t.main (j * h) c_DEL - t.main (j * h) c_ANYDEL * t.main (j * h) c_DEL := by
  have h2 := L.two_le
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hh2 : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  have e : (j + 1) * h - 1 + 1 = (j + 1) * h := by omega
  have hl : t.pp ((j + 1) * h - 1) 3 = 1 := by
    rw [L.smlast]
    have hm : ((j + 1) * h - 1) % h = h - 1 := by
      have : (j + 1) * h - 1 = j * h + (h - 1) := by omega
      rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp [hm]; omega
  have hdel := del_const L (hs ogc305 (by simp)) j (by omega) hT ((j + 1) * h - 1) (by omega) (by omega)
  have hany := anydel_const L (hs ogc308 (by simp)) j (by omega) hT ((j + 1) * h - 1) (by omega) (by omega)
  have hTr : (j + 1) * h - 1 + 1 < t.T := by omega
  refine ⟨?_, ?_, ?_⟩
  · have := prevdel_adv (hs ogc408 (by simp)) _ hTr hl; rw [e] at this; rw [this, hdel]
  · have := prevout_adv (hs ogc410 (by simp)) _ hTr hl; rw [e] at this; exact this
  · have := anydel_adv (hs ogc409 (by simp)) _ hTr hl; rw [e] at this; rw [this, hdel, hany]

theorem continues_iff (hb : SatAll t [ogc435, ogc436, ogc437, ogc463, ogc467, ogc469, ogc471])
    (hp : Sat t ogc0) (ho : Sat t ogc441) (hx : Sat t ogc444) (r : Nat) (hT : r < t.T) :
    Specie.Machines.TxVersion.Continues t r ↔ (t.main r c_DEL = 1 ∧ t.main r c_PREVDEL = 1) ∨ (t.main r c_DEL = 0 ∧ t.main r c_OUT = 1) := by
  obtain ⟨_, bd, bi, _, _, _, _⟩ := class_bools hb r hT
  obtain ⟨_, _, hdi⟩ := one_hot hb hp r hT
  have hx := stxsw_def hx r hT
  unfold Specie.Machines.TxVersion.Continues
  rcases bd with hd | hd
  · rw [hd] at hx ⊢; simp at hx; rw [hx]; constructor
    · intro h; right; exact ⟨rfl, by linarith⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩); · exact absurd h (by norm_num)
      · linarith
  · rw [hd] at hx hdi ⊢; simp at hdi; have ho0 := out_zero_of_ins_zero ho r hT hdi
    rw [ho0, hx]; constructor
    · intro h; left; exact ⟨rfl, by linarith⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩); · linarith
      · exact absurd h (by norm_num)

/-- STXEW is zero on rows that are not segment ends. -/
theorem stxew_only_smlast (hs : SatAll t [ogc315, ogc193]) (r : Nat) (hT : r < t.T) (hnot : t.pp r 3 = 0) :
    t.main r c_STXEW = 0 := by
  by_cases hl : r + 1 < t.T
  · have := (hs ogc315 (by simp)).interior r hl; simp only [ogc315, hnot] at this; linarith
  · have := (hs ogc193 (by simp)).lastRow r (by omega); simp only [ogc193, hnot] at this; linarith

/-- Tx end: STXEW = OUT*(1 - next.OUT) + STXLOCKW*(1 - OUT) at a segment end. -/
theorem stxew_def (hs : Sat t ogc400) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 3 = 1) :
    t.main r c_STXEW = t.main r c_OUT * (1 - t.main (r + 1) c_OUT) + t.main r c_STXLOCKW * (1 - t.main r c_OUT) := by
  have := hs.interior r hT; simp only [ogc400, hl] at this; linarith

theorem active_prefix (hs : Sat t ogc370) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 3 = 1) (h0 : t.main r c_ISACT = 0) :
    t.main (r + 1) c_ISACT = 0 := by
  have := hs.interior r hT; simp only [ogc370, hl, h0] at this; linarith
theorem delete_not_cut (hs : Sat t ogc371) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 3 = 1) (hd : t.main r c_DEL = 1) :
    t.main (r + 1) c_ISACT = 1 := by
  have := hs.interior r hT; simp only [ogc371, hl, hd] at this; linarith
theorem after_last_real_inactive (hs : Sat t ogc412) (r : Nat) (hT : r + 1 < t.T) (hf : t.pp r 8 = 1) :
    t.main (r + 1) c_ISACT = 0 := by
  have := hs.interior r hT; simp only [ogc412, hf] at this; linarith

theorem continues_of_shape (L : Layout segs h t.pp)
    (hb : SatAll t [ogc435, ogc436, ogc437, ogc463, ogc467, ogc469, ogc471])
    (hp : Sat t ogc0) (ho : Sat t ogc441) (hx : Sat t ogc444)
    (hc : SatAll t [ogc408, ogc410, ogc409, ogc305, ogc308])
    (j : Nat) (hj : (j + 2) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hshape : (t.main ((j + 1) * h) 2954 = 1 ∧ t.main (j * h) c_DEL = 1) ∨ (t.main ((j + 1) * h) 2954 = 0 ∧ t.main ((j + 1) * h) 2959 = 1)) :
    Specie.Machines.TxVersion.Continues t ((j + 1) * h) := by
  have hh2 : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  have h2 := L.two_le
  rw [continues_iff hb hp ho hx ((j + 1) * h) (by omega)]
  obtain ⟨hpd, _, _⟩ := carries_of_prev_segment L hc j hj hT
  rcases hshape with ⟨hd1, hd0⟩ | h
  · left; exact ⟨hd1, by rw [hpd]; exact hd0⟩
  · right; exact h

/-- A tx starts at a delete segment whose predecessor is not a delete. -/
theorem tx_start_iff (L : Layout segs h t.pp) (hx : Sat t ogc444)
    (hb : SatAll t [ogc435, ogc436, ogc437, ogc463, ogc467, ogc469, ogc471])
    (hc : SatAll t [ogc408, ogc410, ogc409, ogc305, ogc308])
    (j : Nat) (hj : (j + 2) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    t.main ((j + 1) * h) 2962 = 1 ↔ t.main ((j + 1) * h) 2954 = 1 ∧ t.main (j * h) c_DEL = 0 := by
  have hh2 : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  have h2 := L.two_le
  obtain ⟨hpd, _, _⟩ := carries_of_prev_segment L hc j hj hT
  have hx := stxsw_def hx ((j + 1) * h) (by omega)
  obtain ⟨_, bd, _, _, _, _, _⟩ := class_bools hb ((j + 1) * h) (by omega)
  obtain ⟨_, bd0, _, _, _, _, _⟩ := class_bools hb (j * h) (by nlinarith)
  rw [hx, hpd]
  rcases bd with hd | hd <;> rcases bd0 with hd0 | hd0 <;> simp [hd, hd0]

theorem tx_start_follows_output_or_bridge (hs : Sat t ogc18) (r : Nat) (hT : r < t.T)
    (hstart : t.main r c_STXSW = 1) (hany : t.main r c_ANYDEL = 1) :
    t.main r c_PREVOUT + t.main r c_RELBASE = 1 := by
  have h := hs.row r hT; simp only [ogc18, hstart, hany] at h; linarith

theorem tx_start_after_output_seg (L : Layout segs h t.pp) (hs : Sat t ogc18)
    (hc : SatAll t [ogc408, ogc410, ogc409, ogc305, ogc308])
    (j : Nat) (hj : (j + 2) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hstart : t.main ((j + 1) * h) 2962 = 1) (hany : t.main ((j + 1) * h) 2961 = 1) :
    t.main ((j + 1) * h - 1) 2959 + t.main ((j + 1) * h) c_RELBASE = 1 := by
  have hh2 : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  have h2 := L.two_le
  obtain ⟨_, hpo, _⟩ := carries_of_prev_segment L hc j hj hT
  rw [← hpo]; exact tx_start_follows_output_or_bridge hs _ (by omega) hstart hany

/-- Once a delete segment has occurred, ANYDEL is 1 at every later segment start. -/
theorem anydel_sticky (L : Layout segs h t.pp)
    (hc : SatAll t [ogc408, ogc410, ogc409, ogc305, ogc308])
    (hb : SatAll t [ogc435, ogc436, ogc437, ogc463, ogc467, ogc469, ogc471])
    (hT : segs * h ≤ t.T) (j : Nat) (hj : (j + 2) * h ≤ segs * h)
    (h1 : t.main (j * h) c_ANYDEL = 1 ∨ t.main (j * h) c_DEL = 1) : t.main ((j + 1) * h) 2961 = 1 := by
  have hh2 : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  have h2 := L.two_le
  obtain ⟨_, _, ha⟩ := carries_of_prev_segment L hc j hj hT
  obtain ⟨_, bd, _, _, _, _, _⟩ := class_bools hb (j * h) (by nlinarith)
  rw [ha]
  rcases h1 with h1 | h1
  · rw [h1]; ring
  · rw [h1]; ring

theorem delete_run_not_cut (L : Layout segs h t.pp) (hs : Sat t ogc371) (hd : Sat t ogc305)
    (j : Nat) (hj : (j + 2) * h ≤ segs * h) (hT : segs * h ≤ t.T) (hdel : t.main (j * h) c_DEL = 1) :
    t.main ((j + 1) * h) 2953 = 1 := by
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hh2 : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  have h2 := L.two_le
  have hmod : ∀ m, m < h → (j * h + m) % h = m := by
    intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hl : t.pp (j * h + h - 1) 3 = 1 := by
    rw [L.smlast]; rw [show j * h + h - 1 = j * h + (h - 1) by omega]; simp [hmod (h - 1) (by omega)]; omega
  have hdl := del_const L hd j (by omega) hT (j * h + h - 1) (by omega) (by omega)
  have := delete_not_cut hs (j * h + h - 1) (by omega) hl (by rw [hdl]; exact hdel)
  rwa [show j * h + h - 1 + 1 = (j + 1) * h by omega] at this

/-- Inactivity is a suffix: ISACT(j) = 0 implies ISACT(j+1) = 0. -/
theorem inactive_suffix (L : Layout segs h t.pp) (hs : Sat t ogc370) (hi : Sat t ogc304)
    (j : Nat) (hj : (j + 2) * h ≤ segs * h) (hT : segs * h ≤ t.T) (h0 : t.main (j * h) c_ISACT = 0) :
    t.main ((j + 1) * h) 2953 = 0 := by
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hh2 : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  have h2 := L.two_le
  have hmod : ∀ m, m < h → (j * h + m) % h = m := by
    intro m hm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hl : t.pp (j * h + h - 1) 3 = 1 := by
    rw [L.smlast]; rw [show j * h + h - 1 = j * h + (h - 1) by omega]; simp [hmod (h - 1) (by omega)]; omega
  have hil := isact_const L hi j (by omega) hT (j * h + h - 1) (by omega) (by omega)
  have := active_prefix hs (j * h + h - 1) (by omega) hl (by rw [hil]; exact h0)
  rwa [show j * h + h - 1 + 1 = (j + 1) * h by omega] at this

end Specie.Machines.Grammar
