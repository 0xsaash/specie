import Specie.Machines.StateSeq
import Specie.Machines.TxEconomics
import Specie.Machines.CoinbaseLink
import Specie.Gen.AirColumnSymbols

/-!
Derives the trace windows of the wire transactions from the executed op table. The wire op table
and the trace's op list agree, so every wire op spec is the op word of a real segment. The TXIDX
column (zero on the first row, held within a segment, advanced at a segment end by the next
segment's start flag) places each segment inside the window of the transaction start carrying the
same index. From this, a spend's window with its input and output segments, a lock's window and a
registration's window are derived, and a transaction is shown to have at most one bridge segment.
The message identity and the batch-signature identity are not derived here; they remain separate
link obligations.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.TxWindows

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Layout Specie.Machines.TxParse Specie.Protocol Specie.Machines.LiftCore Specie.Machines.StateSeq

variable {Sig : Type}
variable {t : Trace} {P : Word → Word → Word} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}

theorem succ_mul_h (j : Nat) : (j + 1) * h = j * h + h := Nat.succ_mul j h

theorem b01 {x : Int} (hx : x = 0 ∨ x = 1) : 0 ≤ x ∧ x ≤ 1 := by rcases hx with hx | hx <;> rw [hx] <;> norm_num

theorem row_lt (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) : j * h < t.T := by
  have := succ_mul_h (h := h) j; have := M.layout.two_le; have := hT M; omega

theorem row1_lt (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) : j * h + 1 < t.T := by
  have := succ_mul_h (h := h) j; have := M.layout.two_le; have := hT M; omega

theorem segs_pos (M : ModPremises t segs h E P) {j : Nat} (hj : (j + 1) * h ≤ segs * h) : 0 < segs := by
  have := M.layout.two_le
  rcases Nat.eq_zero_or_pos segs with hz | hz
  · exfalso; rw [hz] at hj; simp at hj; omega
  · exact hz

theorem seg_le (M : ModPremises t segs h E P) {j : Nat} (hj : (j + 1) * h ≤ segs * h) : j + 1 ≤ segs :=
  Nat.le_of_mul_le_mul_right hj (by have := M.layout.two_le; omega)

theorem seg_bound (M : ModPremises t segs h E P) {j : Nat} (hj : j + 1 ≤ segs) : (j + 1) * h ≤ segs * h :=
  Nat.mul_le_mul_right h hj


/-- TXIDX is constant on a segment. -/
theorem txidx_hold (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_TXIDX = t.main (j * h) c_TXIDX :=
  Specie.Machines.Grammar.const_on_segment 4373 Specie.Extracted.Grouping.ogc26 (fun _ _ _ _ _ _ _ _ => rfl) (Gr _ (by simp [Specie.Machines.TxToState.txidxGates])) M.layout j hj (hT M)

/-- The next segment's TXIDX is this segment's plus the next segment's start flag. -/
theorem txidx_step (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (j : Nat) (hj : (j + 2) * h ≤ segs * h) :
    t.main ((j + 1) * h) 4373 = t.main (j * h) c_TXIDX + t.main ((j + 1) * h) 2962 := by
  have L := M.layout; have hT := hT M; have hpad := M.hpad; have h2 := L.two_le
  have hhs := succ_mul_h (h := h) j
  have hhs2 : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  have hlast : t.pp (j * h + h - 1) 3 = 1 := by
    rw [L.smlast]; rw [if_pos]; constructor
    · omega
    · rw [show j * h + h - 1 = j * h + (h - 1) by omega, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hadv := (Gr Specie.Extracted.Grouping.ogc29 (by simp [Specie.Machines.TxToState.txidxGates])).interior (j * h + h - 1) (by omega)
  simp only [Specie.Extracted.Grouping.ogc29, hlast] at hadv
  have e1 : j * h + h - 1 + 1 = (j + 1) * h := by omega
  rw [e1] at hadv
  have hheld := txidx_hold M Gr j (by omega) (j * h + h - 1) (by omega) (by omega)
  linarith

theorem del_bool (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T) : t.main r c_DEL = 0 ∨ t.main r c_DEL = 1 :=
  (Specie.Machines.Grammar.class_bools (parseSat M).bools r hr).2.1

/-- PREVDEL at a segment start is the previous segment's DEL. -/
theorem prevdel_seg (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j) :
    t.main (j * h) c_PREVDEL = t.main ((j - 1) * h) 2954 := by
  have := (Specie.Machines.Grammar.carries_of_prev_segment M.layout (parseSat M).carries (j - 1)
    (by rw [show j - 1 + 2 = j + 1 by omega]; exact hj) (hT M)).1
  rw [show j - 1 + 1 = j by omega] at this; exact this

theorem stxsw_seg (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    t.main (j * h) c_STXSW = t.main (j * h) c_DEL * (1 - t.main (j * h) c_PREVDEL) :=
  Specie.Machines.Grammar.stxsw_def (parseSat M).stxsw_def (j * h) (row_lt M j hj)

theorem stxsw_bool (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    t.main (j * h) c_STXSW = 0 ∨ t.main (j * h) c_STXSW = 1 := by
  rw [stxsw_seg M j hj]
  rcases del_bool M (j * h) (row_lt M j hj) with h0 | h1
  · left; rw [h0]; ring
  · rcases Nat.eq_zero_or_pos j with hz | hz
    · exfalso; subst hz
      have := (seg0_neither M.layout (parseSat M) (pinSat M) (hT M) (segs_pos M hj)).1
      simp only [Nat.zero_mul] at h1; linarith
    · rw [prevdel_seg M j hj hz]
      rcases del_bool M ((j - 1) * h) (row_lt M (j - 1) (seg_bound M (by have := seg_le M hj; omega))) with h0' | h1'
      · right; rw [h1, h0']; ring
      · left; rw [h1, h1']; ring

/-- A transaction start is a delete segment whose predecessor segment is not a delete. -/
theorem start_iff (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j) :
    t.main (j * h) c_STXSW = 1 ↔ t.main (j * h) c_DEL = 1 ∧ t.main ((j - 1) * h) 2954 = 0 := by
  rw [stxsw_seg M j hj, prevdel_seg M j hj hj1]
  rcases del_bool M (j * h) (row_lt M j hj) with hd | hd <;>
    rcases del_bool M ((j - 1) * h) (row_lt M (j - 1) (seg_bound M (by have := seg_le M hj; omega))) with hd' | hd' <;>
    simp [hd, hd']

theorem txidx_mono (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) :
    ∀ d j, (j + d + 1) * h ≤ segs * h → t.main (j * h) c_TXIDX ≤ t.main ((j + d) * h) 4373 := by
  intro d
  induction d with
  | zero => intro j _; simp
  | succ d ih =>
    intro j hj
    have hj' : (j + d + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hj
    have hs := txidx_step M Gr (j + d) (by rw [show j + d + 2 = j + (d + 1) + 1 by omega]; exact hj)
    rw [show j + (d + 1) = j + d + 1 by omega]
    rcases stxsw_bool M (j + d + 1) (by rw [show j + d + 1 + 1 = j + (d + 1) + 1 by omega]; exact hj) with h0 | h1 <;>
      linarith [ih j hj']

/-- TXIDX strictly increases across a transaction start. -/
theorem txidx_start_lt (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (j j' : Nat) (hjj : j < j') (hj' : (j' + 1) * h ≤ segs * h) (hs : t.main (j' * h) c_STXSW = 1) :
    t.main (j * h) c_TXIDX + 1 ≤ t.main (j' * h) c_TXIDX := by
  have hstep := txidx_step M Gr (j' - 1) (by rw [show j' - 1 + 2 = j' + 1 by omega]; exact hj')
  rw [show j' - 1 + 1 = j' by omega] at hstep
  have hm := txidx_mono M Gr (j' - 1 - j) j
    (by rw [show j + (j' - 1 - j) + 1 = j' by omega]; exact le_trans (Nat.mul_le_mul_right h (by omega)) hj')
  rw [show j + (j' - 1 - j) = j' - 1 by omega] at hm
  rw [hs] at hstep; linarith

/-- With no start in `(j0, j]`, segment `j` carries the TXIDX of start `j0`. -/
theorem txidx_const_of_no_start (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (j0 j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj0 : j0 ≤ j)
    (hwin : ∀ j', j0 < j' → j' ≤ j → t.main (j' * h) c_STXSW = 0) : t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX := by
  have := Specie.Machines.TxToState.txidx_const_gen M Gr j0 j hj hj0 hwin
  rw [← this]
  exact (txidx_hold M Gr j hj (j * h + 1) (by omega) (by have := succ_mul_h (h := h) j; have := M.layout.two_le; omega)).symm

/-- A segment carrying start `j0`'s TXIDX lies at or after `j0`, with no start in between. -/
theorem seg_in_window (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (j0 j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj0 : (j0 + 1) * h ≤ segs * h)
    (hs : t.main (j0 * h) c_STXSW = 1) (hx : t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX) :
    j0 ≤ j ∧ ∀ j', j0 < j' → j' ≤ j → t.main (j' * h) c_STXSW = 0 := by
  have hle : j0 ≤ j := by
    by_contra hlt; push_neg at hlt
    have := txidx_start_lt M Gr j j0 hlt hj0 hs; linarith
  refine ⟨hle, fun j' h1 h2 => ?_⟩
  have hj'h : (j' + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hj
  rcases stxsw_bool M j' hj'h with h0 | h1'
  · exact h0
  · exfalso
    have a := txidx_start_lt M Gr j0 j' h1 hj'h h1'
    have b := txidx_mono M Gr (j - j') j' (by rw [show j' + (j - j') + 1 = j + 1 by omega]; exact hj)
    rw [show j' + (j - j') = j by omega] at b
    linarith


/-- The row after the last real segment is inactive and has no class. -/
theorem pad_row_classes (M : ModPremises t segs h E P) :
    t.main (segs * h) c_DEL = 0 ∧ t.main (segs * h) c_OUT = 0 ∧ t.main (segs * h) c_SLOCKW = 0 ∧ t.main (segs * h) c_SREGW = 0 := by
  have hpad := M.hpad
  have ha := Specie.Machines.DerivedRanges.isact_tail (canon M) M.layout M.deriv M.hpos 0 (by omega)
  rw [Nat.add_zero] at ha
  obtain ⟨hz, _, _⟩ := Specie.Machines.Grammar.one_hot (parseSat M).bools (parseSat M).partition (segs * h) hpad
  obtain ⟨hd, hi, hl, hg, _⟩ := hz ha
  exact ⟨hd, Specie.Machines.Grammar.out_zero_of_ins_zero (parseSat M).out_def (segs * h) hpad hi, hl, hg⟩

theorem del_zero_of_out (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T) (ho : t.main r c_OUT = 1) : t.main r c_DEL = 0 := by
  obtain ⟨_, _, hprod⟩ := Specie.Machines.Grammar.one_hot (parseSat M).bools (parseSat M).partition r hr
  obtain ⟨_, _, bi, _⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools r hr
  rcases bi with h0 | h1
  · exfalso; rw [Specie.Machines.Grammar.out_zero_of_ins_zero (parseSat M).out_def r hr h0] at ho; norm_num at ho
  · rw [h1, mul_one] at hprod; exact hprod

theorem out_zero_of_del (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T) (hd : t.main r c_DEL = 1) : t.main r c_OUT = 0 := by
  obtain ⟨_, _, hprod⟩ := Specie.Machines.Grammar.one_hot (parseSat M).bools (parseSat M).partition r hr
  rw [hd, one_mul] at hprod
  exact Specie.Machines.Grammar.out_zero_of_ins_zero (parseSat M).out_def r hr hprod

/-- OUT is boolean on every segment start beyond the two coinbase segments. -/
theorem out_bool (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj2 : 2 ≤ j) :
    t.main (j * h) c_OUT = 0 ∨ t.main (j * h) c_OUT = 1 := by
  have hr := row_lt M j hj
  have h2 := M.layout.two_le
  have hjh : 2 * h ≤ j * h := Nat.mul_le_mul_right h hj2
  have hd := Specie.Machines.Grammar.out_def (parseSat M).out_def (j * h) hr
  have hp6 : t.pp (j * h) 6 = 0 := by rw [M.layout.scb]; rw [if_neg]; omega
  have hs2 : t.main (j * h) c_SCB2 = 0 := Specie.Machines.CoinbaseLink.scb2_off M (j * h) hr (by intro ⟨_, hh, _⟩; omega)
  obtain ⟨_, _, bi, _, _, br, _⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h) hr
  rw [hd, hp6, hs2]
  rcases bi with hi | hi <;> rcases br with hr' | hr' <;> rw [hi, hr'] <;> norm_num

/-- A bridge segment (lock or registration) is neither a delete nor an output. -/
theorem class_of_bridge (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T)
    (hb : t.main r c_SLOCKW = 1 ∨ t.main r c_SREGW = 1) : t.main r c_DEL = 0 ∧ t.main r c_OUT = 0 := by
  have hp := Specie.Machines.Grammar.partition (parseSat M).partition r hr
  obtain ⟨ba, bd, bi, bm, bl, _, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools r hr
  have hd : t.main r c_DEL = 0 := by
    rcases hb with x | x <;> linarith [b01 ba, b01 bd, b01 bi, b01 bm, b01 bl, b01 bg]
  have hi : t.main r c_INS = 0 := by
    rcases hb with x | x <;> linarith [b01 ba, b01 bd, b01 bi, b01 bm, b01 bl, b01 bg]
  exact ⟨hd, Specie.Machines.Grammar.out_zero_of_ins_zero (parseSat M).out_def r hr hi⟩

/-- TXIDX does not advance into a bridge segment; it names the transaction it follows. -/
theorem txidx_bridge_next (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hb : t.main ((j + 1) * h) 4374 = 1 ∨ t.main ((j + 1) * h) 4376 = 1) :
    t.main ((j + 1) * h) 4373 = t.main (j * h + 1) c_TXIDX := by
  have L := M.layout
  have h2 := L.two_le
  have hpad := M.hpad
  have hhs := succ_mul_h (h := h) j
  have hr1 : (j + 1) * h < t.T := by omega
  have hdel0 : t.main ((j + 1) * h) 2954 = 0 := (class_of_bridge M ((j + 1) * h) hr1 hb).1
  have hstart : t.main ((j + 1) * h) 2962 = 0 := by
    have hst := Specie.Machines.Grammar.stxsw_def (parseSat M).stxsw_def ((j + 1) * h) hr1
    rw [hdel0] at hst; simpa using hst
  have hlast : t.pp (j * h + h - 1) 3 = 1 := by
    rw [L.smlast]
    rw [if_pos]
    refine ⟨by omega, ?_⟩
    rw [show j * h + h - 1 = j * h + (h - 1) by omega, Nat.mul_comm, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
  have hadv := (Gr Specie.Extracted.Grouping.ogc29 (by simp [Specie.Machines.TxToState.txidxGates])).interior (j * h + h - 1) (by omega)
  simp only [Specie.Extracted.Grouping.ogc29, hlast] at hadv
  rw [show j * h + h - 1 + 1 = (j + 1) * h by omega, hstart] at hadv
  have hhold1 := txidx_hold M Gr j hj (j * h + h - 1) (by omega) (by omega)
  have hhold2 := txidx_hold M Gr j hj (j * h + 1) (by omega) (by omega)
  linarith [hadv, hhold1, hhold2]

/-- Two transaction starts with the same TXIDX are the same segment. -/
theorem start_unique (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (j0 j0' : Nat) (hj0 : (j0 + 1) * h ≤ segs * h) (hj0' : (j0' + 1) * h ≤ segs * h)
    (hs : t.main (j0 * h) c_STXSW = 1) (hs' : t.main (j0' * h) c_STXSW = 1)
    (heq : t.main (j0 * h) c_TXIDX = t.main (j0' * h) c_TXIDX) : j0 = j0' := by
  rcases Nat.lt_trichotomy j0 j0' with hlt | he | hgt
  · have := txidx_start_lt M Gr j0 j0' hlt hj0' hs'; omega
  · exact he
  · have := txidx_start_lt M Gr j0' j0 hgt hj0 hs; omega

/-- Two windows over the same start have the same end. -/
theorem window_end_unique (M : ModPremises t segs h E P) {j0 jd je jd' je' : Nat}
    (hjd : j0 ≤ jd) (hje : jd ≤ je) (hjd' : j0 ≤ jd') (hje' : jd' ≤ je')
    (hdel : ∀ i, j0 ≤ i → i ≤ jd → t.main (i * h) c_DEL = 1)
    (hout : ∀ i, jd < i → i ≤ je → t.main (i * h) c_DEL = 0 ∧ t.main (i * h) c_OUT = 1)
    (hnout : t.main ((je + 1) * h) 2959 = 0)
    (hend : jd < je ∨ t.main ((je + 1) * h) 2954 = 0)
    (hdel' : ∀ i, j0 ≤ i → i ≤ jd' → t.main (i * h) c_DEL = 1)
    (hout' : ∀ i, jd' < i → i ≤ je' → t.main (i * h) c_DEL = 0 ∧ t.main (i * h) c_OUT = 1)
    (hnout' : t.main ((je' + 1) * h) 2959 = 0)
    (hend' : jd' < je' ∨ t.main ((je' + 1) * h) 2954 = 0) :
    je = je' := by
  rcases Nat.lt_trichotomy je je' with hlt | he | hgt
  · exfalso
    rcases Nat.lt_or_ge jd' (je + 1) with hlt' | hge'
    · have := hout' (je + 1) hlt' (by omega); omega
    · have h1 := hdel' (je + 1) (by omega) (by omega)
      rcases hend with hgt' | hnd
      · have h2 := hout je hgt' le_rfl
        have h3 := hdel' je (by omega) (by omega)
        omega
      · omega
  · exact he
  · exfalso
    rcases Nat.lt_or_ge jd (je' + 1) with hlt' | hge'
    · have := hout (je' + 1) hlt' (by omega); omega
    · have h1 := hdel (je' + 1) (by omega) (by omega)
      rcases hend' with hgt' | hnd
      · have h2 := hout' je' hgt' le_rfl
        have h3 := hdel je' (by omega) (by omega)
        omega
      · omega

/-- A transaction has at most one bridge segment. -/
theorem bridge_seg_unique (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    {j0 jd js j0' jd' js' : Nat} (B : SlfOwn.BShape t h j0 jd js) (B' : SlfOwn.BShape t h j0' jd' js')
    (hjs : (js + 1) * h ≤ segs * h) (hjs' : (js' + 1) * h ≤ segs * h)
    (hst : t.main (j0 * h) c_STXSW = 1) (hst' : t.main (j0' * h) c_STXSW = 1)
    (heq : t.main (j0 * h) c_TXIDX = t.main (j0' * h) c_TXIDX) : js = js' := by
  have L := M.layout
  have h2 := L.two_le
  have hpad := M.hpad
  have hhs := succ_mul_h (h := h) js
  have hhs' := succ_mul_h (h := h) js'
  have hs1 := B.j0_pos; have hs2 := B.j0_le; have hs3 := B.jd_lt
  have hp1 := B'.j0_pos; have hp2 := B'.j0_le; have hp3 := B'.jd_lt
  have hj0 : (j0 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hjs
  have hj0' : (j0' + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hjs'
  have he0 : j0 = j0' := start_unique M Gr j0 j0' hj0 hj0' hst hst' heq
  rcases Nat.lt_trichotomy js js' with hlt | he | hgt
  · exfalso
    obtain ⟨hd0, ho0⟩ := class_of_bridge M (js * h) (by omega) B.bridge
    rcases Nat.lt_or_ge jd' js with hgt' | hle
    · have := B'.out js hgt' hlt; omega
    · have := B'.del js (by omega) (by omega); omega
  · exact he
  · exfalso
    obtain ⟨hd0, ho0⟩ := class_of_bridge M (js' * h) (by omega) B'.bridge
    rcases Nat.lt_or_ge jd js' with hgt' | hle
    · have := B.out js' hgt' hgt; omega
    · have := B.del js' (by omega) (by omega); omega

/-- A transaction has at most one lock segment. -/
theorem lock_seg_unique (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    {j0 jd js j0' jd' js' : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (Sh' : Specie.Machines.TxParse.Shape t h j0' jd' js')
    (hjs : (js + 1) * h ≤ segs * h) (hjs' : (js' + 1) * h ≤ segs * h)
    (heq : t.main (j0 * h) c_TXIDX = t.main (j0' * h) c_TXIDX) : js = js' :=
  bridge_seg_unique M Gr (SlfOwn.shapeToB Sh) (SlfOwn.shapeToB Sh') hjs hjs'
    (Specie.Machines.TxParse.tx_start M.layout (parseSat M) Sh hjs (hT M)).1
    (Specie.Machines.TxParse.tx_start M.layout (parseSat M) Sh' hjs' (hT M)).1 heq

/-- A transaction has at most one registration segment. -/
theorem register_seg_unique (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    {j0 jd js j0' jd' js' : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (Sh' : V3.ShapeV3 t h j0' jd' js')
    (hjs : (js + 1) * h ≤ segs * h) (hjs' : (js' + 1) * h ≤ segs * h)
    (heq : t.main (j0 * h) c_TXIDX = t.main (j0' * h) c_TXIDX) : js = js' :=
  bridge_seg_unique M Gr (V3.toB Sh) (V3.toB Sh') hjs hjs'
    (V3.v3_tx_start M.layout (parseSat M) Sh hjs (hT M)).1
    (V3.v3_tx_start M.layout (parseSat M) Sh' hjs' (hT M)).1 heq

/-- From a delete segment the deletes continue to a segment whose successor is not a delete. -/
theorem del_run_fwd (M : ModPremises t segs h E P) : ∀ n j0, segs ≤ j0 + n → (j0 + 1) * h ≤ segs * h → t.main (j0 * h) c_DEL = 1 →
    ∃ jd, j0 ≤ jd ∧ (jd + 1) * h ≤ segs * h ∧ (∀ i, j0 ≤ i → i ≤ jd → t.main (i * h) c_DEL = 1) ∧ t.main ((jd + 1) * h) 2954 = 0 := by
  intro n
  induction n with
  | zero => intro j0 hn hj _; exfalso; have := seg_le M hj; omega
  | succ n ih =>
    intro j0 hn hj hd
    by_cases hnext : j0 + 1 = segs
    · refine ⟨j0, le_rfl, hj, fun i h1 h2 => ?_, ?_⟩
      · rw [show i = j0 by omega]; exact hd
      · rw [hnext]; exact (pad_row_classes M).1
    · have hj' : (j0 + 1 + 1) * h ≤ segs * h := seg_bound M (by have := seg_le M hj; omega)
      rcases del_bool M ((j0 + 1) * h) (row_lt M (j0 + 1) hj') with h0 | h1
      · refine ⟨j0, le_rfl, hj, fun i h1 h2 => ?_, h0⟩
        rw [show i = j0 by omega]; exact hd
      · obtain ⟨jd, a, b, c, d⟩ := ih (j0 + 1) (by omega) hj' h1
        refine ⟨jd, by omega, b, fun i h1 h2 => ?_, d⟩
        rcases Nat.lt_or_ge i (j0 + 1) with hlt | hge
        · rw [show i = j0 by omega]; exact hd
        · exact c i hge h2

/-- After the delete run the outputs continue to a segment whose successor is not an output. -/
theorem out_run_fwd (M : ModPremises t segs h E P) : ∀ n jd, segs ≤ jd + n → 1 ≤ jd → (jd + 1) * h ≤ segs * h →
    ∃ je, jd ≤ je ∧ (je + 1) * h ≤ segs * h ∧ (∀ i, jd < i → i ≤ je → t.main (i * h) c_DEL = 0 ∧ t.main (i * h) c_OUT = 1)
      ∧ t.main ((je + 1) * h) 2959 = 0 := by
  intro n
  induction n with
  | zero => intro jd hn _ hj; exfalso; have := seg_le M hj; omega
  | succ n ih =>
    intro jd hn hjd1 hj
    by_cases hnext : jd + 1 = segs
    · refine ⟨jd, le_rfl, hj, fun i h1 h2 => by omega, ?_⟩
      rw [hnext]; exact (pad_row_classes M).2.1
    · have hj' : (jd + 1 + 1) * h ≤ segs * h := seg_bound M (by have := seg_le M hj; omega)
      rcases out_bool M (jd + 1) hj' (by omega) with ho0 | ho1
      · exact ⟨jd, le_rfl, hj, fun i h1 h2 => by omega, ho0⟩
      · obtain ⟨je, a, b, c, d⟩ := ih (jd + 1) (by omega) (by omega) hj'
        refine ⟨je, by omega, b, fun i h1 h2 => ?_, d⟩
        rcases Nat.lt_or_ge i (jd + 1 + 1) with hlt | hge
        · rw [show i = jd + 1 by omega]; exact ⟨del_zero_of_out M _ (row_lt M (jd + 1) hj') ho1, ho1⟩
        · exact c i (by omega) h2

/-- A delete segment closes a delete run from some transaction start, with no later start. -/
theorem start_of_del (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hd : t.main (j * h) c_DEL = 1) :
    ∃ j0, 1 ≤ j0 ∧ j0 ≤ j ∧ (∀ i, j0 ≤ i → i ≤ j → t.main (i * h) c_DEL = 1) ∧ t.main ((j0 - 1) * h) 2954 = 0
      ∧ t.main (j0 * h) c_STXSW = 1 ∧ (∀ j', j0 < j' → j' ≤ j → t.main (j' * h) c_STXSW = 0) := by
  obtain ⟨j0, a, b, c, d⟩ := del_run M.layout (parseSat M) (pinSat M) (hT M) j hj hd
  have hj0 : (j0 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hj
  refine ⟨j0, a, b, c, d, (start_iff M j0 hj0 a).2 ⟨c j0 le_rfl b, d⟩, fun j' h1 h2 => ?_⟩
  have hj' : (j' + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hj
  rcases stxsw_bool M j' hj' with h0 | h1'
  · exact h0
  · exfalso
    have e1 := ((start_iff M j' hj' (by omega)).1 h1').2
    have e2 := c (j' - 1) (by omega) (by omega)
    linarith

/-- A DEL or OUT segment carrying a window's TXIDX lies inside that window. -/
theorem seg_placed (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    (j0 jd je j : Nat) (hje : (je + 1) * h ≤ segs * h) (hj : (j + 1) * h ≤ segs * h)
    (hj0 : 1 ≤ j0) (hjd : j0 ≤ jd) (hjde : jd ≤ je)
    (hdel : ∀ i, j0 ≤ i → i ≤ jd → t.main (i * h) c_DEL = 1) (hdel1 : t.main ((jd + 1) * h) 2954 = 0)
    (hout : ∀ i, jd < i → i ≤ je → t.main (i * h) c_DEL = 0 ∧ t.main (i * h) c_OUT = 1) (hout1 : t.main ((je + 1) * h) 2959 = 0)
    (hprev : t.main ((j0 - 1) * h) 2954 = 0)
    (hx : t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX) :
    (t.main (j * h) c_DEL = 1 → j0 ≤ j ∧ j ≤ jd) ∧ (t.main (j * h) c_OUT = 1 → jd < j ∧ j ≤ je) := by
  have hj0h : (j0 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hje
  have hs : t.main (j0 * h) c_STXSW = 1 := (start_iff M j0 hj0h hj0).2 ⟨hdel j0 le_rfl hjd, hprev⟩
  obtain ⟨hle, hno⟩ := seg_in_window M Gr j0 j hj hj0h hs hx
  have hrow := row_lt M j hj
  have key : t.main (j * h) c_DEL + t.main (j * h) c_OUT = 1 →
      ∃ jd', j0 ≤ jd' ∧ jd' ≤ j ∧ (∀ i, j0 ≤ i → i ≤ jd' → t.main (i * h) c_DEL = 1)
        ∧ (∀ i, jd' < i → i ≤ j → t.main (i * h) c_DEL = 0 ∧ t.main (i * h) c_OUT = 1) := by
    intro hw
    obtain ⟨j0'', jd', a, b, c, d, e, f⟩ := walk M.layout (parseSat M) (pinSat M) (hT M) j hj hw
    have hs'' : t.main (j0'' * h) c_STXSW = 1 :=
      (start_iff M j0'' (le_trans (Nat.mul_le_mul_right h (by omega)) hj) a).2 ⟨d j0'' le_rfl b, f⟩
    have hle'' : j0'' ≤ j0 := by
      by_contra hlt; push_neg at hlt
      have := hno j0'' hlt (le_trans b c); rw [this] at hs''; norm_num at hs''
    have heq : j0'' = j0 := by
      by_contra hne
      have hlt : j0'' < j0 := lt_of_le_of_ne hle'' hne
      have hj0d : j0 ≤ jd' := by
        by_contra hgt; push_neg at hgt
        have e1 := (e j0 hgt hle).1; have e2 := hdel j0 le_rfl hjd; linarith
      have e1 := d (j0 - 1) (by omega) (by omega); linarith
    exact ⟨jd', by omega, c, fun i h1 h2 => d i (by omega) h2, e⟩
  constructor
  · intro hd
    have ho := out_zero_of_del M (j * h) hrow hd
    obtain ⟨jd', h1, h2, h3, h4⟩ := key (by rw [hd, ho]; norm_num)
    refine ⟨hle, ?_⟩
    have hjjd' : j ≤ jd' := by
      by_contra hgt; push_neg at hgt; have := (h4 j hgt le_rfl).1; linarith
    by_contra hgt; push_neg at hgt
    have := h3 (jd + 1) (by omega) (by omega); linarith
  · intro ho
    have hd := del_zero_of_out M (j * h) hrow ho
    obtain ⟨jd', h1, h2, h3, h4⟩ := key (by rw [hd, ho]; norm_num)
    have hjd'le : jd' ≤ jd := by
      by_contra hgt; push_neg at hgt; have := h3 (jd + 1) (by omega) (by omega); linarith
    have hjlt : jd' < j := by
      by_contra hh'; push_neg at hh'
      have hjj : j = jd' := by omega
      have := h3 j (by omega) (by omega); linarith
    have hjdle : jd ≤ jd' := by
      by_contra hgt; push_neg at hgt
      have e1 := (h4 (jd' + 1) (by omega) (by omega)).1; have e2 := hdel (jd' + 1) (by omega) (by omega); linarith
    constructor
    · by_contra hle'; push_neg at hle'
      have := hdel j hle hle'; linarith
    · by_contra hgt; push_neg at hgt
      have := (h4 (je + 1) (by omega) (by omega)).2; linarith


theorem mem_opSegs (t : Trace) (h : Nat) : ∀ n j, j < n → Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 → j ∈ opSegs t h n := by
  intro n
  induction n with
  | zero => intro j hj _; omega
  | succ n ih =>
    intro j hj hg
    simp only [opSegs, List.mem_append]
    rcases Nat.lt_or_ge j n with hlt | hge
    · left; exact ih j hlt hg
    · right; have : j = n := by omega
      subst this; rw [if_neg hg]; simp

/-- Every wire op spec is the op word of a real op segment. -/
theorem spec_segment (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (sp : Specie.Protocol.ExecLink.OpSpec) (hsp : sp ∈ Specie.Protocol.ExecLink.opSpecs H b) :
    ∃ j, (j + 1) * h ≤ segs * h ∧ Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0
      ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp ∧ word t (j * h + 1) 1018 = sp.right := by
  obtain ⟨hlen, hpt⟩ := Specie.Protocol.ExecLink.op_components H hP b hlink hncl
  have hrows : Specie.Protocol.ExecLink.opRows t (t.T - 1) = (opSegs t h segs).map (fun j => j * h + 1) := by
    rw [opRows_real M, opRows_eq_opSegs M segs le_rfl]
  obtain ⟨i, h2, hi⟩ := List.mem_iff_getElem.mp hsp
  have h1' : i < (Specie.Protocol.ExecLink.opRows t (t.T - 1)).length := by rw [hlen]; exact h2
  obtain ⟨hword, hright⟩ := hpt i h1' h2
  have h1 : i < (opSegs t h segs).length := by rw [hrows, List.length_map] at h1'; exact h1'
  have hrow : (Specie.Protocol.ExecLink.opRows t (t.T - 1))[i] = (opSegs t h segs)[i] * h + 1 := by simp only [hrows, List.getElem_map]
  rw [hrow, hi] at hword; rw [hrow, hi] at hright
  obtain ⟨hjlt, hg⟩ := opSegs_mem t h segs _ (List.getElem_mem h1)
  exact ⟨(opSegs t h segs)[i], Nat.mul_le_mul_right h hjlt, hg, hword, hright⟩

/-- Every real op segment is the op word of a wire op spec. -/
theorem segment_spec (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) :
    ∃ sp ∈ Specie.Protocol.ExecLink.opSpecs H b, Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp ∧ word t (j * h + 1) 1018 = sp.right := by
  obtain ⟨hlen, hpt⟩ := Specie.Protocol.ExecLink.op_components H hP b hlink hncl
  have hrows : Specie.Protocol.ExecLink.opRows t (t.T - 1) = (opSegs t h segs).map (fun j => j * h + 1) := by
    rw [opRows_real M, opRows_eq_opSegs M segs le_rfl]
  have hjlt : j < segs := by have := seg_le M hj; omega
  obtain ⟨i, hi, hji⟩ := List.mem_iff_getElem.mp (mem_opSegs t h segs j hjlt hg)
  have h1' : i < (Specie.Protocol.ExecLink.opRows t (t.T - 1)).length := by rw [hrows, List.length_map]; exact hi
  have h2 : i < (Specie.Protocol.ExecLink.opSpecs H b).length := by rw [← hlen]; exact h1'
  obtain ⟨hword, hright⟩ := hpt i h1' h2
  have hrow : (Specie.Protocol.ExecLink.opRows t (t.T - 1))[i] = j * h + 1 := by simp only [hrows, List.getElem_map, hji]
  rw [hrow] at hword hright
  exact ⟨_, List.getElem_mem h2, hword, hright⟩

/-- An op segment's class is its spec's op code, and its TXIDX is the spec's tx index. -/
theorem seg_class_of_spec (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) :
    t.main (j * h + 1) c_TXIDX = sp.txi
    ∧ (sp.op = 0 → t.main (j * h) c_DEL = 1)
    ∧ (sp.op = 1 → t.main (j * h) c_OUT = 1)
    ∧ (sp.op = 3 → t.main (j * h) c_SLOCKW = 1)
    ∧ (sp.op = 5 → t.main (j * h) c_SREGW = 1)
    ∧ (t.main (j * h) c_SLOCKW = 1 → sp.op = 3)
    ∧ (t.main (j * h) c_SREGW = 1 → sp.op = 5) := by
  have L := M.layout; have hT := hT M; have hhs := succ_mul_h (h := h) j; have h2 := L.two_le
  have hr1 : j * h + 1 < t.T := row1_lt M j hj
  obtain ⟨ha, hp6, hs2, hj1⟩ := op_seg_class M j hj hg
  obtain ⟨hopt, _, _⟩ := opWord_limbs t (j * h + 1) sp hword
  have htxi : t.main (j * h + 1) c_TXIDX = sp.txi := by
    have := congrFun hword ⟨1, by omega⟩; simpa [Specie.Machines.OpDigest.opWord, Specie.Protocol.ExecLink.specWord, w] using this
  obtain ⟨_, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h + 1) hr1
  have hsum := (Specie.Machines.Grammar.one_hot (parseSat M).bools (parseSat M).partition (j * h + 1) hr1).2.1 ha
  have hrel := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (j * h + 1) hr1).2
  simp only [Specie.Machines.OpDigest.opType, hp6, hs2] at hopt
  have hdec := optype_lemma _ _ _ _ _ _ bi bm bl brel bg bd hsum hrel (sp.op : Int) (by rw [← hopt]; ring)
  have hdelc := Specie.Machines.Grammar.del_const L ((parseSat M).carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hj hT (j * h + 1) (by omega) (by omega)
  have houtc := out_const L (parseSat M) (pinSat M) j hj hT (j * h + 1) (by omega) (by omega)
  have hlkc := Specie.Machines.Grammar.lock_const L (parseSat M).hold_lock j hj hT (j * h + 1) (by omega) (by omega)
  have hrgc := Specie.Machines.Grammar.reg_const L (parseSat M).hold_reg j hj hT (j * h + 1) (by omega) (by omega)
  have hod := Specie.Machines.Grammar.out_def (parseSat M).out_def (j * h + 1) hr1
  rw [hp6, hs2] at hod
  refine ⟨htxi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have h0' : (sp.op : Int) = 0 := by exact_mod_cast h0
    rw [← hdelc]
    rcases hdec with ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
      | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
    all_goals first | (exfalso; linarith) | linarith
  · intro h1; have h1' : (sp.op : Int) = 1 := by exact_mod_cast h1
    rw [← houtc, hod]
    rcases hdec with ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
      | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
    all_goals first | (exfalso; linarith) | (rw [a1, a2]; norm_num)
  · intro h3; have h3' : (sp.op : Int) = 3 := by exact_mod_cast h3
    rw [← hlkc]
    rcases hdec with ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
      | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
    all_goals first | (exfalso; linarith) | linarith
  · intro h5; have h5' : (sp.op : Int) = 5 := by exact_mod_cast h5
    rw [← hrgc]
    rcases hdec with ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
      | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
    all_goals first | (exfalso; linarith) | linarith
  · intro hl; have hl1 : t.main (j * h + 1) c_SLOCKW = 1 := by rw [hlkc]; exact hl
    rcases hdec with ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
      | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
    all_goals first | exact_mod_cast o | (exfalso; linarith)
  · intro hgr; have hg1 : t.main (j * h + 1) c_SREGW = 1 := by rw [hrgc]; exact hgr
    rcases hdec with ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
      | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
    all_goals first | exact_mod_cast o | (exfalso; linarith)

/-- A bridge segment is an op segment. -/
theorem opGate_of_bridge (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hj1 : 1 ≤ j)
    (hb : t.main (j * h) c_SLOCKW = 1 ∨ t.main (j * h) c_SREGW = 1) : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 := by
  have L := M.layout; have hT := hT M; have hhs := succ_mul_h (h := h) j; have h2 := L.two_le
  have hr1 : j * h + 1 < t.T := row1_lt M j hj
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by
    rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have hs32 : t.pp (j * h + 1) 32 = 0 := by
    rw [L.scbc1]; rw [if_neg]; intro ⟨h1, _⟩
    have : 1 * h ≤ j * h := Nat.mul_le_mul_right h hj1; omega
  have hbr : t.main (j * h + 1) c_SLOCKW = 1 ∨ t.main (j * h + 1) c_SREGW = 1 := by
    rcases hb with hl | hg
    · left; rw [Specie.Machines.Grammar.lock_const L (parseSat M).hold_lock j hj hT (j * h + 1) (by omega) (by omega)]; exact hl
    · right; rw [Specie.Machines.Grammar.reg_const L (parseSat M).hold_reg j hj hT (j * h + 1) (by omega) (by omega)]; exact hg
  obtain ⟨ba, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h + 1) hr1
  have hpart := Specie.Machines.Grammar.partition (parseSat M).partition (j * h + 1) hr1
  have hact : t.main (j * h + 1) c_ISACT = 1 := by
    rcases ba with h0 | h1
    · exfalso; rw [h0] at hpart
      rcases hbr with x | x <;> linarith [b01 bd, b01 bi, b01 bm, b01 bl, b01 bg]
    · exact h1
  have hs2 : t.main (j * h + 1) c_SCB2 = 0 := by
    have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc473
      (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (j * h + 1) hr1
    simp only [Specie.Extracted.OpStructure.ogc473] at hg
    have hb2 := Specie.Machines.LemmasCore.bool_of (by have := (pinSat M).scb2_bool.row (j * h + 1) hr1; simp only [Specie.Extracted.OpStructure.ogc476] at this; linear_combination this)
    rcases hb2 with z | o
    · exact z
    · exfalso; rw [o] at hg
      rcases hbr with x | x <;> linarith [b01 brel, b01 bm, b01 bd, b01 bl, b01 bg]
  have h4824 : t.main (j * h + 1) c_SCB2C1 = 0 := by
    have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477
      (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (j * h + 1) hr1
    simp only [Specie.Extracted.OpStructure.ogc477, hsc1, hs2] at hg; linarith
  simp only [Specie.Machines.OpDigest.opGate, hsc1, hs32, h4824, hact]; norm_num


theorem tx_index_lt {b : Body Sig} {k : Nat} {tx : Tx Sig} (htx : b.txs[k]? = some tx) : k < b.txs.length :=
  (List.getElem?_eq_some_iff.mp htx).1

theorem input_spec_mem (H : Prim) (b : Body Sig) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (inp : Input Sig) (hinp : inp ∈ tx.inputs) :
    (⟨0, k + 1, inp.slot, commit H inp.coin, commit H inp.coin, 0⟩ : Specie.Protocol.ExecLink.OpSpec) ∈ Specie.Protocol.ExecLink.opSpecs H b := by
  simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append, List.mem_flatMap, List.mem_range]
  left; right
  refine ⟨k, tx_index_lt htx, ?_⟩
  rw [htx]; simp only [Specie.Protocol.ExecLink.txSpecs, List.mem_append, List.mem_map]
  left; left; exact ⟨inp, hinp, rfl⟩

theorem output_spec_mem (H : Prim) (b : Body Sig) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (o : Output) (ho : o ∈ tx.outputs) :
    (⟨1, k + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : Specie.Protocol.ExecLink.OpSpec) ∈ Specie.Protocol.ExecLink.opSpecs H b := by
  simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append, List.mem_flatMap, List.mem_range]
  left; right
  refine ⟨k, tx_index_lt htx, ?_⟩
  rw [htx]; simp only [Specie.Protocol.ExecLink.txSpecs, List.mem_append, List.mem_map]
  left; right; exact ⟨o, ho, rfl⟩

theorem lock_spec_mem (H : Prim) (b : Body Sig) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc) :
    (⟨3, k + 1, 0, H.P (amountWord a) mc, ZERO, 0⟩ : Specie.Protocol.ExecLink.OpSpec) ∈ Specie.Protocol.ExecLink.opSpecs H b := by
  simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append, List.mem_flatMap, List.mem_range]
  left; right
  refine ⟨k, tx_index_lt htx, ?_⟩
  rw [htx]; simp only [Specie.Protocol.ExecLink.txSpecs, List.mem_append, List.mem_map]
  right; rw [hk]; simp

theorem register_spec_mem (H : Prim) (b : Body Sig) (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx)
    (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p) :
    (⟨5, k + 1, 0, H.P cid cid, ZERO, 0⟩ : Specie.Protocol.ExecLink.OpSpec) ∈ Specie.Protocol.ExecLink.opSpecs H b := by
  simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append, List.mem_flatMap, List.mem_range]
  left; right
  refine ⟨k, tx_index_lt htx, ?_⟩
  rw [htx]; simp only [Specie.Protocol.ExecLink.txSpecs, List.mem_append, List.mem_map]
  right; rw [hk]; simp

/-- The TXIDX at a spec's segment start is the spec's transaction index. -/
theorem txidx_seg_of_spec (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) :
    t.main (j * h) c_TXIDX = sp.txi := by
  rw [← txidx_hold M Gr j hj (j * h + 1) (by omega) (by have := succ_mul_h (h := h) j; have := M.layout.two_le; omega)]
  exact (seg_class_of_spec M j hj hg sp hword).1

theorem segs_pos_of_M (M : ModPremises t segs h E P) : 0 < segs := by
  have := M.hpos
  rcases Nat.eq_zero_or_pos segs with hz | hz
  · exfalso; rw [hz] at this; simp at this
  · exact hz

theorem opW_limbs {a b c d : Int} {sp : Specie.Protocol.ExecLink.OpSpec} (hw : Specie.Machines.TxToState.opW a b c d = Specie.Protocol.ExecLink.specWord sp) :
    c = ((sp.slot % 65536 : Nat) : Int) ∧ d = ((sp.slot / 65536 : Nat) : Int) := by
  constructor
  · have := congrFun hw ⟨2, by omega⟩; simpa [Specie.Machines.TxToState.opW, Specie.Protocol.ExecLink.specWord, w] using this
  · have := congrFun hw ⟨3, by omega⟩; simpa [Specie.Machines.TxToState.opW, Specie.Protocol.ExecLink.specWord, w] using this

/-- No transaction start lies in `(j0, js]` of a lock shape. -/
theorem no_start_lock (M : ModPremises t segs h E P) {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    ∀ j', j0 < j' → j' ≤ js → t.main (j' * h) c_STXSW = 0 := by
  have L := M.layout; have hT := hT M; have h2h := L.two_le
  intro j' h1 h2
  have hsc0 : t.pp (j' * h) 0 = 1 := by
    rw [L.sc0]; rw [if_pos ⟨by have := succ_mul_h (h := h) j'; have := Nat.mul_le_mul_right h (show j' + 1 ≤ js + 1 by omega); rw [Nat.succ_mul j' h] at this; omega, Nat.mul_mod_left _ _⟩]
  have hq := (no_start_in_window L (parseSat M) Sh hjs hT (j' * h)
    (by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ j' by omega); rw [Nat.succ_mul j0 h] at this; omega)
    (by have := Nat.mul_le_mul_right h (show j' + 1 ≤ js + 1 by omega); rw [Nat.succ_mul j' h] at this; omega)).1
  rw [hsc0, mul_one] at hq; exact hq

/-- No transaction start lies in `(j0, js]` of a registration shape. -/
theorem no_start_register (M : ModPremises t segs h E P) {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    ∀ j', j0 < j' → j' ≤ js → t.main (j' * h) c_STXSW = 0 := by
  have L := M.layout; have hT := hT M; have h2h := L.two_le
  intro j' h1 h2
  have hsc0 : t.pp (j' * h) 0 = 1 := by
    rw [L.sc0]; rw [if_pos ⟨by have := succ_mul_h (h := h) j'; have := Nat.mul_le_mul_right h (show j' + 1 ≤ js + 1 by omega); rw [Nat.succ_mul j' h] at this; omega, Nat.mul_mod_left _ _⟩]
  have hq := (V3.v3_no_start_in_window L (parseSat M) Sh hjs hT (j' * h)
    (by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ j' by omega); rw [Nat.succ_mul j0 h] at this; omega)
    (by have := Nat.mul_le_mul_right h (show j' + 1 ≤ js + 1 by omega); rw [Nat.succ_mul j' h] at this; omega)).1
  rw [hsc0, mul_one] at hq; exact hq


/-- A spend with an input and an output has a trace window containing its input and output segments. -/
theorem spend_window (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (hk : tx.kind = .spend)
    (hin : tx.inputs ≠ []) (hout : tx.outputs ≠ []) :
    ∃ j0 jd je, V1.ShapeV1 t h j0 jd je ∧ (je + 1) * h ≤ segs * h ∧ t.main (j0 * h) c_TXIDX = k + 1
      ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
          ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord ⟨0, k + 1, inp.slot, commit H inp.coin, commit H inp.coin, 0⟩
          ∧ word t (j * h + 1) 1018 = commit H inp.coin)
      ∧ (∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j ≤ je
          ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord ⟨1, k + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩
          ∧ word t (j * h + 1) 1018 = commit H o.coin) := by
  have h2 := M.layout.two_le
  obtain ⟨inp0, hinp0⟩ := List.exists_mem_of_ne_nil tx.inputs hin
  obtain ⟨ja, hja, hga, hwa, _⟩ := spec_segment M H hP b hlink hncl _ (input_spec_mem H b k tx htx inp0 hinp0)
  have hda := (seg_class_of_spec M ja hja hga _ hwa).2.1 rfl
  have hxa : t.main (ja * h) c_TXIDX = k + 1 := by
    have := txidx_seg_of_spec M Gr ja hja hga _ hwa; rw [this]; push_cast; ring
  obtain ⟨j0, hj0, hj0a, hdels, hprev, hs0, hno⟩ := start_of_del M ja hja hda
  have hj0h : (j0 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hja
  obtain ⟨jd, hjd, hjdh, hdel, hdel1⟩ := del_run_fwd M segs j0 (by omega) hj0h (hdels j0 le_rfl hj0a)
  obtain ⟨je, hje, hjeh, hout', hout1⟩ := out_run_fwd M segs jd (by omega) (by omega) hjdh
  have hx0 : t.main (j0 * h) c_TXIDX = k + 1 := by
    rw [← txidx_const_of_no_start M Gr j0 ja hja hj0a hno]; exact hxa
  have hinputs : ∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
      ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord ⟨0, k + 1, inp.slot, commit H inp.coin, commit H inp.coin, 0⟩
      ∧ word t (j * h + 1) 1018 = commit H inp.coin := by
    intro inp hinp
    obtain ⟨j, hj, hg, hw, hr⟩ := spec_segment M H hP b hlink hncl _ (input_spec_mem H b k tx htx inp hinp)
    have hd := (seg_class_of_spec M j hj hg _ hw).2.1 rfl
    have hx : t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX := by
      rw [hx0, txidx_seg_of_spec M Gr j hj hg _ hw]; push_cast; ring
    obtain ⟨h1, h2'⟩ := (seg_placed M Gr j0 jd je j hjeh hj hj0 hjd hje hdel hdel1 hout' hout1 hprev hx).1 hd
    exact ⟨j, h1, h2', hw, hr⟩
  have houtputs : ∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j ≤ je
      ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord ⟨1, k + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩
      ∧ word t (j * h + 1) 1018 = commit H o.coin := by
    intro o ho
    obtain ⟨j, hj, hg, hw, hr⟩ := spec_segment M H hP b hlink hncl _ (output_spec_mem H b k tx htx o ho)
    have hd := (seg_class_of_spec M j hj hg _ hw).2.2.1 rfl
    have hx : t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX := by
      rw [hx0, txidx_seg_of_spec M Gr j hj hg _ hw]; push_cast; ring
    obtain ⟨h1, h2'⟩ := (seg_placed M Gr j0 jd je j hjeh hj hj0 hjd hje hdel hdel1 hout' hout1 hprev hx).2 hd
    exact ⟨j, h1, h2', hw, hr⟩
  obtain ⟨o0, ho0⟩ := List.exists_mem_of_ne_nil tx.outputs hout
  obtain ⟨jo, hjo1, hjo2, _, _⟩ := houtputs o0 ho0
  have hnb : t.main ((je + 1) * h) 4374 = 0 ∧ t.main ((je + 1) * h) 4376 = 0 := by
    by_cases hlast : je + 1 = segs
    · rw [hlast]; exact ⟨(pad_row_classes M).2.2.1, (pad_row_classes M).2.2.2⟩
    · have hje2 : (je + 1 + 1) * h ≤ segs * h := seg_bound M (by have := seg_le M hjeh; omega)
      have hrow := row_lt M (je + 1) hje2
      have bridge_contra : (t.main ((je + 1) * h) 4374 = 1 ∨ t.main ((je + 1) * h) 4376 = 1) → False := by
        intro hb
        have hg := opGate_of_bridge M (je + 1) hje2 (by omega) hb
        obtain ⟨sp, hsp, hw, _⟩ := segment_spec M H hP b hlink hncl (je + 1) hje2 hg
        obtain ⟨_, _, _, _, _, hl3, hg5⟩ := seg_class_of_spec M (je + 1) hje2 hg sp hw
        have hd0 := (class_of_bridge M ((je + 1) * h) hrow hb).1
        have hx1 : t.main ((je + 1) * h) 4373 = t.main (j0 * h) c_TXIDX := by
          apply txidx_const_of_no_start M Gr j0 (je + 1) hje2 (by omega)
          intro j' h1 h2
          rcases Nat.lt_or_ge j' (je + 1) with hlt | hge
          · have hj'h : (j' + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hjeh
            rcases stxsw_bool M j' hj'h with z | o
            · exact z
            · exfalso
              obtain ⟨d1, d2⟩ := (start_iff M j' hj'h (by omega)).1 o
              rcases Nat.lt_or_ge j' (jd + 1) with hlt' | hge'
              · have := hdel (j' - 1) (by omega) (by omega); linarith
              · have := (hout' j' (by omega) (by omega)).1; linarith
          · have hjj : j' = je + 1 := by omega
            rw [hjj, stxsw_seg M (je + 1) hje2, hd0]; ring
        have hk1 : sp.txi = k + 1 := by
          have := txidx_seg_of_spec M Gr (je + 1) hje2 hg sp hw
          rw [hx1, hx0] at this; exact_mod_cast this.symm
        rcases hb with x | x
        · obtain ⟨k', tx', htx', a, cid, mc, hkind, hsp'⟩ := Specie.Protocol.ExecLink.spec_of_op3 H b sp hsp (hl3 x)
          have hkk : k' + 1 = k + 1 := by rw [hsp'] at hk1; exact hk1
          have hk' : k' = k := by omega
          subst hk'; rw [htx] at htx'; injection htx' with htt; subst htt
          rw [hk] at hkind; cases hkind
        · obtain ⟨k', tx', htx', cid, p', hkind, hsp'⟩ := Specie.Protocol.ExecLink.spec_of_op5 H b sp hsp (hg5 x)
          have hkk : k' + 1 = k + 1 := by rw [hsp'] at hk1; exact hk1
          have hk' : k' = k := by omega
          subst hk'; rw [htx] at htx'; injection htx' with htt; subst htt
          rw [hk] at hkind; cases hkind
      obtain ⟨_, _, _, _, bl, _, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools ((je + 1) * h) hrow
      exact ⟨bl.resolve_right (fun x => bridge_contra (Or.inl x)), bg.resolve_right (fun x => bridge_contra (Or.inr x))⟩
  exact ⟨j0, jd, je, ⟨hj0, hjd, by omega, hdel, hout', hprev, hout1, hnb⟩, hjeh, hx0, hinputs, houtputs⟩

/-- A lock transaction's window: its start carries the tx index and holds its inputs and outputs. -/
theorem lock_window (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (a : Int) (cid : MintOpening) (mc : Word) (hk : tx.kind = .lock a cid mc) :
    ∃ js, (js + 1) * h ≤ segs * h ∧ 1 ≤ js ∧ t.main (js * h) c_SLOCKW = 1
      ∧ ∀ j0 jd, Specie.Machines.TxParse.Shape t h j0 jd js →
          t.main (j0 * h) c_TXIDX = k + 1
          ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
              ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord ⟨0, k + 1, inp.slot, commit H inp.coin, commit H inp.coin, 0⟩
              ∧ word t (j * h + 1) 1018 = commit H inp.coin)
          ∧ (∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j < js
              ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord ⟨1, k + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩
              ∧ word t (j * h + 1) 1018 = commit H o.coin) := by
  have L := M.layout; have hT := hT M; have h2 := L.two_le
  obtain ⟨js, hjs, hg, hw, _⟩ := spec_segment M H hP b hlink hncl _ (lock_spec_mem H b k tx htx a cid mc hk)
  have hl := (seg_class_of_spec M js hjs hg _ hw).2.2.2.1 rfl
  have hj1 : 1 ≤ js := (op_seg_class M js hjs hg).2.2.2
  have hxs : t.main (js * h) c_TXIDX = k + 1 := by
    have := txidx_seg_of_spec M Gr js hjs hg _ hw; rw [this]; push_cast; ring
  refine ⟨js, hjs, hj1, hl, fun j0 jd Sh => ?_⟩
  have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
  have hrows := row_lt M js hjs
  obtain ⟨hdjs, hojs⟩ := class_of_bridge M (js * h) hrows (Or.inl hl)
  have hdel1 : t.main ((jd + 1) * h) 2954 = 0 := by
    rcases Nat.lt_or_ge (jd + 1) js with hlt | hge
    · exact (Sh.out (jd + 1) (by omega) hlt).1
    · rw [show jd + 1 = js by omega]; exact hdjs
  have hjs1 : (js - 1 + 1) * h ≤ segs * h := by rw [show js - 1 + 1 = js by omega]; exact le_trans (Nat.mul_le_mul_right h (by omega)) hjs
  have hout' : ∀ i, jd < i → i ≤ js - 1 → t.main (i * h) c_DEL = 0 ∧ t.main (i * h) c_OUT = 1 := fun i h1 h2 => Sh.out i h1 (by omega)
  have hout1 : t.main ((js - 1 + 1) * h) 2959 = 0 := by rw [show js - 1 + 1 = js by omega]; exact hojs
  have hno := no_start_lock M Sh hjs
  have hx0 : t.main (j0 * h) c_TXIDX = k + 1 := by
    rw [← txidx_const_of_no_start M Gr j0 js hjs (by omega) hno]; exact hxs
  refine ⟨hx0, fun inp hinp => ?_, fun o ho => ?_⟩
  · obtain ⟨j, hj, hg', hw', hr'⟩ := spec_segment M H hP b hlink hncl _ (input_spec_mem H b k tx htx inp hinp)
    have hd := (seg_class_of_spec M j hj hg' _ hw').2.1 rfl
    have hx : t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX := by
      rw [hx0, txidx_seg_of_spec M Gr j hj hg' _ hw']; push_cast; ring
    obtain ⟨h1, h2'⟩ := (seg_placed M Gr j0 jd (js - 1) j hjs1 hj hs1 hs2 (by omega) Sh.del hdel1 hout' hout1 Sh.prev_not_del hx).1 hd
    exact ⟨j, h1, h2', hw', hr'⟩
  · obtain ⟨j, hj, hg', hw', hr'⟩ := spec_segment M H hP b hlink hncl _ (output_spec_mem H b k tx htx o ho)
    have hd := (seg_class_of_spec M j hj hg' _ hw').2.2.1 rfl
    have hx : t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX := by
      rw [hx0, txidx_seg_of_spec M Gr j hj hg' _ hw']; push_cast; ring
    obtain ⟨h1, h2'⟩ := (seg_placed M Gr j0 jd (js - 1) j hjs1 hj hs1 hs2 (by omega) Sh.del hdel1 hout' hout1 Sh.prev_not_del hx).2 hd
    exact ⟨j, h1, by omega, hw', hr'⟩

/-- A registration transaction's window, mirroring `lock_window`. -/
theorem register_window (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (cid : Word) (p : RegParams) (hk : tx.kind = .register cid p) :
    ∃ js, (js + 1) * h ≤ segs * h ∧ 1 ≤ js ∧ t.main (js * h) c_SREGW = 1
      ∧ ∀ j0 jd, V3.ShapeV3 t h j0 jd js →
          t.main (j0 * h) c_TXIDX = k + 1
          ∧ (∀ inp ∈ tx.inputs, ∃ j, j0 ≤ j ∧ j ≤ jd
              ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord ⟨0, k + 1, inp.slot, commit H inp.coin, commit H inp.coin, 0⟩
              ∧ word t (j * h + 1) 1018 = commit H inp.coin)
          ∧ (∀ o ∈ tx.outputs, ∃ j, jd < j ∧ j < js
              ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord ⟨1, k + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩
              ∧ word t (j * h + 1) 1018 = commit H o.coin) := by
  have L := M.layout; have hT := hT M; have h2 := L.two_le
  obtain ⟨js, hjs, hg, hw, _⟩ := spec_segment M H hP b hlink hncl _ (register_spec_mem H b k tx htx cid p hk)
  have hl := (seg_class_of_spec M js hjs hg _ hw).2.2.2.2.1 rfl
  have hj1 : 1 ≤ js := (op_seg_class M js hjs hg).2.2.2
  have hxs : t.main (js * h) c_TXIDX = k + 1 := by
    have := txidx_seg_of_spec M Gr js hjs hg _ hw; rw [this]; push_cast; ring
  refine ⟨js, hjs, hj1, hl, fun j0 jd Sh => ?_⟩
  have hs1 := Sh.j0_pos; have hs2 := Sh.j0_le; have hs3 := Sh.jd_lt
  have hrows := row_lt M js hjs
  obtain ⟨hdjs, hojs⟩ := class_of_bridge M (js * h) hrows (Or.inr hl)
  have hdel1 : t.main ((jd + 1) * h) 2954 = 0 := by
    rcases Nat.lt_or_ge (jd + 1) js with hlt | hge
    · exact (Sh.out (jd + 1) (by omega) hlt).1
    · rw [show jd + 1 = js by omega]; exact hdjs
  have hjs1 : (js - 1 + 1) * h ≤ segs * h := by rw [show js - 1 + 1 = js by omega]; exact le_trans (Nat.mul_le_mul_right h (by omega)) hjs
  have hout' : ∀ i, jd < i → i ≤ js - 1 → t.main (i * h) c_DEL = 0 ∧ t.main (i * h) c_OUT = 1 := fun i h1 h2 => Sh.out i h1 (by omega)
  have hout1 : t.main ((js - 1 + 1) * h) 2959 = 0 := by rw [show js - 1 + 1 = js by omega]; exact hojs
  have hno := no_start_register M Sh hjs
  have hx0 : t.main (j0 * h) c_TXIDX = k + 1 := by
    rw [← txidx_const_of_no_start M Gr j0 js hjs (by omega) hno]; exact hxs
  refine ⟨hx0, fun inp hinp => ?_, fun o ho => ?_⟩
  · obtain ⟨j, hj, hg', hw', hr'⟩ := spec_segment M H hP b hlink hncl _ (input_spec_mem H b k tx htx inp hinp)
    have hd := (seg_class_of_spec M j hj hg' _ hw').2.1 rfl
    have hx : t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX := by
      rw [hx0, txidx_seg_of_spec M Gr j hj hg' _ hw']; push_cast; ring
    obtain ⟨h1, h2'⟩ := (seg_placed M Gr j0 jd (js - 1) j hjs1 hj hs1 hs2 (by omega) Sh.del hdel1 hout' hout1 Sh.prev_not_del hx).1 hd
    exact ⟨j, h1, h2', hw', hr'⟩
  · obtain ⟨j, hj, hg', hw', hr'⟩ := spec_segment M H hP b hlink hncl _ (output_spec_mem H b k tx htx o ho)
    have hd := (seg_class_of_spec M j hj hg' _ hw').2.2.1 rfl
    have hx : t.main (j * h) c_TXIDX = t.main (j0 * h) c_TXIDX := by
      rw [hx0, txidx_seg_of_spec M Gr j hj hg' _ hw']; push_cast; ring
    obtain ⟨h1, h2'⟩ := (seg_placed M Gr j0 jd (js - 1) j hjs1 hj hs1 hs2 (by omega) Sh.del hdel1 hout' hout1 Sh.prev_not_del hx).2 hd
    exact ⟨j, h1, by omega, hw', hr'⟩

/-- A lock shape is determined by its lock segment. -/
theorem shape_unique {j0 jd j0' jd' js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (Sh' : Specie.Machines.TxParse.Shape t h j0' jd' js) :
    j0 = j0' ∧ jd = jd' := by
  have a1 := Sh.j0_pos; have a2 := Sh.j0_le; have a3 := Sh.jd_lt
  have b1 := Sh'.j0_pos; have b2 := Sh'.j0_le; have b3 := Sh'.jd_lt
  have key : ∀ {x0 xd y0 yd : Nat}, Specie.Machines.TxParse.Shape t h x0 xd js → Specie.Machines.TxParse.Shape t h y0 yd js → y0 < x0 → False := by
    intro x0 xd y0 yd X Y hlt
    have hx0 : t.main (x0 * h) c_DEL = 1 := X.del x0 le_rfl X.j0_le
    have hle : x0 ≤ yd := by
      by_contra hgt; push_neg at hgt
      have := (Y.out x0 hgt (lt_of_le_of_lt X.j0_le X.jd_lt)).1; linarith
    have := Y.del (x0 - 1) (by omega) (by omega)
    have := X.prev_not_del; linarith
  have e0 : j0 = j0' := by
    rcases Nat.lt_trichotomy j0 j0' with hlt | heq | hgt
    · exact absurd hlt (fun hlt => key Sh' Sh hlt)
    · exact heq
    · exact absurd hgt (fun hgt => key Sh Sh' hgt)
  subst e0
  have ed : jd = jd' := by
    rcases Nat.lt_trichotomy jd jd' with hlt | heq | hgt
    · exfalso; have h1 := Sh'.del (jd + 1) (by omega) (by omega); have h2 := (Sh.out (jd + 1) (by omega) (by omega)).1; linarith
    · exact heq
    · exfalso; have h1 := Sh.del (jd' + 1) (by omega) (by omega); have h2 := (Sh'.out (jd' + 1) (by omega) (by omega)).1; linarith
  exact ⟨rfl, ed⟩

/-- A registration shape is determined by its registration segment. -/
theorem shape_unique_v3 {j0 jd j0' jd' js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (Sh' : V3.ShapeV3 t h j0' jd' js) :
    j0 = j0' ∧ jd = jd' := by
  have a1 := Sh.j0_pos; have a2 := Sh.j0_le; have a3 := Sh.jd_lt
  have b1 := Sh'.j0_pos; have b2 := Sh'.j0_le; have b3 := Sh'.jd_lt
  have key : ∀ {x0 xd y0 yd : Nat}, V3.ShapeV3 t h x0 xd js → V3.ShapeV3 t h y0 yd js → y0 < x0 → False := by
    intro x0 xd y0 yd X Y hlt
    have hx0 : t.main (x0 * h) c_DEL = 1 := X.del x0 le_rfl X.j0_le
    have hle : x0 ≤ yd := by
      by_contra hgt; push_neg at hgt
      have := (Y.out x0 hgt (lt_of_le_of_lt X.j0_le X.jd_lt)).1; linarith
    have := Y.del (x0 - 1) (by omega) (by omega)
    have := X.prev_not_del; linarith
  have e0 : j0 = j0' := by
    rcases Nat.lt_trichotomy j0 j0' with hlt | heq | hgt
    · exact absurd hlt (fun hlt => key Sh' Sh hlt)
    · exact heq
    · exact absurd hgt (fun hgt => key Sh Sh' hgt)
  subst e0
  have ed : jd = jd' := by
    rcases Nat.lt_trichotomy jd jd' with hlt | heq | hgt
    · exfalso; have h1 := Sh'.del (jd + 1) (by omega) (by omega); have h2 := (Sh.out (jd + 1) (by omega) (by omega)).1; linarith
    · exact heq
    · exfalso; have h1 := Sh.del (jd' + 1) (by omega) (by omega); have h2 := (Sh'.out (jd' + 1) (by omega) (by omega)).1; linarith
  exact ⟨rfl, ed⟩

end Specie.Machines.TxWindows
