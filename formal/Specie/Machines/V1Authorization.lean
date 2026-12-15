import Specie.Gen.AirColumns
import Specie.Machines.BridgeWordPositions
import Specie.Machines.StateRail
import Specie.Gen.ExtractedChangeWord
import Specie.Gen.ExtractedW0Mux
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Authorization of a v1 (plain spend) transaction DEL+ OUT+.

The interpretation theorem for a v1 tx, composed from the same machine-extracted regions as the
lock chain plus the last-output lane activation (SLASTOUT) and the CPERM ties. Given a v1 shape
on segments j0..je (deletes j0..jd, outputs jd+1..je, j0-1 not a delete, je+1 neither an output
nor a bridge segment, and a row after the tx) it yields: (i) the signed message is tx_message of
the digest held into the last output's lane; (ii) that digest is the reset-seeded fold of the
tx's fold words; (iii) the tx is v1 on every row (SLKTX = SRGTX = 0); (iv) the fold words are
exactly the commit-row-1 words of the tx's segments; (v) a delete's or non-last output's word is
its commitment, and the last output's word is its change word.
Gate names are pinned by expression identity, not by position: positional names shift whenever
a constraint is added earlier in the AIR.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.V1

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Layout Specie.Machines.TxParse Specie.Machines.LockAuth Specie.Extracted.OpStructure

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- A v1 tx on segments j0..je: deletes, then at least one output, preceded by a non-delete. -/
structure ShapeV1 (t : Trace) (h j0 jd je : Nat) : Prop where
  j0_pos : 1 ≤ j0
  j0_le : j0 ≤ jd
  jd_lt : jd < je
  del : ∀ j, j0 ≤ j → j ≤ jd → t.main (j * h) c_DEL = 1
  out : ∀ j, jd < j → j ≤ je → t.main (j * h) c_DEL = 0 ∧ t.main (j * h) c_OUT = 1
  prev_not_del : t.main ((j0 - 1) * h) 2954 = 0
  next_not_out : t.main ((je + 1) * h) 2959 = 0
  next_not_bridge : t.main ((je + 1) * h) 4374 = 0 ∧ t.main ((je + 1) * h) 4376 = 0

/-- The v1-specific gates beyond the parse, pin and host gate sets. -/
structure V1Sat (t : Trace) : Prop where
  srgtx_hold      : Sat t Specie.Extracted.TxVersion.ogc54
  srgtx_broadcast : Sat t Specie.Extracted.TxVersion.ogc73
  end_lock_pin    : Sat t Specie.Extracted.TxVersion.ogc68
  end_reg_pin     : Sat t Specie.Extracted.TxVersion.ogc69
  stxe_def        : Sat t Specie.Extracted.TxVersion.ogc75
  lock_converse   : Sat t Specie.Extracted.TxVersion.ogc70
  reg_converse    : Sat t Specie.Extracted.TxVersion.ogc71
  marker          : Sat t Specie.Extracted.TxVersion.ogc102
  hasnext_hold    : Sat t Specie.Extracted.SlastOut.ogc40
  hasnext_pin     : Sat t Specie.Extracted.SlastOut.ogc44
  slastout_def    : Sat t Specie.Extracted.SlastOut.ogc52
  tie_nonlast     : SatAll t [Specie.Extracted.SlastOut.ogc1, Specie.Extracted.SlastOut.ogc2, Specie.Extracted.SlastOut.ogc3,
    Specie.Extracted.SlastOut.ogc4, Specie.Extracted.SlastOut.ogc5, Specie.Extracted.SlastOut.ogc6, Specie.Extracted.SlastOut.ogc7,
    Specie.Extracted.SlastOut.ogc8, Specie.Extracted.SlastOut.ogc9, Specie.Extracted.SlastOut.ogc10, Specie.Extracted.SlastOut.ogc11,
    Specie.Extracted.SlastOut.ogc12]
  tie_last        : SatAll t [Specie.Extracted.SlastOut.ogc13, Specie.Extracted.SlastOut.ogc14, Specie.Extracted.SlastOut.ogc15,
    Specie.Extracted.SlastOut.ogc16, Specie.Extracted.SlastOut.ogc17, Specie.Extracted.SlastOut.ogc18, Specie.Extracted.SlastOut.ogc19,
    Specie.Extracted.SlastOut.ogc20, Specie.Extracted.SlastOut.ogc21, Specie.Extracted.SlastOut.ogc22, Specie.Extracted.SlastOut.ogc23,
    Specie.Extracted.SlastOut.ogc24]

theorem V1Sat.bridgeVersion (V : V1Sat t) : SatAll t [Specie.Extracted.TxVersion.ogc54,
    Specie.Extracted.TxVersion.ogc69, Specie.Extracted.TxVersion.ogc71, Specie.Extracted.TxVersion.ogc75] := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact V.srgtx_hold
  · exact V.end_reg_pin
  · exact V.reg_converse
  · exact V.stxe_def

theorem smlast_of (L : Layout segs h t.pp) (j : Nat) (hj : (j + 1) * h ≤ segs * h) : t.pp ((j + 1) * h - 1) 3 = 1 := by
  have h2 := L.two_le
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  rw [L.smlast]
  have hm : ((j + 1) * h - 1) % h = h - 1 := by
    rw [show (j + 1) * h - 1 = j * h + (h - 1) by omega, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [if_pos ⟨by omega, hm⟩]

theorem sc1_of (L : Layout segs h t.pp) (j : Nat) (hj : (j + 1) * h ≤ segs * h) : t.pp (j * h + 1) 1 = 1 := by
  have h2 := L.two_le
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  rw [L.sc1]; have : (j * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [if_pos ⟨by omega, this⟩]

theorem v1_no_start_in_window (L : Layout segs h t.pp) (S : ParseSat t)
    {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ q, j0 * h + 1 < q → q < (je + 1) * h → t.main q c_STXSW * t.pp q 0 = 0 ∧ t.main q c_SDIGRST = 0 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  intro q hq1 hq2
  have hpos : 0 < h := by omega
  set j := q / h with hj
  set m := q % h with hm
  have hqjm : q = j * h + m := by rw [hj, hm, Nat.mul_comm]; exact (Nat.div_add_mod q h).symm
  have hmh : m < h := Nat.mod_lt _ hpos
  have hj0 : j0 ≤ j := by have := (Nat.le_div_iff_mul_le hpos).mpr (show j0 * h ≤ q by omega); rw [← hj] at this; exact this
  have hje' : j ≤ je := by have := (Nat.div_lt_iff_lt_mul hpos).mpr hq2; rw [← hj] at this; omega
  have hjh : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  have hhj : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hqT : q < t.T := by omega
  have hsc0 : t.pp q 0 = if m = 0 then 1 else 0 := by rw [L.sc0]; simp only [← hm]; by_cases hm0 : m = 0 <;> simp [hm0]; omega
  have hsc1 : t.pp q 1 = if m = 1 then 1 else 0 := by rw [L.sc1]; simp only [← hm]; by_cases hm1 : m = 1 <;> simp [hm1]; omega
  have hrst := sdigrst_def S.sdigrst q hqT
  by_cases hjj0 : j = j0
  · have hm2 : 2 ≤ m := by subst hjj0; omega
    rw [if_neg (by omega)] at hsc0; rw [if_neg (by omega)] at hsc1
    constructor
    · rw [hsc0]; ring
    · rw [hrst, hsc1]; ring
  · have hst := stxsw_const L S.stxsw_def (S.carries ogc305 (by simp)) S.hold_prevdel j hjh hT q (by omega) (by rw [Nat.succ_mul]; omega)
    have hstx0 : t.main (j * h) c_STXSW = 0 := by
      rw [Specie.Machines.Grammar.stxsw_def S.stxsw_def (j * h) (by omega)]
      by_cases hjd : j ≤ jd
      · have hj1 : j0 ≤ j - 1 := by omega
        obtain ⟨hpd, _, _⟩ := Specie.Machines.Grammar.carries_of_prev_segment L S.carries (j - 1) (by rw [show j - 1 + 2 = j + 1 by omega]; exact hjh) hT
        rw [show j - 1 + 1 = j by omega] at hpd
        rw [hpd, Sh.del (j - 1) hj1 (by omega)]; ring
      · rw [(Sh.out j (by omega) hje').1]; ring
    rw [hrst, hst, hstx0]; constructor <;> ring

theorem v1_tx_start (L : Layout segs h t.pp) (S : ParseSat t) {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je)
    (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    t.main (j0 * h) c_STXSW = 1 ∧ t.pp (j0 * h) 0 = 1 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hh0 : (j0 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ je + 1)) hje
  have hh1 : (j0 - 1 + 2) * h ≤ segs * h := by rw [show j0 - 1 + 2 = j0 + 1 by omega]; exact hh0
  have hj0 := Specie.Machines.Grammar.tx_start_iff L S.stxsw_def S.bools S.carries (j0 - 1) hh1 hT
  rw [show j0 - 1 + 1 = j0 by omega] at hj0
  refine ⟨hj0.mpr ⟨Sh.del j0 le_rfl Sh.j0_le, Sh.prev_not_del⟩, ?_⟩
  rw [L.sc0]; simp [Nat.mul_mod_left]; have hh : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega

theorem v1_reset_row (L : Layout segs h t.pp) (S : ParseSat t) (hsl : ∀ r, r < t.T → t.main r c_SLF = 0 ∨ t.main r c_SLF = 1)
    {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    t.main (j0 * h + 1) c_SDIGRST = 1 ∧ t.main (j0 * h + 1) c_SDIGFOLD ≠ 0 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hh0 : (j0 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ je + 1)) hje
  have hhj : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
  have hsc1 := sc1_of L j0 hh0
  obtain ⟨hst, _⟩ := v1_tx_start L S Sh hje hT
  have hst1 : t.main (j0 * h + 1) c_STXSW = 1 := by
    rw [stxsw_const L S.stxsw_def (S.carries ogc305 (by simp)) S.hold_prevdel j0 hh0 hT (j0 * h + 1) (by omega) (by omega)]; exact hst
  have hdel1 : t.main (j0 * h + 1) c_DEL = 1 := by
    rw [Specie.Machines.Grammar.del_const L (S.carries ogc305 (by simp)) j0 hh0 hT (j0 * h + 1) (by omega) (by omega)]
    exact Sh.del j0 le_rfl Sh.j0_le
  constructor
  · rw [sdigrst_def S.sdigrst _ (by omega), hsc1, hst1]; ring
  · rw [sdigfold_def S.sdigfold _ (by omega), hsc1, hdel1]
    obtain ⟨_, _, hdi⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition (j0 * h + 1) (by omega)
    have hins0 : t.main (j0 * h + 1) c_INS = 0 := by
      rcases mul_eq_zero.mp hdi with h | h
      · rw [hdel1] at h; norm_num at h
      · exact h
    rw [Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def _ (by omega) hins0]
    rcases hsl (j0 * h + 1) (by omega) with hs0 | hs1 <;> [rw [hs0]; rw [hs1]] <;> norm_num

/-- Continuity holds at every boundary from the start segment into each segment up to je. -/
theorem v1_window_continues (L : Layout segs h t.pp) (S : ParseSat t) {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je)
    (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j0 * h + 1 ≤ r → r < (je + 1) * h - 1 → t.pp r 3 = 1 → Specie.Machines.TxVersion.Continues t (r + 1) := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  intro r hr1 hr2 hl
  have hpos : 0 < h := by omega
  have hsm := L.smlast r; rw [hl] at hsm
  have hmod : r % h = h - 1 := by
    by_contra hc; simp [hc] at hsm
  set j := r / h with hj
  have hr : r = j * h + (h - 1) := by
    have := Nat.div_add_mod r h; rw [hmod, ← hj, Nat.mul_comm] at this; omega
  have hjb : j0 ≤ j := by have := (Nat.le_div_iff_mul_le hpos).mpr (show j0 * h ≤ r by omega); rw [← hj] at this; exact this
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hjt : j + 1 ≤ je := by
    have hlt : j * h < je * h := by omega
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hj2 : (j + 2) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 2 ≤ je + 1)) hje
  rw [show r + 1 = (j + 1) * h by rw [Nat.succ_mul]; omega]
  apply Specie.Machines.Grammar.continues_of_shape L S.bools S.partition S.out_def S.stxsw_def S.carries j hj2 hT
  by_cases hjd : j + 1 ≤ jd
  · left; exact ⟨Sh.del (j + 1) (by omega) hjd, Sh.del j hjb (by omega)⟩
  · right; exact Sh.out (j + 1) (by omega) hjt

theorem srgtx_step (L : Layout segs h t.pp) (V : V1Sat t) (r : Nat) (hr : r + 1 < t.T)
    (hreal : r + 1 < segs * h) (hcont : t.pp r 3 = 1 → Specie.Machines.TxVersion.Continues t (r + 1)) :
    t.main (r + 1) c_SRGTX = t.main r c_SRGTX := by
  have h54 := V.srgtx_hold.interior r hr
  have h73 := V.srgtx_broadcast.interior r hr
  have hsm := L.smlast r
  by_cases hb : r < segs * h ∧ r % h = h - 1
  · have : t.pp r 3 = 1 := by rw [hsm]; simp [hb]
    exact Specie.Machines.TxVersion.srgtx_broadcast _ _ _ _ _ _ _ _ rfl this (hcont this) h73
  · have : t.pp r 3 = 0 := by rw [hsm]; simp [hb]
    exact Specie.Machines.TxVersion.srgtx_hold _ _ _ _ _ _ _ _ rfl this h54

theorem srgtx_const (L : Layout segs h t.pp) (V : V1Sat t) (a b : Nat) (hab : a ≤ b)
    (hreal : b < segs * h) (hT : segs * h ≤ t.T)
    (hcont : ∀ r, a ≤ r → r < b → t.pp r 3 = 1 → Specie.Machines.TxVersion.Continues t (r + 1)) :
    ∀ r, a ≤ r → r ≤ b → t.main r c_SRGTX = t.main a c_SRGTX := by
  intro r har hrb
  induction r with
  | zero => have : a = 0 := by omega
            subst this; rfl
  | succ k ih =>
    by_cases hk : a ≤ k
    · have step := srgtx_step L V k (by omega) (by omega) (hcont k hk (by omega))
      rw [step]; exact ih hk (by omega)
    · have : a = k + 1 := by omega
      subst this; rfl

/-- A v1 tx is v1 on every row from its reset row to its end. -/
theorem v1_version (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (V : V1Sat t)
    (htx : SatAll t [Specie.Extracted.TxVersion.ogc53, Specie.Extracted.TxVersion.ogc72])
    {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hjeT : (je + 1) * h < t.T) :
    t.main ((je + 1) * h - 1) 2963 = 1 ∧
    (∀ r, j0 * h + 1 ≤ r → r ≤ (je + 1) * h - 1 → t.main r c_SLKTX = 0 ∧ t.main r c_SRGTX = 0) := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  set e := (je + 1) * h - 1 with he
  have hl : t.pp e 3 = 1 := smlast_of L je hje
  have heT : e + 1 < t.T := by omega
  have he1 : e + 1 = (je + 1) * h := by omega
  have houte : t.main e c_OUT = 1 := by
    rw [out_const L S Pn je hje hT e (by omega) (by omega)]; exact (Sh.out je (by omega) le_rfl).2
  have hend : t.main e c_STXEW = 1 := by
    have g := V.stxe_def.interior e heT
    simp only [Specie.Extracted.TxVersion.ogc75, hl] at g
    rw [he1, Sh.next_not_out, houte] at g; linarith
  have hlk : t.main e c_SLKTX = 0 := by
    have g := V.end_lock_pin.interior e heT
    simp only [Specie.Extracted.TxVersion.ogc68, hend] at g
    rw [he1, Sh.next_not_bridge.1] at g; linarith
  have hrg : t.main e c_SRGTX = 0 := by
    have g := V.end_reg_pin.interior e heT
    simp only [Specie.Extracted.TxVersion.ogc69, hend] at g
    rw [he1, Sh.next_not_bridge.2] at g; linarith
  have hcont := v1_window_continues L S Sh hje hT
  have ha_e : j0 * h + 1 ≤ e := by
    have h1 := Nat.mul_le_mul_right h (show j0 + 1 ≤ je by omega)
    have h2' : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
    omega
  have hcl := Specie.Machines.TxVersion.slktx_const L htx (j0 * h + 1) e ha_e (by omega) hT (fun r h1 h2 hs => hcont r h1 (by omega) hs)
  have hcr := srgtx_const L V (j0 * h + 1) e ha_e (by omega) hT (fun r h1 h2 hs => hcont r h1 (by omega) hs)
  refine ⟨hend, fun r h1 h2 => ⟨?_, ?_⟩⟩
  · rw [hcl r h1 h2, ← hcl e ha_e le_rfl]; exact hlk
  · rw [hcr r h1 h2, ← hcr e ha_e le_rfl]; exact hrg

theorem v1_no_slf (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t)
    {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ f, j0 * h ≤ f → f < (je + 1) * h → t.main f c_SLF = 0 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  intro f hf1 hf2
  by_contra hne
  have hfT : f < t.T := by omega
  obtain ⟨hhost, hreal, _⟩ := SlfOwn.slf_row H L f hfT hne
  set j := f / h with hj
  have hdm : j * h + f % h = f := by rw [hj, Nat.mul_comm]; exact Nat.div_add_mod f h
  have hml : f % h < h := Nat.mod_lt f (by omega)
  have hjf : j * h ≤ f := by omega
  have hh1 : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hfj : f < (j + 1) * h := by omega
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hpos : 0 < h := by omega
  have hj0 : j0 ≤ j := by have := (Nat.le_div_iff_mul_le hpos).mpr (show j0 * h ≤ f by omega); rw [← hj] at this; exact this
  have hjje : j ≤ je := by have := (Nat.div_lt_iff_lt_mul hpos).mpr hf2; rw [← hj] at this; omega
  have hjreal : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  have hhj : t.main (j * h) c_HOSTW = 1 := by rw [← SlfOwn.host_const H L j hjreal hT f hjf hfj]; exact hhost
  obtain ⟨hnext, hb⟩ := SlfOwn.host_next_bridge H L S hT j hjreal hhj
  have hh2 : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  rcases Nat.lt_or_ge (j + 1) (je + 1) with hlt | hge
  · obtain ⟨hd, ho⟩ := SlfOwn.bridge_class S ((j + 1) * h) (by omega) hb
    by_cases hjd : j + 1 ≤ jd
    · have := Sh.del (j + 1) (by omega) hjd; rw [this] at hd; exact one_ne_zero hd
    · have := (Sh.out (j + 1) (by omega) (by omega)).2; rw [this] at ho; exact one_ne_zero ho
  · have : j + 1 = je + 1 := by omega
    rw [this] at hb
    rcases hb with hb | hb
    · rw [Sh.next_not_bridge.1] at hb; exact zero_ne_one hb
    · rw [Sh.next_not_bridge.2] at hb; exact zero_ne_one hb

theorem v1_fold_row (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t)
    {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (j : Nat) (hj0 : j0 ≤ j) (hjje : j ≤ je) : t.main (j * h + 1) c_SDIGFOLD = 1 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjreal : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  have hhj : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hsc1 := sc1_of L j hjreal
  have hj0h : j0 * h ≤ j * h := Nat.mul_le_mul_right h hj0
  have hjeh : j * h ≤ je * h := Nat.mul_le_mul_right h hjje
  have hslf := v1_no_slf H L S Sh hje hT (j * h + 1) (by omega) (by omega)
  have hdel := Specie.Machines.Grammar.del_const L (S.carries ogc305 (by simp)) j hjreal hT (j * h + 1) (by omega) (by omega)
  have hout := out_const L S Pn j hjreal hT (j * h + 1) (by omega) (by omega)
  rw [sdigfold_def S.sdigfold _ (by omega), hsc1, hslf, hdel, hout]
  by_cases hjd : j ≤ jd
  · have hd1 := Sh.del j hj0 hjd
    obtain ⟨_, _, hdi⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition (j * h) (by omega)
    have hins0 : t.main (j * h) c_INS = 0 := by
      rcases mul_eq_zero.mp hdi with h | h
      · rw [hd1] at h; norm_num at h
      · exact h
    rw [hd1, Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def _ (by omega) hins0]; ring
  · obtain ⟨hd0, ho1⟩ := Sh.out j (by omega) hjje
    have hany := Specie.Machines.Grammar.anydel_const L (S.carries ogc308 (by simp)) j hjreal hT (j * h + 1) (by omega) (by omega)
    have hany1 : t.main (j * h) c_ANYDEL = 1 :=
      SlfOwn.anydel_after L S hT j0 (Sh.del j0 le_rfl Sh.j0_le) j (by omega) hjreal
    rw [hd0, ho1, hany, hany1]; ring

/-- An output segment's row carries neither bridge selector. -/
theorem out_row_not_bridge (S : ParseSat t) (r : Nat) (hT : r < t.T) (ho : t.main r c_OUT = 1) :
    t.main r c_SLOCKW = 0 ∧ t.main r c_SREGW = 0 := by
  obtain ⟨ba, bd, bi, bm, bl, _, br⟩ := Specie.Machines.Grammar.class_bools S.bools r hT
  have hp := Specie.Machines.Grammar.partition S.partition r hT
  have hins : t.main r c_INS = 1 := by
    rcases bi with hi | hi
    · exfalso; have := Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def r hT hi; rw [this] at ho; exact zero_ne_one ho
    · exact hi
  have nd : 0 ≤ t.main r c_DEL := by rcases bd with h | h <;> rw [h] <;> norm_num
  have nm : 0 ≤ t.main r c_MAT := by rcases bm with h | h <;> rw [h] <;> norm_num
  have nl : 0 ≤ t.main r c_SLOCKW := by rcases bl with h | h <;> rw [h] <;> norm_num
  have nr : 0 ≤ t.main r c_SREGW := by rcases br with h | h <;> rw [h] <;> norm_num
  have na : t.main r c_ISACT ≤ 1 := by rcases ba with h | h <;> rw [h] <;> norm_num
  rw [hins] at hp
  constructor
  · rcases bl with h | h
    · exact h
    · exfalso; rw [h] at hp; linarith
  · rcases br with h | h
    · exact h
    · exfalso; rw [h] at hp; linarith

/-- HASNEXT on a segment's rows equals OUT of the next segment's first row. -/
theorem hasnext_of (L : Layout segs h t.pp) (V : V1Sat t) (hT : segs * h ≤ t.T)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hjT : (j + 1) * h < t.T) (r : Nat) (hr1 : j * h ≤ r) (hr2 : r < (j + 1) * h) :
    t.main r c_HASNEXT = t.main ((j + 1) * h) 2959 := by
  have h2 := L.two_le
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hc := Specie.Machines.Grammar.const_on_segment 2966 Specie.Extracted.SlastOut.ogc40 (fun _ _ _ _ _ _ _ _ => rfl) V.hasnext_hold L j hj hT
  rw [hc r hr1 hr2, ← hc ((j + 1) * h - 1) (by omega) (by omega)]
  have hl := smlast_of L j hj
  have g := V.hasnext_pin.interior ((j + 1) * h - 1) (by omega)
  simp only [Specie.Extracted.SlastOut.ogc44, hl] at g
  rw [show (j + 1) * h - 1 + 1 = (j + 1) * h by omega] at g; linarith

/-- SLASTOUT is 1 on the last output's commit row and 0 on every other segment of the tx. -/
theorem v1_slastout (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (V : V1Sat t)
    {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hjeT : (je + 1) * h < t.T) (j : Nat) (hj0 : j0 ≤ j) (hjje : j ≤ je) :
    t.main (j * h + 1) c_SLASTOUT = if j = je then 1 else 0 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjreal : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  have hhj : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hjeh : j * h ≤ je * h := Nat.mul_le_mul_right h hjje
  have hf := v1_fold_row H L S Pn Sh hje hT j hj0 hjje
  have hslf := v1_no_slf H L S Sh hje hT (j * h + 1) (by have := Nat.mul_le_mul_right h hj0; omega) (by omega)
  have hout := out_const L S Pn j hjreal hT (j * h + 1) (by omega) (by omega)
  have hjT : (j + 1) * h < t.T := by have := Nat.mul_le_mul_right h (show j + 1 ≤ je + 1 by omega); omega
  have hhn := hasnext_of L V hT j hjreal hjT (j * h + 1) (by omega) (by omega)
  have g := V.slastout_def.row (j * h + 1) (by omega)
  simp only [Specie.Extracted.SlastOut.ogc52] at g
  rw [hf, hslf, hout, hhn] at g
  by_cases hjd : j ≤ jd
  ·
    have hd1 := Sh.del j hj0 hjd
    obtain ⟨_, _, hdi⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition (j * h) (by omega)
    have hins0 : t.main (j * h) c_INS = 0 := by
      rcases mul_eq_zero.mp hdi with h | h
      · rw [hd1] at h; norm_num at h
      · exact h
    rw [Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def _ (by omega) hins0] at g
    rw [if_neg (by omega)]; linarith
  · have ho := (Sh.out j (by omega) hjje).2
    rw [ho] at g
    by_cases hje' : j = je
    · subst hje'; rw [Sh.next_not_out] at g; rw [if_pos rfl]; linarith
    · have := (Sh.out (j + 1) (by omega) (by omega)).2
      rw [this] at g; rw [if_neg hje']; linarith

/-- The message lane is active on the last output's rows 2..18. -/
theorem v1_lane_active (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (S : ParseSat t) (Pn : PinSat t) (V : V1Sat t)
    (H : SlfOwn.HostSat t) {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (hjeT : (je + 1) * h < t.T) :
    ∀ j, j ≤ 16 → t.main (je * h + 2 + j) c_SLO_SEG = 1 := by
  have L := Pm.layout
  have hT := Pm.hT
  have h19 := Pm.h19
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  set s := je * h with hs
  have hmod : ∀ j, j < h → (s + j) % h = j := by
    intro j hj; rw [hs, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  have hlast : t.main (s + 1) c_SLASTOUT = 1 := by
    have := v1_slastout H L S Pn V Sh hje hT hjeT je (by omega) le_rfl; rw [if_pos rfl] at this; exact this
  have hver := (v1_version L S Pn V (fun g hg => Pm.sat_tx_version g (by simp at hg; rcases hg with h | h <;> simp [h])) Sh hje hT hjeT).2
  obtain ⟨hlk, hrg⟩ := hver (s + 1) (by have := Nat.mul_le_mul_right h (show j0 ≤ je by omega); omega) (by omega)
  have hout1 : t.main (s + 1) c_OUT = 1 := by
    rw [out_const L S Pn je hje hT (s + 1) (by omega) (by omega)]; exact (Sh.out je (by omega) le_rfl).2
  obtain ⟨hnl, hnr⟩ := out_row_not_bridge S (s + 1) (by omega) hout1
  have hslo1 : t.main (s + 1) c_SLO_SEG = 1 := by
    have hsc1 : t.pp (s + 1) 1 = 1 := by rw [L.sc1]; simp [hmod 1 (by omega)]; omega
    have hg := (Pm.sat_slo_seg Specie.Extracted.SloSeg.ogc13 (by simp)).row (s + 1) (by omega)
    simp only [Specie.Extracted.SloSeg.ogc13, hsc1, hlast, hlk, hrg, hnl, hnr] at hg; linarith
  have hslo_all : ∀ j, 1 ≤ j → j ≤ 18 → t.main (s + j) c_SLO_SEG = 1 := by
    intro j hj1 hj18
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; exact hslo1
      · have hkl : t.pp (s + k) 3 = 0 := by rw [L.smlast]; simp [hmod k (by omega)]; omega
        have hg := (Pm.sat_slo_seg Specie.Extracted.SloSeg.ogc56 (by simp)).interior (s + k) (by omega)
        simp only [Specie.Extracted.SloSeg.ogc56, hkl] at hg
        have := ih (by omega) (by omega); rw [show s + (k + 1) = s + k + 1 by omega]; linarith
  intro j hj; rw [show s + 2 + j = s + (2 + j) by omega]; exact hslo_all (2 + j) (by omega) (by omega)

theorem digList_elem (w : Word) : ∀ r, w ∈ Specie.Machines.DigFold.digList t a r → ∃ f, a ≤ f ∧ f < r ∧ t.main f c_SDIGFOLD ≠ 0 ∧ w = word t f 3431 := by
  intro r; induction r with
  | zero => intro hw; simp [Specie.Machines.DigFold.digList] at hw
  | succ k ih =>
    intro hw
    simp only [Specie.Machines.DigFold.digList, List.mem_append] at hw
    rcases hw with hw | hw
    · obtain ⟨f, h1, h2, h3, h4⟩ := ih hw; exact ⟨f, h1, by omega, h3, h4⟩
    · by_cases hc : a ≤ k ∧ t.main k c_SDIGFOLD ≠ 0
      · rw [if_pos hc] at hw; simp at hw; exact ⟨k, hc.1, by omega, hc.2, hw⟩
      · rw [if_neg hc] at hw; simp at hw

/-- A fold row inside the tx's window is a commit-row-1 of one of its segments. -/
theorem v1_fold_row_shape (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t)
    {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T)
    (f : Nat) (hf1 : j0 * h + 1 ≤ f) (hf2 : f < je * h + 2) (hf : t.main f c_SDIGFOLD ≠ 0) :
    ∃ j, j0 ≤ j ∧ j ≤ je ∧ f = j * h + 1 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hfT : f < t.T := by omega
  have hslf := v1_no_slf H L S Sh hje hT f (by omega) (by omega)
  have hd := sdigfold_def S.sdigfold f hfT
  rw [hslf] at hd
  have hsc1 : t.pp f 1 ≠ 0 := by
    intro hz; rw [hz] at hd; simp at hd; exact hf hd
  have hl := L.sc1 f
  have hcond : f < segs * h ∧ f % h = 1 := by
    by_contra hc; rw [hl, if_neg hc] at hsc1; exact hsc1 rfl
  set j := f / h with hj
  have hdm : j * h + f % h = f := by rw [hj, Nat.mul_comm]; exact Nat.div_add_mod f h
  have hpos : 0 < h := by omega
  refine ⟨j, ?_, ?_, by omega⟩
  · have := (Nat.le_div_iff_mul_le hpos).mpr (show j0 * h ≤ f by omega); rw [← hj] at this; exact this
  · have := (Nat.div_lt_iff_lt_mul hpos).mpr (show f < (je + 1) * h by omega); rw [← hj] at this; omega

theorem tie_nonlast_word (V : V1Sat t) (r : Nat) (hT : r < t.T) (hf : t.main r c_SDIGFOLD = 1) (hslf : t.main r c_SLF = 0)
    (hnl : t.main r c_SLASTOUT = 0) : word t r 3431 = word t r 263 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc1 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc1, hf, hslf, hnl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc2 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc2, hf, hslf, hnl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc3 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc3, hf, hslf, hnl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc4 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc4, hf, hslf, hnl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc5 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc5, hf, hslf, hnl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc6 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc6, hf, hslf, hnl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc7 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc7, hf, hslf, hnl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc8 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc8, hf, hslf, hnl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc9 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc9, hf, hslf, hnl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc10 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc10, hf, hslf, hnl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc11 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc11, hf, hslf, hnl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_nonlast Specie.Extracted.SlastOut.ogc12 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc12, hf, hslf, hnl] at hg; simp at hg ⊢; linarith

theorem tie_last_word (V : V1Sat t) (r : Nat) (hT : r < t.T) (hf : t.main r c_SDIGFOLD = 1) (hslf : t.main r c_SLF = 0)
    (hl : t.main r c_SLASTOUT = 1) : word t r 3431 = word t r 3407 := by
  funext i; simp only [word]; fin_cases i
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc13 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc13, hf, hslf, hl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc14 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc14, hf, hslf, hl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc15 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc15, hf, hslf, hl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc16 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc16, hf, hslf, hl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc17 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc17, hf, hslf, hl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc18 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc18, hf, hslf, hl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc19 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc19, hf, hslf, hl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc20 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc20, hf, hslf, hl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc21 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc21, hf, hslf, hl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc22 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc22, hf, hslf, hl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc23 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc23, hf, hslf, hl] at hg; simp at hg ⊢; linarith
  · have hg := (V.tie_last Specie.Extracted.SlastOut.ogc24 (by simp)).row r hT; simp only [Specie.Extracted.SlastOut.ogc24, hf, hslf, hl] at hg; simp at hg ⊢; linarith

/-- Authorization of a v1 tx on a given shape: message, fold, version, words and ties. -/
theorem v1_authorized (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (S : ParseSat t) (Pn : PinSat t) (V : V1Sat t)
    (H : SlfOwn.HostSat t) {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (hjeT : (je + 1) * h < t.T) :
    let r0 := j0 * h; let a := j0 * h + 1; let s := je * h
    word t r0 1520 = Specie.Machines.MsgLane.txMessage E P (word t (s + 2) 2989)
    ∧ word t (s + 2) 2989 = (Specie.Machines.DigFold.digList t a (s + 2)).foldl P (word t a 2977)
    ∧ (∀ r, a ≤ r → r ≤ (je + 1) * h - 1 → t.main r c_SLKTX = 0 ∧ t.main r c_SRGTX = 0) ∧ t.main ((je + 1) * h - 1) 2963 = 1
    ∧ (∀ j, j0 ≤ j → j ≤ je → word t (j * h + 1) 3431 ∈ Specie.Machines.DigFold.digList t a (s + 2))
    ∧ (∀ w, w ∈ Specie.Machines.DigFold.digList t a (s + 2) → ∃ j, j0 ≤ j ∧ j ≤ je ∧ w = word t (j * h + 1) 3431)
    ∧ (∀ j, j0 ≤ j → j < je → word t (j * h + 1) 3431 = word t (j * h + 1) 263)
    ∧ word t (s + 1) 3431 = word t (s + 1) 3407 := by
  intro r0 a s
  have L := Pm.layout
  have hT := Pm.hT
  have h19 := Pm.h19
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hj0e : j0 * h + h ≤ je * h := by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ je by omega); have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega
  have sat_lane : SatAll t Specie.Machines.MsgLane.laneGates := (Specie.Machines.MsgLaneLift.lane_lift Pm.prime Pm.lane_canon Pm.lane_mod).1
  have hslo := v1_lane_active Pm S Pn V H Sh hje hjeT
  obtain ⟨hstart, hsc0⟩ := v1_tx_start L S Sh hje hT
  have hnostart : ∀ q, r0 < q → q ≤ s + 18 → t.main q c_STXSW * t.pp q 0 = 0 := by
    intro q hq1 hq2
    by_cases hqa : q = j0 * h + 1
    · subst hqa; have : t.pp (j0 * h + 1) 0 = 0 := by
        rw [L.sc0]; rw [if_neg]; intro hc; have := hc.2; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at this; omega
      rw [this]; ring
    · exact (v1_no_start_in_window L S Sh hje hT q (by omega) (by omega)).1
  have hlane := Specie.Machines.MsgLane.signed_message_is_tx_message L Pm.perm_expand Pm.perm_mfold sat_lane h19 s (Nat.mul_mod_left je h) (by omega) hT hslo
  have hc := Specie.Machines.MsgLane.txmsg_const sat_lane r0 (by omega) hstart hsc0 (s + 18) (by omega) (by omega) hnostart
  have hi : word t r0 1520 = Specie.Machines.MsgLane.txMessage E P (word t (s + 2) 2989) := by rw [← hc, hlane]
  obtain ⟨hrst, hfa⟩ := v1_reset_row L S Pm.slf_bool Sh hje hT
  have hnorst : ∀ q, a < q → q < s + 2 → t.main q c_SDIGRST = 0 := fun q hq1 hq2 =>
    (v1_no_start_in_window L S Sh hje hT q hq1 (by omega)).2
  have hii := Specie.Machines.DigFold.digacc_model Pm.perm_dig Pm.sat_dig a hfa (s + 2) (by omega) (by omega) hnorst
  have hver := v1_version L S Pn V (fun g hg => Pm.sat_tx_version g (by simp at hg; rcases hg with h | h <;> simp [h])) Sh hje hT hjeT
  have hiv1 : ∀ j, j0 ≤ j → j ≤ je → word t (j * h + 1) 3431 ∈ Specie.Machines.DigFold.digList t a (s + 2) := by
    intro j hj0 hjje
    have hf := v1_fold_row H L S Pn Sh hje hT j hj0 hjje
    have hjh := Nat.mul_le_mul_right h hj0
    have hjeh := Nat.mul_le_mul_right h hjje
    exact Specie.Machines.DigFold.digList_mem (j * h + 1) a (by omega) (by rw [hf]; exact one_ne_zero) (s + 2) (by omega)
  have hiv2 : ∀ w, w ∈ Specie.Machines.DigFold.digList t a (s + 2) → ∃ j, j0 ≤ j ∧ j ≤ je ∧ w = word t (j * h + 1) 3431 := by
    intro w hw
    obtain ⟨f, hf1, hf2, hf, hwf⟩ := digList_elem w (s + 2) hw
    obtain ⟨j, hj0, hjje, hfj⟩ := v1_fold_row_shape H L S Sh hje hT f hf1 hf2 hf
    exact ⟨j, hj0, hjje, by rw [hwf, hfj]⟩
  have hv1 : ∀ j, j0 ≤ j → j < je → word t (j * h + 1) 3431 = word t (j * h + 1) 263 := by
    intro j hj0 hjlt
    have hjh := Nat.mul_le_mul_right h hj0
    have hjeh := Nat.mul_le_mul_right h (show j ≤ je by omega)
    have hf := v1_fold_row H L S Pn Sh hje hT j hj0 (by omega)
    have hslf := v1_no_slf H L S Sh hje hT (j * h + 1) (by omega) (by omega)
    have hnl := v1_slastout H L S Pn V Sh hje hT hjeT j hj0 (by omega)
    rw [if_neg (by omega)] at hnl
    exact tie_nonlast_word V (j * h + 1) (by omega) hf hslf hnl
  have hv2 : word t (s + 1) 3431 = word t (s + 1) 3407 := by
    have hf := v1_fold_row H L S Pn Sh hje hT je (by omega) le_rfl
    have hslf := v1_no_slf H L S Sh hje hT (s + 1) (by omega) (by omega)
    have hl := v1_slastout H L S Pn V Sh hje hT hjeT je (by omega) le_rfl
    rw [if_pos rfl] at hl
    exact tie_last_word V (s + 1) (by omega) hf hslf hl
  exact ⟨hi, hii, hver.2, hver.1, hiv1, hiv2, hv1, hv2⟩

/-- OUT = INS*(1 - SCB - SCB2 - SREL) is bounded: -2 <= OUT <= 1. -/
theorem out_bounds (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (r : Nat) (hT : r < t.T) :
    -2 ≤ t.main r c_OUT ∧ t.main r c_OUT ≤ 1 := by
  rw [Specie.Machines.Grammar.out_def S.out_def r hT]
  obtain ⟨_, _, bi, _, _, be, _⟩ := Specie.Machines.Grammar.class_bools S.bools r hT
  have b2 := Specie.Machines.LemmasCore.bool_of (by have := Pn.scb2_bool.row r hT; simp only [ogc476] at this; linear_combination this)
  have bs : t.pp r 6 = 0 ∨ t.pp r 6 = 1 := by rw [L.scb]; split <;> simp
  rcases bi with hi | hi <;> rcases bs with hs | hs <;> rcases b2 with h2 | h2 <;> rcases be with he | he <;>
    rw [hi, hs, h2, he] <;> norm_num

/-- A v1 tx end determines its shape. -/
theorem shape_of_v1_end (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (V : V1Sat t) (hT : segs * h ≤ t.T)
    (je : Nat) (hje : (je + 1) * h ≤ segs * h) (hjeT : (je + 1) * h < t.T)
    (hend : t.main ((je + 1) * h - 1) 2963 = 1) (hlk : t.main ((je + 1) * h - 1) 4378 = 0)
    (hrg : t.main ((je + 1) * h - 1) 4380 = 0) :
    ∃ j0 jd, ShapeV1 t h j0 jd je := by
  have h2 := L.two_le
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  set e := (je + 1) * h - 1 with he
  have he1 : e + 1 = (je + 1) * h := by omega
  have hl : t.pp e 3 = 1 := smlast_of L je hje
  have hmk : t.main e c_STXLOCKW = 0 := by
    have := Specie.Machines.TxVersion.marker _ _ _ _ _ _ _ _ (V.marker.row e (by omega)); rw [this, hlk]; ring
  have g := V.stxe_def.interior e (by omega)
  simp only [Specie.Extracted.TxVersion.ogc75, hl, hend, hmk] at g
  have hprod : t.main e c_OUT * (1 - t.main (e + 1) c_OUT) = 1 := by linarith
  obtain ⟨_, hb1⟩ := out_bounds L S Pn e (by omega)
  obtain ⟨_, hb2⟩ := out_bounds L S Pn (e + 1) (by omega)
  have hx : t.main e c_OUT = 1 ∨ t.main e c_OUT = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hprod
  have houte : t.main e c_OUT = 1 := by
    rcases hx with hx | hx
    · exact hx
    · exfalso; rw [hx] at hprod; have : t.main (e + 1) c_OUT = 2 := by linarith
      linarith
  have hnext : t.main (e + 1) c_OUT = 0 := by rw [houte] at hprod; linarith
  have hout : t.main (je * h) c_OUT = 1 := by rw [← out_const L S Pn je hje hT e (by omega) (by omega)]; exact houte
  have hins : t.main (je * h) c_INS = 1 := by
    obtain ⟨_, _, bi, _⟩ := Specie.Machines.Grammar.class_bools S.bools (je * h) (by omega)
    rcases bi with hi | hi
    · exfalso; have := Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def (je * h) (by omega) hi; rw [this] at hout; exact zero_ne_one hout
    · exact hi
  have hdel : t.main (je * h) c_DEL = 0 := by
    obtain ⟨_, _, hdi⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition (je * h) (by omega)
    rw [hins, mul_one] at hdi; exact hdi
  obtain ⟨j0, jd, hj0, hj0jd, hjdje, hd, ho, hprev⟩ := walk L S Pn hT je hje (by rw [hdel, hout]; ring)
  have hjdlt : jd < je := by
    rcases Nat.lt_or_ge jd je with hlt | hge
    · exact hlt
    · exfalso
      have hjd : jd = je := by omega
      have := hd jd hj0jd le_rfl; rw [hjd] at this; rw [this] at hdel; exact one_ne_zero hdel
  have hnl : t.main (e + 1) c_SLOCKW = 0 := by
    have g := V.lock_converse.interior e (by omega)
    simp only [Specie.Extracted.TxVersion.ogc70, hend, hlk] at g; linarith
  have hnr : t.main (e + 1) c_SREGW = 0 := by
    have g := V.reg_converse.interior e (by omega)
    simp only [Specie.Extracted.TxVersion.ogc71, hend, hrg] at g; linarith
  rw [he1] at hnext hnl hnr
  exact ⟨j0, jd, ⟨hj0, hj0jd, hjdlt, hd, fun j h1 h2 => ho j h1 h2, hprev, hnext, hnl, hnr⟩⟩

/-- v1 authorization from a v1 tx end alone, the shape being derived. -/
theorem v1_authorized_of_end (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (S : ParseSat t) (Pn : PinSat t) (V : V1Sat t)
    (H : SlfOwn.HostSat t) (je : Nat) (hje : (je + 1) * h ≤ segs * h) (hjeT : (je + 1) * h < t.T)
    (hend : t.main ((je + 1) * h - 1) 2963 = 1) (hlk : t.main ((je + 1) * h - 1) 4378 = 0)
    (hrg : t.main ((je + 1) * h - 1) 4380 = 0) :
    ∃ j0 jd, ShapeV1 t h j0 jd je ∧
      (word t (j0 * h) 1520 = Specie.Machines.MsgLane.txMessage E P (word t (je * h + 2) 2989)
       ∧ word t (je * h + 2) 2989 = (Specie.Machines.DigFold.digList t (j0 * h + 1) (je * h + 2)).foldl P (word t (j0 * h + 1) 2977)
       ∧ (∀ r, j0 * h + 1 ≤ r → r ≤ (je + 1) * h - 1 → t.main r c_SLKTX = 0 ∧ t.main r c_SRGTX = 0) ∧ t.main ((je + 1) * h - 1) 2963 = 1
       ∧ (∀ j, j0 ≤ j → j ≤ je → word t (j * h + 1) 3431 ∈ Specie.Machines.DigFold.digList t (j0 * h + 1) (je * h + 2))
       ∧ (∀ w, w ∈ Specie.Machines.DigFold.digList t (j0 * h + 1) (je * h + 2) → ∃ j, j0 ≤ j ∧ j ≤ je ∧ w = word t (j * h + 1) 3431)
       ∧ (∀ j, j0 ≤ j → j < je → word t (j * h + 1) 3431 = word t (j * h + 1) 263)
       ∧ word t (je * h + 1) 3431 = word t (je * h + 1) 3407) := by
  obtain ⟨j0, jd, Sh⟩ := shape_of_v1_end Pm.layout S Pn V Pm.hT je hje hjeT hend hlk hrg
  exact ⟨j0, jd, Sh, v1_authorized Pm S Pn V H Sh hje hjeT⟩


/-- The v1 seed word: domain, version 1, head limbs, then network and fork limbs. -/
def seedV1 (w0f netLimb forkLimb : Nat → Int) : Word := fun i =>
  if i.val = 0 then 1397773400
  else if i.val = 1 then 1
  else if i.val ≤ 7 then w0f (i.val - 2)
  else if i.val ≤ 9 then netLimb (i.val - 8)
  else forkLimb (i.val - 10)

def w0Gates : List Gate := [Specie.Extracted.W0Mux.ogc0, Specie.Extracted.W0Mux.ogc1, Specie.Extracted.W0Mux.ogc2,
  Specie.Extracted.W0Mux.ogc3, Specie.Extracted.W0Mux.ogc4, Specie.Extracted.W0Mux.ogc5, Specie.Extracted.W0Mux.ogc6,
  Specie.Extracted.W0Mux.ogc7, Specie.Extracted.W0Mux.ogc8, Specie.Extracted.W0Mux.ogc9, Specie.Extracted.W0Mux.ogc10,
  Specie.Extracted.W0Mux.ogc11]

theorem v1_seed_row (hs : SatAll t w0Gates) (a : Nat) (hT : a < t.T) (hrst : t.main a c_SDIGRST = 1)
    (hlk : t.main a c_SLKTX = 0) (hrg : t.main a c_SRGTX = 0) :
    word t a 2977 = seedV1 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i))
      (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i)) := by
  funext i; simp only [word, seedV1]; fin_cases i
  · have g := (hs Specie.Extracted.W0Mux.ogc0 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc0, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc1 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc1, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc2 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc2, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc3 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc3, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc4 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc4, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc5 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc5, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc6 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc6, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc7 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc7, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc8 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc8, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc9 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc9, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc10 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc10, hrst, hlk, hrg] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.W0Mux.ogc11 (by simp [w0Gates])).row a hT; simp only [Specie.Extracted.W0Mux.ogc11, hrst, hlk, hrg] at g; simp at g ⊢; linarith

structure CwPermFaithful (t : Trace) (P : Word → Word → Word) : Prop where
  tag : ∀ r, r < t.T → word t r 5742 = P Specie.Machines.LockAuth.lastOutW (word t r 3446)
  outer : ∀ r, r < t.T → word t r 3407 = P (word t r 5742) (word t r 12)

def cwGates : List Gate := [Specie.Extracted.ChangeWord.ogc0, Specie.Extracted.ChangeWord.ogc1, Specie.Extracted.ChangeWord.ogc2,
  Specie.Extracted.ChangeWord.ogc3, Specie.Extracted.ChangeWord.ogc4, Specie.Extracted.ChangeWord.ogc5, Specie.Extracted.ChangeWord.ogc6,
  Specie.Extracted.ChangeWord.ogc7, Specie.Extracted.ChangeWord.ogc8, Specie.Extracted.ChangeWord.ogc9, Specie.Extracted.ChangeWord.ogc10,
  Specie.Extracted.ChangeWord.ogc11]

theorem cwown_tie (hs : SatAll t cwGates) (r : Nat) (hT : r + 1 < t.T) (hsc0 : t.pp r 0 = 1) :
    word t (r + 1) 3446 = word t r 12 := by
  funext i; simp only [word]; fin_cases i
  · have g := (hs Specie.Extracted.ChangeWord.ogc0 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc0, hsc0] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.ChangeWord.ogc1 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc1, hsc0] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.ChangeWord.ogc2 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc2, hsc0] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.ChangeWord.ogc3 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc3, hsc0] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.ChangeWord.ogc4 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc4, hsc0] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.ChangeWord.ogc5 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc5, hsc0] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.ChangeWord.ogc6 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc6, hsc0] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.ChangeWord.ogc7 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc7, hsc0] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.ChangeWord.ogc8 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc8, hsc0] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.ChangeWord.ogc9 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc9, hsc0] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.ChangeWord.ogc10 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc10, hsc0] at g; simp at g ⊢; linarith
  · have g := (hs Specie.Extracted.ChangeWord.ogc11 (by simp [cwGates])).interior r hT; simp only [Specie.Extracted.ChangeWord.ogc11, hsc0] at g; simp at g ⊢; linarith

def segWords (t : Trace) (h j0 : Nat) : Nat → List Word
  | 0 => []
  | n + 1 => segWords t h j0 n ++ [word t ((j0 + n) * h + 1) 3431]

theorem digList_succ (a r : Nat) :
    Specie.Machines.DigFold.digList t a (r + 1) = Specie.Machines.DigFold.digList t a r ++ (if a ≤ r ∧ t.main r c_SDIGFOLD ≠ 0 then [word t r 3431] else []) := rfl

theorem digList_flat (a : Nat) : ∀ m m', m ≤ m' → (∀ r, m ≤ r → r < m' → t.main r c_SDIGFOLD = 0) →
    Specie.Machines.DigFold.digList t a m' = Specie.Machines.DigFold.digList t a m := by
  intro m m' hmm hno
  induction m' with
  | zero => have : m = 0 := by omega
            rw [this]
  | succ k ih =>
    rcases Nat.lt_or_ge k m with hlt | hge
    · have : m = k + 1 := by omega
      rw [this]
    · rw [digList_succ, ih hge (fun r h1 h2 => hno r h1 (by omega))]
      have := hno k hge (by omega)
      rw [if_neg (by intro hc; exact hc.2 this)]; simp

theorem digList_below (a : Nat) : ∀ m, m ≤ a → Specie.Machines.DigFold.digList t a m = [] := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ k ih => intro hk; rw [digList_succ, ih (by omega), if_neg (by intro hc; omega)]; rfl

theorem v1_digList_ordered (H : SlfOwn.HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t)
    {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    Specie.Machines.DigFold.digList t (j0 * h + 1) (je * h + 2) = segWords t h j0 (je - j0 + 1) := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hnofold : ∀ r, j0 * h ≤ r → r < (je + 1) * h → r % h ≠ 1 → t.main r c_SDIGFOLD = 0 := by
    intro r h1 h3 hm
    have hslf := v1_no_slf H L S Sh hje hT r h1 h3
    have hsc1 : t.pp r 1 = 0 := by rw [L.sc1]; rw [if_neg]; intro hc; exact hm hc.2
    rw [sdigfold_def S.sdigfold r (by omega), hsc1, hslf]; ring
  have key : ∀ k, k ≤ je - j0 → Specie.Machines.DigFold.digList t (j0 * h + 1) ((j0 + k) * h + 2) = segWords t h j0 (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hf : t.main (j0 * h + 1) c_SDIGFOLD ≠ 0 := by
        have := v1_fold_row H L S Pn Sh hje hT j0 le_rfl (by omega); rw [this]; exact one_ne_zero
      rw [show (j0 + 0) * h + 2 = j0 * h + 1 + 1 by rfl, digList_succ, digList_below (j0 * h + 1) _ le_rfl,
        if_pos ⟨le_rfl, hf⟩]
      simp [segWords]
    | succ k ih =>
      intro hk
      have hjk : (j0 + k + 1 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j0 + k + 1 + 1 ≤ je + 1)) hje
      have hjk_le : (j0 + k + 1) * h ≤ je * h := Nat.mul_le_mul_right h (by omega)
      have hh1 : (j0 + k + 1) * h = (j0 + k) * h + h := Nat.succ_mul (j0 + k) h
      have hh2 : (j0 + k + 1 + 1) * h = (j0 + k + 1) * h + h := Nat.succ_mul (j0 + k + 1) h
      have hj0k : j0 * h ≤ (j0 + k) * h := Nat.mul_le_mul_right h (by omega)
      have hflat := digList_flat (t := t) (j0 * h + 1) ((j0 + k) * h + 2) ((j0 + k + 1) * h + 1) (by omega) (by
        intro r hr1 hr2
        apply hnofold r (by omega) (by omega)
        intro hm
        obtain ⟨d, hd⟩ : ∃ d, r = (j0 + k) * h + d := ⟨r - (j0 + k) * h, by omega⟩
        have hd2 : 2 ≤ d := by omega
        have hdh : d ≤ h := by omega
        rw [hd, Nat.mul_comm, Nat.mul_add_mod] at hm
        rcases Nat.lt_or_ge d h with hlt' | hge'
        · rw [Nat.mod_eq_of_lt hlt'] at hm; omega
        · have : d = h := by omega
          rw [this, Nat.mod_self] at hm; omega)
      have hf : t.main ((j0 + k + 1) * h + 1) 3443 ≠ 0 := by
        have := v1_fold_row H L S Pn Sh hje hT (j0 + k + 1) (by omega) (by omega); rw [this]; exact one_ne_zero
      have hk1 : (j0 + (k + 1)) * h + 2 = (j0 + k + 1) * h + 1 + 1 := by rw [show j0 + (k + 1) = j0 + k + 1 by omega]
      have ha_le : j0 * h + 1 ≤ (j0 + k + 1) * h + 1 := by omega
      rw [hk1, digList_succ, hflat, ih (by omega), if_pos ⟨ha_le, hf⟩]
      simp [segWords, show j0 + (k + 1) = j0 + k + 1 by omega]
  have := key (je - j0) le_rfl
  rw [show j0 + (je - j0) = je by omega] at this
  exact this

theorem v1_authorized_fields (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (S : ParseSat t) (Pn : PinSat t) (V : V1Sat t)
    (H : SlfOwn.HostSat t) (hw0 : SatAll t w0Gates) (hcw : SatAll t cwGates) (Cw : CwPermFaithful t P)
    (Rf : Specie.Machines.StateRail.RailPermFaithful t P) (Rs : Specie.Machines.StateRail.RailSat t) (h3 : 3 ≤ h)
    {j0 jd je : Nat} (Sh : ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hjeT : (je + 1) * h < t.T) :
    let r0 := j0 * h; let a := j0 * h + 1; let s := je * h
    word t r0 1520 = Specie.Machines.MsgLane.txMessage E P ((segWords t h j0 (je - j0 + 1)).foldl P
      (seedV1 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i))))
    ∧ (∀ j, j0 ≤ j → j < je →
        word t (j * h + 1) 3431 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)
        ∧ word t (j * h + 1) 263 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12))
    ∧ word t (s + 1) 3431 = P (P Specie.Machines.LockAuth.lastOutW (word t s 12)) (word t (s + 1) 12)
    ∧ word t (s + 1) 263 = P (P (word t s 0) (word t s 12)) (word t (s + 1) 12)
    ∧ (∀ r, a ≤ r → r ≤ (je + 1) * h - 1 → t.main r c_SLKTX = 0 ∧ t.main r c_SRGTX = 0) ∧ t.main ((je + 1) * h - 1) 2963 = 1 := by
  intro r0 a s
  have L := Pm.layout
  have hT := Pm.hT
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  obtain ⟨hi, hii, hver, hend, _, _, hv1, hv2⟩ := v1_authorized Pm S Pn V H Sh hje hjeT
  obtain ⟨hrst, _⟩ := v1_reset_row L S Pm.slf_bool Sh hje hT
  obtain ⟨hlk_a, hrg_a⟩ := hver a le_rfl (by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ je by omega); have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega)
  have hseed := v1_seed_row hw0 a (by have := Nat.mul_le_mul_right h (show j0 ≤ je by omega); omega) hrst hlk_a hrg_a
  have hord := v1_digList_ordered H L S Pn Sh hje hT
  refine ⟨?_, ?_, ?_, ?_, hver, hend⟩
  · rw [hi, hii, hord, hseed]
  · intro j hj0 hjlt
    have hjreal : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
    have lc := Specie.Machines.StateRail.leaf_commitments L Rf Rs h3 j hjreal hT
    exact ⟨by rw [hv1 j hj0 hjlt]; exact lc.2.2.1, lc.2.2.1⟩
  · have hsc0 : t.pp s 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by omega, Nat.mul_mod_left je h⟩]
    rw [hv2, Cw.outer (s + 1) (by omega), Cw.tag (s + 1) (by omega),
        cwown_tie hcw s (by omega) hsc0]
  · exact (Specie.Machines.StateRail.leaf_commitments L Rf Rs h3 je hje hT).2.2.1

end Specie.V1
