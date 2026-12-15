import Specie.Machines.Grammar
import Specie.Machines.TxVersion
import Specie.Machines.LockAuthorization
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Interprets the trace as a transaction for a lock: derives, from the extracted gates, the
structural facts the lock authorization theorem needs for a lock segment preceded by the
contiguous shape `DEL+ OUT*`. These are the transaction start (the first delete's commit row has
STXSW = 1), the digest reset row right after it, the absence of any other start or reset inside
the window, continuity at every segment boundary, and the lock segment's selectors on all rows.
The contiguity pins (an output follows a delete or an output, a transaction end sits on a delete
or output segment, the coinbase segment is never a delete or a bridge class) make the shape
itself a theorem: walking back from a lock segment always finds `DEL+ OUT*` starting at a
segment whose predecessor is not a delete. Without them a non-folding separator segment inside
the transaction would be accepted. So `lock_authorized_of_lock` needs no shape premise.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

-- Gate names `ogcN` are resolved by exact expression, not position; positional names move
-- whenever a constraint is added earlier, so do not replace them with positional ones.
namespace Specie.Machines.TxParse

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Extracted.OpStructure Specie.Machines.LockAuth

variable {t : Trace} {segs h : Nat}

/-- SDIGRST equals `sc1 * STXSW`. -/
theorem sdigrst_def (hs : Sat t ogc465) (r : Nat) (hT : r < t.T) : t.main r c_SDIGRST = t.pp r 1 * t.main r c_STXSW := by
  have := hs.row r hT; simp only [ogc465] at this; linarith
/-- SDIGFOLD equals `sc1 * (DEL + OUT * ANYDEL) + SLF`. -/
theorem sdigfold_def (hs : Sat t ogc46) (r : Nat) (hT : r < t.T) :
    t.main r c_SDIGFOLD = t.pp r 1 * (t.main r c_DEL + t.main r c_OUT * t.main r c_ANYDEL) + t.main r c_SLF := by
  have := hs.row r hT; simp only [ogc46] at this; linarith

/-- STXSW is constant across a segment. -/
theorem stxsw_const (L : Layout segs h t.pp) (hx : Sat t ogc444) (hd : Sat t ogc305) (hpd : Sat t ogc307)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_STXSW = t.main (j * h) c_STXSW := by
  intro r h1 h2
  rw [Specie.Machines.Grammar.stxsw_def hx r (by omega), Specie.Machines.Grammar.stxsw_def hx (j * h) (by omega),
    Specie.Machines.Grammar.del_const L hd j hj hT r h1 h2, Specie.Machines.Grammar.prevdel_const L hpd j hj hT r h1 h2]

/-- Shape behind lock segment `js`: deletes on `j0..jd`, outputs up to `js - 1`, no delete before. -/
structure Shape (t : Trace) (h j0 jd js : Nat) : Prop where
  j0_pos : 1 ≤ j0
  j0_le : j0 ≤ jd
  jd_lt : jd < js
  del : ∀ j, j0 ≤ j → j ≤ jd → t.main (j * h) c_DEL = 1
  out : ∀ j, jd < j → j < js → t.main (j * h) c_DEL = 0 ∧ t.main (j * h) c_OUT = 1
  prev_not_del : t.main ((j0 - 1) * h) 2954 = 0
  lock : t.main (js * h) c_SLOCKW = 1

/-- The op-structure gates this module reads. -/
structure ParseSat (t : Trace) : Prop where
  bools : SatAll t [ogc435, ogc436, ogc437, ogc463, ogc467, ogc469, ogc471]
  partition : Sat t ogc0
  out_def : Sat t ogc441
  stxsw_def : Sat t ogc444
  carries : SatAll t [ogc408, ogc410, ogc409, ogc305, ogc308]
  hold_prevdel : Sat t ogc307
  hold_isact : Sat t ogc304
  hold_lock : Sat t ogc311
  hold_reg : Sat t ogc313
  sdigrst : Sat t ogc465
  sdigfold : Sat t ogc46

/-- No transaction start and no digest reset occur inside the window after the reset row. -/
theorem no_start_in_window (L : Layout segs h t.pp) (S : ParseSat t)
    {j0 jd js : Nat} (Sh : Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ q, j0 * h + 1 < q → q < (js + 1) * h → t.main q c_STXSW * t.pp q 0 = 0 ∧ t.main q c_SDIGRST = 0 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  intro q hq1 hq2
  have hpos : 0 < h := by omega
  set j := q / h with hj
  set m := q % h with hm
  have hqjm : q = j * h + m := by rw [hj, hm, Nat.mul_comm]; exact (Nat.div_add_mod q h).symm
  have hmh : m < h := Nat.mod_lt _ hpos
  have hj0 : j0 ≤ j := by have := (Nat.le_div_iff_mul_le hpos).mpr (show j0 * h ≤ q by omega); rw [← hj] at this; exact this
  have hjs' : j ≤ js := by have := (Nat.div_lt_iff_lt_mul hpos).mpr hq2; rw [← hj] at this; omega
  have hjh : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ js + 1)) hjs
  have hhj : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hqT : q < t.T := by omega
  have hsc0 : t.pp q 0 = if m = 0 then 1 else 0 := by rw [L.sc0]; simp only [← hm]; by_cases hm0 : m = 0 <;> simp [hm0]; omega
  have hsc1 : t.pp q 1 = if m = 1 then 1 else 0 := by rw [L.sc1]; simp only [← hm]; by_cases hm1 : m = 1 <;> simp [hm1]; omega
  have hrst := sdigrst_def S.sdigrst q hqT
  by_cases hjj0 : j = j0
  ·
    have hm2 : 2 ≤ m := by subst hjj0; omega
    rw [if_neg (by omega)] at hsc0; rw [if_neg (by omega)] at hsc1
    constructor
    · rw [hsc0]; ring
    · rw [hrst, hsc1]; ring
  ·
    have hst := stxsw_const L S.stxsw_def (S.carries ogc305 (by simp)) S.hold_prevdel j hjh hT q (by omega) (by rw [Nat.succ_mul]; omega)
    have hstx0 : t.main (j * h) c_STXSW = 0 := by
      rw [Specie.Machines.Grammar.stxsw_def S.stxsw_def (j * h) (by omega)]
      by_cases hjd : j ≤ jd
      · have hj1 : j0 ≤ j - 1 := by omega
        obtain ⟨hpd, _, _⟩ := Specie.Machines.Grammar.carries_of_prev_segment L S.carries (j - 1) (by rw [show j - 1 + 2 = j + 1 by omega]; exact hjh) hT
        rw [show j - 1 + 1 = j by omega] at hpd
        rw [hpd, Sh.del (j - 1) hj1 (by omega)]; ring
      · by_cases hjs'' : j = js
        · have hlk : t.main (j * h) c_SLOCKW = 1 := by rw [hjs'']; exact Sh.lock
          obtain ⟨ba, bd, bi, bm, bl, _, br⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h) (show j * h < t.T by omega)
          have hp := Specie.Machines.Grammar.partition S.partition (j * h) (show j * h < t.T by omega)
          have hd0 : t.main (j * h) c_DEL = 0 := by
            rcases ba with ha | ha <;> rcases bd with hd | hd <;> rcases bi with hi | hi <;> rcases bm with hm' | hm' <;> rcases br with hr | hr <;>
              first | exact hd | (exfalso; rw [ha, hd, hi, hm', hr, hlk] at hp; norm_num at hp)
          rw [hd0]; ring
        · rw [(Sh.out j (by omega) (by omega)).1]; ring
    rw [hrst, hst, hstx0]; constructor <;> ring

/-- The first delete's commit row has STXSW = 1 and sc0 = 1. -/
theorem tx_start (L : Layout segs h t.pp) (S : ParseSat t) {j0 jd js : Nat} (Sh : Shape t h j0 jd js)
    (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    t.main (j0 * h) c_STXSW = 1 ∧ t.pp (j0 * h) 0 = 1 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hh0 : (j0 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ js + 1)) hjs
  have hh1 : (j0 - 1 + 2) * h ≤ segs * h := by rw [show j0 - 1 + 2 = j0 + 1 by omega]; exact hh0
  have hj0 := Specie.Machines.Grammar.tx_start_iff L S.stxsw_def S.bools S.carries (j0 - 1) hh1 hT
  rw [show j0 - 1 + 1 = j0 by omega] at hj0
  refine ⟨hj0.mpr ⟨Sh.del j0 le_rfl Sh.j0_le, Sh.prev_not_del⟩, ?_⟩
  rw [L.sc0]; simp [Nat.mul_mod_left]; have hh : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega

/-- The reset row has SDIGRST = 1 and is a fold row. -/
theorem reset_row (L : Layout segs h t.pp) (S : ParseSat t) (hsl : ∀ r, r < t.T → t.main r c_SLF = 0 ∨ t.main r c_SLF = 1)
    {j0 jd js : Nat} (Sh : Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    t.main (j0 * h + 1) c_SDIGRST = 1 ∧ t.main (j0 * h + 1) c_SDIGFOLD ≠ 0 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hh0 : (j0 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ js + 1)) hjs
  have hhj : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
  have hsc1 : t.pp (j0 * h + 1) 1 = 1 := by
    rw [L.sc1]; have : (j0 * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp [this]; omega
  obtain ⟨hst, _⟩ := tx_start L S Sh hjs hT
  have hst1 : t.main (j0 * h + 1) c_STXSW = 1 := by
    rw [stxsw_const L S.stxsw_def (S.carries ogc305 (by simp)) S.hold_prevdel j0 hh0 hT (j0 * h + 1) (by omega) (by omega)]; exact hst
  have hdel1 : t.main (j0 * h + 1) c_DEL = 1 := by
    rw [Specie.Machines.Grammar.del_const L (S.carries ogc305 (by simp)) j0 hh0 hT (j0 * h + 1) (by omega) (by omega)]
    exact Sh.del j0 le_rfl Sh.j0_le
  constructor
  · rw [sdigrst_def S.sdigrst _ (by omega), hsc1, hst1]; ring
  · rw [sdigfold_def S.sdigfold _ (by omega), hsc1, hdel1]
    obtain ⟨_, _, _, _, _, _, _⟩ := Specie.Machines.Grammar.class_bools S.bools (j0 * h + 1) (by omega)
    obtain ⟨_, _, hdi⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition (j0 * h + 1) (by omega)
    have hins0 : t.main (j0 * h + 1) c_INS = 0 := by
      rcases mul_eq_zero.mp hdi with h | h
      · rw [hdel1] at h; norm_num at h
      · exact h
    rw [Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def _ (by omega) hins0]
    rcases hsl (j0 * h + 1) (by omega) with hs0 | hs1 <;> [rw [hs0]; rw [hs1]] <;> norm_num

/-- Every segment boundary inside the window is a delete continuation or an output. -/
theorem window_continues (L : Layout segs h t.pp) (S : ParseSat t) {j0 jd js : Nat} (Sh : Shape t h j0 jd js)
    (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j0 * h + 1 ≤ r → r < js * h - 1 → t.pp r 3 = 1 → Specie.Machines.TxVersion.Continues t (r + 1) := by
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
  have hhjs : js * h = (js - 1) * h + h := by have := Nat.succ_mul (js - 1) h; rw [Nat.succ_eq_add_one, show js - 1 + 1 = js by omega] at this; exact this
  have hjt : j + 1 < js := by
    have hlt : j * h < (js - 1) * h := by omega
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hj2 : (j + 2) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 2 ≤ js + 1)) hjs
  rw [show r + 1 = (j + 1) * h by rw [Nat.succ_mul]; omega]
  apply Specie.Machines.Grammar.continues_of_shape L S.bools S.partition S.out_def S.stxsw_def S.carries j hj2 hT
  by_cases hjd : j + 1 ≤ jd
  · left; exact ⟨Sh.del (j + 1) (by omega) hjd, Sh.del j hjb (by omega)⟩
  · right; exact Sh.out (j + 1) (by omega) (by omega)

/-- On every row of the lock segment, SLOCKW = 1 and SREGW = 0. -/
theorem lock_rows (L : Layout segs h t.pp) (S : ParseSat t) {j0 jd js : Nat} (Sh : Shape t h j0 jd js)
    (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ j, j < h → t.main (js * h + j) c_SLOCKW = 1 ∧ t.main (js * h + j) c_SREGW = 0 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  intro j hj
  have hl := Specie.Machines.Grammar.lock_const L S.hold_lock js hjs hT (js * h + j) (by omega) (by omega)
  have hg := Specie.Machines.Grammar.reg_const L S.hold_reg js hjs hT (js * h + j) (by omega) (by omega)
  rw [hl, hg, Sh.lock]
  refine ⟨rfl, ?_⟩
  obtain ⟨ba, bd, bi, bm, bl, _, br⟩ := Specie.Machines.Grammar.class_bools S.bools (js * h) (by omega)
  have hp := Specie.Machines.Grammar.partition S.partition (js * h) (by omega)
  rcases ba with ha | ha <;> rcases bd with hd | hd <;> rcases bi with hi | hi <;> rcases bm with hm | hm <;> rcases br with hr | hr <;>
    first | exact hr | (exfalso; rw [ha, hd, hi, hm, hr, Sh.lock] at hp; norm_num at hp)

/-- Authorization from the transaction shape and the three lock words in its signed digest. -/
theorem lock_authorized_of_shape {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P) (S : ParseSat t)
    {j0 jd js : Nat} (Sh : Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (hsig : Specie.Machines.LockAuthorization.LockDigestWords t (j0 * h + 1) (js * h) h) :
    let r0 := j0 * h
    let a := j0 * h + 1
    let s := js * h
    word t r0 1520 = Specie.Machines.MsgLane.txMessage E P (word t (s + 2) 2989)
    ∧ word t (s + 2) 2989 = (Specie.Machines.DigFold.digList t a (s + 2)).foldl P (word t a 2977)
    ∧ t.main a c_DIGIN_1 = 2 ∧ (∀ r, a ≤ r → r ≤ s - 1 → t.main r c_SLKTX = 1) ∧ t.main (s - 1) c_STXLOCKW = 1
    ∧ word t s 5396 ∈ Specie.Machines.DigFold.digList t a (s + 2) ∧ word t (s + 1) 5396 ∈ Specie.Machines.DigFold.digList t a (s + 2)
      ∧ word t (s + h - 2) 5396 ∈ Specie.Machines.DigFold.digList t a (s + 2)
    ∧ (∀ i, i < 12 → t.main s (5396 + i) = t.main s (12 + i))
    ∧ (∀ i, i < 12 → t.main (s + 1) (5396 + i) = t.main (s + 1) (12 + i))
    ∧ (∀ i, i < 12 → t.main (s + h - 2) (5396 + i) = t.main s i)
    ∧ t.main (s - 1) c_LKA = t.main s c_INO ∧ t.main (s - 1) c_LKA_1 = t.main s c_INO_1 := by
  intro r0 a s
  have L := Pm.layout
  have hT := Pm.hT
  have h19 := Pm.h19
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hhj0 : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
  have hjj : j0 + 1 ≤ js := by omega
  have hsep : (j0 + 1) * h ≤ js * h := Nat.mul_le_mul_right h hjj
  obtain ⟨hstart, hsc0r0⟩ := tx_start L S Sh hjs hT
  obtain ⟨hrst, hfa⟩ := reset_row L S Pm.slf_bool Sh hjs hT
  have hwin := no_start_in_window L S Sh hjs hT
  have hcont := window_continues L S Sh hjs hT
  have hlr := lock_rows L S Sh hjs hT
  exact Specie.Machines.LockAuthorization.lock_authorized Pm hnc r0 a s (by omega) (by omega) (Nat.mul_mod_left js h) (by omega)
    hstart hsc0r0
    (fun q h1 h2 => by
      by_cases hq : q = j0 * h + 1
      ·
        subst hq
        have : t.pp (j0 * h + 1) 0 = 0 := by
          rw [L.sc0]; have : (j0 * h + 1) % h = 1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp [this]
        rw [this]; ring
      · exact (hwin q (by omega) (by omega)).1)
    hfa hrst
    (fun q h1 h2 => (hwin q (by omega) (by omega)).2)
    (fun r h1 h2 hl => hcont r h1 h2 hl)
    (fun j hj => (hlr j hj).1) (fun j hj => (hlr j hj).2)
    hsig

/-- An output segment follows a delete or an output segment. -/
theorem pin_out_pred (hs : Sat t ogc372) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 3 = 1) (ho : t.main (r + 1) c_OUT = 1) :
    t.main r c_DEL + t.main r c_OUT = 1 := by
  have := hs.interior r hT; simp only [ogc372, hl, ho] at this; linarith
theorem pin_end_class (hs : Sat t ogc445) (r : Nat) (hT : r < t.T) (he : t.main r c_STXEW = 1) :
    t.main r c_OUT + t.main r c_DEL = 1 := by
  have := hs.row r hT; simp only [ogc445, he] at this; linarith
theorem pin_cb_not_del (hs : Sat t ogc481) (r : Nat) (hT : r < t.T) (hcb : t.pp r 6 = 1) : t.main r c_DEL = 0 := by
  have := hs.row r hT; simp only [ogc481, hcb] at this; linarith
/-- The coinbase segment carries no class except insert. -/
theorem pin_cb_not_bridge (hs : Sat t ogc479) (hb : SatAll t [ogc435, ogc436, ogc437, ogc463, ogc467, ogc469, ogc471])
    (r : Nat) (hT : r < t.T) (hcb : t.pp r 6 = 1) : t.main r c_SLOCKW = 0 ∧ t.main r c_SREGW = 0 ∧ t.main r c_SRELW = 0 ∧ t.main r c_MAT = 0 := by
  have := hs.row r hT; simp only [ogc479, hcb] at this
  obtain ⟨_, _, _, bm, bl, be, br⟩ := Specie.Machines.Grammar.class_bools hb r hT
  rcases bl with hl | hl <;> rcases br with hr | hr <;> rcases be with hE | hE <;> rcases bm with hM | hM <;> rw [hl, hr, hE, hM] at this <;>
    first | (exact ⟨hl, hr, hE, hM⟩) | (exfalso; norm_num at this)

/-- The contiguity pins the shape derivation reads beyond `ParseSat`. -/
structure PinSat (t : Trace) : Prop where
  out_pred : Sat t ogc372
  end_class : Sat t ogc445
  cb_not_del : Sat t ogc481
  cb_not_bridge : Sat t ogc479
  hold_scb2 : Sat t ogc314
  hold_ins : Sat t ogc306
  hold_rel : Sat t ogc312
  scb2_bool : Sat t ogc476

/-- OUT is constant across a segment. -/
theorem out_const (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_OUT = t.main (j * h) c_OUT := by
  intro r h1 h2
  have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have h2h := L.two_le
  have hscb : t.pp r 6 = t.pp (j * h) 6 := by
    rw [L.scb, L.scb]
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h1 h2 ⊢
      rw [if_pos h2, if_pos (by omega)]
    · have hge : h ≤ j * h := by have := Nat.mul_le_mul_right h (show 1 ≤ j by omega); simpa using this
      rw [if_neg (by omega), if_neg (by omega)]
  rw [Specie.Machines.Grammar.out_def S.out_def r (by omega), Specie.Machines.Grammar.out_def S.out_def (j * h) (by omega), hscb,
    Specie.Machines.Grammar.ins_const L Pn.hold_ins j hj hT r h1 h2, Specie.Machines.Grammar.rel_const L Pn.hold_rel j hj hT r h1 h2,
    Specie.Machines.Grammar.const_on_segment 4608 ogc314 (fun _ _ _ _ _ _ _ _ => rfl) Pn.hold_scb2 L j hj hT r h1 h2]

/-- Segment 0 (the coinbase) is neither a delete nor an output. -/
theorem seg0_neither (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T) (hpos : 0 < segs) :
    t.main 0 2954 = 0 ∧ t.main 0 2959 ≠ 1 := by
  have h2 := L.two_le
  have hT0 : 0 < t.T := by nlinarith
  have hcb : t.pp 0 6 = 1 := by rw [L.scb]; simp; omega
  refine ⟨pin_cb_not_del Pn.cb_not_del 0 hT0 hcb, ?_⟩
  intro ho
  have := Specie.Machines.Grammar.out_def S.out_def 0 hT0
  rw [ho, hcb] at this
  obtain ⟨_, _, bi, _, _, br, _⟩ := Specie.Machines.Grammar.class_bools S.bools 0 hT0
  have b2 := Specie.Machines.LemmasCore.bool_of (by have := Pn.scb2_bool.row 0 hT0; simp only [ogc476] at this; linear_combination this)
  rcases bi with h | h <;> rcases br with h' | h' <;> rcases b2 with h'' | h'' <;> rw [h, h', h''] at this <;> norm_num at this

/-- A delete on segment `j` walks back to a run start `j0 >= 1` whose predecessor is no delete. -/
theorem del_run (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T) :
    ∀ j, (j + 1) * h ≤ segs * h → t.main (j * h) c_DEL = 1 →
      ∃ j0, 1 ≤ j0 ∧ j0 ≤ j ∧ (∀ i, j0 ≤ i → i ≤ j → t.main (i * h) c_DEL = 1) ∧ t.main ((j0 - 1) * h) 2954 = 0 := by
  have h2 := L.two_le
  intro j
  induction j with
  | zero =>
    intro hj hd; exfalso
    have hsegs : 0 < segs := by
      rcases Nat.eq_zero_or_pos segs with hz | hz
      · rw [hz] at hj; simp at hj; omega
      · exact hz
    have := (seg0_neither L S Pn hT hsegs).1; simp at hd; omega
  | succ j ih =>
    intro hj hd
    have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
    have hh2 : (j + 1 + 1) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
    have hj' : (j + 1) * h ≤ segs * h := by omega
    obtain ⟨_, bd, _, _, _, _, _⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h) (by omega)
    rcases bd with h0 | h1
    · exact ⟨j + 1, by omega, le_rfl, fun i hi1 hi2 => by rw [show i = j + 1 by omega]; exact hd, by simpa using h0⟩
    · obtain ⟨j0, a, b, c, d⟩ := ih hj' h1
      exact ⟨j0, a, by omega, fun i hi1 hi2 => by rcases Nat.lt_or_ge i (j + 1) with hlt | hge; exact c i hi1 (by omega); rw [show i = j + 1 by omega]; exact hd, d⟩

/-- A delete or output segment closes a run `DEL+ OUT*` starting at some segment `j0 >= 1`. -/
theorem walk (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T) :
    ∀ j, (j + 1) * h ≤ segs * h → t.main (j * h) c_DEL + t.main (j * h) c_OUT = 1 →
      ∃ j0 jd, 1 ≤ j0 ∧ j0 ≤ jd ∧ jd ≤ j ∧ (∀ i, j0 ≤ i → i ≤ jd → t.main (i * h) c_DEL = 1)
        ∧ (∀ i, jd < i → i ≤ j → t.main (i * h) c_DEL = 0 ∧ t.main (i * h) c_OUT = 1) ∧ t.main ((j0 - 1) * h) 2954 = 0 := by
  have h2 := L.two_le
  intro j
  induction j with
  | zero =>
    intro hj hs; exfalso
    have hsegs : 0 < segs := by
      rcases Nat.eq_zero_or_pos segs with hz | hz
      · rw [hz] at hj; simp at hj; omega
      · exact hz
    obtain ⟨h0, h1⟩ := seg0_neither L S Pn hT hsegs; simp at hs; rw [h0] at hs; exact h1 (by linarith)
  | succ j ih =>
    intro hj hs
    have hh : (j + 1) * h = j * h + h := Nat.succ_mul j h
    have hh2 : (j + 1 + 1) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
    have hj' : (j + 1) * h ≤ segs * h := by omega
    obtain ⟨_, bd, _, _, _, _, _⟩ := Specie.Machines.Grammar.class_bools S.bools ((j + 1) * h) (by omega)
    rcases bd with h0 | h1
    ·
      have ho : t.main ((j + 1) * h) 2959 = 1 := by linarith
      have hl : t.pp ((j + 1) * h - 1) 3 = 1 := by
        rw [L.smlast]; have : ((j + 1) * h - 1) % h = h - 1 := by
          rw [show (j + 1) * h - 1 = j * h + (h - 1) by omega, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp [this]; omega
      have hp := pin_out_pred Pn.out_pred ((j + 1) * h - 1) (by omega) hl (by rw [show (j + 1) * h - 1 + 1 = (j + 1) * h by omega]; exact ho)
      rw [Specie.Machines.Grammar.del_const L (S.carries ogc305 (by simp)) j hj' hT _ (by omega) (by omega),
          out_const L S Pn j hj' hT _ (by omega) (by omega)] at hp
      obtain ⟨j0, jd, a, b, c, d, e, f⟩ := ih hj' hp
      refine ⟨j0, jd, a, b, by omega, d, fun i hi1 hi2 => ?_, f⟩
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · exact e i hi1 (by omega)
      · rw [show i = j + 1 by omega]; exact ⟨h0, ho⟩
    ·
      obtain ⟨j0, a, b, c, d⟩ := del_run L S Pn hT (j + 1) hj h1
      exact ⟨j0, j + 1, a, b, le_rfl, c, fun i hi1 hi2 => by omega, d⟩

/-- A lock segment is preceded by `DEL+ OUT*` from a segment whose predecessor is not a delete. -/
theorem shape_of_lock (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t)
    (htx : SatAll t [Specie.Extracted.TxVersion.ogc74])
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) (hpos : 1 ≤ js) (hlock : t.main (js * h) c_SLOCKW = 1) :
    ∃ j0 jd, Shape t h j0 jd js := by
  have h2 := L.two_le
  have hh : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hhp : js * h = (js - 1) * h + h := by have := Nat.succ_mul (js - 1) h; rw [Nat.succ_eq_add_one, show js - 1 + 1 = js by omega] at this; exact this
  have hl : t.pp (js * h - 1) 3 = 1 := by
    rw [L.smlast]; have : (js * h - 1) % h = h - 1 := by
      rw [show js * h - 1 = (js - 1) * h + (h - 1) by omega, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp [this]; omega
  have hend : t.main (js * h - 1) c_STXEW = 1 := by
    have g := (htx Specie.Extracted.TxVersion.ogc74 (by simp)).interior (js * h - 1) (by omega)
    exact Specie.Machines.TxVersion.lock_predecessor _ _ _ _ _ _ _ _ rfl hl (by rw [show js * h - 1 + 1 = js * h by omega]; exact hlock) g
  have hcls := pin_end_class Pn.end_class (js * h - 1) (by omega) hend
  have hj1 : (js - 1 + 1) * h ≤ segs * h := by rw [show js - 1 + 1 = js by omega]; omega
  have hb1 : (js - 1) * h ≤ js * h - 1 := by omega
  have hb2 : js * h - 1 < (js - 1 + 1) * h := by rw [show js - 1 + 1 = js by omega]; omega
  rw [Specie.Machines.Grammar.del_const L (S.carries ogc305 (by simp)) (js - 1) hj1 hT _ hb1 hb2,
      out_const L S Pn (js - 1) hj1 hT _ hb1 hb2] at hcls
  obtain ⟨j0, jd, a, b, c, d, e, f⟩ := walk L S Pn hT (js - 1) hj1 (by linarith)
  exact ⟨j0, jd, ⟨a, b, by omega, d, fun j h1 h2 => e j h1 (by omega), f, hlock⟩⟩

/-- Lock authorization with the shape derived from the segment pins. -/
theorem lock_authorized_of_lock {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P) (S : ParseSat t) (Pn : PinSat t)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hlock : t.main (js * h) c_SLOCKW = 1)
    (hsig : ∀ j0 jd, Shape t h j0 jd js → Specie.Machines.LockAuthorization.LockDigestWords t (j0 * h + 1) (js * h) h) :
    ∃ j0 jd, Shape t h j0 jd js ∧
      (let r0 := j0 * h; let a := j0 * h + 1; let s := js * h
       word t r0 1520 = Specie.Machines.MsgLane.txMessage E P (word t (s + 2) 2989)
       ∧ word t (s + 2) 2989 = (Specie.Machines.DigFold.digList t a (s + 2)).foldl P (word t a 2977)
       ∧ t.main a c_DIGIN_1 = 2 ∧ (∀ r, a ≤ r → r ≤ s - 1 → t.main r c_SLKTX = 1) ∧ t.main (s - 1) c_STXLOCKW = 1
       ∧ word t s 5396 ∈ Specie.Machines.DigFold.digList t a (s + 2) ∧ word t (s + 1) 5396 ∈ Specie.Machines.DigFold.digList t a (s + 2)
         ∧ word t (s + h - 2) 5396 ∈ Specie.Machines.DigFold.digList t a (s + 2)
       ∧ (∀ i, i < 12 → t.main s (5396 + i) = t.main s (12 + i))
       ∧ (∀ i, i < 12 → t.main (s + 1) (5396 + i) = t.main (s + 1) (12 + i))
       ∧ (∀ i, i < 12 → t.main (s + h - 2) (5396 + i) = t.main s i)
       ∧ t.main (s - 1) c_LKA = t.main s c_INO ∧ t.main (s - 1) c_LKA_1 = t.main s c_INO_1) := by
  have htx : SatAll t [Specie.Extracted.TxVersion.ogc74] := fun g hg => Pm.sat_tx_version g (by simp at hg; simp [hg])
  obtain ⟨j0, jd, Sh⟩ := shape_of_lock Pm.layout S Pn htx js hjs Pm.hT hpos hlock
  exact ⟨j0, jd, Sh, lock_authorized_of_shape Pm hnc S Sh hjs (hsig j0 jd Sh)⟩

end Specie.Machines.TxParse
