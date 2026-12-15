import Specie.Machines.V1Authorization
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Authorization of a bridge register transaction `DEL+ OUT+ REG`.

Proves the interpretation theorem for a register transaction, composed from the same
machine-extracted regions as the lock chain. The register segment's predecessor is an active
output, so the transaction shape is derived from the register segment alone. The signed message
is the tx message of the digest held into the register segment, the seed's version limb is 3,
and the register segment's executed chain word is part of the signed digest. The registration
fee is accounted for in `TxSums.tx_conservation`. Column numbers follow `V1Authorization`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

-- Gate names `ogcN` are pinned by exact expression (see the extracted gate identities
-- table), not by position; positional `gcN` names shift when constraints are added.
namespace Specie.V3

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Layout Specie.Machines.TxParse Specie.Machines.LockAuth Specie.Extracted.OpStructure

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- A register tx on segments j0..js: deletes j0..jd, outputs jd+1..js-1, register at js. -/
structure ShapeV3 (t : Trace) (h j0 jd js : Nat) : Prop where
  j0_pos : 1 ≤ j0
  j0_le : j0 ≤ jd
  jd_lt : jd < js
  del : ∀ j, j0 ≤ j → j ≤ jd → t.main (j * h) c_DEL = 1
  out : ∀ j, jd < j → j < js → t.main (j * h) c_DEL = 0 ∧ t.main (j * h) c_OUT = 1
  prev_not_del : t.main ((j0 - 1) * h) 2954 = 0
  reg : t.main (js * h) c_SREGW = 1

def toB {j0 jd js : Nat} (Sh : ShapeV3 t h j0 jd js) : SlfOwn.BShape t h j0 jd js :=
  ⟨Sh.j0_pos, Sh.j0_le, Sh.jd_lt, Sh.del, Sh.out, Sh.prev_not_del, Or.inr Sh.reg⟩

/-- The register shape DEL+ OUT+ is derived from the register segment alone. -/
theorem shape_of_register (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hreg_pred : Sat t ogc470)
    (hT : segs * h ≤ t.T) (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hreg : t.main (js * h) c_SREGW = 1) :
    ∃ j0 jd, ShapeV3 t h j0 jd js := by
  have h2 := L.two_le
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have e1 : (js - 1 + 1) * h = js * h := by rw [show js - 1 + 1 = js by omega]
  have hhq : js * h = (js - 1) * h + h := by have := Nat.succ_mul (js - 1) h; rw [Nat.succ_eq_add_one, show js - 1 + 1 = js by omega] at this; exact this
  have hpo : t.main (js * h) c_PREVOUT = 1 := by
    have := hreg_pred.row (js * h) (by omega); simp only [ogc470, hreg] at this; linarith
  obtain ⟨_, hcarry, _⟩ := Specie.Machines.Grammar.carries_of_prev_segment L S.carries (js - 1) (by rw [show js - 1 + 2 = js + 1 by omega]; exact hjs) hT
  rw [show js - 1 + 1 = js by omega] at hcarry
  have hout : t.main ((js - 1) * h) 2959 = 1 := by
    rw [← out_const L S Pn (js - 1) (by rw [e1]; omega) hT (js * h - 1) (by omega) (by omega), ← hcarry]; exact hpo
  have hins : t.main ((js - 1) * h) 2955 = 1 := by
    obtain ⟨_, _, bi, _⟩ := Specie.Machines.Grammar.class_bools S.bools ((js - 1) * h) (by omega)
    rcases bi with hi | hi
    · exfalso; have := Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def ((js - 1) * h) (by omega) hi; rw [this] at hout; exact zero_ne_one hout
    · exact hi
  have hdel : t.main ((js - 1) * h) 2954 = 0 := by
    obtain ⟨_, _, hdi⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition ((js - 1) * h) (by omega)
    rw [hins, mul_one] at hdi; exact hdi
  obtain ⟨j0, jd, hj0, hj0jd, hjdq, hd, ho, hprev⟩ := walk L S Pn hT (js - 1) (by rw [e1]; omega) (by rw [hdel, hout]; ring)
  have hjdlt : jd < js - 1 := by
    rcases Nat.lt_or_ge jd (js - 1) with hlt | hge
    · exact hlt
    · exfalso
      have hjd : jd = js - 1 := by omega
      have := hd jd hj0jd le_rfl; rw [hjd] at this; rw [this] at hdel; exact one_ne_zero hdel
  exact ⟨j0, jd, ⟨hj0, hj0jd, by omega, hd, fun j h1 h3 => ho j h1 (by omega), hprev, hreg⟩⟩

theorem v3_no_start_in_window (L : Layout segs h t.pp) (S : ParseSat t)
    {j0 jd js : Nat} (Sh : ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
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
      · by_cases hjs'' : j = js
        · have hd0 : t.main (j * h) c_DEL = 0 := by rw [hjs'']; exact (SlfOwn.bridge_class S (js * h) (by omega) (Or.inr Sh.reg)).1
          rw [hd0]; ring
        · rw [(Sh.out j (by omega) (by omega)).1]; ring
    rw [hrst, hst, hstx0]; constructor <;> ring

theorem v3_tx_start (L : Layout segs h t.pp) (S : ParseSat t) {j0 jd js : Nat} (Sh : ShapeV3 t h j0 jd js)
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

theorem v3_reset_row (L : Layout segs h t.pp) (S : ParseSat t) (hsl : ∀ r, r < t.T → t.main r c_SLF = 0 ∨ t.main r c_SLF = 1)
    {j0 jd js : Nat} (Sh : ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    t.main (j0 * h + 1) c_SDIGRST = 1 ∧ t.main (j0 * h + 1) c_SDIGFOLD ≠ 0 := by
  have h2 := L.two_le
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hh0 : (j0 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j0 + 1 ≤ js + 1)) hjs
  have hhj : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
  have hsc1 := V1.sc1_of L j0 hh0
  obtain ⟨hst, _⟩ := v3_tx_start L S Sh hjs hT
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

theorem v3_window_continues (L : Layout segs h t.pp) (S : ParseSat t) {j0 jd js : Nat} (Sh : ShapeV3 t h j0 jd js)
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

theorem register_rows (L : Layout segs h t.pp) (S : ParseSat t) {j0 jd js : Nat} (Sh : ShapeV3 t h j0 jd js)
    (hjs : (js + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ j, j < h → t.main (js * h + j) c_SREGW = 1 ∧ t.main (js * h + j) c_SLOCKW = 0 := by
  have h2 := L.two_le
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  intro j hj
  have hg := Specie.Machines.Grammar.reg_const L S.hold_reg js hjs hT (js * h + j) (by omega) (by omega)
  have hl := Specie.Machines.Grammar.lock_const L S.hold_lock js hjs hT (js * h + j) (by omega) (by omega)
  rw [hg, hl, Sh.reg]
  refine ⟨rfl, ?_⟩
  obtain ⟨ba, bd, bi, bm, bl, _, br⟩ := Specie.Machines.Grammar.class_bools S.bools (js * h) (by omega)
  have hp := Specie.Machines.Grammar.partition S.partition (js * h) (by omega)
  rcases ba with ha | ha <;> rcases bd with hd | hd <;> rcases bi with hi | hi <;> rcases bm with hm | hm <;> rcases bl with hl' | hl' <;>
    first | exact hl' | (exfalso; rw [ha, hd, hi, hm, hl', Sh.reg] at hp; norm_num at hp)

theorem register_authorized (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P) (S : ParseSat t) (Pn : PinSat t)
    (V : V1.V1Sat t) (H : SlfOwn.HostSat t) {j0 jd js : Nat} (Sh : ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    let r0 := j0 * h; let a := j0 * h + 1; let s := js * h
    word t r0 1520 = Specie.Machines.MsgLane.txMessage E P (word t (s + 2) 2989)
    ∧ word t (s + 2) 2989 = (Specie.Machines.DigFold.digList t a (s + 2)).foldl P (word t a 2977)
    ∧ t.main a c_DIGIN_1 = 3 ∧ (∀ r, a ≤ r → r ≤ s - 1 → t.main r c_SRGTX = 1 ∧ t.main r c_SLKTX = 0) ∧ t.main (s - 1) c_STXEW = 1
    ∧ word t s 5396 ∈ Specie.Machines.DigFold.digList t a (s + 2)
    ∧ (∀ i, i < 12 → t.main s (5396 + i) = t.main s (12 + i)) := by
  intro r0 a s
  have L := Pm.layout
  have hT := Pm.hT
  have h19 := Pm.h19
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hhq : js * h = (js - 1) * h + h := by have := Nat.succ_mul (js - 1) h; rw [Nat.succ_eq_add_one, show js - 1 + 1 = js by omega] at this; exact this
  have hj0s : j0 * h + h ≤ js * h := by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega); have : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h; omega
  have hT0 : 0 < t.T := by omega
  have sat_lane : SatAll t Specie.Machines.MsgLane.laneGates := (Specie.Machines.MsgLaneLift.lane_lift Pm.prime Pm.lane_canon Pm.lane_mod).1
  have hmod : ∀ j, j < h → (s + j) % h = j := by
    intro j hj; rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  have hrows := register_rows L S Sh hjs hT
  have hl : t.pp (s - 1) 3 = 1 := by
    have := V1.smlast_of L (js - 1) (by rw [show js - 1 + 1 = js by omega]; omega)
    rw [show (js - 1 + 1) * h - 1 = s - 1 by rw [show js - 1 + 1 = js by omega]] at this; exact this
  have hpo : t.main s c_PREVOUT = 1 := by
    have hr0 : t.main s c_SREGW = 1 := (hrows 0 (by omega)).1
    have := H.reg_pred.row s (by omega); simp only [ogc470, Sh.reg, hr0] at this; linarith
  obtain ⟨_, hcarry, _⟩ := Specie.Machines.Grammar.carries_of_prev_segment L S.carries (js - 1) (by rw [show js - 1 + 2 = js + 1 by omega]; exact hjs) hT
  rw [show js - 1 + 1 = js by omega] at hcarry
  have houte : t.main (s - 1) c_OUT = 1 := by rw [← hcarry]; exact hpo
  have hnext0 : t.main s c_OUT = 0 := (SlfOwn.bridge_class S s (by omega) (Or.inr Sh.reg)).2
  have hmk : t.main (s - 1) c_STXLOCKW = t.main (s - 1) c_STXEW * t.main (s - 1) c_SLKTX :=
    Specie.Machines.TxVersion.marker _ _ _ _ _ _ _ _ (V.marker.row (s - 1) (by omega))
  have hend : t.main (s - 1) c_STXEW = 1 := by
    have g := V.stxe_def.interior (s - 1) (by omega)
    simp only [Specie.Extracted.TxVersion.ogc75, hl] at g
    rw [show s - 1 + 1 = s by omega, hnext0, houte] at g; linarith
  have hrg_e : t.main (s - 1) c_SRGTX = 1 := by
    have g := V.reg_converse.interior (s - 1) (by omega)
    simp only [Specie.Extracted.TxVersion.ogc71, hend] at g
    rw [show s - 1 + 1 = s by omega, Sh.reg] at g; linarith
  have hcont := v3_window_continues L S Sh hjs hT
  have ha_e : a ≤ s - 1 := by omega
  have hcr := V1.srgtx_const L V a (s - 1) ha_e (by omega) hT (fun r h1 h2 hs => hcont r h1 h2 hs)
  have hver : ∀ r, a ≤ r → r ≤ s - 1 → t.main r c_SRGTX = 1 ∧ t.main r c_SLKTX = 0 := by
    intro r h1 h2
    have hr : t.main r c_SRGTX = 1 := by rw [hcr r h1 h2, ← hcr (s - 1) ha_e le_rfl]; exact hrg_e
    refine ⟨hr, ?_⟩
    have hex := Specie.Machines.TxVersion.exclusive _ _ _ _ _ _ _ _ ((Pm.sat_tx_version Specie.Extracted.TxVersion.ogc104 (by simp)).row r (by omega))
    rw [hr] at hex; linarith
  obtain ⟨hrst, hfa⟩ := v3_reset_row L S Pm.slf_bool Sh hjs hT
  have hseed := Specie.Machines.W0Mux.seed_version_limb _ _ _ _ _ _ _ _ hrst (Pm.sat_w0_mux.row a (by omega))
  obtain ⟨hrg_a, hlk_a⟩ := hver a le_rfl ha_e
  have hiii : t.main a c_DIGIN_1 = 3 := by rw [hseed, hrg_a, hlk_a]; ring
  have hslo1 : t.main (s + 1) c_SLO_SEG = 1 := by
    have hsc1 : t.pp (s + 1) 1 = 1 := by rw [L.sc1]; simp [hmod 1 (by omega)]; omega
    have hout1 : t.main (s + 1) c_OUT = 0 := by rw [out_const L S Pn js hjs hT (s + 1) (by omega) (by omega)]; exact hnext0
    have hnl : t.main (s + 1) c_SLASTOUT = 0 := by
      have g := V.slastout_def.row (s + 1) (by omega); simp only [Specie.Extracted.SlastOut.ogc52] at g; rw [hout1] at g; linarith
    have hg := (Pm.sat_slo_seg Specie.Extracted.SloSeg.ogc13 (by simp)).row (s + 1) (by omega)
    have hr1a : t.main (s + 1) c_SREGW = 1 := (hrows 1 (by omega)).1
    have hr1b : t.main (s + 1) c_SLOCKW = 0 := (hrows 1 (by omega)).2
    simp only [Specie.Extracted.SloSeg.ogc13, hsc1, hnl, hr1a, hr1b] at hg; linarith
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
  have hslo : ∀ j, j ≤ 16 → t.main (s + 2 + j) c_SLO_SEG = 1 := by
    intro j hj; rw [show s + 2 + j = s + (2 + j) by omega]; exact hslo_all (2 + j) (by omega) (by omega)
  obtain ⟨hstart, hsc0⟩ := v3_tx_start L S Sh hjs hT
  have hnostart : ∀ q, r0 < q → q ≤ s + 18 → t.main q c_STXSW * t.pp q 0 = 0 := by
    intro q hq1 hq2
    by_cases hqa : q = j0 * h + 1
    · subst hqa; have : t.pp (j0 * h + 1) 0 = 0 := by
        rw [L.sc0]; rw [if_neg]; intro hc; have := hc.2; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at this; omega
      rw [this]; ring
    · exact (v3_no_start_in_window L S Sh hjs hT q (by omega) (by omega)).1
  have hlane := Specie.Machines.MsgLane.signed_message_is_tx_message L Pm.perm_expand Pm.perm_mfold sat_lane h19 s (Nat.mul_mod_left js h) (by omega) hT hslo
  have hc := Specie.Machines.MsgLane.txmsg_const sat_lane r0 (by omega) hstart hsc0 (s + 18) (by omega) (by omega) hnostart
  have hi : word t r0 1520 = Specie.Machines.MsgLane.txMessage E P (word t (s + 2) 2989) := by rw [← hc, hlane]
  have hnorst : ∀ q, a < q → q < s + 2 → t.main q c_SDIGRST = 0 := fun q hq1 hq2 =>
    (v3_no_start_in_window L S Sh hjs hT q hq1 (by omega)).2
  have hii := Specie.Machines.DigFold.digacc_model Pm.perm_dig Pm.sat_dig a hfa (s + 2) (by omega) (by omega) hnorst
  have prev : js - 1 + 1 = js := by omega
  have room : (js-1+2)*h ≤ segs*h := by simpa [show js-1+2 = js+1 by omega] using hjs
  have row := SlfOwn.signed_row_for_successor H L hT (js-1) 2 room (by omega)
  let f := (js-1)*h+2
  have modF : f % h = 2 := by dsimp [f]; rw [Nat.mul_comm (js-1) h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have first : a ≤ f := by
    have := Nat.mul_le_mul_right h (show j0 ≤ js-1 by omega)
    dsimp [a, f]; omega
  have fToS : f < s := by dsimp [f, s]; omega
  have lock0 : t.main s c_SLOCKW = 0 := by simpa using (hrows 0 (by omega)).2
  have hit : t.main f c_SLF = 1 := by
    change t.main f c_SLF = _ at row
    rw [prev] at row
    change t.main f c_SLF = (t.main s c_SLOCKW + t.main s c_SREGW) * _ at row
    simpa [L.p2, L.p3, L.p4, modF, show 5 ≤ h by omega, show f < segs*h by omega,
      lock0, show t.main s c_SREGW = 1 from Sh.reg, f] using row
  have correspondence := (SlfOwn.bridge_words_positional H L S Pn V.bridgeVersion hT (by omega)
    Pm.perm_lock hnc Pm.sat_bridge (js-1) room).1
  rw [prev] at correspondence
  have wordEq : word t f 3431 = word t s 5396 := correspondence (by rw [Sh.reg, lock0]; decide)
  have foldRow := Specie.Machines.DigFold.slf_row_is_fold_row Pm.sat_anydel f (by omega)
    (by omega) (Pm.slf_bool f (by omega)) (Pm.fold_term_nonneg f (by omega))
  have hiv := Specie.Machines.DigFold.digList_mem f a first foldRow (s+2) (by omega)
  rw [wordEq] at hiv
  have hsc0s : t.pp s 0 = 1 := by rw [L.sc0, if_pos ⟨by omega, Nat.mul_mod_left js h⟩]
  have hv := Specie.Machines.LockContent.register_chain_word_pinned (fun g hg => Pm.sat_lock_content g (by
      simp at hg; rcases hg with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h])) s (by omega) hsc0s Sh.reg
  exact ⟨hi, hii, hiii, hver, hend, hiv, hv⟩

/-- Register authorization follows from the register segment alone; the shape is derived. -/
theorem register_authorized_of_segment (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P) (S : ParseSat t) (Pn : PinSat t)
    (V : V1.V1Sat t) (H : SlfOwn.HostSat t) (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js)
    (hreg : t.main (js * h) c_SREGW = 1) :
    ∃ j0 jd, ShapeV3 t h j0 jd js ∧
      (word t (j0 * h) 1520 = Specie.Machines.MsgLane.txMessage E P (word t (js * h + 2) 2989)
       ∧ word t (js * h + 2) 2989 = (Specie.Machines.DigFold.digList t (j0 * h + 1) (js * h + 2)).foldl P (word t (j0 * h + 1) 2977)
       ∧ t.main (j0 * h + 1) c_DIGIN_1 = 3 ∧ (∀ r, j0 * h + 1 ≤ r → r ≤ js * h - 1 → t.main r c_SRGTX = 1 ∧ t.main r c_SLKTX = 0)
       ∧ t.main (js * h - 1) c_STXEW = 1
       ∧ word t (js * h) 5396 ∈ Specie.Machines.DigFold.digList t (j0 * h + 1) (js * h + 2)
       ∧ (∀ i, i < 12 → t.main (js * h) (5396 + i) = t.main (js * h) (12 + i))) := by
  obtain ⟨j0, jd, Sh⟩ := shape_of_register Pm.layout S Pn H.reg_pred Pm.hT js hjs hpos hreg
  exact ⟨j0, jd, Sh, register_authorized Pm hnc S Pn V H Sh hjs⟩

end Specie.V3
