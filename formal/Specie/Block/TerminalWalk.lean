import Specie.Machines.TxWindows
import Specie.Block.WindowSides
import Specie.Block.LaneActivity
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Classifies the terminal segment of a delete run in a block trace, for all three lane versions.
From a delete segment it walks back to the transaction start and forward through the delete run
and the output run, then reads the successor's two bridge selectors to decide the version: spend
(lane on the final output), bridge lock, or bridge register (lane on the trailing bridge segment).
It assembles the versioned shapes, derives lane activity and the no-reset intervals from them, and
returns the one unclassifiable case (a spend with no outputs) as data rather than assuming it away.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.TerminalWalk

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Layout Specie.AuthModP

variable {t : Trace} {P : Word → Word → Word} {E : Word → Specie.Machines.MsgLane.Lanes} {segs h : Nat}

/-- Which segment the AIR runs the lane on: final output, bridge lock, or bridge register. -/
inductive Kind where
  | spend
  | lock
  | register
deriving DecidableEq

/-- From a delete segment: tx start, delete run, output run, and the version-deciding successor. -/
theorem terminal_of_delete (M : ModPremises t segs h E P)
    (jsel : Nat) (hjs : (jsel + 1) * h ≤ segs * h) (hd : t.main (jsel * h) c_DEL = 1) :
    ∃ (j0 jd je : Nat) (k : Kind),
      1 ≤ j0 ∧ j0 ≤ jsel ∧ jsel ≤ jd ∧ jd ≤ je ∧ (je + 1) * h ≤ segs * h
      ∧ (∀ i, j0 ≤ i → i ≤ jd → t.main (i * h) c_DEL = 1)
      ∧ t.main ((jd + 1) * h) 2954 = 0
      ∧ (∀ i, jd < i → i ≤ je → t.main (i * h) c_DEL = 0 ∧ t.main (i * h) c_OUT = 1)
      ∧ t.main ((je + 1) * h) 2959 = 0
      ∧ t.main (j0 * h) c_STXSW = 1
      ∧ t.main ((j0 - 1) * h) 2954 = 0
      ∧ (∀ j', j0 < j' → j' ≤ jsel → t.main (j' * h) c_STXSW = 0)
      ∧ (k = Kind.spend → t.main ((je + 1) * h) 4374 = 0 ∧ t.main ((je + 1) * h) 4376 = 0)
      ∧ (k = Kind.lock → t.main ((je + 1) * h) 4374 = 1 ∧ (je + 2) * h ≤ segs * h)
      ∧ (k = Kind.register → t.main ((je + 1) * h) 4376 = 1 ∧ (je + 2) * h ≤ segs * h) := by
  obtain ⟨j0, hj01, hj0s, hdels, hprev, hstart, hnostart⟩ := Specie.Machines.TxWindows.start_of_del M jsel hjs hd
  obtain ⟨jd, hjd, hjdb, hdelrun, hdnext⟩ :=
    Specie.Machines.TxWindows.del_run_fwd M segs jsel (by omega) hjs hd
  obtain ⟨je, hje, hjeb, houtrun, honext⟩ :=
    Specie.Machines.TxWindows.out_run_fwd M segs jd (by omega) (by omega) hjdb
  have hdelall : ∀ i, j0 ≤ i → i ≤ jd → t.main (i * h) c_DEL = 1 := by
    intro i hi1 hi2
    rcases Nat.lt_or_ge jsel i with hgt | hle
    · exact hdelrun i (by omega) hi2
    · exact hdels i hi1 hle
  have hreal_of_sel : ∀ j, j * h < t.T →
      (t.main (j * h) c_SLOCKW = 1 ∨ t.main (j * h) c_SREGW = 1) → (j + 1) * h ≤ segs * h := by
    intro j hjT hsel
    have hpart := Specie.Machines.Grammar.partition (parseSat M).partition (j * h) hjT
    have hdel := (bools M).b 2954 (by decide) (j * h) hjT
    have hins := (bools M).b 2955 (by decide) (j * h) hjT
    have hmat := (bools M).b 2969 (by decide) (j * h) hjT
    have hlkb := (bools M).b 4374 (by decide) (j * h) hjT
    have hrgb := (bools M).b 4376 (by decide) (j * h) hjT
    have hjlt : j * h < segs * h := by
      by_contra hge
      have htail := Specie.Machines.DerivedRanges.isact_tail (canon M) M.layout M.deriv M.hpos (j * h - segs * h)
        (by omega)
      rw [show segs * h + (j * h - segs * h) = j * h by omega] at htail
      rcases hsel with hs | hs <;> rcases hdel with hd | hd <;> rcases hins with hi | hi <;>
        rcases hmat with hm | hm <;> rcases hlkb with hb1 | hb1 <;> rcases hrgb with hb2 | hb2 <;> omega
    have hh : 0 < h := by have := M.layout.two_le; omega
    have hjs : j < segs := by
      by_contra hc
      have : segs * h ≤ j * h := Nat.mul_le_mul_right h (by omega)
      omega
    exact Nat.mul_le_mul_right h (by omega)
  by_cases hlk : t.main ((je + 1) * h) 4374 = 1
  · exact ⟨j0, jd, je, Kind.lock, hj01, hj0s, hjd, hje, hjeb,
      hdelall, hdnext, houtrun, honext, hstart, hprev, hnostart,
      by intro hk; exact absurd hk (by simp),
      fun _ => ⟨hlk, hreal_of_sel (je + 1) (lt_of_le_of_lt hjeb M.hpad) (Or.inl hlk)⟩,
      by intro hk; exact absurd hk (by simp)⟩
  · by_cases hrg : t.main ((je + 1) * h) 4376 = 1
    · exact ⟨j0, jd, je, Kind.register, hj01, hj0s, hjd, hje, hjeb,
        hdelall, hdnext, houtrun, honext, hstart, hprev, hnostart,
        by intro hk; exact absurd hk (by simp), by intro hk; exact absurd hk (by simp),
        fun _ => ⟨hrg, hreal_of_sel (je + 1) (lt_of_le_of_lt hjeb M.hpad) (Or.inr hrg)⟩⟩
    ·
      have hlk0 : t.main ((je + 1) * h) 4374 = 0 := by
        rcases (bools M).b 4374 (by decide) ((je + 1) * h) (lt_of_le_of_lt hjeb M.hpad) with h | h
        · exact h
        · exact absurd h hlk
      have hrg0 : t.main ((je + 1) * h) 4376 = 0 := by
        rcases (bools M).b 4376 (by decide) ((je + 1) * h) (lt_of_le_of_lt hjeb M.hpad) with h | h
        · exact h
        · exact absurd h hrg
      exact ⟨j0, jd, je, Kind.spend, hj01, hj0s, hjd, hje, hjeb,
        hdelall, hdnext, houtrun, honext, hstart, hprev, hnostart,
        fun _ => ⟨hlk0, hrg0⟩, by intro hk; exact absurd hk (by simp), by intro hk; exact absurd hk (by simp)⟩

/-- The lane segment row index selected for each version. -/
def laneOf (h je : Nat) : Kind → Nat
  | Kind.spend => je * h
  | Kind.lock => (je + 1) * h
  | Kind.register => (je + 1) * h

theorem laneOf_aligned (h je : Nat) (k : Kind) : (laneOf h je k) % h = 0 := by
  cases k <;> simp only [laneOf] <;> exact Nat.mul_mod_left _ _


/-- A shape of the right version containing the selected delete, with the lane segment in range. -/
def Selected (t : Trace) (h segs jsel : Nat) : Prop :=
  (∃ j0 jd je, V1.ShapeV1 t h j0 jd je ∧ (j0 ≤ jsel ∧ jsel ≤ jd) ∧ (je + 1) * h ≤ segs * h)
  ∨ (∃ j0 jd js, Specie.Machines.TxParse.Shape t h j0 jd js ∧ (j0 ≤ jsel ∧ jsel ≤ jd) ∧ (js + 1) * h ≤ segs * h)
  ∨ (∃ j0 jd js, V3.ShapeV3 t h j0 jd js ∧ (j0 ≤ jsel ∧ jsel ≤ jd) ∧ (js + 1) * h ≤ segs * h)

/-- The delete run is followed by neither an output nor a bridge segment. -/
def ZeroOutputSpend (t : Trace) (h segs jsel : Nat) : Prop :=
  ∃ j0 jd, 1 ≤ j0 ∧ (jd + 1) * h ≤ segs * h
    ∧ t.main (j0 * h) c_STXSW = 1 ∧ t.main ((j0 - 1) * h) 2954 = 0
    ∧ (∀ i, j0 ≤ i → i ≤ jd → t.main (i * h) c_DEL = 1) ∧ (j0 ≤ jsel ∧ jsel ≤ jd)
    ∧ t.main ((jd + 1) * h) 2954 = 0 ∧ t.main ((jd + 1) * h) 2959 = 0
    ∧ t.main ((jd + 1) * h) 4374 = 0 ∧ t.main ((jd + 1) * h) 4376 = 0

/-- Every selected delete yields a versioned shape or the named zero-output spend. -/
theorem shape_of_delete (M : ModPremises t segs h E P)
    (jsel : Nat) (hjs : (jsel + 1) * h ≤ segs * h) (hd : t.main (jsel * h) c_DEL = 1) :
    Selected t h segs jsel ∨ ZeroOutputSpend t h segs jsel := by
  obtain ⟨j0, jd, je, k, hj01, hj0s, hjd, hje, hjeb, hdelall, hdnext, houtrun, honext, hstart,
    hprev, hnostart, hsp, hlk, hrg⟩ := terminal_of_delete M jsel hjs hd
  cases k with
  | lock =>
    obtain ⟨hlkv, hreal⟩ := hlk rfl
    exact Or.inl (Or.inr (Or.inl ⟨j0, jd, je + 1,
      ⟨hj01, le_trans hj0s hjd, by omega, hdelall,
        fun j hj1 hj2 => houtrun j hj1 (by omega), hprev, hlkv⟩,
      ⟨hj0s, hjd⟩, hreal⟩))
  | register =>
    obtain ⟨hrgv, hreal⟩ := hrg rfl
    exact Or.inl (Or.inr (Or.inr ⟨j0, jd, je + 1,
      ⟨hj01, le_trans hj0s hjd, by omega, hdelall,
        fun j hj1 hj2 => houtrun j hj1 (by omega), hprev, hrgv⟩,
      ⟨hj0s, hjd⟩, hreal⟩))
  | spend =>
    obtain ⟨hlk0, hrg0⟩ := hsp rfl
    rcases Nat.lt_or_ge jd je with hlt | hge
    · exact Or.inl (Or.inl ⟨j0, jd, je,
        ⟨hj01, le_trans hj0s hjd, hlt, hdelall, houtrun, hprev, honext, ⟨hlk0, hrg0⟩⟩,
        ⟨hj0s, hjd⟩, hjeb⟩)
    · have hje' : jd = je := by omega
      refine Or.inr ⟨j0, jd, hj01, by rw [hje']; exact hjeb, hstart, hprev, hdelall, ⟨hj0s, hjd⟩,
        hdnext, ?_, ?_, ?_⟩
      · rw [hje']; exact honext
      · rw [hje']; exact hlk0
      · rw [hje']; exact hrg0

/-- Lane activity for the spend version, from the selected shape. -/
theorem slo_of_spend_selection (M : ModPremises t segs h E P)
    (Sp : Specie.Machines.TxParse.ParseSat t) (Pn : Specie.Machines.TxParse.PinSat t) (Vs : V1.V1Sat t) (Hh : SlfOwn.HostSat t)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    (je * h) % h = 0 ∧ je * h + h ≤ segs * h
      ∧ ∀ j, j ≤ 16 → t.main (je * h + 2 + j) c_SLO_SEG = 1 := by
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  refine ⟨Nat.mul_mod_left je h, by omega, ?_⟩
  exact V1.v1_lane_active (premises M) Sp Pn Vs Hh Sh hje (lt_of_le_of_lt hje M.hpad)

/-- Lane activity for the bridge-lock version, from the selected shape. -/
theorem slo_of_lock_selection (M : ModPremises t segs h E P)
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    (js * h) % h = 0 ∧ js * h + h ≤ segs * h
      ∧ ∀ j, j ≤ 16 → t.main (js * h + 2 + j) c_SLO_SEG = 1 := by
  have Pm := premises M
  have h2 := M.layout.two_le
  have h19 := Pm.h19
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hrows := Specie.Machines.TxParse.lock_rows M.layout (parseSat M) Sh hjs (hT M)
  obtain ⟨hlk1, hrg1⟩ := hrows 1 (by omega)
  have hnolast : t.main (js * h + 1) c_SLASTOUT = 0 :=
    Specie.Machines.SlastOut.slastout_zero_of_lock t (js * h + 1) (by have := M.hpad; omega)
      (Pm.sat_slastout _ (by simp)) (Pm.sat_slastout _ (by simp)) (Pm.sat_slastout _ (by simp))
      (Pm.sat_slastout _ (by simp)) (Pm.sat_op_bools _ (by simp)) (Pm.sat_op_bools _ (by simp))
      (Pm.sat_op_bools _ (by simp)) Pm.sat_isact_bool hlk1
  refine ⟨Nat.mul_mod_left js h, by omega, ?_⟩
  exact Specie.Block.LaneActivity.slo_of_bridge Pm (js * h) (Nat.mul_mod_left js h) (by omega)
    (Or.inl ⟨hlk1, hrg1⟩) hnolast

/-- Lane activity for the bridge-register version, from the selected shape. -/
theorem slo_of_register_selection (M : ModPremises t segs h E P)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    (js * h) % h = 0 ∧ js * h + h ≤ segs * h
      ∧ ∀ j, j ≤ 16 → t.main (js * h + 2 + j) c_SLO_SEG = 1 := by
  have Pm := premises M
  have h2 := M.layout.two_le
  have h19 := Pm.h19
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hrows := V3.register_rows M.layout (parseSat M) Sh hjs (hT M)
  obtain ⟨hrg1, hlk1⟩ := hrows 1 (by omega)
  have hout0 : t.main (js * h) c_OUT = 0 :=
    (SlfOwn.bridge_class (parseSat M) (js * h) (by have := M.hpad; omega) (Or.inr Sh.reg)).2
  have hout1 : t.main (js * h + 1) c_OUT = 0 := by
    rw [Specie.Machines.TxParse.out_const M.layout (parseSat M) (pinSat M) js hjs (hT M) (js * h + 1)
      (by omega) (by omega)]
    exact hout0
  have hnolast : t.main (js * h + 1) c_SLASTOUT = 0 := by
    have g := (v1Sat M).slastout_def.row (js * h + 1) (by have := M.hpad; omega)
    simp only [Specie.Extracted.SlastOut.ogc52] at g
    rw [hout1] at g; linarith
  refine ⟨Nat.mul_mod_left js h, by omega, ?_⟩
  exact Specie.Block.LaneActivity.slo_of_bridge Pm (js * h) (Nat.mul_mod_left js h) (by omega)
    (Or.inr ⟨hlk1, hrg1⟩) hnolast


/-- The transaction-start reset does not fire at a segment's offset 1. -/
theorem no_reset_at_offset1 (M : ModPremises t segs h E P) (j0 : Nat) :
    t.main (j0 * h + 1) c_STXSW * t.pp (j0 * h + 1) 0 = 0 := by
  have h2 := M.layout.two_le
  have hmod : (j0 * h + 1) % h = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hz : t.pp (j0 * h + 1) 0 = 0 := by rw [M.layout.sc0, if_neg (by simp [hmod])]
  rw [hz]; ring

/-- No-reset intervals for a spend window whose lane is the final output. -/
theorem no_reset_v1 (M : ModPremises t segs h E P)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (jsel : Nat) (hj0 : j0 ≤ jsel) (hjd : jsel ≤ jd) :
    (∀ r, j0 * h < r → r ≤ jsel * h → t.main r c_STXSW * t.pp r 0 = 0)
    ∧ (∀ r, j0 * h < r → r ≤ je * h + 18 → t.main r c_STXSW * t.pp r 0 = 0) := by
  have h2 := M.layout.two_le
  have h19 := (premises M).h19
  have hjdlt := Sh.jd_lt
  have hhse : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hmono : jsel * h ≤ je * h := Nat.mul_le_mul_right h (by omega)
  have key : ∀ r, j0 * h < r → r < (je + 1) * h → t.main r c_STXSW * t.pp r 0 = 0 := by
    intro r hr1 hr2
    rcases Nat.lt_or_ge (j0 * h + 1) r with hgt | hle
    · exact (V1.v1_no_start_in_window M.layout (parseSat M) Sh hje (hT M) r hgt hr2).1
    · have : r = j0 * h + 1 := by omega
      rw [this]; exact no_reset_at_offset1 M j0
  exact ⟨fun r h1 h2' => key r h1 (by omega), fun r h1 h2' => key r h1 (by omega)⟩

/-- No-reset intervals for a bridge-lock window, with the lane at the lock segment. -/
theorem no_reset_v2 (M : ModPremises t segs h E P)
    {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (jsel : Nat) (hj0 : j0 ≤ jsel) (hjd : jsel ≤ jd) :
    (∀ r, j0 * h < r → r ≤ jsel * h → t.main r c_STXSW * t.pp r 0 = 0)
    ∧ (∀ r, j0 * h < r → r ≤ js * h + 18 → t.main r c_STXSW * t.pp r 0 = 0) := by
  have h2 := M.layout.two_le
  have h19 := (premises M).h19
  have hjdlt := Sh.jd_lt
  have hhse : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hmono : jsel * h ≤ js * h := Nat.mul_le_mul_right h (by omega)
  have key : ∀ r, j0 * h < r → r < (js + 1) * h → t.main r c_STXSW * t.pp r 0 = 0 := by
    intro r hr1 hr2
    rcases Nat.lt_or_ge (j0 * h + 1) r with hgt | hle
    · exact (Specie.Machines.TxParse.no_start_in_window M.layout (parseSat M) Sh hjs (hT M) r hgt hr2).1
    · have : r = j0 * h + 1 := by omega
      rw [this]; exact no_reset_at_offset1 M j0
  exact ⟨fun r h1 h2' => key r h1 (by omega), fun r h1 h2' => key r h1 (by omega)⟩

/-- No-reset intervals for a bridge-register window. -/
theorem no_reset_v3 (M : ModPremises t segs h E P)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h)
    (jsel : Nat) (hj0 : j0 ≤ jsel) (hjd : jsel ≤ jd) :
    (∀ r, j0 * h < r → r ≤ jsel * h → t.main r c_STXSW * t.pp r 0 = 0)
    ∧ (∀ r, j0 * h < r → r ≤ js * h + 18 → t.main r c_STXSW * t.pp r 0 = 0) := by
  have h2 := M.layout.two_le
  have h19 := (premises M).h19
  have hjdlt := Sh.jd_lt
  have hhse : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hmono : jsel * h ≤ js * h := Nat.mul_le_mul_right h (by omega)
  have key : ∀ r, j0 * h < r → r < (js + 1) * h → t.main r c_STXSW * t.pp r 0 = 0 := by
    intro r hr1 hr2
    rcases Nat.lt_or_ge (j0 * h + 1) r with hgt | hle
    · exact (V3.v3_no_start_in_window M.layout (parseSat M) Sh hjs (hT M) r hgt hr2).1
    · have : r = j0 * h + 1 := by omega
      rw [this]; exact no_reset_at_offset1 M j0
  exact ⟨fun r h1 h2' => key r h1 (by omega), fun r h1 h2' => key r h1 (by omega)⟩


/-- The successor of a zero-output delete run is inactive, matured insert, release, or coinbase 2. -/
theorem zeroOutputSpend_successor (M : ModPremises t segs h E P) {jsel : Nat}
    (Z : ZeroOutputSpend t h segs jsel) :
    ∃ jd, (jd + 1) * h ≤ segs * h
      ∧ (t.main ((jd + 1) * h) 2953 = 0
        ∨ t.main ((jd + 1) * h) 2969 = 1
        ∨ t.main ((jd + 1) * h) 4375 = 1
        ∨ t.main ((jd + 1) * h) 4608 = 1) := by
  obtain ⟨j0, jd, hj01, hjdb, hstart, hprev, hdels, hins, hndel, hnout, hnlk, hnrg⟩ := Z
  have h2 := M.layout.two_le
  refine ⟨jd, hjdb, ?_⟩
  have hhs : (jd + 1) * h = jd * h + h := Nat.succ_mul jd h
  have hrT : (jd + 1) * h < t.T := lt_of_le_of_lt hjdb M.hpad
  have hpart := Specie.Machines.Grammar.partition (parseSat M).partition ((jd + 1) * h) hrT
  have hgo := Specie.Machines.Grammar.out_def (parseSat M).out_def ((jd + 1) * h) hrT
  have hins' := (bools M).b 2955 (by decide) ((jd + 1) * h) hrT
  have hmat := (bools M).b 2969 (by decide) ((jd + 1) * h) hrT
  have hia := (bools M).b 2953 (by decide) ((jd + 1) * h) hrT
  have hrel := (bools M).b 4375 (by decide) ((jd + 1) * h) hrT
  have hcb2 := (bools M).b 4608 (by decide) ((jd + 1) * h) hrT
  have hscb : t.pp ((jd + 1) * h) 6 = 0 := by
    rw [M.layout.scb, if_neg (by
      have : j0 ≤ jd := hins.1.trans hins.2
      have : h ≤ jd * h := Nat.le_mul_of_pos_left h (by omega)
      omega)]
  rcases hins' with hi | hi
  ·
    rcases hmat with hm | hm
    · exact Or.inl (by rcases hia with ha | ha <;> omega)
    · exact Or.inr (Or.inl hm)
  ·
    rw [hnout, hi, hscb] at hgo
    simp only [one_mul, sub_zero] at hgo
    rcases hrel with hr | hr
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [hr] at hgo; linarith
    · exact Or.inr (Or.inr (Or.inl hr))

end Specie.Block.TerminalWalk
