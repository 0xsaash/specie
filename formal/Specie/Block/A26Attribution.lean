import Specie.Block.A26NoEnd
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Attribution: every transaction end belongs to an open transaction.
The start/end count identity (`#starts = #ends` at the last real row) is global, so it cannot rule
out a local deficit of one start without an end. This file ties ends to starts with a one-sided
invariant `InvK`: ends never run ahead of starts, and a delete or output segment is part of an
open transaction. It rests on two contiguity pins: an end sits on a delete or output segment
(`gc445`), and an output's predecessor is a delete or output (`gc372`). A deficit constant `k`
carries through every step, so a missing end from an unterminated delete run is permanent and
`ZeroOutputSpend` is refuted. `OUT` is not boolean on a coinbase segment, so the invariant tests
`OUT = 1` rather than summing `DEL + OUT`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.A26Attr

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Layout Specie.AuthModP

variable {t : Trace} {P : Word → Word → Word} {E : Word → Specie.Machines.MsgLane.Lanes} {segs h : Nat}


/-- A row's offset inside its segment is its residue. -/
theorem seg_mod (h j m : Nat) (hm : m < h) : (j * h + m) % h = m := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

/-- `smlast` is 0 on every row of a segment except its last. -/
theorem smlast_zero_in_seg (L : Layout segs h t.pp) (j r : Nat)
    (h1 : j * h ≤ r) (h2 : r < (j + 1) * h - 1) : t.pp r 3 = 0 := by
  have hh2 := L.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hm : r % h = r - j * h := by
    have := seg_mod h j (r - j * h) (by omega)
    rw [show j * h + (r - j * h) = r by omega] at this; exact this
  rw [L.smlast]; split
  · rename_i hc; exfalso; rw [hm] at hc; omega
  · rfl

/-- The start counter is constant over a row range whose increments all vanish. -/
theorem startCount_const (a : Nat) :
    ∀ b, a ≤ b → (∀ r, a ≤ r → r < b → t.pp r 3 * t.main (r + 1) c_STXSW = 0) →
      A26.startCount t b = A26.startCount t a := by
  intro b
  induction b with
  | zero => intro hab _; have : a = 0 := by omega
            rw [this]
  | succ k ih =>
    intro hab hz
    rcases Nat.lt_or_ge a (k + 1) with hlt | hge
    · have hk := ih (by omega) (fun r h1 h2 => hz r h1 (by omega))
      simp only [A26.startCount, hk, hz k (by omega) (by omega), add_zero]
    · have : a = k + 1 := by omega
      rw [this]

/-- The end counter does not move between a segment's first and last row. -/
theorem endCount_at_last (L : Layout segs h t.pp) (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    A26.endCount t ((j + 1) * h - 1) = A26.endCount t (j * h) := by
  have hh2 := L.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  exact Specie.Block.A26NoEnd.endCount_const (t := t) (j * h) ((j + 1) * h - 1) (by omega)
    (fun r hr1 hr2 => by rw [smlast_zero_in_seg L j r hr1 (by omega)]; ring)

/-- The start counter does not move between a segment's first and last row. -/
theorem startCount_at_last (L : Layout segs h t.pp) (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    A26.startCount t ((j + 1) * h - 1) = A26.startCount t (j * h) := by
  have hh2 := L.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  exact startCount_const (t := t) (j * h) ((j + 1) * h - 1) (by omega)
    (fun r hr1 hr2 => by rw [smlast_zero_in_seg L j r hr1 (by omega)]; ring)

/-- The end counter advances once per segment, by that segment's end flag at its last row. -/
theorem endCount_seg (L : Layout segs h t.pp) (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    A26.endCount t ((j + 1) * h) = A26.endCount t (j * h) + t.main ((j + 1) * h - 1) 2963 := by
  have hh2 := L.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hsm : t.pp ((j + 1) * h - 1) 3 = 1 := V1.smlast_of L j hj
  have hconst := endCount_at_last (t := t) L j hj
  have hstep : A26.endCount t (((j + 1) * h - 1) + 1)
      = A26.endCount t ((j + 1) * h - 1) + t.pp ((j + 1) * h - 1) 3 * t.main ((j + 1) * h - 1) 2963 := by
    simp only [A26.endCount]
  rw [show ((j + 1) * h - 1) + 1 = (j + 1) * h from by omega] at hstep
  rw [hstep, hsm, one_mul, hconst]

/-- The start counter advances once per segment, by the following segment's start flag. -/
theorem startCount_seg (L : Layout segs h t.pp) (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    A26.startCount t ((j + 1) * h) = A26.startCount t (j * h) + t.main ((j + 1) * h) 2962 := by
  have hh2 := L.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hsm : t.pp ((j + 1) * h - 1) 3 = 1 := V1.smlast_of L j hj
  have hconst := startCount_at_last (t := t) L j hj
  have hstep : A26.startCount t (((j + 1) * h - 1) + 1)
      = A26.startCount t ((j + 1) * h - 1) + t.pp ((j + 1) * h - 1) 3 * t.main ((j + 1) * h - 1 + 1) 2962 := by
    simp only [A26.startCount]
  rw [show ((j + 1) * h - 1) + 1 = (j + 1) * h from by omega] at hstep
  rw [hstep, hsm, one_mul, hconst]


/-- An output segment carries `SLOCKW = 0`. -/
theorem slockw_zero_of_out (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T)
    (ho : t.main r c_OUT = 1) : t.main r c_SLOCKW = 0 := by
  rcases (bools M).b 4374 (by decide) r hr with hz | hone
  · exact hz
  · exfalso
    have := (Specie.Machines.TxWindows.class_of_bridge M r hr (Or.inl hone)).2
    omega


/-- One-sided open-transaction invariant at segment `j` with deficit constant `k`. -/
def InvK (t : Trace) (h : Nat) (k : Int) (j : Nat) : Prop :=
  k + A26.endCount t (j * h) ≤ A26.startCount t (j * h) ∧
    ((t.main (j * h) c_DEL = 1 ∨ t.main (j * h) c_OUT = 1) →
      k + A26.endCount t (j * h) + 1 ≤ A26.startCount t (j * h))

/-- The invariant passes from one segment to the next. -/
theorem invK_step (M : ModPremises t segs h E P) (V : V1.V1Sat t)
    (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t)
    (G : Specie.Machines.DerivedRanges.DerivGates t) (hTm : Specie.Machines.DerivedRanges.Terminal t)
    (k : Int) (j : Nat) (hj2 : (j + 1 + 1) * h ≤ segs * h) (ihK : InvK t h k j) :
    InvK t h k (j + 1) := by
  have hh2 := M.layout.two_le
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega)) hj2
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hhs2 : (j + 1 + 1) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  obtain ⟨ih1, ih2⟩ := ihK
  have haT : j * h < t.T := Specie.Machines.TxWindows.row_lt M j hj
  have hrT : (j + 1) * h < t.T := by have := M.hpad; omega
  have heT : (j + 1) * h - 1 < t.T := by omega
  have heT1 : ((j + 1) * h - 1) + 1 < t.T := by omega
  have hea : ((j + 1) * h - 1) + 1 = (j + 1) * h := by omega
  have hsm : t.pp ((j + 1) * h - 1) 3 = 1 := V1.smlast_of M.layout j hj
  have hec := endCount_seg (t := t) M.layout j hj
  have hsc := startCount_seg (t := t) M.layout j hj
  have hde : t.main ((j + 1) * h - 1) 2954 = t.main (j * h) c_DEL :=
    Specie.Machines.Grammar.del_const M.layout ((parseSat M).carries Specie.Extracted.OpStructure.ogc305 (by simp))
      j hj (hT M) _ (by omega) (by omega)
  have hoe : t.main ((j + 1) * h - 1) 2959 = t.main (j * h) c_OUT :=
    Specie.Machines.TxParse.out_const M.layout (parseSat M) (pinSat M) j hj (hT M) _ (by omega) (by omega)
  have hpd : t.main ((j + 1) * h) 2960 = t.main (j * h) c_DEL := by
    have := Specie.Machines.Grammar.prevdel_adv ((parseSat M).carries Specie.Extracted.OpStructure.ogc408 (by simp))
      ((j + 1) * h - 1) heT1 hsm
    rw [hea] at this; rw [this, hde]
  have hst := Specie.Machines.DerivedRanges.stxs_eq C B G ((j + 1) * h) hrT
  have bda := Specie.Machines.TxWindows.del_bool M (j * h) haT
  have bda' := Specie.Machines.TxWindows.del_bool M ((j + 1) * h) hrT
  have bse := Specie.Machines.DerivedRanges.stxe_bool C B M.layout G hTm ((j + 1) * h - 1) heT
  have c0 : k + A26.endCount t (j * h) + t.main ((j + 1) * h - 1) 2963
      ≤ A26.startCount t (j * h) := by
    rcases bse with hz | hone
    · rw [hz]; omega
    · have hcl := Specie.Machines.TxParse.pin_end_class (pinSat M).end_class ((j + 1) * h - 1) heT hone
      rw [hde, hoe] at hcl
      have hopen : t.main (j * h) c_DEL = 1 ∨ t.main (j * h) c_OUT = 1 := by
        rcases bda with x | x
        · right; omega
        · left; exact x
      have := ih2 hopen
      rw [hone]; omega
  have c1 : k + A26.endCount t ((j + 1) * h) ≤ A26.startCount t ((j + 1) * h) := by
    rw [hec, hsc]; rcases hst.2 with x | x <;> omega
  refine ⟨c1, ?_⟩
  intro hopen'
  by_cases hd' : t.main ((j + 1) * h) 2954 = 1
  ·
    have hstxs : t.main ((j + 1) * h) 2962 = 1 - t.main (j * h) c_DEL := by
      rw [hst.1, hd', hpd]; ring
    by_cases hda : t.main (j * h) c_DEL = 1
    ·
      have houe : t.main ((j + 1) * h - 1) 2959 = 0 :=
        Specie.Block.A26NoEnd.out_zero_of_del M j hj hda _ (by omega) (by omega)
      have hnlk : t.main ((j + 1) * h) 4374 = 0 :=
        Specie.Block.A26NoEnd.slockw_zero_of_del M (j + 1) hj2 hd'
      have hstxe : t.main ((j + 1) * h - 1) 2963 = 0 :=
        A26.no_end_of_out0_nolock V.stxe_def V.marker V.end_lock_pin ((j + 1) * h - 1) heT1 hsm houe
          (by rw [hea]; exact hnlk)
      have := ih2 (Or.inl hda)
      rw [hec, hsc, hstxe, hstxs, hda]; omega
    ·
      have hd0 : t.main (j * h) c_DEL = 0 := by
        rcases bda with x | x
        · exact x
        · omega
      rw [hec, hsc, hstxs, hd0]
      omega
  ·
    have ho' : t.main ((j + 1) * h) 2959 = 1 := by
      rcases hopen' with x | x
      · exact absurd x hd'
      · exact x
    have hd0' : t.main ((j + 1) * h) 2954 = 0 := Specie.Machines.TxWindows.del_zero_of_out M _ hrT ho'
    have hstxs : t.main ((j + 1) * h) 2962 = 0 := by rw [hst.1, hd0']; ring
    have hcl := Specie.Machines.TxParse.pin_out_pred (pinSat M).out_pred ((j + 1) * h - 1) heT1 hsm (by rw [hea]; exact ho')
    rw [hde, hoe] at hcl
    have hstxe : t.main ((j + 1) * h - 1) 2963 = 0 := by
      rcases bda with hd0 | hd1
      ·
        have houe : t.main ((j + 1) * h - 1) 2959 = 1 := by rw [hoe]; omega
        have g75 := V.stxe_def.interior ((j + 1) * h - 1) heT1
        simp only [Specie.Extracted.TxVersion.ogc75, hsm, houe] at g75
        rw [hea, ho'] at g75
        nlinarith [g75]
      ·
        have houe : t.main ((j + 1) * h - 1) 2959 = 0 :=
          Specie.Block.A26NoEnd.out_zero_of_del M j hj hd1 _ (by omega) (by omega)
        have hnlk : t.main ((j + 1) * h) 4374 = 0 := slockw_zero_of_out M _ hrT ho'
        exact A26.no_end_of_out0_nolock V.stxe_def V.marker V.end_lock_pin ((j + 1) * h - 1) heT1 hsm houe
          (by rw [hea]; exact hnlk)
    have hopen : t.main (j * h) c_DEL = 1 ∨ t.main (j * h) c_OUT = 1 := by
      rcases bda with x | x
      · right; omega
      · left; exact x
    have := ih2 hopen
    rw [hec, hsc, hstxe, hstxs]; omega


/-- The invariant propagates from any segment where it holds. -/
theorem invK_from (M : ModPremises t segs h E P) (V : V1.V1Sat t)
    (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t)
    (G : Specie.Machines.DerivedRanges.DerivGates t) (hTm : Specie.Machines.DerivedRanges.Terminal t)
    (k : Int) {jb : Nat} (base : InvK t h k jb) :
    ∀ j, jb ≤ j → (j + 1) * h ≤ segs * h → InvK t h k j := by
  have hh2 := M.layout.two_le
  intro j
  induction j with
  | zero => intro hjb _; rw [show jb = 0 from by omega] at base; exact base
  | succ j ih =>
    intro hjb hj2
    rcases Nat.lt_or_ge jb (j + 1) with hlt | hge
    · exact invK_step M V C B G hTm k j hj2
        (ih (by omega) (le_trans (Nat.mul_le_mul_right h (by omega)) hj2))
    · rw [show j + 1 = jb from by omega]; exact base

/-- The invariant holds at every segment, starting from the coinbase segment. -/
theorem inv_all (M : ModPremises t segs h E P) (V : V1.V1Sat t)
    (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t)
    (G : Specie.Machines.DerivedRanges.DerivGates t) (hTm : Specie.Machines.DerivedRanges.Terminal t) :
    ∀ j, (j + 1) * h ≤ segs * h → InvK t h 0 j := by
  have hh2 := M.layout.two_le
  intro j hj
  have hpos : 0 < segs := by
    rcases Nat.eq_zero_or_pos segs with hz | hz
    · rw [hz] at hj; simp at hj; omega
    · exact hz
  refine invK_from M V C B G hTm 0 ?_ j (Nat.zero_le j) hj
  obtain ⟨hd0, ho0⟩ := Specie.Machines.TxParse.seg0_neither M.layout (parseSat M) (pinSat M) (hT M) hpos
  refine ⟨?_, ?_⟩
  · simp only [Nat.zero_mul, A26.endCount, A26.startCount]; omega
  · intro hx
    exfalso
    simp only [Nat.zero_mul] at hx hd0 ho0
    rcases hx with x | x
    · omega
    · exact ho0 x

/-- At the first segment of a delete run, starts exceed ends by at least one. -/
theorem open_at_del (M : ModPremises t segs h E P) (V : V1.V1Sat t)
    (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t)
    (G : Specie.Machines.DerivedRanges.DerivGates t) (hTm : Specie.Machines.DerivedRanges.Terminal t)
    (j0 : Nat) (hj0 : (j0 + 1) * h ≤ segs * h) (hdel : t.main (j0 * h) c_DEL = 1) :
    A26.endCount t (j0 * h) + 1 ≤ A26.startCount t (j0 * h) := by
  have := (inv_all M V C B G hTm j0 hj0).2 (Or.inl hdel); omega


/-- The end counter is constant across a window in which every end flag is zero. -/
theorem endCount_const_window (L : Layout segs h t.pp) {j0 jd b : Nat}
    (hj0d : j0 ≤ jd) (hjdb : (jd + 1) * h ≤ segs * h) (hb : b ≤ (jd + 1) * h) (hab : j0 * h ≤ b)
    (hnoend : ∀ j, j0 ≤ j → j ≤ jd → t.main ((j + 1) * h - 1) 2963 = 0) :
    A26.endCount t b = A26.endCount t (j0 * h) := by
  have hh2 := L.two_le
  have hjds : (jd + 1) * h = jd * h + h := Nat.succ_mul jd h
  refine Specie.Block.A26NoEnd.endCount_const (t := t) (j0 * h) b hab ?_
  intro r hr1 hr2
  rw [L.smlast]; split
  · rename_i hc
    obtain ⟨hc1, hc2⟩ := hc
    have hdm := Nat.div_add_mod r h
    have hcomm : h * (r / h) = r / h * h := Nat.mul_comm h (r / h)
    have hsucc : (r / h + 1) * h = r / h * h + h := Nat.succ_mul (r / h) h
    have hre : r = (r / h + 1) * h - 1 := by omega
    have hj0 : j0 ≤ r / h := (Nat.le_div_iff_mul_le (by omega)).2 hr1
    have hjd : r / h ≤ jd := by
      have hlt : r / h < jd + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
      omega
    rw [one_mul, hre]; exact hnoend (r / h) hj0 hjd
  · ring

/-- Within an end-free delete run, starts stay ahead of ends by at least one. -/
theorem deficit_in_window (M : ModPremises t segs h E P) (V : V1.V1Sat t)
    (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t)
    (G : Specie.Machines.DerivedRanges.DerivGates t) (hTm : Specie.Machines.DerivedRanges.Terminal t)
    {j0 jd b : Nat} (hj0d : j0 ≤ jd) (hjdb : (jd + 1) * h ≤ segs * h)
    (hb : b ≤ (jd + 1) * h) (hab : j0 * h ≤ b) (hbT : b < t.T)
    (hdel0 : t.main (j0 * h) c_DEL = 1)
    (hnoend : ∀ j, j0 ≤ j → j ≤ jd → t.main ((j + 1) * h - 1) 2963 = 0) :
    1 + A26.endCount t b ≤ A26.startCount t b := by
  have hh2 := M.layout.two_le
  have hjds : (jd + 1) * h = jd * h + h := Nat.succ_mul jd h
  have hopen := open_at_del M V C B G hTm j0
    (le_trans (Nat.mul_le_mul_right h (by omega)) hjdb) hdel0
  have hend := endCount_const_window (t := t) M.layout hj0d hjdb hb hab hnoend
  have hmono := Specie.Block.A26NoEnd.startCount_mono C B G (j0 * h) b hab hbT
  omega


/-- `ZeroOutputSpend` is refuted in all four successor cases using only the AIR. -/
theorem zeroOutputSpend_false
    (M : ModPremises t segs h E P) (V : V1.V1Sat t)
    (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t) (L : Layout segs h t.pp)
    (G : Specie.Machines.DerivedRanges.DerivGates t) (hTm : Specie.Machines.DerivedRanges.Terminal t)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h)
    {jsel : Nat} (Z : Specie.Block.TerminalWalk.ZeroOutputSpend t h segs jsel) :
    False := by
  obtain ⟨j0, jd, hin, hjdb, hstart, hdel0, hndel, hnout, hnoend⟩ := Specie.Block.A26NoEnd.no_end_in_window M V Z
  have hh2 := L.two_le
  have hj0d : j0 ≤ jd := hin.1.trans hin.2
  have hmul : j0 * h ≤ jd * h := Nat.mul_le_mul_right h hj0d
  have hsegs : jd + 1 ≤ segs := Specie.Machines.TxWindows.seg_le M hjdb
  have hjds : (jd + 1) * h = jd * h + h := Nat.succ_mul jd h
  have hTb : segs * h < t.T := M.hpad
  have hjf : (segs - 1 + 1) * h = segs * h := by rw [show segs - 1 + 1 = segs from by omega]
  have hjfs : (segs - 1) * h + h = segs * h := by rw [← hjf]; exact (Nat.succ_mul (segs - 1) h).symm
  have hfin : t.pp (segs * h - 1) 8 = 1 := L.sfin_last_real (by omega)
  have hrfT : segs * h - 1 < t.T := by omega
  have hbal := A26.a26_starts_eq_ends C B L G hTm hT18 h19 (segs * h - 1) hrfT hfin
  have heL : A26.endCount t (segs * h - 1) = A26.endCount t ((segs - 1) * h) := by
    have hx := endCount_at_last (t := t) L (segs - 1) (by omega); rw [hjf] at hx; exact hx
  have hsL : A26.startCount t (segs * h - 1) = A26.startCount t ((segs - 1) * h) := by
    have hx := startCount_at_last (t := t) L (segs - 1) (by omega); rw [hjf] at hx; exact hx
  rcases Nat.lt_or_ge jd (segs - 1) with hlt | hge
  ·
    have base : InvK t h 1 (jd + 1) := by
      refine ⟨deficit_in_window M V C B G hTm hj0d hjdb (le_refl _) (by omega) (by omega) hdel0 hnoend, ?_⟩
      intro hx; exfalso; rcases hx with x | x <;> omega
    obtain ⟨f1, f2⟩ := invK_from M V C B G hTm 1 base (segs - 1) (by omega) (by omega)
    have bse := Specie.Machines.DerivedRanges.stxe_bool C B L G hTm (segs * h - 1) hrfT
    have hone : t.main (segs * h - 1) c_STXEW = 1 := by
      rcases bse with hz | ho
      · omega
      · exact ho
    have hcl := Specie.Machines.TxParse.pin_end_class (pinSat M).end_class (segs * h - 1) hrfT hone
    have hde : t.main (segs * h - 1) c_DEL = t.main ((segs - 1) * h) 2954 :=
      Specie.Machines.Grammar.del_const L ((parseSat M).carries Specie.Extracted.OpStructure.ogc305 (by simp))
        (segs - 1) (by omega) (hT M) (segs * h - 1) (by omega) (by omega)
    have hoe : t.main (segs * h - 1) c_OUT = t.main ((segs - 1) * h) 2959 :=
      Specie.Machines.TxParse.out_const L (parseSat M) (pinSat M) (segs - 1) (by omega) (hT M)
        (segs * h - 1) (by omega) (by omega)
    have bda := Specie.Machines.TxWindows.del_bool M ((segs - 1) * h) (by omega)
    have hopen : t.main ((segs - 1) * h) 2954 = 1 ∨ t.main ((segs - 1) * h) 2959 = 1 := by
      rcases bda with x | x
      · right; omega
      · left; exact x
    have := f2 hopen
    omega
  ·
    have hjdf : jd = segs - 1 := by omega
    have hzero : t.main (segs * h - 1) c_STXEW = 0 := by
      have hx := hnoend jd hj0d (le_refl jd); rw [hjdf, hjf] at hx; exact hx
    have hdef := deficit_in_window M V C B G hTm hj0d hjdb (b := (jd + 1) * h - 1)
      (by omega) (by omega) (by omega) hdel0 hnoend
    rw [hjdf, hjf] at hdef
    omega

end Specie.A26Attr
