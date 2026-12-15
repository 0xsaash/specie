import Specie.Block.A26Counters
import Specie.Block.TerminalWalk
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
No transaction end fires inside a ZeroOutputSpend window.

Applies the per-row discriminator no_end_of_out0_nolock to every segment of the window that
ZeroOutputSpend describes: each segment is a delete (so OUT = 0) and its successor is not a lock
segment, so the window holds a transaction start and no transaction end (the local deficit).
Also records a reduction to a contradiction with the global starts = ends balance, given one
premise that a transaction is open when the run starts; that premise is discharged in the
attribution file, which refutes ZeroOutputSpend without it.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Block.A26NoEnd

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Machines.LockAuth Specie.Layout Specie.AuthModP

variable {t : Trace} {P : Word → Word → Word} {E : Word → Specie.Machines.MsgLane.Lanes} {segs h : Nat}

/-- A delete segment carries OUT = 0 on every one of its rows. -/
theorem out_zero_of_del (M : ModPremises t segs h E P)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hdel : t.main (j * h) c_DEL = 1) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_OUT = 0 := by
  intro r hr1 hr2
  have h2 := M.layout.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hrT : j * h < t.T := by have := M.hpad; omega
  have hpart := Specie.Machines.Grammar.partition (parseSat M).partition (j * h) hrT
  have hia := (bools M).b 2953 (by decide) (j * h) hrT
  have hins := (bools M).b 2955 (by decide) (j * h) hrT
  have hlk := (bools M).b 4374 (by decide) (j * h) hrT
  have hrg := (bools M).b 4376 (by decide) (j * h) hrT
  have hmat := (bools M).b 2969 (by decide) (j * h) hrT
  have hins0 : t.main (j * h) c_INS = 0 := by
    rcases hia with a|a <;> rcases hins with b|b <;> rcases hlk with c|c <;> rcases hrg with d|d <;>
      rcases hmat with e|e <;> omega
  have hout0 : t.main (j * h) c_OUT = 0 := by
    have := Specie.Machines.Grammar.out_def (parseSat M).out_def (j * h) hrT
    rw [this, hins0]; ring
  rw [Specie.Machines.TxParse.out_const M.layout (parseSat M) (pinSat M) j hj (hT M) r hr1 hr2]
  exact hout0

/-- A delete segment carries SLOCKW = 0 at its start. -/
theorem slockw_zero_of_del (M : ModPremises t segs h E P)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hdel : t.main (j * h) c_DEL = 1) :
    t.main (j * h) c_SLOCKW = 0 := by
  have h2 := M.layout.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hrT : j * h < t.T := by have := M.hpad; omega
  have hpart := Specie.Machines.Grammar.partition (parseSat M).partition (j * h) hrT
  have hia := (bools M).b 2953 (by decide) (j * h) hrT
  have hins := (bools M).b 2955 (by decide) (j * h) hrT
  have hlk := (bools M).b 4374 (by decide) (j * h) hrT
  have hrg := (bools M).b 4376 (by decide) (j * h) hrT
  have hmat := (bools M).b 2969 (by decide) (j * h) hrT
  rcases hia with a|a <;> rcases hins with b|b <;> rcases hlk with c|c <;> rcases hrg with d|d <;>
    rcases hmat with e|e <;> omega

/-- No transaction end fires at any segment of a ZeroOutputSpend window. -/
theorem no_end_in_window (M : ModPremises t segs h E P) (V : V1.V1Sat t)
    {jsel : Nat} (Z : Specie.Block.TerminalWalk.ZeroOutputSpend t h segs jsel) :
    ∃ j0 jd, (j0 ≤ jsel ∧ jsel ≤ jd) ∧ (jd + 1) * h ≤ segs * h
      ∧ t.main (j0 * h) c_STXSW = 1
      ∧ t.main (j0 * h) c_DEL = 1
      ∧ t.main ((jd + 1) * h) 2954 = 0
      ∧ t.main ((jd + 1) * h) 2959 = 0
      ∧ ∀ j, j0 ≤ j → j ≤ jd → t.main ((j + 1) * h - 1) 2963 = 0 := by
  obtain ⟨j0, jd, hj01, hjdb, hstart, hprev, hdels, hin, hndel, hnout, hnlk, hnrg⟩ := Z
  have h2 := M.layout.two_le
  refine ⟨j0, jd, hin, hjdb, hstart, hdels j0 (le_refl _) (hin.1.trans hin.2), hndel, hnout, ?_⟩
  intro j hj1 hj2
  have hjb : (j + 1) * h ≤ segs * h :=
    le_trans (Nat.mul_le_mul_right h (by omega)) hjdb
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hdel := hdels j hj1 hj2
  have hmod : ((j + 1) * h - 1) % h = h - 1 := by
    rw [show (j + 1) * h - 1 = j * h + (h - 1) by omega, Nat.add_mod, Nat.mul_mod_left,
      Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hsm : t.pp ((j + 1) * h - 1) 3 = 1 := by
    rw [M.layout.smlast, if_pos ⟨by omega, hmod⟩]
  have hout := out_zero_of_del M j hjb hdel ((j + 1) * h - 1) (by omega) (by omega)
  have hnextlk : t.main ((j + 1) * h) 4374 = 0 := by
    rcases Nat.lt_or_ge j jd with hlt | hge
    · exact slockw_zero_of_del M (j + 1)
        (le_trans (Nat.mul_le_mul_right h (by omega)) hjdb) (hdels (j + 1) (by omega) (by omega))
    · have : j = jd := by omega
      rw [this]; exact hnlk
  have hrow : ((j + 1) * h - 1) + 1 < t.T := by have := M.hpad; omega
  have hfix : ((j + 1) * h - 1) + 1 = (j + 1) * h := by omega
  have := A26.no_end_of_out0_nolock (t := t) V.stxe_def V.marker V.end_lock_pin
    ((j + 1) * h - 1) hrow hsm hout (by rw [hfix]; exact hnextlk)
  exact this


/-- startCount never decreases, since its increments are products of 0/1 cells. -/
theorem startCount_mono (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t)
    (G : Specie.Machines.DerivedRanges.DerivGates t) (a : Nat) :
    ∀ b, a ≤ b → b < t.T → A26.startCount t a ≤ A26.startCount t b := by
  intro b hab
  induction hab with
  | refl => intro _; exact le_refl _
  | @step k hak ih =>
    intro hkT
    have hprev := ih (by omega)
    have p3 := C.pp01 k 3 (by decide)
    have hs := (Specie.Machines.DerivedRanges.stxs_eq C B G (k + 1) (by omega)).2
    simp only [A26.startCount]
    rcases p3 with e | e <;> rcases hs with f | f <;> simp only [e, f] <;> omega

/-- endCount is constant over any row range whose increments all vanish. -/
theorem endCount_const (a : Nat) :
    ∀ b, a ≤ b → (∀ r, a ≤ r → r < b → t.pp r 3 * t.main r c_STXEW = 0) →
      A26.endCount t b = A26.endCount t a := by
  intro b
  induction b with
  | zero => intro hab _; have : a = 0 := by omega
            rw [this]
  | succ k ih =>
    intro hab hz
    rcases Nat.lt_or_ge a (k + 1) with hlt | hge
    · have hk := ih (by omega) (fun r h1 h2 => hz r h1 (by omega))
      simp only [A26.endCount, hk, hz k (by omega) (by omega), add_zero]
    · have : a = k + 1 := by omega
      rw [this]

/-- ZeroOutputSpend ending the block is refuted, given that a transaction is open at its start. -/
theorem zeroOutputSpend_false_of_open_count
    (M : ModPremises t segs h E P) (V : V1.V1Sat t)
    (C : Specie.Machines.LiftCore.Canon t) (B : Specie.Machines.LiftCore.Bools t) (L : Layout segs h t.pp)
    (G : Specie.Machines.DerivedRanges.DerivGates t) (hTm : Specie.Machines.DerivedRanges.Terminal t)
    (hT18 : t.T ≤ 262144) (h19 : 19 ≤ h)
    {jsel : Nat} (Z : Specie.Block.TerminalWalk.ZeroOutputSpend t h segs jsel)
    {j0 jd : Nat}
    (hjdb : (jd + 1) * h ≤ segs * h) (hj0d : j0 ≤ jd)
    (hnoend : ∀ j, j0 ≤ j → j ≤ jd → t.main ((j + 1) * h - 1) 2963 = 0)
    (hfin : t.pp ((jd + 1) * h - 1) 8 = 1)
    (hopen : A26.endCount t (j0 * h) + 1 ≤ A26.startCount t (j0 * h)) :
    False := by
  have h2 := L.two_le
  have hsT : (jd + 1) * h - 1 < t.T := by have := M.hpad; omega
  have hbal := A26.a26_starts_eq_ends C B L G hTm hT18 h19 ((jd + 1) * h - 1) hsT hfin
  rw [hnoend jd hj0d (le_refl jd)] at hbal
  have hend : A26.endCount t ((jd + 1) * h - 1) = A26.endCount t (j0 * h) := by
    refine endCount_const (j0 * h) ((jd + 1) * h - 1) (by
      have : j0 * h ≤ jd * h := Nat.mul_le_mul_right h hj0d
      have hjds : (jd + 1) * h = jd * h + h := Nat.succ_mul jd h
      omega) ?_
    intro r hr1 hr2
    rcases C.pp01 r 3 (by decide) with e | e
    · rw [e]; ring
    ·
      have hsm : r < segs * h ∧ r % h = h - 1 := by
        have hs' := e; rw [L.smlast] at hs'; split at hs'
        · rename_i hc; exact hc
        · exact absurd hs' (by norm_num)
      have hre : r = (r / h + 1) * h - 1 := by
        have hdm := Nat.div_add_mod r h
        have hcomm : h * (r / h) = r / h * h := Nat.mul_comm h (r / h)
        have hsucc : (r / h + 1) * h = r / h * h + h := Nat.succ_mul (r / h) h
        omega
      have hj0 : j0 ≤ r / h := (Nat.le_div_iff_mul_le (by omega)).2 hr1
      have hjd : r / h ≤ jd := by
        have hlt : r / h < jd + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
          have hjds : (jd + 1) * h = jd * h + h := Nat.succ_mul jd h
          omega)
        omega
      rw [e, one_mul, hre]
      exact hnoend (r / h) hj0 hjd
  have hmono := startCount_mono C B G (j0 * h) ((jd + 1) * h - 1) (by
    have : j0 * h ≤ jd * h := Nat.mul_le_mul_right h hj0d
    have hjds : (jd + 1) * h = jd * h + h := Nat.succ_mul jd h
    omega) (by omega)
  omega

end Specie.Block.A26NoEnd
