import Specie.Machines.BridgeWordPositions
import Specie.Gen.AirColumnSymbols

/-!
Ownership facts at bridge segments of the block trace. A bridge segment's predecessor is a delete
or an output segment, so the sticky any-delete flag is set there; this lets a lock be authorized
by the digest of its own transaction.
-/

namespace Specie.SlfOwn

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Layout Specie.Machines.TxParse Specie.Machines.LockAuth

variable {t : Trace} {segs h : Nat}

/-- A bridge segment's predecessor segment is a delete or an output. -/
theorem bridge_pred (H : HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T)
    (q : Nat) (hq1 : 1 ≤ q) (hq : (q + 1) * h ≤ segs * h) (hb : t.main (q * h) c_SLOCKW = 1 ∨ t.main (q * h) c_SREGW = 1) :
    t.main ((q - 1) * h) 2954 + t.main ((q - 1) * h) 2959 = 1 := by
  have h2 := L.two_le
  have hhq : q * h = (q - 1) * h + h := by
    have := Nat.succ_mul (q - 1) h; rw [Nat.succ_eq_add_one, show q - 1 + 1 = q by omega] at this; exact this
  have hh1 : (q + 1) * h = q * h + h := Nat.succ_mul q h
  have e1 : (q - 1 + 1) * h = q * h := by rw [show q - 1 + 1 = q by omega]
  have hl : t.pp (q * h - 1) 3 = 1 := by
    rw [L.smlast]
    have hm : (q * h - 1) % h = h - 1 := by
      rw [show q * h - 1 = (q - 1) * h + (h - 1) by omega, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos ⟨by omega, hm⟩]
  have hdc := Specie.Machines.Grammar.del_const L (S.carries _ (by simp)) (q - 1) (by omega) hT (q * h - 1) (by omega) (by omega)
  have hoc := out_const L S Pn (q - 1) (by omega) hT (q * h - 1) (by omega) (by omega)
  rcases hb with hlock | hreg
  ·
    have g := H.lock_pred.interior (q * h - 1) (by omega)
    have hend := Specie.Machines.TxVersion.lock_predecessor _ _ _ _ _ _ _ _ rfl hl (by rw [show q * h - 1 + 1 = q * h by omega]; exact hlock) g
    have := pin_end_class Pn.end_class (q * h - 1) (by omega) hend
    rw [hdc, hoc] at this; linarith
  ·
    have hpo : t.main (q * h) c_PREVOUT = 1 := by
      have := H.reg_pred.row (q * h) (by omega); simp only [Specie.Extracted.OpStructure.ogc470, hreg] at this; linarith
    obtain ⟨_, hcarry, _⟩ := Specie.Machines.Grammar.carries_of_prev_segment L S.carries (q - 1) (by rw [show q - 1 + 2 = q + 1 by omega]; exact hq) hT
    rw [show q - 1 + 1 = q by omega] at hcarry
    rw [hcarry, hoc] at hpo
    have hout : t.main ((q - 1) * h) 2959 = 1 := hpo
    have hins : t.main ((q - 1) * h) 2955 = 1 := by
      obtain ⟨_, _, bi, _⟩ := Specie.Machines.Grammar.class_bools S.bools ((q - 1) * h) (by omega)
      rcases bi with hi | hi
      · exfalso; have := Specie.Machines.Grammar.out_zero_of_ins_zero S.out_def ((q - 1) * h) (by omega) hi; rw [this] at hout; exact zero_ne_one hout
      · exact hi
    obtain ⟨_, _, hdi⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition ((q - 1) * h) (by omega)
    rw [hins, mul_one] at hdi
    rw [hdi, hout]; ring

/-- The any-delete flag is 1 at every bridge segment. -/
theorem anydel_at_bridge (H : HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (Pn : PinSat t) (hT : segs * h ≤ t.T)
    (q : Nat) (hq1 : 1 ≤ q) (hq : (q + 1) * h ≤ segs * h) (hb : t.main (q * h) c_SLOCKW = 1 ∨ t.main (q * h) c_SREGW = 1) :
    t.main (q * h) c_ANYDEL = 1 := by
  have hpred := bridge_pred H L S Pn hT q hq1 hq hb
  have h2 := L.two_le
  have hq2 : (q - 1 + 2) * h ≤ segs * h := by rw [show q - 1 + 2 = q + 1 by omega]; exact hq
  have e1 : (q - 1 + 1) * h = q * h := by rw [show q - 1 + 1 = q by omega]
  have hh1 : (q + 1) * h = q * h + h := Nat.succ_mul q h
  obtain ⟨_, bd, _⟩ := Specie.Machines.Grammar.class_bools S.bools ((q - 1) * h) (by have := L.two_le; nlinarith)
  rcases bd with hd0 | hd1
  ·
    obtain ⟨j0, jd, _, hj0jd, hjdq, hdel, _, _⟩ := walk L S Pn hT (q - 1) (by rw [e1]; omega) hpred
    have hdjd : t.main (jd * h) c_DEL = 1 := hdel jd hj0jd le_rfl
    have hjd_lt : jd < q := by
      rcases Nat.lt_or_ge jd (q - 1) with hlt | hge
      · omega
      · have : jd = q - 1 := by omega
        rw [this] at hdjd; rw [hdjd] at hd0; exact absurd hd0 one_ne_zero
    exact anydel_after L S hT jd hdjd q hjd_lt hq
  · have := Specie.Machines.Grammar.anydel_sticky L S.carries S.bools hT (q - 1) hq2 (Or.inr hd1)
    rw [show q - 1 + 1 = q by omega] at this; exact this

/-- A lock is authorized by the digest of its own transaction. -/
theorem lock_authorized_of_lock' {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}
    (Pm : Specie.Machines.LockAuthorization.Premises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P) (S : ParseSat t) (Pn : PinSat t) (H : HostSat t)
    (version : SatAll t [Specie.Extracted.TxVersion.ogc54, Specie.Extracted.TxVersion.ogc69,
      Specie.Extracted.TxVersion.ogc71, Specie.Extracted.TxVersion.ogc75])
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hlock : t.main (js * h) c_SLOCKW = 1) :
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
  apply lock_authorized_of_lock Pm hnc S Pn js hjs hpos hlock
  intro j0 jd Sh
  let j := js - 1
  let s := js*h
  have pred : j+1 = js := by dsimp [j]; omega
  have endHost : j*h+h = s := (Nat.succ_mul j h).symm.trans (congrArg (· * h) pred)
  have endLock : (js+1)*h = s+h := Nat.succ_mul js h
  have room : (j+2)*h ≤ segs*h := by simpa [show j+2 = js+1 by omega] using hjs
  have hT := Pm.hT
  have h19 := Pm.h19
  have earlier : j0*h ≤ j*h := Nat.mul_le_mul_right h (by have := Sh.j0_le; have := Sh.jd_lt; omega)
  have noReg : t.main s c_SREGW = 0 := by simpa [s] using (lock_rows Pm.layout S Sh hjs hT 0 (by omega)).2
  have bridge : t.main ((j+1)*h) c_SLOCKW + t.main ((j+1)*h) c_SREGW = 1 := by rw [pred, hlock, noReg]; decide
  obtain ⟨eq2, eq34⟩ := bridge_words_positional H Pm.layout S Pn version hT (by omega)
    Pm.perm_lock hnc Pm.sat_bridge j room
  have e2 := eq2 (by omega)
  have lock : t.main ((j+1)*h) c_SLOCKW = 1 := by rw [pred]; exact hlock
  obtain ⟨e3,e4⟩ := eq34 (by omega)
  have member : ∀ k, 2 ≤ k → k ≤ 4 → word t (j*h+k) 3431 ∈
      Specie.Machines.DigFold.digList t (j0*h+1) (s+2) := by
    intro k lo hi
    have row := signed_row_for_successor H Pm.layout hT j k room (by omega)
    have opt := optional_word_selector H Pm.layout S version hT j k room (by omega)
    rw [bridge, lock, one_mul] at opt
    have hm : (j*h+k)%h = k := by rw [Nat.mul_comm j h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hit : t.main (j*h+k) c_SLF = 1 := by
      rw [row, bridge, one_mul, Pm.layout.p2, Pm.layout.p3, Pm.layout.p4, hm, opt]
      have real : j*h+k < segs*h := by omega
      interval_cases k <;> simp [real, show 5 ≤ h by omega] <;> omega
    have fold := Specie.Machines.DigFold.slf_row_is_fold_row Pm.sat_anydel (j*h+k) (by omega)
      (by omega) (Pm.slf_bool _ (by omega)) (Pm.fold_term_nonneg _ (by omega))
    exact Specie.Machines.DigFold.digList_mem _ _ (by omega) fold _ (by omega)
  rw [pred] at e2 e3 e4
  change _ ∈ _ ∧ _ ∈ _ ∧ _ ∈ _
  rw [← e2, ← e3, show js*h+h-2 = js*h+(h-2) by omega, ← e4]
  exact ⟨member 2 (by decide) (by decide), member 3 (by decide) (by decide), member 4 (by decide) (by decide)⟩

end Specie.SlfOwn
