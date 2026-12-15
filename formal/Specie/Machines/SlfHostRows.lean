import Specie.Machines.TxParse
import Specie.Gen.ExtractedSlfHost
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Row-level facts about the SLF binding of the block AIR, from the extracted `slf_host` region plus
the tail-inactive gate and the lock and registration predecessor pins. A HOST segment is the
segment just before a bridge (lock or registration) segment; its SLF rows are real rows at
segment-rows 2 to 4. Proves that a host is always followed by a real bridge segment, that the
words the host signs are exactly the words owned by that next bridge segment, and how the signed
and executed prefixes grow at each segment boundary.
-/

namespace Specie.SlfOwn

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace Specie.Layout Specie.Machines.TxParse Specie.Machines.LockAuth

variable {t : Trace} {segs h : Nat}

/-- The SLF-binding gates plus the tail-inactive gate and the lock and registration predecessor pins. -/
structure HostSat (t : Trace) : Prop where
  last_zero     : Sat t Specie.Extracted.SlfHost.ogc0
  hold          : Sat t Specie.Extracted.SlfHost.ogc1
  seg_last      : Sat t Specie.Extracted.SlfHost.ogc2
  derive        : Sat t Specie.Extracted.SlfHost.ogc3
  bool          : Sat t Specie.Extracted.SlfHost.ogc4
  tail_inactive : Sat t Specie.Extracted.OpStructure.ogc412
  reg_pred      : Sat t Specie.Extracted.OpStructure.ogc470
  tx_start_rule : Sat t Specie.Extracted.OpStructure.ogc18
  lock_pred     : Sat t Specie.Extracted.TxVersion.ogc74

theorem host_bool (H : HostSat t) (r : Nat) (hT : r < t.T) : t.main r c_HOSTW = 0 ∨ t.main r c_HOSTW = 1 :=
  Specie.Machines.LemmasCore.bool_of (by have := H.bool.row r hT; simp only [Specie.Extracted.SlfHost.ogc4] at this; linear_combination this)

theorem host_seg_last (H : HostSat t) (r : Nat) (hT : r + 1 < t.T) (hl : t.pp r 3 = 1) :
    t.main r c_HOSTW = t.main (r + 1) c_SLOCKW + t.main (r + 1) c_SREGW := by
  have := H.seg_last.interior r hT; simp only [Specie.Extracted.SlfHost.ogc2, hl] at this; linarith

theorem host_last (H : HostSat t) (r : Nat) (hr : r + 1 = t.T) : t.main r c_HOSTW = 0 := by
  have := H.last_zero.lastRow r hr; simp only [Specie.Extracted.SlfHost.ogc0] at this; linarith

theorem slf_def (H : HostSat t) (r : Nat) (hT : r < t.T) :
    t.main r c_SLF = t.main r c_HOSTW * (t.pp r 40 + (t.pp r 41 + t.pp r 42) * (1 - t.main r c_SRGTX)) := by
  have := H.derive.row r hT; simp only [Specie.Extracted.SlfHost.ogc3] at this; linarith

theorem host_const (H : HostSat t) (L : Layout segs h t.pp) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hT : segs * h ≤ t.T) :
    ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_HOSTW = t.main (j * h) c_HOSTW :=
  Specie.Machines.Grammar.const_on_segment 5422 Specie.Extracted.SlfHost.ogc1 (fun _ _ _ _ _ _ _ _ => rfl) H.hold L j hj hT

/-- An SLF row is a real row of a HOST segment at segment-row 2, 3 or 4. -/
theorem slf_row (H : HostSat t) (L : Layout segs h t.pp) (f : Nat) (hf : f < t.T) (hslf : t.main f c_SLF ≠ 0) :
    t.main f c_HOSTW = 1 ∧ f < segs * h ∧ (f % h = 2 ∨ f % h = 3 ∨ f % h = 4) := by
  have hd := slf_def H f hf
  have h1 : t.main f c_HOSTW = 1 := by
    rcases host_bool H f hf with h0 | h1
    · exfalso; rw [h0, zero_mul] at hd; exact hslf hd
    · exact h1
  refine ⟨h1, ?_⟩
  rw [h1, one_mul] at hd
  have l33 := L.p2 f; have l40 := L.p3 f; have l41 := L.p4 f
  by_contra hnot
  have z33 : t.pp f 40 = 0 := by rw [l33]; rw [if_neg]; intro hc; exact hnot ⟨hc.2.1, Or.inl hc.2.2⟩
  have z40 : t.pp f 41 = 0 := by rw [l40]; rw [if_neg]; intro hc; exact hnot ⟨hc.2.1, Or.inr (Or.inl hc.2.2)⟩
  have z41 : t.pp f 42 = 0 := by rw [l41]; rw [if_neg]; intro hc; exact hnot ⟨hc.2.1, Or.inr (Or.inr hc.2.2)⟩
  rw [z33, z40, z41] at hd; simp at hd; exact hslf hd

/-- A HOST segment is followed by a real segment carrying a lock or registration selector. -/
theorem host_next_bridge (H : HostSat t) (L : Layout segs h t.pp) (S : ParseSat t) (hT : segs * h ≤ t.T)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hh : t.main (j * h) c_HOSTW = 1) :
    (j + 2) * h ≤ segs * h ∧ (t.main ((j + 1) * h) 4374 = 1 ∨ t.main ((j + 1) * h) 4376 = 1) := by
  have h2 := L.two_le
  have hh1 : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hh2 : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  have hhost : t.main ((j + 1) * h - 1) 5422 = 1 := by
    rw [host_const H L j hj hT ((j + 1) * h - 1) (by omega) (by omega)]; exact hh
  have hl : t.pp ((j + 1) * h - 1) 3 = 1 := by
    rw [L.smlast]
    have hm : ((j + 1) * h - 1) % h = h - 1 := by
      rw [show (j + 1) * h - 1 = j * h + (h - 1) by omega, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos ⟨by omega, hm⟩]
  have hTr : (j + 1) * h - 1 + 1 < t.T := by
    by_contra hnot
    have heq : (j + 1) * h - 1 + 1 = t.T := by omega
    have := host_last H _ heq; rw [hhost] at this; exact absurd this one_ne_zero
  have hsum := host_seg_last H _ hTr hl
  rw [hhost, show (j + 1) * h - 1 + 1 = (j + 1) * h by omega] at hsum
  have hreal : (j + 2) * h ≤ segs * h := by
    by_contra hnot
    have hsegs : (j + 1) * h = segs * h := by
      rcases Nat.lt_or_ge (j + 1) segs with hlt | hge
      · exact absurd (Nat.mul_le_mul_right h (show j + 2 ≤ segs by omega)) hnot
      · rcases Nat.lt_or_ge segs (j + 1) with hlt2 | hge2
        · have := Nat.mul_le_mul_right h (show segs + 1 ≤ j + 1 by omega)
          have hsh : (segs + 1) * h = segs * h + h := Nat.succ_mul segs h
          rw [hsh] at this; omega
        · have : segs = j + 1 := le_antisymm hge hge2
          rw [this]
    have hfin : t.pp ((j + 1) * h - 1) 8 = 1 := by rw [L.sfin]; rw [if_pos (by omega)]
    have hin := Specie.Machines.Grammar.after_last_real_inactive H.tail_inactive _ hTr hfin
    rw [show (j + 1) * h - 1 + 1 = (j + 1) * h by omega] at hin
    obtain ⟨hz, _, _⟩ := Specie.Machines.Grammar.one_hot S.bools S.partition ((j + 1) * h) (by omega)
    obtain ⟨_, _, hlk, hrg, _⟩ := hz hin
    rw [hlk, hrg] at hsum; norm_num at hsum
  refine ⟨hreal, ?_⟩
  obtain ⟨_, _, _, _, bl, _, br⟩ := Specie.Machines.Grammar.class_bools S.bools ((j + 1) * h) (by omega)
  rcases bl with hl0 | hl1
  · right; rw [hl0] at hsum; linarith
  · left; exact hl1

/-- The signer in segment `j` emits words for the bridge operation in segment `j + 1`. -/
theorem signed_row_for_successor (H : HostSat t) (L : Layout segs h t.pp) (hT : segs * h ≤ t.T)
    (j k : Nat) (hj : (j + 2) * h ≤ segs * h) (hk : k < h) :
    t.main (j * h + k) c_SLF =
      (t.main ((j + 1) * h) c_SLOCKW + t.main ((j + 1) * h) c_SREGW) *
      (t.pp (j * h + k) 40 + (t.pp (j * h + k) 41 + t.pp (j * h + k) 42) *
        (1 - t.main (j * h + k) c_SRGTX)) := by
  have h2 := L.two_le
  have hnext : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hend : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  have last : (j * h + (h - 1)) + 1 = (j + 1) * h := by omega
  have modLast : (j * h + (h - 1)) % h = h - 1 := by
    rw [Nat.mul_comm j h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have selector : t.pp (j * h + (h - 1)) 3 = 1 := by
    rw [L.smlast, if_pos ⟨by omega, modLast⟩]
  have atLast := host_seg_last H _ (by omega : j * h + (h - 1) + 1 < t.T) selector
  rw [last] at atLast
  have hold := host_const H L j (by omega) hT
  rw [hold _ (by omega) (by omega)] at atLast
  rw [slf_def H _ (by omega), hold _ (by omega) (by omega), atLast]

/-- The signed prefix grows by exactly the words owned by the next bridge segment. -/
theorem signed_segment_words (H : HostSat t) (L : Layout segs h t.pp) (hT : segs * h ≤ t.T)
    (j : Nat) (hj : (j + 2) * h ≤ segs * h) (h5 : 5 ≤ h) :
    let start := j * h
    let bridge := t.main ((j + 1) * h) c_SLOCKW + t.main ((j + 1) * h) c_SREGW
    let atPos := fun k => [word t (start + k) 3431]
    txList t ((j + 1) * h) = txList t start ++
      (if bridge = 0 then [] else atPos 2) ++
      (if bridge * (1 - t.main (start + 3) c_SRGTX) = 0 then [] else atPos 3) ++
      (if bridge * (1 - t.main (start + 4) c_SRGTX) = 0 then [] else atPos 4) := by
  dsimp only
  have hn : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have he : (j + 2) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
  have gate (k : Nat) (hk : k < h) := signed_row_for_successor H L hT j k hj hk
  have mask (k : Nat) (hk : k < h) : t.main (j * h + k) c_SLF =
      (t.main ((j + 1) * h) c_SLOCKW + t.main ((j + 1) * h) c_SREGW) *
      ((if k = 2 then 1 else 0) + ((if k = 3 then 1 else 0) + (if k = 4 then 1 else 0)) *
        (1 - t.main (j * h + k) c_SRGTX)) := by
    have hm : (j * h + k) % h = k := by rw [Nat.mul_comm j h, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    simpa [L.p2, L.p3, L.p4, hm, h5, show j * h + k < segs * h by omega] using gate k hk
  have flat : ∀ k, 5 ≤ k → k ≤ h → txList t (j * h + k) = txList t (j * h + 5) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hlo hhi
      by_cases eq : k + 1 = 5
      · rw [eq]
      have z := mask k (by omega)
      simp [show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega] at z
      rw [Nat.add_succ, txList, z, if_pos rfl, List.append_nil]
      exact ih (by omega) (by omega)
  conv_lhs => rw [hn, flat h h5 le_rfl]
  have z0 := mask 0 (by omega)
  have z1 := mask 1 (by omega)
  have s2 := mask 2 (by omega)
  have s3 := mask 3 (by omega)
  have s4 := mask 4 (by omega)
  norm_num at z0 z1 s2 s3 s4
  simp only [Nat.add_succ, Nat.add_zero, txList, z0, z1, s2, s3, s4, if_pos, List.append_nil]

/-- Executed words sit at offsets 0, 1 and h-2 for a lock and at offset 0 for a registration. -/
theorem executed_row_in_segment (L : Layout segs h t.pp) (S : ParseSat t) (hT : segs * h ≤ t.T)
    (j k : Nat) (hj : (j + 1) * h ≤ segs * h) (hk : k < h) :
    lockGate t (j * h + k) =
      t.main (j * h) c_SLOCKW * ((if k = 0 then 1 else 0) +
        (if k = 1 then 1 else 0) + (if k + 2 = h then 1 else 0)) +
      t.main (j * h) c_SREGW * (if k = 0 then 1 else 0) := by
  have hn : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have h2 := L.two_le
  have hm : (j * h + k) % h = k := by rw [Nat.mul_comm j h, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have nextMod : (j * h + k + 1) % h = (k + 1) % h := by
    rw [Nat.add_assoc, Nat.mul_comm j h, Nat.mul_add_mod]
  have sel : t.pp (j * h + k + 1) 3 = if k + 2 = h then 1 else 0 := by
    rw [L.smlast, nextMod]
    by_cases inside : k + 1 < h
    · rw [Nat.mod_eq_of_lt inside]
      simp only [show j * h + k + 1 < segs * h by omega, true_and]
      by_cases last : k + 2 = h <;> simp [last, show k + 1 = h - 1 ↔ k + 2 = h by omega]
    · have eq : k + 1 = h := by omega
      simp [eq, show 0 ≠ h - 1 by omega, show k + 2 ≠ h by omega]
  rw [lockGate, Specie.Machines.Grammar.lock_const L S.hold_lock j hj hT _ (by omega) (by omega),
    Specie.Machines.Grammar.reg_const L S.hold_reg j hj hT _ (by omega) (by omega), sel, L.sc0, L.sc1, hm]
  simp [show j * h + k < segs * h by omega]

/-- The execution-side prefix at the next segment boundary, including the last real segment. -/
theorem executed_segment_words (L : Layout segs h t.pp) (S : ParseSat t) (hT : segs * h ≤ t.T)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (h5 : 5 ≤ h) :
    let start := j * h
    let lock := t.main start c_SLOCKW
    let reg := t.main start c_SREGW
    let atPos := fun k => [word t (start + k) 5396]
    lockList t ((j + 1) * h) = lockList t start ++
      (if lock + reg = 0 then [] else atPos 0) ++
      (if lock = 0 then [] else atPos 1) ++
      (if lock = 0 then [] else atPos (h - 2)) := by
  dsimp only
  have mask (k : Nat) (hk : k < h) := executed_row_in_segment L S hT j k hj hk
  have flat : ∀ k, 2 ≤ k → k ≤ h - 2 → lockList t (j * h + k) = lockList t (j * h + 2) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hlo hhi
      by_cases eq : k + 1 = 2
      · rw [eq]
      have z := mask k (by omega)
      simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k + 2 ≠ h by omega] at z
      rw [Nat.add_succ, lockList, z, if_pos rfl, List.append_nil]
      exact ih (by omega) (by omega)
  have s0 := mask 0 (by omega)
  have s1 := mask 1 (by omega)
  have sp := mask (h - 2) (by omega)
  have sl := mask (h - 1) (by omega)
  simp [show 2 ≠ h by omega] at s0
  simp [show 3 ≠ h by omega] at s1
  simp [show h - 2 ≠ 0 by omega, show h - 2 ≠ 1 by omega, show h - 2 + 2 = h by omega] at sp
  simp [show h - 1 ≠ 0 by omega, show h - 1 ≠ 1 by omega, show h - 1 + 2 ≠ h by omega] at sl
  rw [show (j + 1) * h = (j * h + (h - 1)) + 1 by rw [Nat.succ_mul]; omega,
    lockList, sl, if_pos rfl, List.append_nil,
    show j * h + (h - 1) = (j * h + (h - 2)) + 1 by omega, lockList, sp,
    flat _ (by omega) le_rfl]
  simp only [Nat.add_succ, Nat.add_zero, lockList, s0, s1]

end Specie.SlfOwn
