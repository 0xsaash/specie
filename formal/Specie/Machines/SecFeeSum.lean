import Specie.Machines.SecFee
import Specie.Machines.AccumulatorRanges
import Specie.Machines.CompositionOccupancy
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Security-fee sum, trace side: the SEC accumulator read on the last real row is a sum of the
protocol's `sec_fee` over the block's transaction-end segments.
Three steps: the accumulator is the running row sum of `smlast * STXE * SEC`; rows are reindexed
to segments; and each segment's term is `sec_fee(height, that segment's IAMT)`.
The rate, division and floor come from the gates, nothing about the fee is assumed.
The final step reindexes the segment sum to a sum over the body's transactions, via an abstract
enumeration of each transaction's end segment with four properties the caller supplies.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.SecFeeSum

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.Layout Specie.AuthModP Specie.Machines.LiftCore

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- A row's fee contribution: last-row flag times transaction-end flag times SEC. -/
def secStep (t : Trace) (r : Nat) : Int := t.pp r 3 * (t.main r c_STXEW * Specie.Machines.SecFee.secOf (t.main r))
def secSum (t : Trace) : Nat → Int
  | 0 => 0
  | r + 1 => secSum t r + secStep t r

def segSec (t : Trace) (h j : Nat) : Int :=
  t.main (j * h + h - 1) c_STXEW * Specie.Machines.SecFee.secOf (t.main (j * h + h - 1))
def secTotal (t : Trace) (h : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => secTotal t h n + segSec t h n

def segFee (t : Trace) (h j : Nat) : Int :=
  t.main (j * h + h - 1) c_STXEW
    * Specie.Machines.SecFee.secFeeOf (Specie.CV1.rawHeight t) (Specie.Machines.SecFee.iamtOf (t.main (j * h + h - 1)))
def feeTotal (t : Trace) (h : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => feeTotal t h n + segFee t h n

/-- The SEC accumulator equals the running sum of per-row fee contributions. -/
theorem asec_eq_secSum (M : ModPremises t segs h E P) (L : Layout segs h t.pp) :
    ∀ r, r < t.T → t.main r c_ASEC + 65536 * t.main r c_ASEC_1 = secSum t r := by
  obtain ⟨h0, hstep, hhold⟩ := Specie.Machines.AccumulatorRanges.asec_rec (canon M) (bools M) (dranges M) L
    M.sec_acc_gates (by have := segs_le_class M; omega)
  intro r
  induction r with
  | zero => intro hT; obtain ⟨e1, e2⟩ := h0 hT; simp only [secSum, e1, e2]; ring
  | succ r ih =>
    intro hr
    have hih := ih (by omega)
    have he : secSum t (r + 1) = secSum t r + secStep t r := rfl
    rcases (canon M).pp01 r 3 (by decide) with e | e
    · obtain ⟨el, eh⟩ := hhold r hr e
      rw [el, eh, he, hih]
      simp only [secStep, e, zero_mul, add_zero]
    ·
      obtain ⟨el, eh⟩ := hstep r hr e
      rw [el, eh, he]
      simp only [secStep, Specie.Machines.SecFee.secOf, e, one_mul]
      linarith [hih]

theorem secSum_const_of_zero (L : Layout segs h t.pp) (m : Nat)
    (hz : ∀ i, m ≤ i → i < m + (h - 1) → secStep t i = 0) :
    ∀ k, k ≤ h - 1 → secSum t (m + k) = secSum t m := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have he : secSum t (m + (k + 1)) = secSum t (m + k) + secStep t (m + k) := rfl
    rw [he, hz (m + k) (by omega) (by omega), add_zero]
    exact ih (by omega)

/-- The row sum reindexes to segments: only a segment's last row contributes. -/
theorem secSum_seg (M : ModPremises t segs h E P) (L : Layout segs h t.pp) :
    ∀ n, n ≤ segs → secSum t (n * h) = secTotal t h n := by
  have h19 := M.h19
  intro n
  induction n with
  | zero => intro _; simp [secTotal, secSum]
  | succ n ih =>
    intro hn
    have hih := ih (by omega)
    have hz : ∀ i, n * h ≤ i → i < n * h + (h - 1) → secStep t i = 0 := by
      intro i h1 h2
      have hrw : i = (i - n * h) + n * h := by omega
      have hmod : i % h = i - n * h := by
        conv_lhs => rw [hrw]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hz0 : t.pp i 3 = 0 := by rw [L.smlast]; rw [if_neg]; intro hc; rw [hmod] at hc; omega
      simp only [secStep, hz0, zero_mul]
    have hwin : secSum t (n * h + (h - 1)) = secSum t (n * h) :=
      secSum_const_of_zero L (n * h) hz (h - 1) le_rfl
    have hrw2 : n * h + (h - 1) = (h - 1) + n * h := by omega
    have hlastmod : (n * h + (h - 1)) % h = h - 1 := by
      rw [hrw2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmul : (n + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hn
    have hlt : n * h + (h - 1) < segs * h := by rw [Nat.succ_mul] at hmul; omega
    have hpp : t.pp (n * h + (h - 1)) 3 = 1 := by rw [L.smlast]; rw [if_pos ⟨hlt, hlastmod⟩]
    have hsucc : (n + 1) * h = n * h + (h - 1) + 1 := by rw [Nat.succ_mul]; omega
    have he : secSum t (n * h + (h - 1) + 1) = secSum t (n * h + (h - 1)) + secStep t (n * h + (h - 1)) := rfl
    rw [hsucc, he, hwin, hih]
    simp only [secStep, hpp, one_mul, secTotal, segSec]
    rw [show n * h + h - 1 = n * h + (h - 1) from by omega]

/-- The accumulator plus the last real row's own term is a segment sum. -/
theorem asec_plus_last (M : ModPremises t segs h E P) (L : Layout segs h t.pp) (hpos : 0 < segs * h) :
    t.main (segs * h - 1) c_ASEC + 65536 * t.main (segs * h - 1) c_ASEC_1
      + (t.main (segs * h - 1) c_STXEW * t.main (segs * h - 1) c_SEC_LO
         + 65536 * (t.main (segs * h - 1) c_STXEW * t.main (segs * h - 1) c_SEC_HI))
    = secTotal t h segs := by
  have h19 := M.h19
  have hpad := M.hpad
  have hacc := asec_eq_secSum M L (segs * h - 1) (by omega)
  have hpp := L.smlast_last_real hpos
  have he : secSum t (segs * h - 1 + 1) = secSum t (segs * h - 1) + secStep t (segs * h - 1) := rfl
  have hfix : segs * h - 1 + 1 = segs * h := by omega
  rw [hfix] at he
  have htot := secSum_seg M L segs le_rfl
  simp only [secStep, hpp, one_mul, Specie.Machines.SecFee.secOf] at he
  rw [← htot, he, ← hacc]
  ring

/-- Each transaction-end segment's term is the protocol fee on its gross input. -/
theorem segSec_eq_segFee (M : ModPremises t segs h E P) (L : Layout segs h t.pp)
    (hE : SatAll t Composition.emissionGates) (hrem : Sat t Specie.Extracted.SecDiv.ogc2)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) : segSec t h j = segFee t h j := by
  have h19 := M.h19
  have hpad := M.hpad
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hrT : j * h + h - 1 < t.T := by omega
  rcases (dranges M).b01 2963 (by decide) (j * h + h - 1) hrT with e | e
  · simp only [segSec, segFee, e, zero_mul]
  · simp only [segSec, segFee, e, one_mul,
      Specie.Machines.SecFee.sec_eq_secFeeOf M hE hrem (j * h + h - 1) hrT e]

/-- The segment sum of SEC terms equals the segment sum of protocol fees. -/
theorem secTotal_eq_feeTotal (M : ModPremises t segs h E P) (L : Layout segs h t.pp)
    (hE : SatAll t Composition.emissionGates) (hrem : Sat t Specie.Extracted.SecDiv.ogc2) :
    ∀ n, n ≤ segs → secTotal t h n = feeTotal t h n := by
  have h19 := M.h19
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hjle : (n + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hn
    simp only [secTotal, feeTotal, ih (by omega), segSec_eq_segFee M L hE hrem n hjle]

/-- The accumulator plus the last row's term is a sum of protocol fees over segments. -/
theorem asec_is_fee_total (M : ModPremises t segs h E P) (L : Layout segs h t.pp)
    (hE : SatAll t Composition.emissionGates) (hrem : Sat t Specie.Extracted.SecDiv.ogc2)
    (hpos : 0 < segs * h) :
    t.main (segs * h - 1) c_ASEC + 65536 * t.main (segs * h - 1) c_ASEC_1
      + (t.main (segs * h - 1) c_STXEW * t.main (segs * h - 1) c_SEC_LO
         + 65536 * (t.main (segs * h - 1) c_STXEW * t.main (segs * h - 1) c_SEC_HI))
    = feeTotal t h segs := by
  rw [asec_plus_last M L hpos, secTotal_eq_feeTotal M L hE hrem segs le_rfl]


theorem take_succ_sum {α : Type} (g : α → Int) (l : List α) (c : Nat) (x : α)
    (hx : l[c]? = some x) : ((l.take (c + 1)).map g).sum = ((l.take c).map g).sum + g x := by
  rw [List.take_succ, hx]
  simp

/-- The segment fee sum equals the sum over the transaction list. -/
theorem feeTotal_eq_tx_sum {α : Type} (g : α → Int) (txs : List α) (e : Nat → Nat)
    (hrange : ∀ k, k < txs.length → e k < segs)
    (hmono : ∀ k k', k < k' → k' < txs.length → e k < e k')
    (hval : ∀ k, ∀ hk : k < txs.length, segFee t h (e k) = g txs[k])
    (hcov : ∀ j, j < segs → segFee t h j ≠ 0 → ∃ k, k < txs.length ∧ j = e k) :
    feeTotal t h segs = (txs.map g).sum := by
  have key : ∀ m, m ≤ segs → ∃ c, c ≤ txs.length ∧ (∀ k, k < txs.length → (e k < m ↔ k < c))
      ∧ feeTotal t h m = ((txs.take c).map g).sum := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨0, Nat.zero_le _, ?_, by simp [feeTotal]⟩
      intro k hk; simp
    | succ m ih =>
      intro hm
      obtain ⟨c, hc, hinv, hsum⟩ := ih (by omega)
      have hstep : feeTotal t h (m + 1) = feeTotal t h m + segFee t h m := rfl
      by_cases hhit : ∃ k, k < txs.length ∧ m = e k
      · obtain ⟨k, hk, hek⟩ := hhit
        have hkc : k = c := by
          have h2 : ¬ (k < c) := fun hx => (by omega : ¬ (e k < m)) ((hinv k hk).mpr hx)
          have h3 : ∀ k', k' < k → k' < c := fun k' hk' =>
            (hinv k' (by omega)).mp (by have := hmono k' k hk' hk; omega)
          by_contra hne
          exact absurd (h3 c (by omega)) (by omega)
        have hinj : ∀ k', k' < txs.length → e k' = m → k' = k := by
          intro k' hk' heq
          rcases Nat.lt_trichotomy k' k with hx | hx | hx
          · have := hmono k' k hx hk; omega
          · exact hx
          · have := hmono k k' hx hk'; omega
        refine ⟨c + 1, by omega, ?_, ?_⟩
        · intro k' hk'
          constructor
          · intro hlt
            rcases Nat.lt_or_ge (e k') m with hb | hge
            · have := (hinv k' hk').mp hb; omega
            · have := hinj k' hk' (by omega); omega
          · intro hlt
            rcases Nat.lt_or_ge k' c with hb | hge
            · have := (hinv k' hk').mpr hb; omega
            · have hkk : k' = k := by omega
              rw [hkk, ← hek]; omega
        ·
          have hxc : txs[c]? = some txs[c] := List.getElem?_eq_getElem (by omega)
          have hvc := hval c (by omega)
          have hmc : m = e c := by rw [hek, hkc]
          rw [hstep, hsum, take_succ_sum g txs c txs[c] hxc, hmc, hvc]
      · push_neg at hhit
        have hz : segFee t h m = 0 := by
          by_contra hnz
          obtain ⟨k, hk, hek⟩ := hcov m (by omega) hnz
          exact hhit k hk hek
        refine ⟨c, hc, ?_, by rw [hstep, hz, add_zero, hsum]⟩
        intro k' hk'
        constructor
        · intro hlt
          rcases Nat.lt_or_ge (e k') m with hb | hge
          · exact (hinv k' hk').mp hb
          · exact absurd (by omega : m = e k') (hhit k' hk')
        · intro hlt; have := (hinv k' hk').mpr hlt; omega
  obtain ⟨c, hc, hinv, hsum⟩ := key segs le_rfl
  have hcn : c = txs.length := by
    by_contra hne
    have hlt : c < txs.length := by omega
    have := (hinv c hlt).mp (hrange c hlt)
    omega
  rw [hsum, hcn, List.take_length]

end Specie.Machines.SecFeeSum
