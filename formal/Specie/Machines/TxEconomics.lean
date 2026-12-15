import Specie.Machines.TxToState
import Specie.Protocol.ExecLink
import Specie.Machines.TxSums
import Specie.Machines.ExtractedCapProof
import Specie.Machines.ExtractedAmountProof
import Specie.Machines.ExtractedFloorProof
import Specie.Gen.ExtractedLockFloor
import Specie.Machines.DerivedRanges
import Specie.Gen.ExtractedTxSums
import Specie.Gen.ExtractedSlastOut
import Mathlib.Tactic

/-!
Transaction economics: conservation of one v1 transaction at the segment level.
`Specie.Machines.TxSums.tx_conservation_derived_fee` states conservation over a transaction's row
window. Here the row sums become segment sums: a row contributes only on a segment's commit-row-0,
where the delete or ordinary-output selector picks the amount word. With the v1 shape (deletes
then outputs) the sum of delete amounts equals the sum of output amounts plus the derived base
fee floor(baseFee * (19 + 7300*n_in + 104*n_out) / 7527) plus the security fee.
`amount_of_segment` ties a delete segment's amount to the wire input it is (the exec link).
The module also covers canonical amount limbs, the dust floor, the lock minimum and the
single-output rule for lock and register transactions.
Not here: the bijection between segments and wire inputs/outputs (the `sum_link` obligation of
`BlockComposition`).
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.TxEconomics
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Layout Specie.Machines.TxSums Specie.Machines.LiftCore

variable {t : Trace} {P : Word → Word → Word} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}

/-- The count-cap gates: input and output counts plus their complements equal 32. -/
def capGates : List Gate := [Specie.Extracted.Cap.ogc0, Specie.Extracted.Cap.ogc1, Specie.Extracted.Cap.ogc2, Specie.Extracted.Cap.ogc3, Specie.Extracted.Cap.ogc4, Specie.Extracted.Cap.ogc5, Specie.Extracted.Cap.ogc6, Specie.Extracted.Cap.ogc7, Specie.Extracted.Cap.ogc8, Specie.Extracted.Cap.ogc9, Specie.Extracted.Cap.ogc10, Specie.Extracted.Cap.ogc11, Specie.Extracted.Cap.ogc12, Specie.Extracted.Cap.ogc13]
/-- The amount-canonicity gates: input/output amount limbs of non-register commit-row-0 are 16-bit. -/
def amountGates : List Gate := [Specie.Extracted.Amount.ogc0, Specie.Extracted.Amount.ogc1, Specie.Extracted.Amount.ogc2, Specie.Extracted.Amount.ogc3, Specie.Extracted.Amount.ogc4, Specie.Extracted.Amount.ogc5, Specie.Extracted.Amount.ogc6, Specie.Extracted.Amount.ogc7, Specie.Extracted.Amount.ogc8, Specie.Extracted.Amount.ogc9, Specie.Extracted.Amount.ogc10, Specie.Extracted.Amount.ogc11, Specie.Extracted.Amount.ogc12, Specie.Extracted.Amount.ogc13, Specie.Extracted.Amount.ogc14, Specie.Extracted.Amount.ogc15, Specie.Extracted.Amount.ogc16, Specie.Extracted.Amount.ogc17, Specie.Extracted.Amount.ogc18, Specie.Extracted.Amount.ogc19, Specie.Extracted.Amount.ogc20, Specie.Extracted.Amount.ogc21, Specie.Extracted.Amount.ogc22, Specie.Extracted.Amount.ogc23, Specie.Extracted.Amount.ogc24, Specie.Extracted.Amount.ogc25, Specie.Extracted.Amount.ogc26, Specie.Extracted.Amount.ogc27, Specie.Extracted.Amount.ogc28, Specie.Extracted.Amount.ogc29, Specie.Extracted.Amount.ogc30, Specie.Extracted.Amount.ogc31, Specie.Extracted.Amount.ogc32, Specie.Extracted.Amount.ogc33]

/-- The dust floor gates: on a floor-gated row amount minus 21000 is a 16-bit value. -/
def floorGates : List Gate := [Specie.Extracted.Floor.ogc0, Specie.Extracted.Floor.ogc1, Specie.Extracted.Floor.ogc2, Specie.Extracted.Floor.ogc3, Specie.Extracted.Floor.ogc4, Specie.Extracted.Floor.ogc5, Specie.Extracted.Floor.ogc6]
-- IDENTITY: block_tx24_tx_sums ogc0
def g_lock_nout : Gate := Specie.Extracted.TxSums.ogc0
-- IDENTITY: block_tx24_tx_sums ogc1
def g_reg_nout : Gate := Specie.Extracted.TxSums.ogc1
-- IDENTITY: block_tx24_slastout ogc50
def g_ocm0 : Gate := Specie.Extracted.SlastOut.ogc50
-- IDENTITY: block_tx24_slastout ogc51
def g_sflrw : Gate := Specie.Extracted.SlastOut.ogc51
def sflrGates : List Gate := [g_ocm0, g_sflrw]

/-- Integer satisfaction of the economics regions that have no generated lift. -/
structure EconSat (t : Trace) : Prop where
  sflr : SatAll t sflrGates
  sums : SatAll t [Specie.Extracted.TxSums.ogc8, Specie.Extracted.TxSums.ogc9, Specie.Extracted.TxSums.ogc10, Specie.Extracted.TxSums.ogc11,
    Specie.Extracted.TxSums.ogc20, Specie.Extracted.TxSums.ogc21, Specie.Extracted.TxSums.ogc22, Specie.Extracted.TxSums.ogc23]
  counts : SatAll t [Specie.Extracted.TxSums.ogc2, Specie.Extracted.TxSums.ogc3, Specie.Extracted.TxSums.ogc14, Specie.Extracted.TxSums.ogc15]
  lock_nout : Sat t g_lock_nout
  reg_nout : Sat t g_reg_nout
  cons_lo : Sat t Specie.Extracted.Cons.consBorrowLo
  cons_hi : Sat t Specie.Extracted.Cons.consBorrowHi

/-- The count-cap gates hold over the integers, from the lifted region. -/
theorem cap_of_M {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : ModPremises t segs h E P) : SatAll t capGates := by
  intro g hg
  apply sat_cap M
  simp only [capGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Specie.Gen.LiftCap.gates, Specie.Gen.LiftCap.gates0]

/-- The amount-canonicity gates hold over the integers, from the lifted region. -/
theorem amount_of_M {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : ModPremises t segs h E P) : SatAll t amountGates := by
  intro g hg
  apply sat_amount M
  simp only [amountGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Specie.Gen.LiftAmount.gates, Specie.Gen.LiftAmount.gates0, Specie.Gen.LiftAmount.gates1]

/-- The fee-derivation gates hold over the integers, from the lifted region. -/
theorem fee_of_M (M : ModPremises t segs h E P) : SatAll t feeDerivGates := by
  intro g hg
  apply sat_fee_deriv M
  simp only [feeDerivGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Specie.Gen.LiftFeeDeriv.gates, Specie.Gen.LiftFeeDeriv.gates0, Specie.Gen.LiftFeeDeriv.gates1]

/-- The base-fee-times-vsize product is nonnegative on every row. -/
theorem nonneg_of_M (M : ModPremises t segs h E P) : ∀ e, e < t.T → 0 ≤ (t.pub_ 90 + 65536 * t.pub_ 91) * ((t.main e 4842 + t.main e 4843 * 2 + t.main e 4844 * 4 + t.main e 4845 * 8 + t.main e 4846 * 16 + t.main e 4847 * 32 + t.main e 4848 * 64 + t.main e 4849 * 128) + 256 * (t.main e 4850 + t.main e 4851 * 2 + t.main e 4852 * 4 + t.main e 4853 * 8 + t.main e 4854 * 16 + t.main e 4855 * 32 + t.main e 4856 * 64 + t.main e 4857 * 128) + 65536 * (t.main e 4858 + t.main e 4859 * 2)) := by
  intro e he
  have u90 := (canon M).pub 90; have u91 := (canon M).pub 91
  have b4842 := b01_range ((bools M).b 4842 (by decide) e he)
  have b4843 := b01_range ((bools M).b 4843 (by decide) e he)
  have b4844 := b01_range ((bools M).b 4844 (by decide) e he)
  have b4845 := b01_range ((bools M).b 4845 (by decide) e he)
  have b4846 := b01_range ((bools M).b 4846 (by decide) e he)
  have b4847 := b01_range ((bools M).b 4847 (by decide) e he)
  have b4848 := b01_range ((bools M).b 4848 (by decide) e he)
  have b4849 := b01_range ((bools M).b 4849 (by decide) e he)
  have b4850 := b01_range ((bools M).b 4850 (by decide) e he)
  have b4851 := b01_range ((bools M).b 4851 (by decide) e he)
  have b4852 := b01_range ((bools M).b 4852 (by decide) e he)
  have b4853 := b01_range ((bools M).b 4853 (by decide) e he)
  have b4854 := b01_range ((bools M).b 4854 (by decide) e he)
  have b4855 := b01_range ((bools M).b 4855 (by decide) e he)
  have b4856 := b01_range ((bools M).b 4856 (by decide) e he)
  have b4857 := b01_range ((bools M).b 4857 (by decide) e he)
  have b4858 := b01_range ((bools M).b 4858 (by decide) e he)
  have b4859 := b01_range ((bools M).b 4859 (by decide) e he)
  apply mul_nonneg <;> omega


theorem sumFrom_add (f : Nat → Int) (a b : Nat) (hab : a ≤ b) : ∀ c, b ≤ c → sumFrom f a c = sumFrom f a b + sumFrom f b c := by
  intro c hbc
  induction c with
  | zero => have : b = 0 := by omega
            subst this; simp [sumFrom_le]
  | succ c ih =>
    by_cases hb : b ≤ c
    · rw [sumFrom_succ_of_le _ _ _ (by omega), sumFrom_succ_of_le _ _ _ hb, ih hb]; ring
    · have : b = c + 1 := by omega
      subst this; rw [sumFrom_le f (c + 1) (c + 1) le_rfl]; ring

theorem sumFrom_congr (f g : Nat → Int) (a : Nat) : ∀ m, (∀ r, a ≤ r → r < m → f r = g r) → sumFrom f a m = sumFrom g a m := by
  intro m; induction m with
  | zero => intro _; rw [sumFrom_le f a 0 (by omega), sumFrom_le g a 0 (by omega)]
  | succ m ih =>
    intro hfg
    by_cases ham : a ≤ m
    · rw [sumFrom_succ_of_le _ _ _ ham, sumFrom_succ_of_le _ _ _ ham, ih (fun r h1 h2 => hfg r h1 (by omega)), hfg m ham (by omega)]
    · rw [sumFrom_le f a (m + 1) (by omega), sumFrom_le g a (m + 1) (by omega)]

theorem sumFrom_zero_fun (a : Nat) : ∀ m, sumFrom (fun _ => (0 : Int)) a m = 0 := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [sumFrom_succ_of_le _ _ _ ham, ih]; ring
    · exact sumFrom_le _ a (m + 1) (by omega)

theorem sumFrom_zero (f : Nat → Int) (a m : Nat) (hz : ∀ r, a ≤ r → r < m → f r = 0) : sumFrom f a m = 0 := by
  rw [sumFrom_congr f (fun _ => 0) a m hz, sumFrom_zero_fun]

theorem sumFrom_const (a : Nat) : ∀ m, a ≤ m → sumFrom (fun _ => (1 : Int)) a m = ((m - a : Nat) : Int) := by
  intro m; induction m with
  | zero => intro h; have : a = 0 := by omega
            subst this; simp [sumFrom_le]
  | succ m ih =>
    intro h
    by_cases ham : a ≤ m
    · rw [sumFrom_succ_of_le _ _ _ ham, ih ham]; omega
    · have : a = m + 1 := by omega
      subst this; rw [sumFrom_le _ (m + 1) (m + 1) le_rfl]; simp

theorem sumFrom_split (F f g : Nat → Int) (c : Int) (hF : ∀ j, F j = f j + c * g j) (a : Nat) :
    ∀ m, sumFrom F a m = sumFrom f a m + c * sumFrom g a m := by
  intro m; induction m with
  | zero => rw [sumFrom_le F a 0 (by omega), sumFrom_le f a 0 (by omega), sumFrom_le g a 0 (by omega)]; ring
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [sumFrom_succ_of_le _ _ _ ham, sumFrom_succ_of_le _ _ _ ham, sumFrom_succ_of_le _ _ _ ham, ih, hF m]; ring
    · rw [sumFrom_le F a (m + 1) (by omega), sumFrom_le f a (m + 1) (by omega), sumFrom_le g a (m + 1) (by omega)]; ring

/-- The lower part of a window split at jd sums over the segments up to jd. -/
theorem sumFrom_if_le (g : Nat → Int) (j0 jd je : Nat) (h1 : j0 ≤ jd + 1) (h2 : jd + 1 ≤ je + 1) :
    sumFrom (fun j => if j ≤ jd then g j else 0) j0 (je + 1) = sumFrom g j0 (jd + 1) := by
  rw [sumFrom_add _ j0 (jd + 1) h1 (je + 1) h2, sumFrom_zero _ (jd + 1) (je + 1) (fun r hr _ => by rw [if_neg (by omega)]),
    sumFrom_congr _ g j0 (jd + 1) (fun r _ hr => by rw [if_pos (by omega)])]; ring

/-- The upper part of a window split at jd sums over the segments after jd. -/
theorem sumFrom_if_gt (g : Nat → Int) (j0 jd je : Nat) (h1 : j0 ≤ jd + 1) (h2 : jd + 1 ≤ je + 1) :
    sumFrom (fun j => if jd < j then g j else 0) j0 (je + 1) = sumFrom g (jd + 1) (je + 1) := by
  rw [sumFrom_add _ j0 (jd + 1) h1 (je + 1) h2, sumFrom_zero _ j0 (jd + 1) (fun r _ hr => by rw [if_neg (by omega)]),
    sumFrom_congr _ g (jd + 1) (je + 1) (fun r hr _ => by rw [if_pos (by omega)])]; ring

/-- A segment's window sum is its first row's value when other rows contribute nothing. -/
theorem sumFrom_segment (f : Nat → Int) (s h : Nat) (hh : 1 ≤ h) (hz : ∀ r, s < r → r < s + h → f r = 0) :
    sumFrom f s (s + h) = f s := by
  have : ∀ m, m + 1 ≤ h → sumFrom f s (s + m + 1) = f s := by
    intro m; induction m with
    | zero => intro _; rw [Nat.add_zero, sumFrom_succ_of_le _ _ _ le_rfl, sumFrom_le f s s le_rfl]; ring
    | succ m ih =>
      intro hm
      rw [show s + (m + 1) + 1 = (s + m + 1) + 1 by ring, sumFrom_succ_of_le _ _ _ (by omega), ih (by omega), hz (s + m + 1) (by omega) (by omega)]; ring
  have := this (h - 1) (by omega)
  rwa [show s + (h - 1) + 1 = s + h by omega] at this

/-- The window sum over segments is the sum of per-segment values. -/
theorem sumFrom_segments (f : Nat → Int) (g : Nat → Int) (h : Nat) (hh : 1 ≤ h) (j0 : Nat) :
    ∀ je, j0 ≤ je → (∀ j, j0 ≤ j → j ≤ je → sumFrom f (j * h) (j * h + h) = g j) →
      sumFrom f (j0 * h) ((je + 1) * h) = sumFrom g j0 (je + 1) := by
  intro je hje hseg
  induction je with
  | zero =>
    have : j0 = 0 := by omega
    subst this
    rw [sumFrom_succ_of_le g 0 0 le_rfl, sumFrom_le g 0 0 le_rfl]
    have := hseg 0 le_rfl le_rfl
    simp only [Nat.zero_mul, zero_add] at this ⊢; rw [Nat.one_mul]; simpa using this
  | succ je ih =>
    by_cases hj : j0 ≤ je
    · have hstep := hseg (je + 1) (by omega) le_rfl
      rw [show (je + 1 + 1) * h = (je + 1) * h + h by ring, sumFrom_add f (j0 * h) ((je + 1) * h) (Nat.mul_le_mul_right h (by omega)) _ (by omega),
        ih hj (fun j h1 h2 => hseg j h1 (by omega)), hstep, sumFrom_succ_of_le g j0 (je + 1) (by omega)]
    · have : j0 = je + 1 := by omega
      subst this
      have hstep := hseg (je + 1) le_rfl le_rfl
      rw [show (je + 1 + 1) * h = (je + 1) * h + h by ring, hstep, sumFrom_succ_of_le g (je + 1) (je + 1) le_rfl, sumFrom_le g (je + 1) (je + 1) le_rfl]; ring

/-- On a non-commit-row-0 row the input/output contributions and counts vanish. -/
theorem contributions_off (L : Layout segs h t.pp) (r : Nat) (hr : r % h ≠ 0 ∨ segs * h ≤ r) :
    inAmt t 0 r = 0 ∧ inAmt t 1 r = 0 ∧ outAmt t 0 r = 0 ∧ outAmt t 1 r = 0 ∧ inCnt t r = 0 ∧ outSel t r = 0 := by
  have h0 : t.pp r 0 = 0 := by
    rw [L.sc0]; rw [if_neg]; intro hc; rcases hr with hr | hr
    · exact hr hc.2
    · omega
  simp [inAmt, outAmt, outSel, inCnt, h0]

theorem sumFrom_eq_sum_Ico (f : Nat → Int) (a : Nat) : ∀ m, a ≤ m → sumFrom f a m = ∑ j ∈ Finset.Ico a m, f j := by
  intro m; induction m with
  | zero => intro h; have : a = 0 := by omega
            subst this; simp [sumFrom_le]
  | succ m ih =>
    intro h
    by_cases ham : a ≤ m
    · rw [sumFrom_succ_of_le _ _ _ ham, ih ham, Finset.sum_Ico_succ_top ham]
    · have : a = m + 1 := by omega
      subst this; simp [sumFrom_le]

/-- A duplicate-free list injected into a segment window sums to the window sum. -/
theorem list_sum_eq_sumFrom {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup) (g : α → Nat) (v : α → Int) (f : Nat → Int)
    (j0 jd : Nat) (hj : j0 ≤ jd + 1)
    (hrange : ∀ x ∈ L, j0 ≤ g x ∧ g x ≤ jd) (hinj : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y)
    (hlen : L.length = jd + 1 - j0) (hv : ∀ x ∈ L, v x = f (g x)) :
    (L.map v).sum = sumFrom f j0 (jd + 1) := by
  rw [sumFrom_eq_sum_Ico f j0 (jd + 1) hj, ← List.sum_toFinset v hL]
  have hinjOn : Set.InjOn g L.toFinset := by
    intro x hx y hy hxy
    exact hinj x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hxy
  have himg : L.toFinset.image g = Finset.Ico j0 (jd + 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      have := hrange x (List.mem_toFinset.mp hx)
      exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩
    · rw [Finset.card_image_of_injOn hinjOn, List.toFinset_card_of_nodup hL, Nat.card_Ico, hlen]
  rw [← himg, Finset.sum_image hinjOn]
  exact Finset.sum_congr rfl (fun x hx => hv x (List.mem_toFinset.mp hx))

/-- A mod-p set carry at a segment boundary gives next c = this c'. -/
theorem set_step_next (C : Canon t) {c c' : Nat} {g : Gate} (hg : SatModP t g)
    (hdef : g = fun l n lp np pub_ FIRST LAST TRANS => (TRANS * ((lp 3) * ((n c) - (l c')))))
    (r : Nat) (hr : r + 1 < t.T) (h3 : t.pp r 3 = 1) : t.main (r + 1) c = t.main r c' := by
  have h := Specie.Machines.DerivedRanges.modp_interior hg r hr
  subst hdef
  simp only [h3] at h
  have c1 := C.main (r + 1) c; have c2 := C.main r c'
  have hz := lift3 C.prime h (by omega) (by omega) (by omega)
  simp only [one_mul] at hz
  linarith

/-- The mirror carry: this c = next c' on a segment's last row. -/
theorem set_step_this (C : Canon t) {c c' : Nat} {g : Gate} (hg : SatModP t g)
    (hdef : g = fun l n lp np pub_ FIRST LAST TRANS => (TRANS * ((lp 3) * ((l c) - (n c')))))
    (r : Nat) (hr : r + 1 < t.T) (h3 : t.pp r 3 = 1) : t.main r c = t.main (r + 1) c' := by
  have h := Specie.Machines.DerivedRanges.modp_interior hg r hr
  subst hdef
  simp only [h3] at h
  have c1 := C.main r c; have c2 := C.main (r + 1) c'
  have hz := lift3 C.prime h (by omega) (by omega) (by omega)
  simp only [one_mul] at hz
  linarith

/-- A transaction window: delete segments j0..jd, ordinary output segments jd+1..je. -/
structure Win (t : Trace) (h j0 jd je : Nat) : Prop where
  j0_pos : 1 ≤ j0
  j0_le : j0 ≤ jd
  jd_le : jd ≤ je
  del : ∀ j, j0 ≤ j → j ≤ jd → t.main (j * h) 2954 = 1
  out : ∀ j, jd < j → j ≤ je → t.main (j * h) 2954 = 0 ∧ t.main (j * h) 2959 = 1
  start : t.main (j0 * h) 2962 = 1 ∧ t.pp (j0 * h) 0 = 1
  rst : t.main (j0 * h + 1) 3444 = 1
  nostart : ∀ q, j0 * h + 1 < q → q < (je + 1) * h → t.main q 2962 * t.pp q 0 = 0 ∧ t.main q 3444 = 0
  stxe : t.main ((je + 1) * h - 1) 2963 = 1

/-- The amount a segment's commit-row-0 carries: two 16-bit limbs recombined. -/
def amt (t : Trace) (h : Nat) (j : Nat) : Int := t.main (j * h) 0 + 65536 * t.main (j * h) 1

/-- The transaction index is constant across every segment of a window, for every version. -/
theorem txidx_const_win (M : ModPremises t segs h E P) (Gr : SatAll t Specie.Machines.TxToState.txidxGates)
    {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (j : Nat) (hj0 : j0 ≤ j) (hjj : j ≤ je) : t.main (j * h + 1) 4373 = t.main (j0 * h) 4373 := by
  have L := M.layout
  have h2 := L.two_le
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  refine Specie.Machines.TxToState.txidx_const_gen M Gr j0 j hj hj0 (fun j' hj' hj'j => ?_)
  have hsc0 : t.pp (j' * h) 0 = 1 := by
    rw [L.sc0]
    rw [if_pos ⟨by have := Nat.mul_le_mul_right h (show j' + 1 ≤ j + 1 by omega); rw [Nat.succ_mul j' h] at this; omega, Nat.mul_mod_left _ _⟩]
  have hno := (W.nostart (j' * h)
    (by have := Nat.mul_le_mul_right h (show j0 + 1 ≤ j' by omega); rw [Nat.succ_mul j0 h] at this; omega)
    (by have := Nat.mul_le_mul_right h (show j' + 1 ≤ je + 1 by omega); rw [Nat.succ_mul j' h] at this; omega)).1
  rw [hsc0, mul_one] at hno; exact hno

/-- The reset fires on the transaction's first row and nowhere else in the window. -/
theorem win_reset_window (M : ModPremises t segs h E P) {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    reset t (j0 * h) = 1 ∧ ∀ q, j0 * h < q → q ≤ (je + 1) * h - 1 → reset t q = 0 := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  obtain ⟨hstart, hsc0a⟩ := W.start
  refine ⟨by simp only [reset]; rw [hstart, hsc0a]; ring, ?_⟩
  intro q hq1 hq2
  by_cases hqa : q = j0 * h + 1
  · have hz : t.pp q 0 = 0 := by
      rw [hqa, L.sc0]; rw [if_neg]; intro hc; have := hc.2
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at this; omega
    simp only [reset]; rw [hz]; ring
  · have := (W.nostart q (by omega) (by omega)).1
    simp only [reset]; rw [mul_comm]; exact this

/-- Per-segment values on each commit-row-0 of the window: deletes up to jd, outputs after. -/
theorem win_window_rows (M : ModPremises t segs h E P) {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    ∀ j, j0 ≤ j → j ≤ je →
      inCnt t (j * h) = (if j ≤ jd then 1 else 0) ∧ outSel t (j * h) = (if jd < j then 1 else 0)
      ∧ (∀ i, inAmt t i (j * h) = if j ≤ jd then t.main (j * h) i else 0)
      ∧ (∀ i, outAmt t i (j * h) = if jd < j then t.main (j * h) i else 0) := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  intro j hj0 hjle
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  have hjh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hs : t.pp (j * h) 0 = 1 := by
    rw [L.sc0]; rw [if_pos ⟨by omega, Nat.mul_mod_left _ _⟩]
  by_cases hjd : j ≤ jd
  · obtain ⟨hdel, _, hins, _, _, _, hrel, hscb, hscb2⟩ := Specie.Machines.TxToState.delete_row_class M j hj (by omega) (W.del j hj0 hjd) (j * h) le_rfl (by omega)
    refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩ <;> simp [inCnt, outSel, inAmt, outAmt, hs, hdel, hins, hscb, hscb2, hrel, hjd, show ¬ jd < j by omega]
  · obtain ⟨hdel0, hout0⟩ := W.out j (by omega) hjle
    have hins0 : t.main (j * h) 2955 = 1 := by
      have hodef := Specie.Machines.Grammar.out_def S.out_def (j * h) (by omega)
      obtain ⟨_, _, bi, _⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h) (by omega)
      rcases bi with h0 | h1
      · rw [h0, zero_mul] at hodef; omega
      · exact h1
    obtain ⟨hins, _, hdel, _, _, _, hrel, hscb, hscb2⟩ := Specie.Machines.TxToState.insert_row_class M j hj (by omega) hins0 hout0 (j * h) le_rfl (by omega)
    refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩ <;> simp [inCnt, outSel, inAmt, outAmt, hs, hdel, hins, hscb, hscb2, hrel, hjd, show jd < j by omega]

/-- The window's row sums are the segment sums, and counts are segment counts. -/
theorem win_window_sums (M : ModPremises t segs h E P) {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    sumFrom (inAmt t 0) (j0 * h) ((je + 1) * h) = sumFrom (fun j => t.main (j * h) 0) j0 (jd + 1)
    ∧ sumFrom (inAmt t 1) (j0 * h) ((je + 1) * h) = sumFrom (fun j => t.main (j * h) 1) j0 (jd + 1)
    ∧ sumFrom (outAmt t 0) (j0 * h) ((je + 1) * h) = sumFrom (fun j => t.main (j * h) 0) (jd + 1) (je + 1)
    ∧ sumFrom (outAmt t 1) (j0 * h) ((je + 1) * h) = sumFrom (fun j => t.main (j * h) 1) (jd + 1) (je + 1)
    ∧ sumFrom (inCnt t) (j0 * h) ((je + 1) * h) = ((jd + 1 - j0 : Nat) : Int)
    ∧ sumFrom (outSel t) (j0 * h) ((je + 1) * h) = ((je - jd : Nat) : Int) := by
  have L := M.layout
  have h19 := M.h19
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  have hrow := win_window_rows M W hje
  have hoff : ∀ j r, j * h < r → r < j * h + h → r % h ≠ 0 := by
    intro j r hr1 hr2 hc
    have hr : r = (r - j * h) + j * h := by omega
    rw [hr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hc; omega
  have hw : ∀ (f : Nat → Int) (g : Nat → Int), (∀ j, j0 ≤ j → j ≤ je → f (j * h) = g j) → (∀ r, r % h ≠ 0 → f r = 0) →
      sumFrom f (j0 * h) ((je + 1) * h) = sumFrom g j0 (je + 1) := by
    intro f g hfirst hoffz
    exact sumFrom_segments f g h (by omega) j0 je (by omega) (fun j hj1 hj2 => by
      rw [sumFrom_segment f (j * h) h (by omega) (fun r hr1 hr2 => hoffz r (hoff j r hr1 hr2))]; exact hfirst j hj1 hj2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw (inAmt t 0) (fun j => if j ≤ jd then t.main (j * h) 0 else 0) (fun j h1 h2 => (hrow j h1 h2).2.2.1 0) (fun r hr => (contributions_off L r (Or.inl hr)).1),
      sumFrom_if_le _ j0 jd je (by omega) (by omega)]
  · rw [hw (inAmt t 1) (fun j => if j ≤ jd then t.main (j * h) 1 else 0) (fun j h1 h2 => (hrow j h1 h2).2.2.1 1) (fun r hr => (contributions_off L r (Or.inl hr)).2.1),
      sumFrom_if_le _ j0 jd je (by omega) (by omega)]
  · rw [hw (outAmt t 0) (fun j => if jd < j then t.main (j * h) 0 else 0) (fun j h1 h2 => (hrow j h1 h2).2.2.2 0) (fun r hr => (contributions_off L r (Or.inl hr)).2.2.1),
      sumFrom_if_gt _ j0 jd je (by omega) (by omega)]
  · rw [hw (outAmt t 1) (fun j => if jd < j then t.main (j * h) 1 else 0) (fun j h1 h2 => (hrow j h1 h2).2.2.2 1) (fun r hr => (contributions_off L r (Or.inl hr)).2.2.2.1),
      sumFrom_if_gt _ j0 jd je (by omega) (by omega)]
  · rw [hw (inCnt t) (fun j => if j ≤ jd then 1 else 0) (fun j h1 h2 => (hrow j h1 h2).1) (fun r hr => (contributions_off L r (Or.inl hr)).2.2.2.2.1),
      sumFrom_if_le _ j0 jd je (by omega) (by omega), sumFrom_const j0 (jd + 1) (by omega)]
  · rw [hw (outSel t) (fun j => if jd < j then 1 else 0) (fun j h1 h2 => (hrow j h1 h2).2.1) (fun r hr => (contributions_off L r (Or.inl hr)).2.2.2.2.2),
      sumFrom_if_gt _ j0 jd je (by omega) (by omega), sumFrom_const (jd + 1) (je + 1) (by omega), show je + 1 - (jd + 1) = je - jd by omega]

/-- The tx-end counts are the window's shape: delete and output segment counts. -/
theorem win_counts_segments (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    t.main ((je + 1) * h - 1) 4827 = ((jd + 1 - j0 : Nat) : Int) ∧ t.main ((je + 1) * h - 1) 4828 = ((je - jd : Nat) : Int) := by
  have L := M.layout
  have hpad := M.hpad
  have h19 := M.h19
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hae : j0 * h ≤ (je + 1) * h - 1 := by have := Nat.mul_le_mul_right h (show j0 ≤ je by omega); omega
  have heT : (je + 1) * h - 1 < t.T := by omega
  obtain ⟨ha, hnores⟩ := win_reset_window M W hje
  obtain ⟨n1, n2⟩ := counts_from_reset Ec.counts L.sgen_zero (L.sc0_zero M.hpos) (j0 * h) ha ((je + 1) * h - 1) hae heT hnores
  have he1 : (je + 1) * h - 1 + 1 = (je + 1) * h := by omega
  rw [he1] at n1 n2
  obtain ⟨_, _, _, _, w5, w6⟩ := win_window_sums M W hje
  exact ⟨n1.trans w5, n2.trans w6⟩

/-- The tx-end fee cells equal the derived base fee for the window's counts. -/
theorem win_derived_fee (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    t.main ((je + 1) * h - 1) 2658 + 65536 * t.main ((je + 1) * h - 1) 2659
      = (t.pub_ 90 + 65536 * t.pub_ 91) * (19 + t.main ((je + 1) * h - 1) 4378 * 156 + t.main ((je + 1) * h - 1) 4380 * 200
          + ((jd + 1 - j0 : Nat) : Int) * 7300 + ((je - jd : Nat) : Int) * 104) / 7527 := by
  have hpad := M.hpad
  have heT : (je + 1) * h - 1 < t.T := by omega
  obtain ⟨n1, n2⟩ := win_counts_segments M Ec W hje
  have := derived_fee_cells (fee_of_M M) _ heT W.stxe ((nonneg_of_M M) _ heT)
  rw [n1, n2] at this
  exact this

/-- Conservation at the segment level: delete amounts equal outputs plus base fee. -/
theorem win_conservation_segments (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    sumFrom (amt t h) j0 (jd + 1)
      = sumFrom (amt t h) (jd + 1) (je + 1)
        + (t.pub_ 90 + 65536 * t.pub_ 91) * (19 + t.main ((je + 1) * h - 1) 4378 * 156 + t.main ((je + 1) * h - 1) 4380 * 200
            + ((jd + 1 - j0 : Nat) : Int) * 7300 + ((je - jd : Nat) : Int) * 104) / 7527
        + (t.main ((je + 1) * h - 1) 5864 + 65536 * t.main ((je + 1) * h - 1) 5865)
        + t.main ((je + 1) * h - 1) 4377 * (t.main ((je + 1) * h - 1) 1759 + 65536 * t.main ((je + 1) * h - 1) 1760)
        + t.main ((je + 1) * h - 1) 4380 * 210000 := by
  have L := M.layout
  have hpad := M.hpad
  have h19 := M.h19
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hae : j0 * h ≤ (je + 1) * h - 1 := by have := Nat.mul_le_mul_right h (show j0 ≤ je by omega); omega
  have heT : (je + 1) * h - 1 < t.T := by omega
  obtain ⟨ha, hnores⟩ := win_reset_window M W hje
  have hcons := tx_conservation_derived_fee Ec.sums Ec.counts (fee_of_M M) Ec.cons_lo Ec.cons_hi L.sgen_zero (L.sc0_zero M.hpos)
    (j0 * h) ((je + 1) * h - 1) ha hnores hae heT W.stxe ((nonneg_of_M M) _ heT)
  have he1 : (je + 1) * h - 1 + 1 = (je + 1) * h := by omega
  rw [he1] at hcons
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := win_window_sums M W hje
  rw [w1, w2, w3, w4, w5, w6] at hcons
  rw [sumFrom_split (amt t h) (fun j => t.main (j * h) 0) (fun j => t.main (j * h) 1) 65536 (fun j => rfl) j0 (jd + 1),
    sumFrom_split (amt t h) (fun j => t.main (j * h) 0) (fun j => t.main (j * h) 1) 65536 (fun j => rfl) (jd + 1) (je + 1)]
  linarith [hcons]

/-- The per-transaction input accumulator at the tx end is the window's gross input. -/
theorem win_iamt_is_gross (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    t.main ((je + 1) * h - 1) 538 + 65536 * t.main ((je + 1) * h - 1) 539
      = sumFrom (amt t h) j0 (jd + 1) := by
  have L := M.layout
  have hpad := M.hpad
  have h19 := M.h19
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hae : j0 * h ≤ (je + 1) * h - 1 := by
    have := Nat.mul_le_mul_right h (show j0 ≤ je by omega); omega
  have heT : (je + 1) * h - 1 < t.T := by omega
  obtain ⟨ha, hnores⟩ := win_reset_window M W hje
  obtain ⟨h538, h539, _, _⟩ := sums_from_reset Ec.sums L.sgen_zero (L.sc0_zero M.hpos) (j0 * h) ha
    ((je + 1) * h - 1) hae heT hnores
  have he1 : (je + 1) * h - 1 + 1 = (je + 1) * h := by omega
  rw [he1] at h538 h539
  obtain ⟨w1, w2, _, _, _, _⟩ := win_window_sums M W hje
  rw [h538, h539, w1, w2,
    sumFrom_split (amt t h) (fun j => t.main (j * h) 0) (fun j => t.main (j * h) 1) 65536 (fun j => rfl) j0 (jd + 1)]

/-- The window's input and output counts are at most 32. -/
theorem win_caps (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    jd + 1 - j0 ≤ 32 ∧ je - jd ≤ 32 := by
  have hpad := M.hpad
  have heT : (je + 1) * h - 1 < t.T := by omega
  have hend := W.stxe
  obtain ⟨n1, n2⟩ := win_counts_segments M Ec W hje
  have hc := Specie.Extracted.Cap.extracted_caps (t.main ((je + 1) * h - 1)) (t.main (nextRow t.T ((je + 1) * h - 1))) (t.pp ((je + 1) * h - 1)) (t.pp (nextRow t.T ((je + 1) * h - 1))) t.pub_
    (first ((je + 1) * h - 1)) (last t.T ((je + 1) * h - 1)) (trans t.T ((je + 1) * h - 1)) hend
    ((cap_of_M M _ (by simp [capGates])).row _ heT) ((cap_of_M M _ (by simp [capGates])).row _ heT) ((cap_of_M M _ (by simp [capGates])).row _ heT)
    ((cap_of_M M _ (by simp [capGates])).row _ heT) ((cap_of_M M _ (by simp [capGates])).row _ heT) ((cap_of_M M _ (by simp [capGates])).row _ heT)
    ((cap_of_M M _ (by simp [capGates])).row _ heT) ((cap_of_M M _ (by simp [capGates])).row _ heT) ((cap_of_M M _ (by simp [capGates])).row _ heT)
    ((cap_of_M M _ (by simp [capGates])).row _ heT) ((cap_of_M M _ (by simp [capGates])).row _ heT) ((cap_of_M M _ (by simp [capGates])).row _ heT)
    ((cap_of_M M _ (by simp [capGates])).row _ heT) ((cap_of_M M _ (by simp [capGates])).row _ heT)
  rw [n1, n2] at hc
  constructor <;> omega

/-- A lock transaction's window has exactly one output. -/
theorem lock_win_nout (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hslk : t.main ((je + 1) * h - 1) 4378 = 1) :
    je - jd = 1 := by
  have hpad := M.hpad
  have heT : (je + 1) * h - 1 < t.T := by omega
  have hend := W.stxe
  have n2 := (win_counts_segments M Ec W hje).2
  have g := Ec.lock_nout.row _ heT
  simp only [g_lock_nout, Specie.Extracted.TxSums.ogc0, hend, hslk, n2] at g
  omega

/-- A register transaction's window has exactly one output. -/
theorem register_win_nout (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (hsrg : t.main ((je + 1) * h - 1) 4380 = 1) :
    je - jd = 1 := by
  have hpad := M.hpad
  have heT : (je + 1) * h - 1 < t.T := by omega
  have hend := W.stxe
  have n2 := (win_counts_segments M Ec W hje).2
  have g := Ec.reg_nout.row _ heT
  simp only [g_reg_nout, Specie.Extracted.TxSums.ogc1, hend, hsrg, n2] at g
  omega

/-- The v1 window carries no register marker on any segment's commit-row-0. -/
theorem win_noreg (M : ModPremises t segs h E P) {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    ∀ j, j0 ≤ j → j ≤ je → t.main (j * h) 4376 = 0 := by
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  intro j hj0 hjle
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  have hjh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  by_cases hjd : j ≤ jd
  · exact (Specie.Machines.TxToState.delete_row_class M j hj (by omega) (W.del j hj0 hjd) (j * h) le_rfl (by omega)).2.2.2.2.1
  · obtain ⟨hdel0, hout0⟩ := W.out j (by omega) hjle
    have hins0 : t.main (j * h) 2955 = 1 := by
      have hodef := Specie.Machines.Grammar.out_def S.out_def (j * h) (by omega)
      obtain ⟨_, _, bi, _⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h) (by omega)
      rcases bi with h0 | h1
      · rw [h0, zero_mul] at hodef; omega
      · exact h1
    exact (Specie.Machines.TxToState.insert_row_class M j hj (by omega) hins0 hout0 (j * h) le_rfl (by omega)).2.2.2.2.1

/-- The output flag is 1 on every row of an output segment of the v1 window. -/
theorem win_output_rows_out (M : ModPremises t segs h E P) {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    ∀ j, jd < j → j ≤ je → ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r 2959 = 1 ∧ t.main r 4374 = 0 := by
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  intro j hjd hjle r hr0 hr1
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  have hjh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  obtain ⟨hdel0, hout0⟩ := W.out j hjd hjle
  have hins0 : t.main (j * h) 2955 = 1 := by
    have hodef := Specie.Machines.Grammar.out_def S.out_def (j * h) (by omega)
    obtain ⟨_, _, bi, _⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h) (by omega)
    rcases bi with h0 | h1
    · rw [h0, zero_mul] at hodef; omega
    · exact h1
  obtain ⟨hins, _, _, hlk, _, _, hrel, hscb, hscb2⟩ := Specie.Machines.TxToState.insert_row_class M j hj (by omega) hins0 hout0 r hr0 hr1
  refine ⟨?_, hlk⟩
  rw [Specie.Machines.Grammar.out_def S.out_def r (by omega), hins, hscb, hscb2, hrel]; ring

/-- The floor gate fires on every output of a transaction with at least two outputs. -/
theorem win_floor_gate (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (h2out : jd + 2 ≤ je) :
    ∀ j, jd < j → j ≤ je → t.main (j * h) 2968 = 1 := by
  have L := M.layout
  have hT := hT M
  have hpad := M.hpad
  have h19 := M.h19
  have C := canon M
  have B := bools M
  have G := M.deriv
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  have hout := win_output_rows_out M W hje
  intro j hjd hjle
  have hj : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  have hjh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hrT : j * h < t.T := by omega
  have hs : t.pp (j * h) 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by omega, Nat.mul_mod_left _ _⟩]
  have hocm : t.main (j * h) 2967 = 1 := by
    have g := (Ec.sflr g_ocm0 (by simp [sflrGates])).row (j * h) hrT
    simp only [g_ocm0, Specie.Extracted.SlastOut.ogc50] at g
    rw [hs, (hout j hjd hjle (j * h) le_rfl (by omega)).1] at g; linarith
  have hpb := Specie.Machines.DerivedRanges.prevout_bool C B L G (j * h) hrT
  have hhb : t.main (j * h) 2966 = 0 ∨ t.main (j * h) 2966 = 1 :=
    Specie.Machines.DerivedRanges.hasnext_out C B L G M.hpos hT (Specie.Machines.DerivedRanges.terminal_of_padded L hpad) (j * h) hrT
      (by rw [(hout j hjd hjle (j * h) le_rfl (by omega)).1]; norm_num)
  have hone : t.main (j * h) 2965 = 1 ∨ t.main (j * h) 2966 = 1 := by
    by_cases hprev : jd + 1 < j
    ·
      left
      have hjm : (j - 1 + 1) * h = j * h := by rw [show j - 1 + 1 = j by omega]
      have hjmh : (j - 1) * h + h = j * h := by rw [← Nat.succ_mul, hjm]
      have h3 : t.pp (j * h - 1) 3 = 1 := by
        rw [L.smlast]; rw [if_pos]; constructor
        · omega
        · have e : j * h - 1 = (j - 1) * h + (h - 1) := by omega
          rw [e, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hset := set_step_next C G.prevout_set rfl (j * h - 1) (by omega) h3
      rw [show j * h - 1 + 1 = j * h by omega] at hset
      rw [hset]
      exact (hout (j - 1) (by omega) (by omega) (j * h - 1) (by omega) (by omega)).1
    ·
      right
      have hnext : (j + 1 + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 + 1 ≤ je + 1)) hje
      have hjh2 : (j + 1 + 1) * h = (j + 1) * h + h := Nat.succ_mul (j + 1) h
      have h3 : t.pp (j * h + (h - 1)) 3 = 1 := by
        rw [L.smlast]; rw [if_pos]; constructor
        · omega
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hset := set_step_this C G.hasnext_set rfl (j * h + (h - 1)) (by omega) h3
      have hc := Specie.Machines.DerivedRanges.hasnext_const C L G j hj hT (j * h + (h - 1)) (by omega) le_rfl
      rw [← hc, hset, show j * h + (h - 1) + 1 = (j + 1) * h by omega]
      exact (hout (j + 1) (by omega) (by omega) ((j + 1) * h) le_rfl (by omega)).1
  have g := (Ec.sflr g_sflrw (by simp [sflrGates])).row (j * h) hrT
  simp only [g_sflrw, Specie.Extracted.SlastOut.ogc51] at g
  rw [hocm] at g
  rcases hpb with hp | hp <;> rcases hhb with hq | hq <;> simp only [hp, hq] at g hone <;> first | linarith | (simp at hone)

/-- The fee and expiry limbs of a v1 transaction are 16-bit. -/
theorem win_head_limbs_canonical (M : ModPremises t segs h E P) {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    (0 ≤ t.main (j0 * h + 1) 2973 ∧ t.main (j0 * h + 1) 2973 ≤ 65535) ∧ (0 ≤ t.main (j0 * h + 1) 2974 ∧ t.main (j0 * h + 1) 2974 ≤ 65535)
    ∧ (0 ≤ t.main (j0 * h + 1) 2975 ∧ t.main (j0 * h + 1) 2975 ≤ 65535) ∧ (0 ≤ t.main (j0 * h + 1) 2976 ∧ t.main (j0 * h + 1) 2976 ≤ 65535) := by
  have L := M.layout
  have hT := hT M
  have hpad := M.hpad
  have h19 := M.h19
  have S := parseSat M
  have D := dranges M
  have _s1 := W.j0_pos; have _s2 := W.j0_le; have _s3 := W.jd_le
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hj0h : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
  have hle := Nat.mul_le_mul_right h (show j0 ≤ je by omega)
  have haT : j0 * h + 1 < t.T := by omega
  have heT : (je + 1) * h - 1 < t.T := by omega
  have hrst := W.rst
  have hnorst : ∀ q, j0 * h + 1 < q → q ≤ (je + 1) * h - 1 → t.main q 3444 = 0 :=
    fun q h1 h2 => (W.nostart q h1 (by omega)).2
  have hend := W.stxe
  obtain ⟨c0, c1, _⟩ := Head.signed_fee_ceiling (canon M) (bools M) (dranges M) (sat_fc M) (satmodp_fc_ceil M) (j0 * h + 1) ((je + 1) * h - 1) (by omega) heT hrst hnorst hend
  have hend' : t.main ((je + 1) * h - 1) 2963 ≠ 0 := by rw [hend]; norm_num
  have hrst' : t.main (j0 * h + 1) 3444 ≠ 0 := by rw [hrst]; norm_num
  have r0 := D.gr 3960 2963 0 65535 (by simp [gatedRangeTable]) _ heT hend'
  have r1 := D.gr 3961 2963 0 65535 (by simp [gatedRangeTable]) _ heT hend'
  have r2 := D.gr 2975 3444 0 65535 (by simp [gatedRangeTable]) _ haT hrst'
  have r3 := D.gr 2976 3444 0 65535 (by simp [gatedRangeTable]) _ haT hrst'
  rw [c0] at r0; rw [c1] at r1
  exact ⟨r0, r1, r2, r3⟩

/-- On a non-register segment's commit-row-0 the amount limbs are 16-bit. -/
theorem segment_amount_canonical (M : ModPremises t segs h E P) (Ec : EconSat t) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hreg : t.main (j * h) 4376 = 0) :
    (0 ≤ t.main (j * h) 0 ∧ t.main (j * h) 0 < 65536) ∧ (0 ≤ t.main (j * h) 1 ∧ t.main (j * h) 1 < 65536) := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have hjh : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hrT : j * h < t.T := by omega
  have hs : t.pp (j * h) 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by omega, Nat.mul_mod_left _ _⟩]
  exact Specie.Extracted.Amount.extracted_amount_canonical (t.main (j * h)) (t.main (nextRow t.T (j * h))) (t.pp (j * h)) (t.pp (nextRow t.T (j * h))) t.pub_
    (first (j * h)) (last t.T (j * h)) (trans t.T (j * h)) hs hreg
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT) (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)
    (((amount_of_M M) _ (by simp [amountGates])).row _ hrT)

/-- A wire amount whose amount word is canonical limbs lies in [0, 2^32). -/
theorem amount_bounds_of_amountWord (t : Trace) (j h : Nat) (a : Int)
    (hw : word t (j * h) 0 = Specie.Protocol.amountWord a)
    (hc : (0 ≤ t.main (j * h) 0 ∧ t.main (j * h) 0 < 65536) ∧ (0 ≤ t.main (j * h) 1 ∧ t.main (j * h) 1 < 65536)) :
    0 ≤ a ∧ a ≤ 4294967295 := by
  have h0 : t.main (j * h) 0 = Specie.Protocol.amountWord a ⟨0, by omega⟩ := congrFun hw ⟨0, by omega⟩
  have h1 : t.main (j * h) 1 = Specie.Protocol.amountWord a ⟨1, by omega⟩ := congrFun hw ⟨1, by omega⟩
  simp only [Specie.Protocol.amountWord, Specie.Protocol.w, Specie.Protocol.lo16, Specie.Protocol.hi16] at h0 h1
  simp at h0 h1
  rw [h0, h1] at hc
  have := Int.emod_add_mul_ediv a 65536
  omega


theorem bounds01 {x : Int} (h : x = 0 ∨ x = 1) : 0 ≤ x ∧ x ≤ 1 := by rcases h with rfl | rfl <;> norm_num

theorem floor_bit_cols : ∀ c, c ∈ List.range' 2919 34 → c ∈ boolColsList := by decide




theorem amount_bit_cols : ∀ c, c ∈ List.range' 2887 32 → c ∈ boolColsList := by decide

private theorem floorGate_bounds (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T) :
    0 ≤ t.main r 2968 + t.main r 2967 * t.main r 4378 + t.pp r 0 * t.main r 4375 ∧
    t.main r 2968 + t.main r 2967 * t.main r 4378 + t.pp r 0 * t.main r 4375 ≤ 3 := by
  have C := canon M
  have B := bools M
  have s := bounds01 ((dranges M).b01 2968 (by decide) r hr)
  have o := bounds01 (Specie.Machines.DerivedRanges.ocm0_eq C B M.layout M.deriv r hr).2
  have l := bounds01 (B.b 4378 (by decide) r hr)
  have p := bounds01 (C.pp01 r 0 (by decide))
  have v := bounds01 (B.b 4375 (by decide) r hr)
  have ol := mul_le_mul o.2 l.2 l.1 (by decide : (0 : Int) ≤ 1)
  have pv := mul_le_mul p.2 v.2 v.1 (by decide : (0 : Int) ≤ 1)
  have := mul_nonneg o.1 l.1
  have := mul_nonneg p.1 v.1
  omega

private theorem floor_row_active (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T)
    (hs : t.main r 2968 + t.main r 2967 * t.main r 4378 + t.pp r 0 * t.main r 4375 ≠ 0) :
    (0 ≤ t.main r 0 ∧ t.main r 0 ≤ 65535) ∧ (0 ≤ t.main r 1 ∧ t.main r 1 ≤ 65535) := by
  have C := canon M
  have B := bools M
  have startInsert : t.pp r 0 = 1 ∧ t.main r 2955 = 1 := by
    by_cases ordinary : t.main r 2968 = 0
    · rw [ordinary, zero_add] at hs
      have oc := (Specie.Machines.DerivedRanges.ocm0_eq C B M.layout M.deriv r hr).1
      have out := (Specie.Machines.DerivedRanges.out_eq C B M.layout M.deriv r hr).1
      have rel := (Specie.Machines.DerivedRanges.ins_impl C B M.deriv r hr).2
      constructor
      · rcases C.pp01 r 0 (by decide) with h | h
        · simp [h] at oc; simp [h, oc] at hs
        · exact h
      · rcases B.b 2955 (by decide) r hr with h | h
        · simp [h] at rel out; simp [out] at oc; simp [rel, oc] at hs
        · exact h
    · exact Specie.Machines.DerivedRanges.sflrw_row C B M.layout M.deriv r hr ordinary
  have oh := Specie.Machines.DerivedRanges.onehot C B M.deriv r hr
  have hd := bounds01 (B.b 2954 (by decide) r hr)
  have hm := bounds01 (B.b 2969 (by decide) r hr)
  have hl := bounds01 (B.b 4374 (by decide) r hr)
  have hg := bounds01 (B.b 4376 (by decide) r hr)
  have hrow : t.pp r 0 = 1 ∧ t.main r 4376 = 0 := ⟨startInsert.1, by omega⟩
  have a0 := (amount_of_M M Specie.Extracted.Amount.ogc0 (by simp [amountGates])).row r hr
  have a1 := (amount_of_M M Specie.Extracted.Amount.ogc1 (by simp [amountGates])).row r hr
  simp only [Specie.Extracted.Amount.ogc0, Specie.Extracted.Amount.ogc1, hrow.1, hrow.2, sub_zero, one_mul] at a0 a1
  have b2887 := bounds01 ((bools M).b 2887 (amount_bit_cols 2887 (by decide)) r hr)
  have b2888 := bounds01 ((bools M).b 2888 (amount_bit_cols 2888 (by decide)) r hr)
  have b2889 := bounds01 ((bools M).b 2889 (amount_bit_cols 2889 (by decide)) r hr)
  have b2890 := bounds01 ((bools M).b 2890 (amount_bit_cols 2890 (by decide)) r hr)
  have b2891 := bounds01 ((bools M).b 2891 (amount_bit_cols 2891 (by decide)) r hr)
  have b2892 := bounds01 ((bools M).b 2892 (amount_bit_cols 2892 (by decide)) r hr)
  have b2893 := bounds01 ((bools M).b 2893 (amount_bit_cols 2893 (by decide)) r hr)
  have b2894 := bounds01 ((bools M).b 2894 (amount_bit_cols 2894 (by decide)) r hr)
  have b2895 := bounds01 ((bools M).b 2895 (amount_bit_cols 2895 (by decide)) r hr)
  have b2896 := bounds01 ((bools M).b 2896 (amount_bit_cols 2896 (by decide)) r hr)
  have b2897 := bounds01 ((bools M).b 2897 (amount_bit_cols 2897 (by decide)) r hr)
  have b2898 := bounds01 ((bools M).b 2898 (amount_bit_cols 2898 (by decide)) r hr)
  have b2899 := bounds01 ((bools M).b 2899 (amount_bit_cols 2899 (by decide)) r hr)
  have b2900 := bounds01 ((bools M).b 2900 (amount_bit_cols 2900 (by decide)) r hr)
  have b2901 := bounds01 ((bools M).b 2901 (amount_bit_cols 2901 (by decide)) r hr)
  have b2902 := bounds01 ((bools M).b 2902 (amount_bit_cols 2902 (by decide)) r hr)
  have b2903 := bounds01 ((bools M).b 2903 (amount_bit_cols 2903 (by decide)) r hr)
  have b2904 := bounds01 ((bools M).b 2904 (amount_bit_cols 2904 (by decide)) r hr)
  have b2905 := bounds01 ((bools M).b 2905 (amount_bit_cols 2905 (by decide)) r hr)
  have b2906 := bounds01 ((bools M).b 2906 (amount_bit_cols 2906 (by decide)) r hr)
  have b2907 := bounds01 ((bools M).b 2907 (amount_bit_cols 2907 (by decide)) r hr)
  have b2908 := bounds01 ((bools M).b 2908 (amount_bit_cols 2908 (by decide)) r hr)
  have b2909 := bounds01 ((bools M).b 2909 (amount_bit_cols 2909 (by decide)) r hr)
  have b2910 := bounds01 ((bools M).b 2910 (amount_bit_cols 2910 (by decide)) r hr)
  have b2911 := bounds01 ((bools M).b 2911 (amount_bit_cols 2911 (by decide)) r hr)
  have b2912 := bounds01 ((bools M).b 2912 (amount_bit_cols 2912 (by decide)) r hr)
  have b2913 := bounds01 ((bools M).b 2913 (amount_bit_cols 2913 (by decide)) r hr)
  have b2914 := bounds01 ((bools M).b 2914 (amount_bit_cols 2914 (by decide)) r hr)
  have b2915 := bounds01 ((bools M).b 2915 (amount_bit_cols 2915 (by decide)) r hr)
  have b2916 := bounds01 ((bools M).b 2916 (amount_bit_cols 2916 (by decide)) r hr)
  have b2917 := bounds01 ((bools M).b 2917 (amount_bit_cols 2917 (by decide)) r hr)
  have b2918 := bounds01 ((bools M).b 2918 (amount_bit_cols 2918 (by decide)) r hr)
  omega

/-- A floor-gated row is a non-register commit-row-0 whose amount limbs are 16-bit. -/
theorem floor_row (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T)
    (hs : t.main r 2968 ≠ 0) :
    (0 ≤ t.main r 0 ∧ t.main r 0 ≤ 65535) ∧ (0 ≤ t.main r 1 ∧ t.main r 1 ≤ 65535) := by
  apply floor_row_active M r hr
  have C := canon M
  have B := bools M
  have a := (bounds01 ((dranges M).b01 2968 (by decide) r hr)).1
  have b := mul_nonneg (C.main r 2967).1 (C.main r 4378).1
  have c := mul_nonneg (bounds01 (C.pp01 r 0 (by decide))).1 (C.main r 4375).1
  omega

/-- The floor high-limb compare gate lifts to the integers (hand lift). -/
theorem floor_ogc4_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.Floor.ogc4 := by
  intro r hr
  have h := M.floor_cmp Specie.Extracted.Floor.ogc4 (by simp) r hr
  simp only [Specie.Extracted.Floor.ogc4] at h ⊢
  have C := canon M
  have c1 := C.main r 1
  have b2919 := bounds01 ((bools M).b 2919 (floor_bit_cols 2919 (by decide)) r hr)
  have b2920 := bounds01 ((bools M).b 2920 (floor_bit_cols 2920 (by decide)) r hr)
  have b2921 := bounds01 ((bools M).b 2921 (floor_bit_cols 2921 (by decide)) r hr)
  have b2922 := bounds01 ((bools M).b 2922 (floor_bit_cols 2922 (by decide)) r hr)
  have b2923 := bounds01 ((bools M).b 2923 (floor_bit_cols 2923 (by decide)) r hr)
  have b2924 := bounds01 ((bools M).b 2924 (floor_bit_cols 2924 (by decide)) r hr)
  have b2925 := bounds01 ((bools M).b 2925 (floor_bit_cols 2925 (by decide)) r hr)
  have b2926 := bounds01 ((bools M).b 2926 (floor_bit_cols 2926 (by decide)) r hr)
  have b2927 := bounds01 ((bools M).b 2927 (floor_bit_cols 2927 (by decide)) r hr)
  have b2928 := bounds01 ((bools M).b 2928 (floor_bit_cols 2928 (by decide)) r hr)
  have b2929 := bounds01 ((bools M).b 2929 (floor_bit_cols 2929 (by decide)) r hr)
  have b2930 := bounds01 ((bools M).b 2930 (floor_bit_cols 2930 (by decide)) r hr)
  have b2931 := bounds01 ((bools M).b 2931 (floor_bit_cols 2931 (by decide)) r hr)
  have b2932 := bounds01 ((bools M).b 2932 (floor_bit_cols 2932 (by decide)) r hr)
  have b2933 := bounds01 ((bools M).b 2933 (floor_bit_cols 2933 (by decide)) r hr)
  have b2934 := bounds01 ((bools M).b 2934 (floor_bit_cols 2934 (by decide)) r hr)
  have b2935 := bounds01 ((bools M).b 2935 (floor_bit_cols 2935 (by decide)) r hr)
  have b2936 := bounds01 ((bools M).b 2936 (floor_bit_cols 2936 (by decide)) r hr)
  have b2937 := bounds01 ((bools M).b 2937 (floor_bit_cols 2937 (by decide)) r hr)
  have b2938 := bounds01 ((bools M).b 2938 (floor_bit_cols 2938 (by decide)) r hr)
  have b2939 := bounds01 ((bools M).b 2939 (floor_bit_cols 2939 (by decide)) r hr)
  have b2940 := bounds01 ((bools M).b 2940 (floor_bit_cols 2940 (by decide)) r hr)
  have b2941 := bounds01 ((bools M).b 2941 (floor_bit_cols 2941 (by decide)) r hr)
  have b2942 := bounds01 ((bools M).b 2942 (floor_bit_cols 2942 (by decide)) r hr)
  have b2943 := bounds01 ((bools M).b 2943 (floor_bit_cols 2943 (by decide)) r hr)
  have b2944 := bounds01 ((bools M).b 2944 (floor_bit_cols 2944 (by decide)) r hr)
  have b2945 := bounds01 ((bools M).b 2945 (floor_bit_cols 2945 (by decide)) r hr)
  have b2946 := bounds01 ((bools M).b 2946 (floor_bit_cols 2946 (by decide)) r hr)
  have b2947 := bounds01 ((bools M).b 2947 (floor_bit_cols 2947 (by decide)) r hr)
  have b2948 := bounds01 ((bools M).b 2948 (floor_bit_cols 2948 (by decide)) r hr)
  have b2949 := bounds01 ((bools M).b 2949 (floor_bit_cols 2949 (by decide)) r hr)
  have b2950 := bounds01 ((bools M).b 2950 (floor_bit_cols 2950 (by decide)) r hr)
  have b2951 := bounds01 ((bools M).b 2951 (floor_bit_cols 2951 (by decide)) r hr)
  have b2952 := bounds01 ((bools M).b 2952 (floor_bit_cols 2952 (by decide)) r hr)
  have gate := floorGate_bounds M r hr
  refine mul_liftable_gated C.prime (bounded_liftable _ (by omega))
    (fun hne => bounded_liftable _ (by have := (floor_row_active M r hr hne).2; omega)) h

theorem floor_ogc5_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.Floor.ogc5 := by
  intro r hr
  have h := M.floor_cmp Specie.Extracted.Floor.ogc5 (by simp) r hr
  simp only [Specie.Extracted.Floor.ogc5] at h ⊢
  have C := canon M
  have c0 := C.main r 0
  have b2919 := bounds01 ((bools M).b 2919 (floor_bit_cols 2919 (by decide)) r hr)
  have b2920 := bounds01 ((bools M).b 2920 (floor_bit_cols 2920 (by decide)) r hr)
  have b2921 := bounds01 ((bools M).b 2921 (floor_bit_cols 2921 (by decide)) r hr)
  have b2922 := bounds01 ((bools M).b 2922 (floor_bit_cols 2922 (by decide)) r hr)
  have b2923 := bounds01 ((bools M).b 2923 (floor_bit_cols 2923 (by decide)) r hr)
  have b2924 := bounds01 ((bools M).b 2924 (floor_bit_cols 2924 (by decide)) r hr)
  have b2925 := bounds01 ((bools M).b 2925 (floor_bit_cols 2925 (by decide)) r hr)
  have b2926 := bounds01 ((bools M).b 2926 (floor_bit_cols 2926 (by decide)) r hr)
  have b2927 := bounds01 ((bools M).b 2927 (floor_bit_cols 2927 (by decide)) r hr)
  have b2928 := bounds01 ((bools M).b 2928 (floor_bit_cols 2928 (by decide)) r hr)
  have b2929 := bounds01 ((bools M).b 2929 (floor_bit_cols 2929 (by decide)) r hr)
  have b2930 := bounds01 ((bools M).b 2930 (floor_bit_cols 2930 (by decide)) r hr)
  have b2931 := bounds01 ((bools M).b 2931 (floor_bit_cols 2931 (by decide)) r hr)
  have b2932 := bounds01 ((bools M).b 2932 (floor_bit_cols 2932 (by decide)) r hr)
  have b2933 := bounds01 ((bools M).b 2933 (floor_bit_cols 2933 (by decide)) r hr)
  have b2934 := bounds01 ((bools M).b 2934 (floor_bit_cols 2934 (by decide)) r hr)
  have b2935 := bounds01 ((bools M).b 2935 (floor_bit_cols 2935 (by decide)) r hr)
  have b2936 := bounds01 ((bools M).b 2936 (floor_bit_cols 2936 (by decide)) r hr)
  have b2937 := bounds01 ((bools M).b 2937 (floor_bit_cols 2937 (by decide)) r hr)
  have b2938 := bounds01 ((bools M).b 2938 (floor_bit_cols 2938 (by decide)) r hr)
  have b2939 := bounds01 ((bools M).b 2939 (floor_bit_cols 2939 (by decide)) r hr)
  have b2940 := bounds01 ((bools M).b 2940 (floor_bit_cols 2940 (by decide)) r hr)
  have b2941 := bounds01 ((bools M).b 2941 (floor_bit_cols 2941 (by decide)) r hr)
  have b2942 := bounds01 ((bools M).b 2942 (floor_bit_cols 2942 (by decide)) r hr)
  have b2943 := bounds01 ((bools M).b 2943 (floor_bit_cols 2943 (by decide)) r hr)
  have b2944 := bounds01 ((bools M).b 2944 (floor_bit_cols 2944 (by decide)) r hr)
  have b2945 := bounds01 ((bools M).b 2945 (floor_bit_cols 2945 (by decide)) r hr)
  have b2946 := bounds01 ((bools M).b 2946 (floor_bit_cols 2946 (by decide)) r hr)
  have b2947 := bounds01 ((bools M).b 2947 (floor_bit_cols 2947 (by decide)) r hr)
  have b2948 := bounds01 ((bools M).b 2948 (floor_bit_cols 2948 (by decide)) r hr)
  have b2949 := bounds01 ((bools M).b 2949 (floor_bit_cols 2949 (by decide)) r hr)
  have b2950 := bounds01 ((bools M).b 2950 (floor_bit_cols 2950 (by decide)) r hr)
  have b2951 := bounds01 ((bools M).b 2951 (floor_bit_cols 2951 (by decide)) r hr)
  have b2952 := bounds01 ((bools M).b 2952 (floor_bit_cols 2952 (by decide)) r hr)
  have gate := floorGate_bounds M r hr
  refine mul_liftable_gated C.prime (bounded_liftable _ (by omega))
    (fun hne => bounded_liftable _ (by have := (floor_row_active M r hr hne).1; omega)) h

/-- The floor gates hold over the integers. -/
theorem floor_of_M (M : ModPremises t segs h E P) : SatAll t floorGates := by
  intro g hg
  simp only [floorGates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sat_floor M _ (by simp [Specie.Gen.LiftFloor.gates, Specie.Gen.LiftFloor.gates0])
  · exact sat_floor M _ (by simp [Specie.Gen.LiftFloor.gates, Specie.Gen.LiftFloor.gates0])
  · exact sat_floor M _ (by simp [Specie.Gen.LiftFloor.gates, Specie.Gen.LiftFloor.gates0])
  · exact sat_floor M _ (by simp [Specie.Gen.LiftFloor.gates, Specie.Gen.LiftFloor.gates0])
  · exact floor_ogc4_lift M
  · exact floor_ogc5_lift M
  · exact sat_floor M _ (by simp [Specie.Gen.LiftFloor.gates, Specie.Gen.LiftFloor.gates0])

theorem floor_on_selected_row (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T)
    (active : t.main r 2968 + t.main r 2967*t.main r 4378 + t.pp r 0*t.main r 4375 ≠ 0) :
    21000 ≤ t.main r 0 + 65536 * t.main r 1 := by
  have h0 := (floor_of_M M Specie.Extracted.Floor.ogc4 (by simp [floorGates])).row r hr
  have h1 := (floor_of_M M Specie.Extracted.Floor.ogc5 (by simp [floorGates])).row r hr
  have h2 := (floor_of_M M Specie.Extracted.Floor.ogc6 (by simp [floorGates])).row r hr
  simp only [Specie.Extracted.Floor.ogc4, Specie.Extracted.Floor.ogc5, Specie.Extracted.Floor.ogc6] at h0 h1 h2
  replace h0 := (mul_eq_zero.mp h0).resolve_left active
  replace h1 := (mul_eq_zero.mp h1).resolve_left active
  replace h2 := (mul_eq_zero.mp h2).resolve_left active
  have b2919 := bounds01 ((bools M).b 2919 (floor_bit_cols 2919 (by decide)) r hr)
  have b2920 := bounds01 ((bools M).b 2920 (floor_bit_cols 2920 (by decide)) r hr)
  have b2921 := bounds01 ((bools M).b 2921 (floor_bit_cols 2921 (by decide)) r hr)
  have b2922 := bounds01 ((bools M).b 2922 (floor_bit_cols 2922 (by decide)) r hr)
  have b2923 := bounds01 ((bools M).b 2923 (floor_bit_cols 2923 (by decide)) r hr)
  have b2924 := bounds01 ((bools M).b 2924 (floor_bit_cols 2924 (by decide)) r hr)
  have b2925 := bounds01 ((bools M).b 2925 (floor_bit_cols 2925 (by decide)) r hr)
  have b2926 := bounds01 ((bools M).b 2926 (floor_bit_cols 2926 (by decide)) r hr)
  have b2927 := bounds01 ((bools M).b 2927 (floor_bit_cols 2927 (by decide)) r hr)
  have b2928 := bounds01 ((bools M).b 2928 (floor_bit_cols 2928 (by decide)) r hr)
  have b2929 := bounds01 ((bools M).b 2929 (floor_bit_cols 2929 (by decide)) r hr)
  have b2930 := bounds01 ((bools M).b 2930 (floor_bit_cols 2930 (by decide)) r hr)
  have b2931 := bounds01 ((bools M).b 2931 (floor_bit_cols 2931 (by decide)) r hr)
  have b2932 := bounds01 ((bools M).b 2932 (floor_bit_cols 2932 (by decide)) r hr)
  have b2933 := bounds01 ((bools M).b 2933 (floor_bit_cols 2933 (by decide)) r hr)
  have b2934 := bounds01 ((bools M).b 2934 (floor_bit_cols 2934 (by decide)) r hr)
  have b2935 := bounds01 ((bools M).b 2935 (floor_bit_cols 2935 (by decide)) r hr)
  have b2936 := bounds01 ((bools M).b 2936 (floor_bit_cols 2936 (by decide)) r hr)
  have b2937 := bounds01 ((bools M).b 2937 (floor_bit_cols 2937 (by decide)) r hr)
  have b2938 := bounds01 ((bools M).b 2938 (floor_bit_cols 2938 (by decide)) r hr)
  have b2939 := bounds01 ((bools M).b 2939 (floor_bit_cols 2939 (by decide)) r hr)
  have b2940 := bounds01 ((bools M).b 2940 (floor_bit_cols 2940 (by decide)) r hr)
  have b2941 := bounds01 ((bools M).b 2941 (floor_bit_cols 2941 (by decide)) r hr)
  have b2942 := bounds01 ((bools M).b 2942 (floor_bit_cols 2942 (by decide)) r hr)
  have b2943 := bounds01 ((bools M).b 2943 (floor_bit_cols 2943 (by decide)) r hr)
  have b2944 := bounds01 ((bools M).b 2944 (floor_bit_cols 2944 (by decide)) r hr)
  have b2945 := bounds01 ((bools M).b 2945 (floor_bit_cols 2945 (by decide)) r hr)
  have b2946 := bounds01 ((bools M).b 2946 (floor_bit_cols 2946 (by decide)) r hr)
  have b2947 := bounds01 ((bools M).b 2947 (floor_bit_cols 2947 (by decide)) r hr)
  have b2948 := bounds01 ((bools M).b 2948 (floor_bit_cols 2948 (by decide)) r hr)
  have b2949 := bounds01 ((bools M).b 2949 (floor_bit_cols 2949 (by decide)) r hr)
  have b2950 := bounds01 ((bools M).b 2950 (floor_bit_cols 2950 (by decide)) r hr)
  have b2951 := bounds01 ((bools M).b 2951 (floor_bit_cols 2951 (by decide)) r hr)
  have b2952 := bounds01 ((bools M).b 2952 (floor_bit_cols 2952 (by decide)) r hr)
  omega

/-- On a floor-gated row the amount is at least 21000. -/
theorem floor_on_row (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T)
    (hg : t.main r 2968 = 1) : 21000 ≤ t.main r 0 + 65536*t.main r 1 := by
  have C := canon M
  have b := mul_nonneg (C.main r 2967).1 (C.main r 4378).1
  have c := mul_nonneg (bounds01 (C.pp01 r 0 (by decide))).1 (C.main r 4375).1
  have active : t.main r 2968 + t.main r 2967 * t.main r 4378 + t.pp r 0 * t.main r 4375 ≠ 0 := by omega
  exact floor_on_selected_row M r hr active

theorem lock_change_on_row (M : ModPremises t segs h E P) (Ec : EconSat t) (j : Nat)
    (bound : (j+1)*h ≤ segs*h) (out : t.main (j*h) 2959 = 1)
    (lockEnd : t.main ((j+1)*h-1) 4378 = 1) : 21000 ≤ amt t h j := by
  have hh := M.h19
  have next : (j+1)*h = j*h+h := Nat.succ_mul ..
  have pad := M.hpad
  have start : t.pp (j*h) 0 = 1 := by rw [M.layout.sc0, if_pos ⟨by omega, Nat.mul_mod_left ..⟩]
  have ocm := (Ec.sflr g_ocm0 (by simp [sflrGates])).row (j*h) (by omega)
  simp only [g_ocm0, Specie.Extracted.SlastOut.ogc50, start, out, one_mul] at ocm
  have hold := Specie.Machines.TxVersion.slktx_const M.layout (sat_htx M) (j*h) ((j+1)*h-1)
    (by omega) (by omega) (by omega) (by
      intro r lo hi endrow
      have off : t.pp r 3 = 0 := by
        have within : r-j*h < h := by omega
        have md : r%h = r-j*h := by
          calc r%h = (h*j + (r-j*h))%h := by congr 1; rw [Nat.mul_comm h j]; omega
               _ = r-j*h := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt within]
        rw [M.layout.smlast, if_neg]; rintro ⟨_,last⟩; omega
      omega)
  have lock := hold ((j+1)*h-1) (by omega) le_rfl
  have C := canon M
  have other := mul_nonneg (bounds01 (C.pp01 (j*h) 0 (by decide))).1 (C.main (j*h) 4375).1
  apply floor_on_selected_row M (j*h) (by omega)
  have oc : t.main (j*h) 2967 = 1 := by omega
  rw [oc,one_mul,← lock,lockEnd]
  have := (C.main (j*h) 2968).1
  omega

set_option maxRecDepth 16000 in
theorem lk_bit_cols : ∀ c, c ∈ List.range' 6019 34 → c ∈ boolColsList := by decide

/-- A lock's commit-row-0 is not a register segment, so its amount limbs are 16-bit. -/
theorem lock_row (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T)
    (hlk : t.main r 4374 = 1) (hs : t.pp r 0 = 1) :
    (0 ≤ t.main r 0 ∧ t.main r 0 ≤ 65535) ∧ (0 ≤ t.main r 1 ∧ t.main r 1 ≤ 65535) := by
  obtain ⟨_, bd, bi, bm, _, _, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools r hr
  have hoh := (dranges M).onehot r hr
  rw [hlk] at hoh
  have hreg : t.main r 4376 = 0 := by
    rcases bd with d0 | d1 <;> rcases bi with h0 | h1 <;> rcases bg with g0 | g1 <;>
      rcases bm with m0 | m1 <;> linarith
  have a0 := (amount_of_M M Specie.Extracted.Amount.ogc0 (by simp [amountGates])).row r hr
  have a1 := (amount_of_M M Specie.Extracted.Amount.ogc1 (by simp [amountGates])).row r hr
  simp only [Specie.Extracted.Amount.ogc0, Specie.Extracted.Amount.ogc1, hs, hreg, sub_zero, one_mul] at a0 a1
  have b2887 := bounds01 ((bools M).b 2887 (amount_bit_cols 2887 (by decide)) r hr)
  have b2888 := bounds01 ((bools M).b 2888 (amount_bit_cols 2888 (by decide)) r hr)
  have b2889 := bounds01 ((bools M).b 2889 (amount_bit_cols 2889 (by decide)) r hr)
  have b2890 := bounds01 ((bools M).b 2890 (amount_bit_cols 2890 (by decide)) r hr)
  have b2891 := bounds01 ((bools M).b 2891 (amount_bit_cols 2891 (by decide)) r hr)
  have b2892 := bounds01 ((bools M).b 2892 (amount_bit_cols 2892 (by decide)) r hr)
  have b2893 := bounds01 ((bools M).b 2893 (amount_bit_cols 2893 (by decide)) r hr)
  have b2894 := bounds01 ((bools M).b 2894 (amount_bit_cols 2894 (by decide)) r hr)
  have b2895 := bounds01 ((bools M).b 2895 (amount_bit_cols 2895 (by decide)) r hr)
  have b2896 := bounds01 ((bools M).b 2896 (amount_bit_cols 2896 (by decide)) r hr)
  have b2897 := bounds01 ((bools M).b 2897 (amount_bit_cols 2897 (by decide)) r hr)
  have b2898 := bounds01 ((bools M).b 2898 (amount_bit_cols 2898 (by decide)) r hr)
  have b2899 := bounds01 ((bools M).b 2899 (amount_bit_cols 2899 (by decide)) r hr)
  have b2900 := bounds01 ((bools M).b 2900 (amount_bit_cols 2900 (by decide)) r hr)
  have b2901 := bounds01 ((bools M).b 2901 (amount_bit_cols 2901 (by decide)) r hr)
  have b2902 := bounds01 ((bools M).b 2902 (amount_bit_cols 2902 (by decide)) r hr)
  have b2903 := bounds01 ((bools M).b 2903 (amount_bit_cols 2903 (by decide)) r hr)
  have b2904 := bounds01 ((bools M).b 2904 (amount_bit_cols 2904 (by decide)) r hr)
  have b2905 := bounds01 ((bools M).b 2905 (amount_bit_cols 2905 (by decide)) r hr)
  have b2906 := bounds01 ((bools M).b 2906 (amount_bit_cols 2906 (by decide)) r hr)
  have b2907 := bounds01 ((bools M).b 2907 (amount_bit_cols 2907 (by decide)) r hr)
  have b2908 := bounds01 ((bools M).b 2908 (amount_bit_cols 2908 (by decide)) r hr)
  have b2909 := bounds01 ((bools M).b 2909 (amount_bit_cols 2909 (by decide)) r hr)
  have b2910 := bounds01 ((bools M).b 2910 (amount_bit_cols 2910 (by decide)) r hr)
  have b2911 := bounds01 ((bools M).b 2911 (amount_bit_cols 2911 (by decide)) r hr)
  have b2912 := bounds01 ((bools M).b 2912 (amount_bit_cols 2912 (by decide)) r hr)
  have b2913 := bounds01 ((bools M).b 2913 (amount_bit_cols 2913 (by decide)) r hr)
  have b2914 := bounds01 ((bools M).b 2914 (amount_bit_cols 2914 (by decide)) r hr)
  have b2915 := bounds01 ((bools M).b 2915 (amount_bit_cols 2915 (by decide)) r hr)
  have b2916 := bounds01 ((bools M).b 2916 (amount_bit_cols 2916 (by decide)) r hr)
  have b2917 := bounds01 ((bools M).b 2917 (amount_bit_cols 2917 (by decide)) r hr)
  have b2918 := bounds01 ((bools M).b 2918 (amount_bit_cols 2918 (by decide)) r hr)
  omega

/-- The lock minimum high-limb compare gate lifts to the integers (hand lift). -/
theorem lock_floor_ogc0_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.LockFloor.ogc0 := by
  intro r hr
  have h := M.lock_floor_cmp Specie.Extracted.LockFloor.ogc0 (by simp) r hr
  simp only [Specie.Extracted.LockFloor.ogc0] at h ⊢
  have hb := (bools M).b 4374 (by decide) r hr
  have hp := (canon M).pp01 r 0 (by decide)
  have k6019 := bounds01 ((bools M).b 6019 (lk_bit_cols 6019 (by decide)) r hr)
  have k6020 := bounds01 ((bools M).b 6020 (lk_bit_cols 6020 (by decide)) r hr)
  have k6021 := bounds01 ((bools M).b 6021 (lk_bit_cols 6021 (by decide)) r hr)
  have k6022 := bounds01 ((bools M).b 6022 (lk_bit_cols 6022 (by decide)) r hr)
  have k6023 := bounds01 ((bools M).b 6023 (lk_bit_cols 6023 (by decide)) r hr)
  have k6024 := bounds01 ((bools M).b 6024 (lk_bit_cols 6024 (by decide)) r hr)
  have k6025 := bounds01 ((bools M).b 6025 (lk_bit_cols 6025 (by decide)) r hr)
  have k6026 := bounds01 ((bools M).b 6026 (lk_bit_cols 6026 (by decide)) r hr)
  have k6027 := bounds01 ((bools M).b 6027 (lk_bit_cols 6027 (by decide)) r hr)
  have k6028 := bounds01 ((bools M).b 6028 (lk_bit_cols 6028 (by decide)) r hr)
  have k6029 := bounds01 ((bools M).b 6029 (lk_bit_cols 6029 (by decide)) r hr)
  have k6030 := bounds01 ((bools M).b 6030 (lk_bit_cols 6030 (by decide)) r hr)
  have k6031 := bounds01 ((bools M).b 6031 (lk_bit_cols 6031 (by decide)) r hr)
  have k6032 := bounds01 ((bools M).b 6032 (lk_bit_cols 6032 (by decide)) r hr)
  have k6033 := bounds01 ((bools M).b 6033 (lk_bit_cols 6033 (by decide)) r hr)
  have k6034 := bounds01 ((bools M).b 6034 (lk_bit_cols 6034 (by decide)) r hr)
  have k6035 := bounds01 ((bools M).b 6035 (lk_bit_cols 6035 (by decide)) r hr)
  have k6036 := bounds01 ((bools M).b 6036 (lk_bit_cols 6036 (by decide)) r hr)
  have k6037 := bounds01 ((bools M).b 6037 (lk_bit_cols 6037 (by decide)) r hr)
  have k6038 := bounds01 ((bools M).b 6038 (lk_bit_cols 6038 (by decide)) r hr)
  have k6039 := bounds01 ((bools M).b 6039 (lk_bit_cols 6039 (by decide)) r hr)
  have k6040 := bounds01 ((bools M).b 6040 (lk_bit_cols 6040 (by decide)) r hr)
  have k6041 := bounds01 ((bools M).b 6041 (lk_bit_cols 6041 (by decide)) r hr)
  have k6042 := bounds01 ((bools M).b 6042 (lk_bit_cols 6042 (by decide)) r hr)
  have k6043 := bounds01 ((bools M).b 6043 (lk_bit_cols 6043 (by decide)) r hr)
  have k6044 := bounds01 ((bools M).b 6044 (lk_bit_cols 6044 (by decide)) r hr)
  have k6045 := bounds01 ((bools M).b 6045 (lk_bit_cols 6045 (by decide)) r hr)
  have k6046 := bounds01 ((bools M).b 6046 (lk_bit_cols 6046 (by decide)) r hr)
  have k6047 := bounds01 ((bools M).b 6047 (lk_bit_cols 6047 (by decide)) r hr)
  have k6048 := bounds01 ((bools M).b 6048 (lk_bit_cols 6048 (by decide)) r hr)
  have k6049 := bounds01 ((bools M).b 6049 (lk_bit_cols 6049 (by decide)) r hr)
  have k6050 := bounds01 ((bools M).b 6050 (lk_bit_cols 6050 (by decide)) r hr)
  have k6051 := bounds01 ((bools M).b 6051 (lk_bit_cols 6051 (by decide)) r hr)
  have k6052 := bounds01 ((bools M).b 6052 (lk_bit_cols 6052 (by decide)) r hr)
  refine bounded_liftable _ ?_ h
  rcases hb with e | e
  · simp only [e, zero_mul]; omega
  · rcases hp with f | f
    · simp only [e, f, one_mul, mul_zero, zero_mul]; omega
    · simp only [e, f, one_mul]
      have hc := lock_row M r hr e f
      omega

/-- The lock minimum low-limb compare gate lifts to the integers (hand lift). -/
theorem lock_floor_ogc1_lift (M : ModPremises t segs h E P) : Sat t Specie.Extracted.LockFloor.ogc1 := by
  intro r hr
  have h := M.lock_floor_cmp Specie.Extracted.LockFloor.ogc1 (by simp) r hr
  simp only [Specie.Extracted.LockFloor.ogc1] at h ⊢
  have hb := (bools M).b 4374 (by decide) r hr
  have hp := (canon M).pp01 r 0 (by decide)
  have k6019 := bounds01 ((bools M).b 6019 (lk_bit_cols 6019 (by decide)) r hr)
  have k6020 := bounds01 ((bools M).b 6020 (lk_bit_cols 6020 (by decide)) r hr)
  have k6021 := bounds01 ((bools M).b 6021 (lk_bit_cols 6021 (by decide)) r hr)
  have k6022 := bounds01 ((bools M).b 6022 (lk_bit_cols 6022 (by decide)) r hr)
  have k6023 := bounds01 ((bools M).b 6023 (lk_bit_cols 6023 (by decide)) r hr)
  have k6024 := bounds01 ((bools M).b 6024 (lk_bit_cols 6024 (by decide)) r hr)
  have k6025 := bounds01 ((bools M).b 6025 (lk_bit_cols 6025 (by decide)) r hr)
  have k6026 := bounds01 ((bools M).b 6026 (lk_bit_cols 6026 (by decide)) r hr)
  have k6027 := bounds01 ((bools M).b 6027 (lk_bit_cols 6027 (by decide)) r hr)
  have k6028 := bounds01 ((bools M).b 6028 (lk_bit_cols 6028 (by decide)) r hr)
  have k6029 := bounds01 ((bools M).b 6029 (lk_bit_cols 6029 (by decide)) r hr)
  have k6030 := bounds01 ((bools M).b 6030 (lk_bit_cols 6030 (by decide)) r hr)
  have k6031 := bounds01 ((bools M).b 6031 (lk_bit_cols 6031 (by decide)) r hr)
  have k6032 := bounds01 ((bools M).b 6032 (lk_bit_cols 6032 (by decide)) r hr)
  have k6033 := bounds01 ((bools M).b 6033 (lk_bit_cols 6033 (by decide)) r hr)
  have k6034 := bounds01 ((bools M).b 6034 (lk_bit_cols 6034 (by decide)) r hr)
  have k6035 := bounds01 ((bools M).b 6035 (lk_bit_cols 6035 (by decide)) r hr)
  have k6036 := bounds01 ((bools M).b 6036 (lk_bit_cols 6036 (by decide)) r hr)
  have k6037 := bounds01 ((bools M).b 6037 (lk_bit_cols 6037 (by decide)) r hr)
  have k6038 := bounds01 ((bools M).b 6038 (lk_bit_cols 6038 (by decide)) r hr)
  have k6039 := bounds01 ((bools M).b 6039 (lk_bit_cols 6039 (by decide)) r hr)
  have k6040 := bounds01 ((bools M).b 6040 (lk_bit_cols 6040 (by decide)) r hr)
  have k6041 := bounds01 ((bools M).b 6041 (lk_bit_cols 6041 (by decide)) r hr)
  have k6042 := bounds01 ((bools M).b 6042 (lk_bit_cols 6042 (by decide)) r hr)
  have k6043 := bounds01 ((bools M).b 6043 (lk_bit_cols 6043 (by decide)) r hr)
  have k6044 := bounds01 ((bools M).b 6044 (lk_bit_cols 6044 (by decide)) r hr)
  have k6045 := bounds01 ((bools M).b 6045 (lk_bit_cols 6045 (by decide)) r hr)
  have k6046 := bounds01 ((bools M).b 6046 (lk_bit_cols 6046 (by decide)) r hr)
  have k6047 := bounds01 ((bools M).b 6047 (lk_bit_cols 6047 (by decide)) r hr)
  have k6048 := bounds01 ((bools M).b 6048 (lk_bit_cols 6048 (by decide)) r hr)
  have k6049 := bounds01 ((bools M).b 6049 (lk_bit_cols 6049 (by decide)) r hr)
  have k6050 := bounds01 ((bools M).b 6050 (lk_bit_cols 6050 (by decide)) r hr)
  have k6051 := bounds01 ((bools M).b 6051 (lk_bit_cols 6051 (by decide)) r hr)
  have k6052 := bounds01 ((bools M).b 6052 (lk_bit_cols 6052 (by decide)) r hr)
  refine bounded_liftable _ ?_ h
  rcases hb with e | e
  · simp only [e, zero_mul]; omega
  · rcases hp with f | f
    · simp only [e, f, one_mul, mul_zero, zero_mul]; omega
    · simp only [e, f, one_mul]
      have hc := lock_row M r hr e f
      omega

/-- On a lock's commit-row-0 the amount is at least 21002. -/
theorem lock_floor_on_row (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T)
    (hlk : t.main r 4374 = 1) (hs : t.pp r 0 = 1) :
    21084 ≤ t.main r 0 + 65536 * t.main r 1 := by
  have h0 := lock_floor_ogc0_lift M r hr
  have h1 := lock_floor_ogc1_lift M r hr
  have h2 := (sat_lock_floor M Specie.Extracted.LockFloor.ogc2
                (by simp [Specie.Gen.LiftLockFloor.gates, Specie.Gen.LiftLockFloor.gates0])).row r hr
  simp only [Specie.Extracted.LockFloor.ogc0, Specie.Extracted.LockFloor.ogc1,
             Specie.Extracted.LockFloor.ogc2, hlk, hs, one_mul, sub_zero] at h0 h1 h2
  have k6019 := bounds01 ((bools M).b 6019 (lk_bit_cols 6019 (by decide)) r hr)
  have k6020 := bounds01 ((bools M).b 6020 (lk_bit_cols 6020 (by decide)) r hr)
  have k6021 := bounds01 ((bools M).b 6021 (lk_bit_cols 6021 (by decide)) r hr)
  have k6022 := bounds01 ((bools M).b 6022 (lk_bit_cols 6022 (by decide)) r hr)
  have k6023 := bounds01 ((bools M).b 6023 (lk_bit_cols 6023 (by decide)) r hr)
  have k6024 := bounds01 ((bools M).b 6024 (lk_bit_cols 6024 (by decide)) r hr)
  have k6025 := bounds01 ((bools M).b 6025 (lk_bit_cols 6025 (by decide)) r hr)
  have k6026 := bounds01 ((bools M).b 6026 (lk_bit_cols 6026 (by decide)) r hr)
  have k6027 := bounds01 ((bools M).b 6027 (lk_bit_cols 6027 (by decide)) r hr)
  have k6028 := bounds01 ((bools M).b 6028 (lk_bit_cols 6028 (by decide)) r hr)
  have k6029 := bounds01 ((bools M).b 6029 (lk_bit_cols 6029 (by decide)) r hr)
  have k6030 := bounds01 ((bools M).b 6030 (lk_bit_cols 6030 (by decide)) r hr)
  have k6031 := bounds01 ((bools M).b 6031 (lk_bit_cols 6031 (by decide)) r hr)
  have k6032 := bounds01 ((bools M).b 6032 (lk_bit_cols 6032 (by decide)) r hr)
  have k6033 := bounds01 ((bools M).b 6033 (lk_bit_cols 6033 (by decide)) r hr)
  have k6034 := bounds01 ((bools M).b 6034 (lk_bit_cols 6034 (by decide)) r hr)
  have k6035 := bounds01 ((bools M).b 6035 (lk_bit_cols 6035 (by decide)) r hr)
  have k6036 := bounds01 ((bools M).b 6036 (lk_bit_cols 6036 (by decide)) r hr)
  have k6037 := bounds01 ((bools M).b 6037 (lk_bit_cols 6037 (by decide)) r hr)
  have k6038 := bounds01 ((bools M).b 6038 (lk_bit_cols 6038 (by decide)) r hr)
  have k6039 := bounds01 ((bools M).b 6039 (lk_bit_cols 6039 (by decide)) r hr)
  have k6040 := bounds01 ((bools M).b 6040 (lk_bit_cols 6040 (by decide)) r hr)
  have k6041 := bounds01 ((bools M).b 6041 (lk_bit_cols 6041 (by decide)) r hr)
  have k6042 := bounds01 ((bools M).b 6042 (lk_bit_cols 6042 (by decide)) r hr)
  have k6043 := bounds01 ((bools M).b 6043 (lk_bit_cols 6043 (by decide)) r hr)
  have k6044 := bounds01 ((bools M).b 6044 (lk_bit_cols 6044 (by decide)) r hr)
  have k6045 := bounds01 ((bools M).b 6045 (lk_bit_cols 6045 (by decide)) r hr)
  have k6046 := bounds01 ((bools M).b 6046 (lk_bit_cols 6046 (by decide)) r hr)
  have k6047 := bounds01 ((bools M).b 6047 (lk_bit_cols 6047 (by decide)) r hr)
  have k6048 := bounds01 ((bools M).b 6048 (lk_bit_cols 6048 (by decide)) r hr)
  have k6049 := bounds01 ((bools M).b 6049 (lk_bit_cols 6049 (by decide)) r hr)
  have k6050 := bounds01 ((bools M).b 6050 (lk_bit_cols 6050 (by decide)) r hr)
  have k6051 := bounds01 ((bools M).b 6051 (lk_bit_cols 6051 (by decide)) r hr)
  have k6052 := bounds01 ((bools M).b 6052 (lk_bit_cols 6052 (by decide)) r hr)
  omega

/-- On a v1 transaction end the lock, register and lock-marker flags are 0. -/
theorem v1_end_flags (M : ModPremises t segs h E P) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    t.main ((je + 1) * h - 1) 2963 = 1 ∧ t.main ((je + 1) * h - 1) 4378 = 0 ∧ t.main ((je + 1) * h - 1) 4380 = 0
    ∧ t.main ((je + 1) * h - 1) 4377 = 0 := by
  have hpad := M.hpad
  have h19 := M.h19
  have V := v1Sat M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (je + 1) * h = je * h + h := Nat.succ_mul je h
  have hj0h : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
  have hle := Nat.mul_le_mul_right h (show j0 + 1 ≤ je by omega)
  have heT : (je + 1) * h - 1 < t.T := by omega
  obtain ⟨_, _, _, _, hver, hend⟩ := V1.v1_authorized_fields (premises M) (parseSat M) (pinSat M) V (hostSat M) (sat_w0 M) (sat_cw M) (AuthModP.perm_cw M) (AuthModP.perm_rail M) (railSat M) (by omega) Sh hje (by omega)
  obtain ⟨hlk, hrg⟩ := hver ((je + 1) * h - 1) (by omega) le_rfl
  refine ⟨hend, hlk, hrg, ?_⟩
  have := Specie.Machines.TxVersion.marker _ _ _ _ _ _ _ _ (V.marker.row ((je + 1) * h - 1) heT); rw [this, hlk]; ring

/-- A v1 shape is a window ending at its last output. -/
theorem v1_win (M : ModPremises t segs h E P) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    Win t h j0 jd je where
  j0_pos := Sh.j0_pos
  j0_le := Sh.j0_le
  jd_le := le_of_lt Sh.jd_lt
  del := Sh.del
  out := Sh.out
  start := V1.v1_tx_start M.layout (parseSat M) Sh hje (hT M)
  rst := (V1.v1_reset_row M.layout (parseSat M) (fun r hr => (bools M).b 4379 (by decide) r hr) Sh hje (hT M)).1
  nostart := V1.v1_no_start_in_window M.layout (parseSat M) Sh hje (hT M)
  stxe := (v1_end_flags M Sh hje).1

theorem v1_counts_segments (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    t.main ((je + 1) * h - 1) 4827 = ((jd + 1 - j0 : Nat) : Int) ∧ t.main ((je + 1) * h - 1) 4828 = ((je - jd : Nat) : Int) :=
  win_counts_segments M Ec (v1_win M Sh hje) hje

/-- The tx-end fee cells of a v1 transaction equal the derived base fee. -/
theorem v1_derived_fee (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    t.main ((je + 1) * h - 1) 2658 + 65536 * t.main ((je + 1) * h - 1) 2659
      = (t.pub_ 90 + 65536 * t.pub_ 91) * (19 + ((jd + 1 - j0 : Nat) : Int) * 7300 + ((je - jd : Nat) : Int) * 104) / 7527 := by
  obtain ⟨_, hlk, hrg, _⟩ := v1_end_flags M Sh hje
  have := win_derived_fee M Ec (v1_win M Sh hje) hje
  rw [hlk, hrg] at this; simp only [zero_mul, add_zero] at this; exact this

/-- v1 segment-level conservation, including the security fee limbs at the tx end. -/
theorem v1_conservation_segments (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    sumFrom (amt t h) j0 (jd + 1)
      = sumFrom (amt t h) (jd + 1) (je + 1)
        + (t.pub_ 90 + 65536 * t.pub_ 91) * (19 + ((jd + 1 - j0 : Nat) : Int) * 7300 + ((je - jd : Nat) : Int) * 104) / 7527
        + (t.main ((je + 1) * h - 1) 5864 + 65536 * t.main ((je + 1) * h - 1) 5865) := by
  obtain ⟨_, hlk, hrg, hmk⟩ := v1_end_flags M Sh hje
  have := win_conservation_segments M Ec (v1_win M Sh hje) hje
  rw [hlk, hrg, hmk] at this; simp only [zero_mul, add_zero, mul_zero] at this; exact this

/-- The v1 form of `win_iamt_is_gross`. -/
theorem v1_iamt_is_gross (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    t.main ((je + 1) * h - 1) 538 + 65536 * t.main ((je + 1) * h - 1) 539
      = sumFrom (amt t h) j0 (jd + 1) := win_iamt_is_gross M Ec (v1_win M Sh hje) hje

theorem v1_caps (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    jd + 1 - j0 ≤ 32 ∧ je - jd ≤ 32 := win_caps M Ec (v1_win M Sh hje) hje

theorem v1_window_noreg (M : ModPremises t segs h E P) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    ∀ j, j0 ≤ j → j ≤ je → t.main (j * h) 4376 = 0 := win_noreg M (v1_win M Sh hje) hje

theorem v1_output_rows_out (M : ModPremises t segs h E P) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    ∀ j, jd < j → j ≤ je → ∀ r, j * h ≤ r → r < (j + 1) * h → t.main r 2959 = 1 ∧ t.main r 4374 = 0 :=
  win_output_rows_out M (v1_win M Sh hje) hje

theorem v1_floor_gate (M : ModPremises t segs h E P) (Ec : EconSat t)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) (h2out : jd + 2 ≤ je) :
    ∀ j, jd < j → j ≤ je → t.main (j * h) 2968 = 1 := win_floor_gate M Ec (v1_win M Sh hje) hje h2out

theorem v1_head_limbs_canonical (M : ModPremises t segs h E P) {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h) :
    (0 ≤ t.main (j0 * h + 1) 2973 ∧ t.main (j0 * h + 1) 2973 ≤ 65535) ∧ (0 ≤ t.main (j0 * h + 1) 2974 ∧ t.main (j0 * h + 1) 2974 ≤ 65535)
    ∧ (0 ≤ t.main (j0 * h + 1) 2975 ∧ t.main (j0 * h + 1) 2975 ≤ 65535) ∧ (0 ≤ t.main (j0 * h + 1) 2976 ∧ t.main (j0 * h + 1) 2976 ≤ 65535) :=
  win_head_limbs_canonical M (v1_win M Sh hje) hje

/-- A lock shape is a window ending at the segment before the lock segment. -/
theorem lock_win (M : ModPremises t segs h E P) {j0 jd js : Nat} (Sh : Specie.Machines.TxParse.Shape t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    Win t h j0 jd (js - 1) := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hjs1 : js - 1 + 1 = js := by omega
  have hjsh : 1 * h ≤ js * h := Nat.mul_le_mul_right h (by omega)
  refine ⟨Sh.j0_pos, Sh.j0_le, by omega, Sh.del, fun j h1 h2 => Sh.out j h1 (by omega),
    Specie.Machines.TxParse.tx_start L S Sh hjs hT, (Specie.Machines.TxParse.reset_row L S (fun r hr => (bools M).b 4379 (by decide) r hr) Sh hjs hT).1,
    fun q h1 h2 => Specie.Machines.TxParse.no_start_in_window L S Sh hjs hT q h1 (by rw [hjs1] at h2; omega), ?_⟩
  rw [hjs1]
  have hl : t.pp (js * h - 1) 3 = 1 := by
    have := V1.smlast_of L (js - 1) (by rw [hjs1]; omega)
    rw [hjs1] at this; exact this
  have g := ((premises M).sat_tx_version Specie.Extracted.TxVersion.ogc74 (by simp)).interior (js * h - 1) (by omega)
  exact Specie.Machines.TxVersion.lock_predecessor _ _ _ _ _ _ _ _ rfl hl (by rw [show js * h - 1 + 1 = js * h by omega]; exact Sh.lock) g

/-- A register shape is a window ending at the segment before the register segment. -/
theorem register_win (M : ModPremises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) : Win t h j0 jd (js - 1) := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hjs1 : js - 1 + 1 = js := by omega
  obtain ⟨_, _, _, _, hend, _, _⟩ := V3.register_authorized (premises M) hnc S (pinSat M) (v1Sat M) (hostSat M) Sh hjs
  refine ⟨Sh.j0_pos, Sh.j0_le, by omega, Sh.del, fun j h1 h2 => Sh.out j h1 (by omega),
    V3.v3_tx_start L S Sh hjs hT, (V3.v3_reset_row L S (fun r hr => (bools M).b 4379 (by decide) r hr) Sh hjs hT).1,
    fun q h1 h2 => V3.v3_no_start_in_window L S Sh hjs hT q h1 (by rw [hjs1] at h2; omega), ?_⟩
  rw [hjs1]; exact hend

/-- On a lock transaction's end the lock flags are set and its amount cells are the lock segment's. -/
theorem lock_end_flags (M : ModPremises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hpos : 1 ≤ js) (hlock : t.main (js * h) 4374 = 1) :
    t.main (js * h - 1) 4378 = 1 ∧ t.main (js * h - 1) 4380 = 0 ∧ t.main (js * h - 1) 4377 = 1
    ∧ t.main (js * h - 1) 1759 = t.main (js * h) 0 ∧ t.main (js * h - 1) 1760 = t.main (js * h) 1 := by
  have hT := hT M
  have h19 := M.h19
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  obtain ⟨j0', jd', Sh', _, _, _, hslk, hmk, _, _, _, _, _, _, hlka, hlkb⟩ :=
    SlfOwn.lock_authorized_of_lock' (premises M) hnc (parseSat M) (pinSat M) (hostSat M) (v1Sat M).bridgeVersion js hjs hpos hlock
  have _s1 := Sh'.j0_pos; have _s2 := Sh'.j0_le; have _s3 := Sh'.jd_lt
  have hle := Nat.mul_le_mul_right h (show j0' + 1 ≤ js by omega)
  have hj0h : (j0' + 1) * h = j0' * h + h := Nat.succ_mul j0' h
  have hlk : t.main (js * h - 1) 4378 = 1 := hslk _ (by omega) le_rfl
  have hex := (dranges M).excl (js * h - 1) (by omega)
  rw [hlk] at hex
  exact ⟨hlk, by linarith, hmk, hlka, hlkb⟩

/-- On a register transaction's end the register flag is set and the others are 0. -/
theorem register_end_flags (M : ModPremises t segs h E P) (hnc : ¬ Specie.Machines.LockAuth.FoldCollision t P)
    {j0 jd js : Nat} (Sh : V3.ShapeV3 t h j0 jd js) (hjs : (js + 1) * h ≤ segs * h) :
    t.main (js * h - 1) 4378 = 0 ∧ t.main (js * h - 1) 4380 = 1 ∧ t.main (js * h - 1) 4377 = 0 := by
  have hT := hT M
  have h19 := M.h19
  have V := v1Sat M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hhs : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hle := Nat.mul_le_mul_right h (show j0 + 1 ≤ js by omega)
  have hj0h : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
  obtain ⟨_, _, _, hver, _, _, _⟩ := V3.register_authorized (premises M) hnc (parseSat M) (pinSat M) V (hostSat M) Sh hjs
  obtain ⟨hrg, hlk⟩ := hver (js * h - 1) (by omega) le_rfl
  refine ⟨hlk, hrg, ?_⟩
  have := Specie.Machines.TxVersion.marker _ _ _ _ _ _ _ _ (V.marker.row (js * h - 1) (by omega)); rw [this, hlk]; ring

/-- A lock segment's commit-row-0 has no register marker or floor gate; amount limbs canonical. -/
theorem lock_segment_row0 (M : ModPremises t segs h E P) (Ec : EconSat t)
    (js : Nat) (hjs : (js + 1) * h ≤ segs * h) (hlock : t.main (js * h) 4374 = 1) :
    t.main (js * h) 4376 = 0 ∧ t.main (js * h) 4374 * t.pp (js * h) 0 = 1 := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have hjh : (js + 1) * h = js * h + h := Nat.succ_mul js h
  have hrT : js * h < t.T := by omega
  have hs : t.pp (js * h) 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by omega, Nat.mul_mod_left _ _⟩]
  obtain ⟨_, bd, bi, bm, _, _, bg⟩ := Specie.Machines.Grammar.class_bools S.bools (js * h) hrT
  have hoh := (dranges M).onehot (js * h) hrT
  rw [hlock] at hoh
  have hins : t.main (js * h) 2955 = 0 := by
    rcases bd with d0 | d1 <;> rcases bi with h0 | h1 <;> rcases bg with g0 | g1 <;> rcases bm with m0 | m1 <;> linarith
  have hreg : t.main (js * h) 4376 = 0 := by
    rcases bd with d0 | d1 <;> rcases bi with h0 | h1 <;> rcases bg with g0 | g1 <;> rcases bm with m0 | m1 <;> linarith
  have hout : t.main (js * h) 2959 = 0 := by rw [Specie.Machines.Grammar.out_def S.out_def (js * h) hrT, hins]; ring
  have hocm : t.main (js * h) 2967 = 0 := by
    have g := (Ec.sflr g_ocm0 (by simp [sflrGates])).row (js * h) hrT
    simp only [g_ocm0, Specie.Extracted.SlastOut.ogc50] at g; rw [hout] at g; linarith
  have _hsf : t.main (js * h) 2968 = 0 := by
    have g := (Ec.sflr g_sflrw (by simp [sflrGates])).row (js * h) hrT
    simp only [g_sflrw, Specie.Extracted.SlastOut.ogc51] at g; rw [hocm] at g; linarith
  refine ⟨hreg, ?_⟩; rw [hlock, hs]; ring

/-- No transaction starts strictly inside the window up to segment j. -/
theorem win_txidx_window (M : ModPremises t segs h E P) {j0 jd je : Nat} (W : Win t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (j : Nat) (hjle : j ≤ je) : ∀ j', j0 < j' → j' ≤ j → t.main (j' * h) 2962 = 0 := by
  intro j' hj' hj'j
  have L := M.layout
  have h19 := M.h19
  have hj'h : (j' + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j' + 1 ≤ je + 1)) hje
  have hjh : (j' + 1) * h = j' * h + h := Nat.succ_mul j' h
  have hle := Nat.mul_le_mul_right h (show j0 + 1 ≤ j' by omega)
  have hj0h : (j0 + 1) * h = j0 * h + h := Nat.succ_mul j0 h
  have hs : t.pp (j' * h) 0 = 1 := by rw [L.sc0]; rw [if_pos ⟨by omega, Nat.mul_mod_left _ _⟩]
  have := (W.nostart (j' * h) (by omega) (by have := Nat.mul_le_mul_right h (show j' + 1 ≤ je + 1 by omega); omega)).1
  rw [hs] at this; linarith

/-- A segment whose amount word is an amount word carries that amount. -/
theorem amt_of_amountWord (t : Trace) (j h : Nat) (a : Int) (ha : 0 ≤ a)
    (hw : word t (j * h) 0 = Specie.Protocol.amountWord a) : amt t h j = a := by
  have h0 : t.main (j * h) 0 = Specie.Protocol.amountWord a ⟨0, by omega⟩ := congrFun hw ⟨0, by omega⟩
  have h1 : t.main (j * h) 1 = Specie.Protocol.amountWord a ⟨1, by omega⟩ := congrFun hw ⟨1, by omega⟩
  simp only [amt]; rw [h0, h1]; exact Specie.Protocol.ExecLink.amountWord_limbs a ha

end Specie.Machines.TxEconomics
