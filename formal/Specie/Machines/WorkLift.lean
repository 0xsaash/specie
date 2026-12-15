import Specie.Machines.WorkGates
import Specie.Gen.WorkColumnSymbols
import Mathlib.Tactic

/-!
Bit, limb and carry bounds and the integer product equation for the work24 AIR, read off the
extracted gates.
`work_unique` takes `2^256 = w*target + w + r` and `r <= target` as hypotheses. The AIR gives
256 witnessed bits for w and r, 256 public-input bits for the target, and 63 product columns with
witnessed carries. This file proves the bit bounds, the public-input identification, the limb and
carry bounds, and all 63 columns chained into the integer product equation, plus the column-sum
bound the field-to-integer bridge consumes. The scan bound and the final step are in `WorkScan`
and `WorkUnique`.
Lemmas take the identity between an accessor (`boolCol c`) and its semantic polynomial as a
parameter, discharged by `rfl` at each use, so no gate position appears here. Satisfaction is
over the integers; the field-to-integer lift and cryptographic soundness are separate obligations.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Specie.Machines.WorkLift

open Specie.Trace
open Specie.Extracted.WorkIndex
open Specie.Machines.WorkGates
open Specie.WorkCol
open Specie.Machines.WorkNth


/-- Booleanity of column c holds, given the identity for its extracted gate. -/
theorem sat_boolGate {t : Trace} (h : WorkSatZ t) {c : Nat} (hc : c < 1892)
    (hid : boolCol c = boolGate c) : Sat t (boolGate c) := hid ▸ sat_boolCol h hc

/-- Booleanity of target bit s holds, given the identity for its extracted gate. -/
theorem sat_targetBitGate {t : Trace} (h : WorkSatZ t) {s : Nat} (hs : s < 256)
    (hid : targetBit s = targetBitGate s) : Sat t (targetBitGate s) := hid ▸ sat_targetBit h hs


/-- A main column constrained boolean is a bit at every row. -/
theorem main_bool {t : Trace} {c : Nat} (hs : Sat t (boolGate c)) {r : Nat} (hr : r < t.T) :
    t.main r c = 0 ∨ t.main r c = 1 := by
  have h := hs r hr
  simp only [boolGate] at h
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by omega)

/-- A boolean main column lies between 0 and 1 at every row. -/
theorem main_bit_bounds {t : Trace} {c : Nat} (hs : Sat t (boolGate c)) {r : Nat} (hr : r < t.T) :
    0 ≤ t.main r c ∧ t.main r c ≤ 1 := by
  rcases main_bool hs hr with h | h <;> omega

/-- A target public-input bit is a bit. -/
theorem pub_bool {t : Trace} {s : Nat} (hs : Sat t (targetBitGate s)) {r : Nat} (hr : r < t.T) :
    t.pub_ s = 0 ∨ t.pub_ s = 1 := by
  have h := hs r hr
  simp only [targetBitGate] at h
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by omega)

/-- A target public-input bit lies between 0 and 1. -/
theorem pub_bit_bounds {t : Trace} {s : Nat} (hs : Sat t (targetBitGate s)) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ s ∧ t.pub_ s ≤ 1 := by
  rcases pub_bool hs hr with h | h <;> omega



theorem wbit0_bool {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    t.main r w_WBIT = 0 ∨ t.main r w_WBIT = 1 :=
  main_bool (sat_boolGate h (by norm_num) (by rfl)) hr

theorem wbit255_bool {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    t.main r w_WBIT_255 = 0 ∨ t.main r w_WBIT_255 = 1 :=
  main_bool (sat_boolGate h (by norm_num) (by rfl)) hr

theorem rbit0_bool {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    t.main r w_RBIT = 0 ∨ t.main r w_RBIT = 1 :=
  main_bool (sat_boolGate h (by norm_num) (by rfl)) hr

theorem carb0_bool {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    t.main r w_CARB = 0 ∨ t.main r w_CARB = 1 :=
  main_bool (sat_boolGate h (by norm_num) (by rfl)) hr

theorem tbit0_bool {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    t.pub_ 0 = 0 ∨ t.pub_ 0 = 1 :=
  pub_bool (sat_targetBitGate h (by norm_num) (by rfl)) hr

theorem tbit255_bool {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    t.pub_ 255 = 0 ∨ t.pub_ 255 = 1 :=
  pub_bool (sat_targetBitGate h (by norm_num) (by rfl)) hr


/-- The work public-input binding polynomial for group g is satisfied. -/
theorem sat_workPiGate {t : Trace} (h : WorkSatZ t) {g : Nat} (hg : g < 16)
    (hid : workPiBind g = workPiGate g) : Sat t (workPiGate g) := hid ▸ sat_workPiBind h hg

/-- Work public-input group g equals the little-endian value of its bits. -/
theorem workPi_eq_bits {t : Trace} {g : Nat} (hs : Sat t (workPiGate g)) {r : Nat} (hr : r < t.T) :
    t.pub_ (256 + g)
      = t.main r (16 * g + 0) * 1 + t.main r (16 * g + 1) * 2 + t.main r (16 * g + 2) * 4
      + t.main r (16 * g + 3) * 8 + t.main r (16 * g + 4) * 16 + t.main r (16 * g + 5) * 32
      + t.main r (16 * g + 6) * 64 + t.main r (16 * g + 7) * 128 + t.main r (16 * g + 8) * 256
      + t.main r (16 * g + 9) * 512 + t.main r (16 * g + 10) * 1024 + t.main r (16 * g + 11) * 2048
      + t.main r (16 * g + 12) * 4096 + t.main r (16 * g + 13) * 8192 + t.main r (16 * g + 14) * 16384
      + t.main r (16 * g + 15) * 32768 := by
  have h := hs r hr
  simp only [workPiGate] at h
  omega

/-- Each work public-input group is a 16-bit value, given its bits are bits. -/
theorem workPi_bounds {t : Trace} {g : Nat} (hs : Sat t (workPiGate g)) {r : Nat} (hr : r < t.T)
    (hb : ∀ j, j < 16 → 0 ≤ t.main r (16 * g + j) ∧ t.main r (16 * g + j) ≤ 1) :
    0 ≤ t.pub_ (256 + g) ∧ t.pub_ (256 + g) ≤ 65535 := by
  have he := workPi_eq_bits hs hr
  have h0 := hb 0 (by norm_num); have h1 := hb 1 (by norm_num); have h2 := hb 2 (by norm_num)
  have h3 := hb 3 (by norm_num); have h4 := hb 4 (by norm_num); have h5 := hb 5 (by norm_num)
  have h6 := hb 6 (by norm_num); have h7 := hb 7 (by norm_num); have h8 := hb 8 (by norm_num)
  have h9 := hb 9 (by norm_num); have h10 := hb 10 (by norm_num); have h11 := hb 11 (by norm_num)
  have h12 := hb 12 (by norm_num); have h13 := hb 13 (by norm_num); have h14 := hb 14 (by norm_num)
  have h15 := hb 15 (by norm_num)
  omega

theorem workPi0_is_bits {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    0 ≤ t.pub_ 256 ∧ t.pub_ 256 ≤ 65535 := by
  have hbits : ∀ j, j < 16 → 0 ≤ t.main r (16 * 0 + j) ∧ t.main r (16 * 0 + j) ≤ 1 := by
    intro j hj
    interval_cases j <;>
      exact main_bit_bounds (sat_boolGate h (by norm_num) (by rfl)) hr
  exact workPi_bounds (sat_workPiGate h (by norm_num) (by rfl)) hr hbits


/-- Each work limb is a byte. -/
theorem wbyte_bounds {t : Trace} {r i : Nat}
    (hb : ∀ b, b < 8 → 0 ≤ t.main r (8 * i + b) ∧ t.main r (8 * i + b) ≤ 1) :
    0 ≤ wbyteG (t.main r) i ∧ wbyteG (t.main r) i ≤ 255 := by
  simp only [wbyteG]
  have h0 := hb 0 (by norm_num); have h1 := hb 1 (by norm_num); have h2 := hb 2 (by norm_num)
  have h3 := hb 3 (by norm_num); have h4 := hb 4 (by norm_num); have h5 := hb 5 (by norm_num)
  have h6 := hb 6 (by norm_num); have h7 := hb 7 (by norm_num)
  omega

/-- Each remainder limb is a byte. -/
theorem rbyte_bounds {t : Trace} {r i : Nat}
    (hb : ∀ b, b < 8 → 0 ≤ t.main r (256 + 8 * i + b) ∧ t.main r (256 + 8 * i + b) ≤ 1) :
    0 ≤ rbyteG (t.main r) i ∧ rbyteG (t.main r) i ≤ 255 := by
  simp only [rbyteG]
  have h0 := hb 0 (by norm_num); have h1 := hb 1 (by norm_num); have h2 := hb 2 (by norm_num)
  have h3 := hb 3 (by norm_num); have h4 := hb 4 (by norm_num); have h5 := hb 5 (by norm_num)
  have h6 := hb 6 (by norm_num); have h7 := hb 7 (by norm_num)
  omega

/-- Each target limb is a byte, from the most-significant-first public-input bits. -/
theorem tbyte_bounds {t : Trace} {j : Nat}
    (hb : ∀ b, b < 8 → 0 ≤ t.pub_ (8 * (31 - j) + b) ∧ t.pub_ (8 * (31 - j) + b) ≤ 1) :
    0 ≤ tbyteG t.pub_ j ∧ tbyteG t.pub_ j ≤ 255 := by
  simp only [tbyteG]
  have h0 := hb 0 (by norm_num); have h1 := hb 1 (by norm_num); have h2 := hb 2 (by norm_num)
  have h3 := hb 3 (by norm_num); have h4 := hb 4 (by norm_num); have h5 := hb 5 (by norm_num)
  have h6 := hb 6 (by norm_num); have h7 := hb 7 (by norm_num)
  omega

/-- Each witnessed carry is a 14-bit value. -/
theorem carry_bounds {t : Trace} {r k : Nat}
    (hb : ∀ b, b < 14 → 0 ≤ t.main r (512 + 14 * k + b) ∧ t.main r (512 + 14 * k + b) ≤ 1) :
    0 ≤ carryG (t.main r) k ∧ carryG (t.main r) k ≤ 16383 := by
  simp only [carryG]
  have h0 := hb 0 (by norm_num); have h1 := hb 1 (by norm_num); have h2 := hb 2 (by norm_num)
  have h3 := hb 3 (by norm_num); have h4 := hb 4 (by norm_num); have h5 := hb 5 (by norm_num)
  have h6 := hb 6 (by norm_num); have h7 := hb 7 (by norm_num); have h8 := hb 8 (by norm_num)
  have h9 := hb 9 (by norm_num); have h10 := hb 10 (by norm_num); have h11 := hb 11 (by norm_num)
  have h12 := hb 12 (by norm_num); have h13 := hb 13 (by norm_num)
  omega

/-- Integer equation of product column 0, which has no incoming carry. -/
theorem prod0_equation {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    wbyteG (t.main r) 0 * tbyteG t.pub_ 0 + wbyteG (t.main r) 0 + rbyteG (t.main r) 0
      = 256 * carryG (t.main r) 0 := by
  have hs := sat_prodColumn h (show (0 : Nat) < 63 by norm_num) r hr
  simp only [prodColumn] at hs
  rw [prodColumn_eq_0] at hs
  linarith

/-- The column-sum bound at column 0 is derived rather than asserted. -/
theorem prod0_sum_lt_2pow22 {t : Trace} {r : Nat}
    (hw : 0 ≤ wbyteG (t.main r) 0 ∧ wbyteG (t.main r) 0 ≤ 255)
    (hr' : 0 ≤ rbyteG (t.main r) 0 ∧ rbyteG (t.main r) 0 ≤ 255)
    (ht : 0 ≤ tbyteG t.pub_ 0 ∧ tbyteG t.pub_ 0 ≤ 255)
    (hc : 0 ≤ carryG (t.main r) 0 ∧ carryG (t.main r) 0 ≤ 16383) :
    0 ≤ wbyteG (t.main r) 0 * tbyteG t.pub_ 0 + wbyteG (t.main r) 0 + rbyteG (t.main r) 0
      ∧ wbyteG (t.main r) 0 * tbyteG t.pub_ 0 + wbyteG (t.main r) 0 + rbyteG (t.main r) 0 < 4194304
      ∧ 256 * carryG (t.main r) 0 < 4194304 := by
  obtain ⟨hw0, hw1⟩ := hw; obtain ⟨hr0, hr1⟩ := hr'; obtain ⟨ht0, ht1⟩ := ht; obtain ⟨hc0, hc1⟩ := hc
  refine ⟨by positivity, ?_, by omega⟩
  nlinarith


/-- Sum of f i * 256^i for i below n, by recursion on n. -/
def limbVal (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => limbVal f n + f n * 256 ^ n

/-- Sum of 256^k * g k for k below n, the weighting that telescopes the columns. -/
def colVal (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => colVal g n + 256 ^ n * g n

/-- The 256-bit integer the work limbs recompose to. -/
def wInt (l : Specie.Extracted.Work.Row) : Int := limbVal (wbyteG l) 32

/-- The 256-bit integer the target public-input bits recompose to. -/
def tInt (pub_ : Specie.Extracted.Work.Row) : Int := limbVal (tbyteG pub_) 32

/-- The 256-bit integer the remainder limbs recompose to. -/
def rInt (l : Specie.Extracted.Work.Row) : Int := limbVal (rbyteG l) 32

/-- A recomposition of non-negative limbs is non-negative. -/
theorem limbVal_nonneg (f : Nat → Int) (n : Nat) (hf : ∀ i, i < n → 0 ≤ f i) : 0 ≤ limbVal f n := by
  induction n with
  | zero => exact le_refl 0
  | succ m ih =>
    have h1 : 0 ≤ limbVal f m := ih fun i hi => hf i (by omega)
    have h2 : 0 ≤ f m * 256 ^ m := mul_nonneg (hf m (by omega)) (by positivity)
    simpa only [limbVal] using add_nonneg h1 h2

/-- A recomposition of n byte limbs is below 256^n. -/
theorem limbVal_lt (f : Nat → Int) (n : Nat) (hf : ∀ i, i < n → 0 ≤ f i ∧ f i ≤ 255) :
    limbVal f n < 256 ^ n := by
  induction n with
  | zero => simp only [limbVal]; norm_num
  | succ m ih =>
    have hlt : limbVal f m < 256 ^ m := ih fun i hi => hf i (by omega)
    have hpos : (0:Int) < 256 ^ m := by positivity
    have hfm := (hf m (by omega)).2
    have : f m * 256 ^ m ≤ 255 * 256 ^ m := by
      exact mul_le_mul_of_nonneg_right hfm (le_of_lt hpos)
    have hp : (256:Int) ^ (m + 1) = 256 * 256 ^ m := by ring
    simp only [limbVal, hp]
    linarith

/-- A weighted sum of vanishing terms vanishes. -/
theorem colVal_eq_zero (g : Nat → Int) (n : Nat) (h : ∀ k, k < n → g k = 0) : colVal g n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h1 : colVal g m = 0 := ih fun k hk => h k (by omega)
    have h2 : g m = 0 := h m (by omega)
    simp only [colVal, h1, h2, mul_zero, add_zero]

/-- All 63 product columns, weighted, sum to zero. -/
theorem columns_sum_zero {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    colVal (fun k => nth allGates (nthN prodColPos k) (t.main r) (t.main (nextRow t.T r)) (t.pp r)
      (t.pp (nextRow t.T r)) t.pub_ (first r) (last t.T r) (trans t.T r)) 63 = 0 :=
  colVal_eq_zero _ 63 fun _ hk => sat_prodColumn h hk r hr

/-- The integer product equation 2^256 = work*target + work + r. -/
theorem product_equation {t : Trace} (h : WorkSatZ t) {r : Nat} (hr : r < t.T) :
    (2:Int) ^ 256 = wInt (t.main r) * tInt t.pub_ + wInt (t.main r) + rInt (t.main r) := by
  have hz := columns_sum_zero h hr
  simp only [colVal] at hz
  rw [prodColumn_eq_0, prodColumn_eq_1, prodColumn_eq_2, prodColumn_eq_3, prodColumn_eq_4, prodColumn_eq_5, prodColumn_eq_6,
    prodColumn_eq_7, prodColumn_eq_8, prodColumn_eq_9, prodColumn_eq_10, prodColumn_eq_11, prodColumn_eq_12, prodColumn_eq_13,
    prodColumn_eq_14, prodColumn_eq_15, prodColumn_eq_16, prodColumn_eq_17, prodColumn_eq_18, prodColumn_eq_19, prodColumn_eq_20,
    prodColumn_eq_21, prodColumn_eq_22, prodColumn_eq_23, prodColumn_eq_24, prodColumn_eq_25, prodColumn_eq_26, prodColumn_eq_27,
    prodColumn_eq_28, prodColumn_eq_29, prodColumn_eq_30, prodColumn_eq_31, prodColumn_eq_32, prodColumn_eq_33, prodColumn_eq_34,
    prodColumn_eq_35, prodColumn_eq_36, prodColumn_eq_37, prodColumn_eq_38, prodColumn_eq_39, prodColumn_eq_40, prodColumn_eq_41,
    prodColumn_eq_42, prodColumn_eq_43, prodColumn_eq_44, prodColumn_eq_45, prodColumn_eq_46, prodColumn_eq_47, prodColumn_eq_48,
    prodColumn_eq_49, prodColumn_eq_50, prodColumn_eq_51, prodColumn_eq_52, prodColumn_eq_53, prodColumn_eq_54, prodColumn_eq_55,
    prodColumn_eq_56, prodColumn_eq_57, prodColumn_eq_58, prodColumn_eq_59, prodColumn_eq_60, prodColumn_eq_61, prodColumn_eq_62] at hz
  simp only [wInt, tInt, rInt, limbVal]
  linear_combination -hz


/-- A list of bounded non-negative terms sums within length times the bound. -/
theorem list_sum_bound (B : Int) (hB : 0 ≤ B) :
    ∀ (xs : List Int), (∀ x ∈ xs, 0 ≤ x ∧ x ≤ B) → 0 ≤ xs.sum ∧ xs.sum ≤ (xs.length : Int) * B
  | [], _ => by simp
  | a :: rest, h => by
    have ha := h a (by simp)
    have hr := list_sum_bound B hB rest (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith [ha.1, hr.1]
    · have : ((rest.length : Int) + 1) * B = (rest.length : Int) * B + B := by ring
      rw [this]; linarith [ha.2, hr.2]

/-- A product of two byte-valued limbs is at most 255*255. -/
theorem limb_prod_bound {a b : Int} (ha : 0 ≤ a ∧ a ≤ 255) (hb : 0 ≤ b ∧ b ≤ 255) :
    0 ≤ a * b ∧ a * b ≤ 65025 := by
  obtain ⟨ha0, ha1⟩ := ha; obtain ⟨hb0, hb1⟩ := hb
  exact ⟨mul_nonneg ha0 hb0, by nlinarith⟩

/-- Worst-case column sum (14-bit carry plus up to 32 limb products) is below 2^22. -/
theorem col_sum_lt_2pow22 {c : Int} (hc : 0 ≤ c ∧ c ≤ 16383)
    {ps : List Int} (hlen : ps.length ≤ 32) (hp : ∀ x ∈ ps, 0 ≤ x ∧ x ≤ 65025)
    {ls : List Int} (hllen : ls.length ≤ 2) (hl : ∀ x ∈ ls, 0 ≤ x ∧ x ≤ 255) :
    0 ≤ c + ps.sum + ls.sum ∧ c + ps.sum + ls.sum ≤ 2097693 := by
  obtain ⟨hps0, hps1⟩ := list_sum_bound 65025 (by norm_num) ps hp
  obtain ⟨hls0, hls1⟩ := list_sum_bound 255 (by norm_num) ls hl
  have hpl : ((ps.length : Int)) * 65025 ≤ 2080800 := by
    have : ((ps.length : Int)) ≤ 32 := by exact_mod_cast hlen
    linarith
  have hll : ((ls.length : Int)) * 255 ≤ 510 := by
    have : ((ls.length : Int)) ≤ 2 := by exact_mod_cast hllen
    linarith
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- 2^22 is the tight power for that worst case: 2^21 does not contain it. -/
theorem col_bound_tight : (2:Int) ^ 21 < 2097693 ∧ 2097693 < (2:Int) ^ 22 := by norm_num


end Specie.Machines.WorkLift
