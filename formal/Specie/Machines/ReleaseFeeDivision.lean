import Specie.Machines.ReleaseFeeRanges
import Specie.Machines.SecFeeRate
import Specie.Gen.ExtractedReleaseFeeRemainder

/-!
Proves that the release fee in the trace is an exact integer division. On a release segment's
start row the selected fee equals `(rate * 2 * gross) / 10000`, the quotient at twice the
security-fee rate read from the trace's era columns. The remainder is checked by its
binary digits and by the complement equation, which together give both remainder bounds.
Two versions are proved: one from integer gate satisfaction, and one from the modular AIR, where
the bounded low and high limb equations are lifted separately before the limbs are recombined.
-/

namespace Specie.Machines.ReleaseFeeDivision

open Specie.Trace Specie.AirCol Specie.Machines.ReleaseFeeSum
open Specie.Extracted

private def digits (l : Row) (base : Nat) : Nat → Int
  | 0 => 0
  | n+1 => digits l base n + l (base+n) * (2:Int)^n

private theorem digits_nonneg (l : Row) (base n : Nat)
    (bounds : ∀ i, i < n → 0 ≤ l (base+i)) : 0 ≤ digits l base n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    exact add_nonneg (ih (fun i hi => bounds i (by omega)))
      (mul_nonneg (bounds n (by omega)) (by positivity))

def bitGates : List Gate := [ReleaseFeeRemainder.ogc2, ReleaseFeeRemainder.ogc3, ReleaseFeeRemainder.ogc4, ReleaseFeeRemainder.ogc5, ReleaseFeeRemainder.ogc6, ReleaseFeeRemainder.ogc7, ReleaseFeeRemainder.ogc8, ReleaseFeeRemainder.ogc9, ReleaseFeeRemainder.ogc10, ReleaseFeeRemainder.ogc11, ReleaseFeeRemainder.ogc12, ReleaseFeeRemainder.ogc13, ReleaseFeeRemainder.ogc14, ReleaseFeeRemainder.ogc15, ReleaseFeeRemainder.ogc16, ReleaseFeeRemainder.ogc17, ReleaseFeeRemainder.ogc18, ReleaseFeeRemainder.ogc19, ReleaseFeeRemainder.ogc20, ReleaseFeeRemainder.ogc21, ReleaseFeeRemainder.ogc22, ReleaseFeeRemainder.ogc23, ReleaseFeeRemainder.ogc24, ReleaseFeeRemainder.ogc25, ReleaseFeeRemainder.ogc26, ReleaseFeeRemainder.ogc27, ReleaseFeeRemainder.ogc28, ReleaseFeeRemainder.ogc29]

private theorem bit_gate (i : Fin 28) :
    bitGates[i.val]'(by change i.val < 28; exact i.isLt) =
    (fun l _ _ _ _ _ _ _ => l (6159+i.val) * (l (6159+i.val)-1)) := by
  fin_cases i <;> rfl

/-- The selected release fee is the integer quotient at twice the trace's era rate. -/
theorem fee_eq_div (t : Trace) (r : Nat) (hr : r < t.T)
    (sc0 : t.pp r 0 = 1) (rel : t.main r c_SRELW = 1)
    (loGate : Sat t ReleaseFeeAccum.ogc4) (hiGate : Sat t ReleaseFeeAccum.ogc9) (remainderGate : Sat t ReleaseFeeRemainder.ogc0)
    (bits : SatAll t bitGates) :
    fee t r = (SecFee.rateOf (t.main r) * 2 * gross t r) / 10000 := by
  let l := t.main r
  have digit_ge (i : Fin 28) : 0 ≤ l (6159+i.val) := by
    have mem := List.getElem_mem (l := bitGates) (n := i.val) (by change i.val < 28; exact i.isLt)
    have gate := bits _ mem
    rw [bit_gate i] at gate
    have eq := gate.row r hr
    change l (6159+i.val) * (l (6159+i.val) - 1) = 0 at eq
    rcases mul_eq_zero.mp eq with h | h <;> omega
  have remPos := digits_nonneg l 6159 14 (fun i hi => digit_ge ⟨i, by omega⟩)
  have compPos := digits_nonneg l 6173 14 (fun i hi => by
    have b := digit_ge ⟨14+i, by omega⟩
    change 0 ≤ l (6159+(14+i)) at b
    rwa [show 6173+i = 6159+(14+i) by omega])
  have remBound := remainderGate.row r hr
  simp only [ReleaseFeeRemainder.ogc0, sc0, rel, one_mul] at remBound
  change 9999 - digits l 6159 14 - digits l 6173 14 = 0 at remBound
  let carry := digits l 6187 15 - 16384
  have lo := loGate.row r hr
  have hi := hiGate.row r hr
  simp only [ReleaseFeeAccum.ogc4, ReleaseFeeAccum.ogc9, sc0, rel, one_mul, zero_add] at lo hi
  have loEq : (SecFee.rateOf l * 2 * l c_RELG_LO - l c_RELF_LO * 10000) -
    digits l 6159 14 - carry * 65536 = 0 := by
    simpa [SecFee.rateOf, carry, digits, l] using lo
  have hiEq : (SecFee.rateOf l * 2 * l c_RELG_HI - l c_RELF_HI * 10000) + carry = 0 := by
    simpa [SecFee.rateOf, carry, digits, l] using hi
  have division : SecFee.rateOf l * 2 * gross t r = fee t r * 10000 + digits l 6159 14 := by
    unfold gross fee
    change SecFee.rateOf l * 2 * (l c_RELG_LO + 65536*l c_RELG_HI) =
      (l c_RELF_LO + 65536*l c_RELF_HI) * 10000 + digits l 6159 14
    linear_combination loEq + 65536 * hiEq
  change fee t r = (SecFee.rateOf l * 2 * gross t r) / 10000
  omega

open Specie.Machines.LiftCore Specie.Lift

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem digits_bounds (l : Row) (base n : Nat)
    (bits : ∀ i, i < n → l (base+i) = 0 ∨ l (base+i) = 1) :
    0 ≤ digits l base n ∧ digits l base n < (2:Int)^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    obtain ⟨hl, hh⟩ := ih (fun i hi => bits i (by omega))
    have pos : 0 < (2:Int)^n := by positivity
    rcases bits n (by omega) with z | z <;> simp only [digits, z, zero_mul, one_mul, pow_succ] <;> omega

/-- Production gates for pricing, off-release zeros and the two gross latches. -/
def pricingGates : List Gate := [Specie.Extracted.ReleaseFeeAccum.ogc4, Specie.Extracted.ReleaseFeeAccum.ogc9,
  Specie.Extracted.ReleaseFeeRemainder.ogc0, Specie.Extracted.ReleaseFeeAccum.ogc10, Specie.Extracted.ReleaseFeeAccum.ogc11,
  Specie.Extracted.ReleaseFeeAccum.ogc7, Specie.Extracted.ReleaseFeeAccum.ogc8, Specie.Extracted.ReleaseFeeAccum.ogc20, Specie.Extracted.ReleaseFeeAccum.ogc21]

private theorem release_bit_mem : ∀ i : Fin 141, 6062+i.val ∈ boolColsList := by decide

/-- On a release segment start, the modular AIR enforces integer fee division. -/
theorem fee_eq_div_mod (t : Trace) (r : Nat) (hr : r < t.T)
    (C : Canon t) (B : Bools t) (sc0 : t.pp r 0 = 1) (rel : t.main r c_SRELW = 1)
    (rate : 0 ≤ SecFee.rateOf (t.main r) ∧ SecFee.rateOf (t.main r) ≤ 20)
    (G : SatAllModP t pricingGates) (R : SatAllModP t ReleaseFeeRanges.rangeGates) :
    fee t r = (SecFee.rateOf (t.main r) * 2 * gross t r) / 10000 := by
  let l := t.main r
  have bound (base n : Nat) (hb : 6062 ≤ base) (he : base+n ≤ 6203) :
      0 ≤ digits l base n ∧ digits l base n < (2:Int)^n := by
    apply digits_bounds
    intro i hi
    have mem := release_bit_mem ⟨base+i-6062, by omega⟩
    change 6062+(base+i-6062) ∈ boolColsList at mem
    rw [show 6062+(base+i-6062) = base+i by omega] at mem
    exact B.b _ mem r hr
  have limb (col base : Nat) (hb : 6062 ≤ base) (he : base+16 ≤ 6203)
      (eq : (l col - digits l base 16) % 2130706433 = 0) : 0 ≤ l col ∧ l col ≤ 65535 := by
    have h := bound base 16 hb he
    norm_num at h
    have canon := C.main r col
    change 0 ≤ l col ∧ l col < 2130706433 at canon
    have := bounded_liftable _ (by omega) eq
    omega
  have gl := limb c_RELG_LO 6062 (by decide) (by decide) (by
    have raw := G ReleaseFeeAccum.ogc10 (by simp [pricingGates]) r hr
    simp only [ReleaseFeeAccum.ogc10, sc0, one_mul] at raw
    exact raw)
  have gh := limb c_RELG_HI 6078 (by decide) (by decide) (by
    have raw := G ReleaseFeeAccum.ogc11 (by simp [pricingGates]) r hr
    simp only [ReleaseFeeAccum.ogc11, sc0, one_mul] at raw
    exact raw)
  have fl := limb c_RELF_LO 6127 (by decide) (by decide) (by
    have raw := R ReleaseFeeAccum.ogc12 (by simp [ReleaseFeeRanges.rangeGates]) r hr
    simp only [ReleaseFeeAccum.ogc12, sc0, one_mul] at raw
    exact raw)
  have fh := limb c_RELF_HI 6143 (by decide) (by decide) (by
    have raw := R ReleaseFeeAccum.ogc13 (by simp [ReleaseFeeRanges.rangeGates]) r hr
    simp only [ReleaseFeeAccum.ogc13, sc0, one_mul] at raw
    exact raw)
  have remRange := bound 6159 14 (by decide) (by decide)
  have compRange := bound 6173 14 (by decide) (by decide)
  have carryRange := bound 6187 15 (by decide) (by decide)
  norm_num at remRange compRange carryRange
  let carry := digits l 6187 15 - 16384
  have hc : -16384 ≤ carry ∧ carry ≤ 16383 := by dsimp [carry]; omega
  have remMod := G ReleaseFeeRemainder.ogc0 (by simp [pricingGates]) r hr
  simp only [ReleaseFeeRemainder.ogc0, sc0, rel, one_mul] at remMod
  change (9999 - digits l 6159 14 - digits l 6173 14) % 2130706433 = 0 at remMod
  have remEq := bounded_liftable _ (by omega) remMod
  have prod (x : Int) (hx : 0 ≤ x ∧ x ≤ 65535) :
      0 ≤ SecFee.rateOf l * 2 * x ∧ SecFee.rateOf l * 2 * x ≤ 2621400 := by
    change 0 ≤ SecFee.rateOf l ∧ SecFee.rateOf l ≤ 20 at rate
    constructor
    · exact mul_nonneg (by omega) hx.1
    · exact mul_le_mul (show SecFee.rateOf l * 2 ≤ 40 by omega) hx.2 hx.1 (by decide)
  have pLow := prod _ gl
  have pHigh := prod _ gh
  have lo := G ReleaseFeeAccum.ogc4 (by simp [pricingGates]) r hr
  have hi := G ReleaseFeeAccum.ogc9 (by simp [pricingGates]) r hr
  simp only [ReleaseFeeAccum.ogc4, ReleaseFeeAccum.ogc9, sc0, rel, one_mul, zero_add] at lo hi
  have loMod : ((SecFee.rateOf l * 2 * l c_RELG_LO - l c_RELF_LO * 10000) -
      digits l 6159 14 - carry * 65536) % 2130706433 = 0 := by
    simpa [SecFee.rateOf, carry, digits, l] using lo
  have hiMod : ((SecFee.rateOf l * 2 * l c_RELG_HI - l c_RELF_HI * 10000) + carry) % 2130706433 = 0 := by
    simpa [SecFee.rateOf, carry, digits, l] using hi
  have loEq := bounded_liftable _ (by omega) loMod
  have hiEq := bounded_liftable _ (by omega) hiMod
  have division : SecFee.rateOf l * 2 * gross t r = fee t r * 10000 + digits l 6159 14 := by
    unfold gross fee
    change SecFee.rateOf l * 2 * (l c_RELG_LO + 65536*l c_RELG_HI) =
      (l c_RELF_LO + 65536*l c_RELF_HI) * 10000 + digits l 6159 14
    linear_combination loEq + 65536 * hiEq
  change fee t r = (SecFee.rateOf l * 2 * gross t r) / 10000
  omega

end Specie.Machines.ReleaseFeeDivision
