import Specie.Machines.ReleaseFeeDivision
import Specie.Machines.ReleaseLimbWitness

namespace Specie.Machines.ReleasePricingWitness

open Specie.Trace Specie.AirCol Specie.Machines.ColBuilder Specie.Machines.ConstructProbe
open Specie.Machines.ReleaseHintArithmetic Specie.Extracted Specie.Lift

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable (fr pp : Nat → ColBuilder.Row) (pub : ColBuilder.Row) (r : Nat)

private def rate := (4 * (c5766 fr pp pub r + c5767 fr pp pub r + c5768 fr pp pub r + c5769 fr pp pub r + c5770 fr pp pub r + c5771 fr pp pub r + c5772 fr pp pub r) + 12 * c5773 fr pp pub r + 16 * c5774 fr pp pub r + 18 * c5775 fr pp pub r + 19 * c5776 fr pp pub r + 20 * (c5777 fr pp pub r + c5778 fr pp pub r + c5779 fr pp pub r + c5780 fr pp pub r + c5781 fr pp pub r + c5782 fr pp pub r + c5783 fr pp pub r + c5784 fr pp pub r + c5785 fr pp pub r + c5786 fr pp pub r + c5787 fr pp pub r + c5788 fr pp pub r + c5789 fr pp pub r + c5790 fr pp pub r + c5791 fr pp pub r + c5792 fr pp pub r + c5793 fr pp pub r))

private theorem rate_eq : rate fr pp pub r = SecFee.rateOf (fun c => col c fr pp pub r) := by
  simp only [rate, SecFee.rateOf]
  change _ = c5766 fr pp pub r * 4 + c5767 fr pp pub r * 4 + c5768 fr pp pub r * 4 + c5769 fr pp pub r * 4 + c5770 fr pp pub r * 4 + c5771 fr pp pub r * 4 + c5772 fr pp pub r * 4 + c5773 fr pp pub r * 12 + c5774 fr pp pub r * 16 + c5775 fr pp pub r * 18 + c5776 fr pp pub r * 19 + c5777 fr pp pub r * 20 + c5778 fr pp pub r * 20 + c5779 fr pp pub r * 20 + c5780 fr pp pub r * 20 + c5781 fr pp pub r * 20 + c5782 fr pp pub r * 20 + c5783 fr pp pub r * 20 + c5784 fr pp pub r * 20 + c5785 fr pp pub r * 20 + c5786 fr pp pub r * 20 + c5787 fr pp pub r * 20 + c5788 fr pp pub r * 20 + c5789 fr pp pub r * 20 + c5790 fr pp pub r * 20 + c5791 fr pp pub r * 20 + c5792 fr pp pub r * 20 + c5793 fr pp pub r * 20
  ring

private def remVal := 2*rate fr pp pub r * (c6056 fr pp pub r + 65536*c6057 fr pp pub r) % 10000
private def biasCarry := 10000*c6059 fr pp pub r - 2*rate fr pp pub r*c6057 fr pp pub r + 16384

private theorem hint_sum (n : Nat) (v : Int) (sel : Prop) [Decidable sel] (f : Nat → Int)
    (eq : ∀ i : Fin n, f i = if sel then (v/2^i.val)%2 else 0) :
    digits n f = if sel then v%2^n else 0 := by
  by_cases on : sel
  · rw [if_pos on, ← reconstruct v n]
    exact digits_congr fun i hi => by simpa [on] using eq ⟨i,hi⟩
  · rw [if_neg on, ← digits_zero n]
    exact digits_congr fun i hi => by simpa [on] using eq ⟨i,hi⟩

private theorem rem_sum :
    digits 14 (fun i => col (6159+i) fr pp pub r) =
      if pp r 0 = 1 ∧ fr r 4375 = 1 then (remVal fr pp pub r) % 16384 else 0 := by
  apply hint_sum
  intro i
  fin_cases i <;> rfl

private theorem complement_sum :
    digits 14 (fun i => col (6173+i) fr pp pub r) =
      if pp r 0 = 1 ∧ fr r 4375 = 1 then (9999 - remVal fr pp pub r) % 16384 else 0 := by
  apply hint_sum
  intro i
  fin_cases i <;> rfl

private theorem carry_sum :
    digits 15 (fun i => col (6187+i) fr pp pub r) =
      if pp r 0 = 1 ∧ fr r 4375 = 1 then (biasCarry fr pp pub r) % 32768 else 0 := by
  apply hint_sum
  intro i
  fin_cases i <;> rfl

theorem division_rows (T : Nat) (fr pp : Nat → ColBuilder.Row) (pub : ColBuilder.Row)
    (startBit : ∀ r, pp r 0 = 0 ∨ pp r 0 = 1) (relBit : ∀ r, fr r 4375 = 0 ∨ fr r 4375 = 1)
    (inactive : ∀ r, fr r 4375 = 0 → c6056 fr pp pub r = 0 ∧ c6057 fr pp pub r = 0 ∧
      c6058 fr pp pub r = 0 ∧ c6059 fr pp pub r = 0)
    (selected : ∀ r, pp r 0 = 1 → fr r 4375 = 1 →
      let bps := SecFee.rateOf (fun c => col c fr pp pub r)
      (0 ≤ bps ∧ bps ≤ 20) ∧ (0 ≤ c6056 fr pp pub r ∧ c6056 fr pp pub r < 65536) ∧
      (0 ≤ c6058 fr pp pub r ∧ c6058 fr pp pub r < 65536) ∧
      c6058 fr pp pub r + 65536*c6059 fr pp pub r =
        (2*bps*(c6056 fr pp pub r+65536*c6057 fr pp pub r))/10000) :
    SatAllModP (traceOfFree T fr pp pub) [ReleaseFeeAccum.ogc4, ReleaseFeeAccum.ogc9, ReleaseFeeRemainder.ogc0] := by
  intro g mem r hr
  let row := fun c => col c fr pp pub r
  let bps := rate fr pp pub r
  let rem := digits 14 (fun i => row (6159+i))
  let comp := digits 14 (fun i => row (6173+i))
  let cc := digits 15 (fun i => row (6187+i)) - pp r 0 * fr r 4375 * 16384
  have remEq := rem_sum fr pp pub r
  have compEq := complement_sum fr pp pub r
  have carryEq := carry_sum fr pp pub r
  have rawRate : SecFee.rateOf row = bps := (rate_eq fr pp pub r).symm
  have equations :
      pp r 0 * (bps*2*c6056 fr pp pub r-c6058 fr pp pub r*10000) - rem - cc*65536 = 0 ∧
      pp r 0 * (bps*2*c6057 fr pp pub r-c6059 fr pp pub r*10000) + cc = 0 ∧
      pp r 0 * fr r 4375 * 9999 - rem - comp = 0 := by
    dsimp only [cc, rem, comp, row]
    rw [remEq, compEq, carryEq]
    rcases startBit r with off | on
    · simp [off]
    rcases relBit r with zero | yes
    · obtain ⟨gl,gh,fl,fh⟩ := inactive r zero
      simp [zero,gl,gh,fl,fh]
    obtain ⟨rateB,gl,fl,price⟩ := selected r on yes
    rw [← rate_eq] at rateB price
    obtain ⟨rm0,rm1,cp0,cp1,cc0,cc1,low⟩ := division_witness rateB gl fl price
    simp only [on, yes, and_self, if_true, one_mul, remVal, biasCarry, bps]
    rw [Int.emod_eq_of_lt rm0 rm1, Int.emod_eq_of_lt cp0 cp1,
      mul_comm (10000:Int) (c6059 fr pp pub r), Int.emod_eq_of_lt cc0 cc1]
    constructor
    · linear_combination low
    constructor <;> ring
  have evalR : ReleaseFeeRemainder.ogc0 row (fun c => col c fr pp pub (nextRow T r))
      (pp r) (pp (nextRow T r)) pub (first r) (last T r) (trans T r) =
      pp r 0 * fr r 4375 * 9999 - rem - comp := by rfl
  have evalL : ReleaseFeeAccum.ogc4 row (fun c => col c fr pp pub (nextRow T r))
      (pp r) (pp (nextRow T r)) pub (first r) (last T r) (trans T r) =
      pp r 0 * (bps*2*c6056 fr pp pub r-c6058 fr pp pub r*10000) - rem - cc*65536 := by
    rw [← rawRate]; simp only [ReleaseFeeAccum.ogc4, SecFee.rateOf, rem, cc, digits, BaseDigits.bsum, zero_add] <;> rfl
  have evalH : ReleaseFeeAccum.ogc9 row (fun c => col c fr pp pub (nextRow T r))
      (pp r) (pp (nextRow T r)) pub (first r) (last T r) (trans T r) =
      pp r 0 * (bps*2*c6057 fr pp pub r-c6059 fr pp pub r*10000) + cc := by
    rw [← rawRate]; simp only [ReleaseFeeAccum.ogc9, SecFee.rateOf, rem, cc, digits, BaseDigits.bsum, zero_add] <;> rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact congrArg (fun x : Int => x % 2130706433) (evalL.trans equations.1)
  · exact congrArg (fun x : Int => x % 2130706433) (evalH.trans equations.2.1)
  · exact congrArg (fun x : Int => x % 2130706433) (evalR.trans equations.2.2)

end Specie.Machines.ReleasePricingWitness
