import Specie.Machines.BaseDigits

/-!
Arithmetic behind the release fee division hints. Shows that the honest witnesses for fee
division (the remainder, its complement and the high-limb carry) satisfy their range and radix
equations, so a prover can always supply them. This is the completeness side of the release
fee division proved in `ReleaseFeeDivision`.
-/

namespace Specie.Machines.ReleaseHintArithmetic

/-- Little-endian reconstruction of an integer from its low binary digits. -/
abbrev digits (n : Nat) (bit : Nat → Int) : Int := BaseDigits.bsum 2 bit n

theorem digits_zero (n : Nat) : digits n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digits, BaseDigits.bsum, ih]

theorem digits_congr {f g : Nat → Int} {n : Nat}
    (eq : ∀ i, i < n → f i = g i) : digits n f = digits n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change digits n f + f n * (2:Int)^n = digits n g + g n * (2:Int)^n
    rw [eq n (by omega), ih (fun i hi => eq i (by omega))]

theorem reconstruct (v : Int) (n : Nat) :
    digits n (fun i => (v / (2:Int)^i) % 2) = v % (2:Int)^n :=
  BaseDigits.bsum_div_digits 2 (by decide) v n

/-- Range and radix equations hold for the three fee-division witnesses; the carry has bias 2^14. -/
theorem division_witness {rate gl gh fl fh : Int}
    (hb : 0 ≤ rate ∧ rate ≤ 20)
    (hg : 0 ≤ gl ∧ gl < 65536) (hf : 0 ≤ fl ∧ fl < 65536)
    (price : fl + 65536*fh = (2*rate*(gl+65536*gh))/10000) :
    let rem := (2*rate*(gl+65536*gh)) % 10000
    let carry := fh*10000 - 2*rate*gh
    0 ≤ rem ∧ rem < 16384 ∧ 0 ≤ 9999-rem ∧ 9999-rem < 16384 ∧
    0 ≤ carry+16384 ∧ carry+16384 < 32768 ∧
    (2*rate*gl - fl*10000) - rem - carry*65536 = 0 := by
  dsimp only
  have remLo := Int.emod_nonneg (2*rate*(gl+65536*gh)) (by decide : (10000:Int) ≠ 0)
  have remHi := Int.emod_lt_of_pos (2*rate*(gl+65536*gh)) (by decide : 0 < (10000:Int))
  have split := Int.emod_add_mul_ediv (2*rate*(gl+65536*gh)) 10000
  rw [← price] at split
  have lo : (2*rate*gl - fl*10000) - (2*rate*(gl+65536*gh))%10000 -
      (fh*10000 - 2*rate*gh)*65536 = 0 := by linear_combination -split
  have lower : 0 ≤ 2*rate*gl := mul_nonneg (by omega) hg.1
  have upper : 2*rate*gl ≤ 2621400 :=
    mul_le_mul (by omega : 2*rate ≤ 40) (by omega : gl ≤ 65535) hg.1 (by decide)
  omega

end Specie.Machines.ReleaseHintArithmetic
