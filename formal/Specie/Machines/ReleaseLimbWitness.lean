import Specie.Machines.ReleaseHintArithmetic
import Specie.Machines.WitnessSel
import Specie.Machines.ConstructProbe
import Specie.Machines.LayoutJoint

/-!
Witness facts for the release amount limbs. The gross and fee amounts are split into low and
high 16-bit windows of their binary digits; at a segment start (sc0) the four latched limbs load
those digits, and both gross limbs coincide with the placed operation's gross amount.
-/

namespace Specie.Machines.ReleaseLimbWitness

open Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Machines.ColBuilder
open Specie.Machines.WitnessSel Specie.Machines.ReleaseHintArithmetic Specie.Layout

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The 16 bits of `v` starting at `off` read as the 16-bit window `(v / 2^off) % 65536`. -/
theorem window (v off : Nat) :
    digits 16 (fun k => if v.testBit (off+k) then (1:Int) else 0) =
      (((v / 2^off) % 65536 : Nat) : Int) := by
  let z := v / 2^off
  have digit (k : Nat) : (if v.testBit (off+k) then (1:Int) else 0) = (z:Int)/(2:Int)^k%2 := by
    rw [Nat.add_comm off k, ← Nat.testBit_div_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    change (if decide (z / 2^k % 2 = 1) then (1:Int) else 0) = _
    have cast : (z:Int)/(2:Int)^k%2 = ((z/2^k%2 : Nat) : Int) := by norm_cast
    rw [cast]; simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rw [digits_congr (fun k _ => digit k), reconstruct]
  change ((z:Int)%65536) = ((z%65536 : Nat):Int)
  norm_cast

def read16 (fr : Nat → Row) (r base : Nat) := digits 16 (fun k => fr r (base+k))

/-- At sc0 the four latched limbs load the corresponding binary digits. -/
theorem load4 (fr pp : Nat → Row) (pub : Row) (r : Nat) (on : pp r 0 = 1) :
    c6056 fr pp pub r = read16 fr r 6062 ∧ c6057 fr pp pub r = read16 fr r 6078 ∧
    c6058 fr pp pub r = read16 fr r 6127 ∧ c6059 fr pp pub r = read16 fr r 6143 := by
  cases r <;> simp only [c6056, c6057, c6058, c6059, on, one_mul, sub_self, zero_mul, add_zero] <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem gross_bit (s : SelData) (W : Nat → Nat → Specie.Poseidon2.St) (r k : Nat) (hk : k < 32) :
    frOf (witOf s) W r (6062+k) = if s.pRELG_BITS r k then 1 else 0 := by
  interval_cases k <;> rfl

theorem fee_bit (s : SelData) (W : Nat → Nat → Specie.Poseidon2.St) (r k : Nat) (hk : k < 32) :
    frOf (witOf s) W r (6127+k) = if s.pRELFB r k then 1 else 0 := by
  interval_cases k <;> rfl

/-- Both gross limbs coincide with the placed operation at its segment start. -/
theorem gross_start (ss : List Specie.Protocol.ExecLink.OpSpec) (h : Nat) (hh : 0 < h)
    (s : SelData) (W : Nat → Nat → Specie.Poseidon2.St) (pp : Nat → Row) (pub : Row)
    (profile : s.pRELG_BITS = releaseGrossBits ss h) (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec)
    (loc : ss[j]? = some a) (on : pp (j*h) 0 = 1)
    (zero : a.op ≠ 4 → a.gross = 0) (bound : a.gross < 4294967296) :
    let fr := frOf (witOf s) W
    c6056 fr pp pub (j*h) = (a.gross % 65536 : Nat) ∧ c6057 fr pp pub (j*h) = (a.gross / 65536 : Nat) := by
  let fr := frOf (witOf s) W
  have bit (k : Nat) (hk : k < 32) : fr (j*h) (6062+k) = if a.gross.testBit k then 1 else 0 := by
    rw [show fr (j*h) (6062+k) = _ from gross_bit s W _ k hk, profile]
    by_cases active : a.op = 4
    · simp [releaseGrossBits, Nat.mul_div_left j hh, loc, active]
    · simp [releaseGrossBits, Nat.mul_div_left j hh, loc, active, zero active]
  have low := (load4 fr pp pub (j*h) on).1
  have high := (load4 fr pp pub (j*h) on).2.1
  have win (o : Nat) (ho : o+16 ≤ 32) : read16 fr (j*h) (6062+o) = ((a.gross/2^o%65536 : Nat):Int) := by
    rw [← window]; apply digits_congr
    intro k hk; rw [Nat.add_assoc]; exact bit (o+k) (by omega)
  change c6056 fr pp pub (j*h) = _ ∧ c6057 fr pp pub (j*h) = _
  rw [low, high, win 0 (by decide), win 16 (by decide)]
  norm_num
  omega

end Specie.Machines.ReleaseLimbWitness
