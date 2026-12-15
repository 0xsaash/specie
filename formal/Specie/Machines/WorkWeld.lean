import Specie.Machines.WorkUnique
import Specie.Machines.PowSpec

/-!
The target weld: the target the work24 AIR divides by is the one decoded from the header's
nBits.
The work lift concerns the integer its own target public inputs recompose to. Production decodes
nBits and the fold welds the decoded target to those bits index for index. That weld is a fold-
level fact, so it is the premise TargetWeld, which also records that the decode succeeded (it
fails on a set sign bit or an exponent above 32). The step from welded bits to the welded
integer is proved here, since that is where off-by-one and endianness errors hide.
-/

set_option autoImplicit false

namespace Specie.Machines.WorkWeld

open Specie.Trace
open Specie.Extracted.WorkIndex
open Specie.Machines.WorkGates
open Specie.Machines.WorkLift
open Specie.Machines.WorkScan


/-- The prefix value depends only on the first n entries. -/
theorem pre_congr {f g : Nat → Int} : ∀ n, (∀ i, i < n → f i = g i) → pre f n = pre g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [pre]
    rw [pre_congr n (fun i hi => h i (by omega)), h n (by omega)]

/-- Bit j of V as the integer 0 or 1. -/
def bitAt (V j : Nat) : Int := if Nat.testBit V j then 1 else 0

/-- Reading the bits of V < 2^n from the most significant end recomposes V. -/
theorem pre_bitAt : ∀ (n V : Nat), V < 2 ^ n → pre (fun s => bitAt V (n - 1 - s)) n = (V : Int)
  | 0, V, hV => by
    simp only [pre]
    have : V = 0 := by omega
    simp [this]
  | n + 1, V, hV => by
    have hhalf : V / 2 < 2 ^ n := by
      have : (2:Nat) ^ (n + 1) = 2 ^ n * 2 := by ring
      omega
    have ih := pre_bitAt n (V / 2) hhalf
    have hshift : ∀ i, i < n → bitAt V (n + 1 - 1 - i) = bitAt (V / 2) (n - 1 - i) := by
      intro i hi
      have he : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      simp only [bitAt, he, Nat.testBit_add_one]
    have hlsb : bitAt V (n + 1 - 1 - n) = (V : Int) - 2 * (V / 2 : Nat) := by
      have hz : n + 1 - 1 - n = 0 := by omega
      have hb : Nat.testBit V 0 = decide (V % 2 = 1) := Nat.testBit_zero V
      rw [hz]
      unfold bitAt
      rw [hb]
      rcases Nat.mod_two_eq_zero_or_one V with h | h
      · rw [h]; norm_num; omega
      · rw [h]; norm_num; omega
    simp only [pre]
    rw [pre_congr n hshift, ih, hlsb]
    ring


/-- Premise: the fold welds the header's decoded nBits target to work24's target bits. -/
structure TargetWeld (t : Trace) (nBits T : Nat) : Prop where
  decodes : Specie.Machines.PowSpec.targetOfNBits nBits = some T
  bits : ∀ s, s < 256 → t.pub_ s = bitAt T (255 - s)

/-- A welded target is below 2^256, derived from the decode rather than assumed. -/
theorem TargetWeld.in_range {t : Trace} {nBits T : Nat} (W : TargetWeld t nBits T) : T < 2 ^ 256 := by
  have h := Specie.Machines.PowSpec.targetOfNBits_lt nBits T W.decodes
  have : (2:Nat) ^ 255 < 2 ^ 256 := by norm_num
  omega

/-- The welded bits recompose to the decoded target as integers. -/
theorem tInt_eq_target {t : Trace} {nBits T : Nat} (W : TargetWeld t nBits T) :
    tInt t.pub_ = (T : Int) := by
  rw [← pre_tbit_eq_tInt]
  rw [pre_congr 256 (fun s hs => by simp only [tbitG]; exact W.bits s hs)]
  exact pre_bitAt 256 T W.in_range


/-- work24's work public input is floor(2^256/(T+1)) for the header's target T. -/
theorem workPi_is_header_work {t : Trace} (h : WorkSatZ t) (hT : 0 < t.T)
    {nBits T : Nat} (W : TargetWeld t nBits T) :
    0 < T ∧ (Specie.Machines.WorkUnique.workPiInt t.pub_).toNat = Specie.Machines.WorkSpec.workFromTarget T := by
  obtain ⟨hpos, hq⟩ := Specie.Machines.WorkUnique.workPi_is_workFromTarget_of_nonempty h hT
  rw [tInt_eq_target W] at hpos hq
  refine ⟨by omega, ?_⟩
  rwa [Int.toNat_natCast] at hq

/-- The same statement phrased against the header's nBits directly. -/
theorem workPi_is_work_of_nBits {t : Trace} (h : WorkSatZ t) (hT : 0 < t.T)
    {nBits T : Nat} (W : TargetWeld t nBits T) :
    Specie.Machines.PowSpec.targetOfNBits nBits = some T
      ∧ (Specie.Machines.WorkUnique.workPiInt t.pub_).toNat = Specie.Machines.WorkSpec.workFromTarget T :=
  ⟨W.decodes, (workPi_is_header_work h hT W).2⟩


/-- The value 1 read most-significant-first over 8 positions is 1. -/
theorem witness_orientation_correct : pre (fun s => bitAt 1 (7 - s)) 8 = (1 : Int) := by decide

/-- Read in the opposite order the value 1 comes back as 128. -/
theorem witness_orientation_reversed : pre (fun s => bitAt 1 s) 8 = (128 : Int) := by decide

/-- Without the range premise 256 over 8 positions reads back as 0. -/
theorem witness_truncates_out_of_range : pre (fun s => bitAt 256 (7 - s)) 8 = (0 : Int) := by decide

/-- The general lemma at the same positions for an in-range value. -/
theorem witness_in_range : pre (fun s => bitAt 200 (8 - 1 - s)) 8 = (200 : Int) :=
  pre_bitAt 8 200 (by norm_num)


/-- The cumulative-work accumulator advances by the header's work, from the lift. -/
theorem acc_advances_by_header_work {wt : Trace} (h7 : WorkSatZ wt) (hwT : 0 < wt.T)
    {nBits Tgt : Nat} (W : TargetWeld wt nBits Tgt)
    {is ws os ts : List Nat}
    (A : Specie.Machines.WorkSpec.AccChain 1 is ws os 0 0)
    (work_weld : Specie.Machines.WorkSpec.ofGroups ws = (Specie.Machines.WorkUnique.workPiInt wt.pub_).toNat)
    (hauth : Specie.Machines.WorkSpec.ofGroups is = Specie.Machines.WorkSpec.cumWork ts) :
    Specie.Machines.WorkSpec.ofGroups os = Specie.Machines.WorkSpec.cumWork (ts ++ [Tgt]) :=
  Specie.Machines.WorkSpec.acc_matches_cumWork A hauth
    (by rw [work_weld]; exact (workPi_is_header_work h7 hwT W).2)


end Specie.Machines.WorkWeld
