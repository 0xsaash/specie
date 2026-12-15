import Specie.Gen.AirColumnSymbols
import Specie.Machines.HbOf
import Specie.Machines.BitsAtWitness
import Specie.Machines.WitnessCond
import Specie.Machines.BitSat
import Specie.Machines.HbMasks

/-!
Decides, by kernel computation over literal column masks, how the AIR's boolean columns split:
each is a built column, a free witness bit, or neither mapped nor permuted. Also pins which built
columns are boolean and shows every booleanity column of `BitSat` is declared boolean by the AIR
or is one of three witness bits whose booleanity gate lives elsewhere. Kept in its own module so
the expensive kernel checks build once.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Specie.Machines.HbSplit

open Specie.Machines.ColBuilder Specie.Machines.BitsAtWitness Specie.Machines.HbOf Specie.Machines.HbMasks

/-- Kernel check: a boolean column is built, a free bit, or neither mapped nor permuted. -/
def splitChk (c : Nat) : Bool :=
  !Nat.testBit boolMask c || Nat.testBit builtMask c || Nat.testBit freeMask c || (!Nat.testBit mappedMask c && pgB c)

theorem split_all : (List.range colBound).all splitChk = true := by decide +kernel

/-- Every boolean column is built, a free bit column, or unmapped and permutation-guarded. -/
theorem boolCols_split : ∀ c ∈ Specie.Machines.LiftCore.boolColsList,
    c ∈ builtCols ∨ c ∈ Specie.Machines.ColBuilder.freeBitCols ∨ (c ∉ mappedCols ∧ permGuards c) := by
  intro c hc
  have hlt : c < colBound := by
    have := boolCols_lt c hc
    unfold colBound; omega
  have hb := (mem_bool c).1 hc
  have h := List.all_eq_true.1 split_all c (List.mem_range.2 hlt)
  simp only [splitChk, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with (h | h) | ⟨h3, h4⟩
  · exact Or.inl ((mem_built c).2 h)
  · exact Or.inr (Or.inl ((mem_free c).2 h))
  · refine Or.inr (Or.inr ⟨fun hm => ?_, (pgB_iff c).2 h4⟩)
    have := (mem_mapped c).1 hm
    rw [this] at h3
    exact absurd h3 (by decide)

def BuiltBoolShape (c : Nat) : Prop := c = 4377 ∨ c = 4379 ∨ c = 5384 ∨ (3690 ≤ c ∧ c < 3721) ∨ c = 5420 ∨ (2887 ≤ c ∧ c < 2919) ∨
      (4829 ≤ c ∧ c < 4841) ∨ (4060 ≤ c ∧ c < 4156) ∨ c = 4156 ∨ c = 4157 ∨
      (544 ≤ c ∧ c < 560) ∨ (3962 ≤ c ∧ c < 4058) ∨ (4842 ≤ c ∧ c < 4958) ∨ (5866 ≤ c ∧ c < 5941) ∨
      (5060 ≤ c ∧ c < 5092) ∨ (5135 ≤ c ∧ c < 5164) ∨ (5165 ≤ c ∧ c < 5381) ∨ (6019 ≤ c ∧ c < 6051) ∨
      (5766 ≤ c ∧ c < 5793) ∨ ((5794 ≤ c ∧ c < 5830) ∨ (6159 ≤ c ∧ c < 6202)) ∨ (5830 ≤ c ∧ c < 5862) ∨ c = 5862 ∨ c = 5863 ∨
      c = 4058 ∨ c = 4059 ∨ c = 5381 ∨ c = 5382 ∨ c = 5383 ∨ c = 5385 ∨ c = 5386 ∨ c = 5387 ∨ c = 6051 ∨ c = 6052 ∨ c = 5793 ∨ (2919 ≤ c ∧ c < 2953) ∨ c = 5945

-- Stated over `Nat.beq`/`Nat.ble` so the kernel check never searches a `Decidable` instance
-- for a many-way disjunction, which is prohibitively slow.
/-- `BuiltBoolShape` as a `Bool` over `Nat.beq` and `Nat.ble`. -/
def shapeBool (c : Nat) : Bool :=
  Nat.beq c 4377
    || Nat.beq c 4379
    || Nat.beq c 5384
    || (Nat.ble 3690 c && Nat.blt c 3721)
    || Nat.beq c 5420
    || (Nat.ble 2887 c && Nat.blt c 2919)
    || (Nat.ble 4829 c && Nat.blt c 4841)
    || (Nat.ble 4060 c && Nat.blt c 4156)
    || Nat.beq c 4156
    || Nat.beq c 4157
    || (Nat.ble 544 c && Nat.blt c 560)
    || (Nat.ble 3962 c && Nat.blt c 4058)
    || (Nat.ble 4842 c && Nat.blt c 4958)
    || (Nat.ble 5866 c && Nat.blt c 5941)
    || (Nat.ble 5060 c && Nat.blt c 5092)
    || (Nat.ble 5135 c && Nat.blt c 5164)
    || (Nat.ble 5165 c && Nat.blt c 5381)
    || (Nat.ble 6019 c && Nat.blt c 6051)
    || (Nat.ble 5766 c && Nat.blt c 5793)
    || ((Nat.ble 5794 c && Nat.blt c 5830) || (Nat.ble 6159 c && Nat.blt c 6202))
    || (Nat.ble 5830 c && Nat.blt c 5862)
    || Nat.beq c 5862
    || Nat.beq c 5863
    || Nat.beq c 4058
    || Nat.beq c 4059
    || Nat.beq c 5381
    || Nat.beq c 5382
    || Nat.beq c 5383
    || Nat.beq c 5385
    || Nat.beq c 5386
    || Nat.beq c 5387
    || Nat.beq c 6051
    || Nat.beq c 6052
    || Nat.beq c 5793
    || (Nat.ble 2919 c && Nat.blt c 2953)
    || Nat.beq c 5945

theorem shapeBool_iff (c : Nat) : shapeBool c = true ↔ BuiltBoolShape c := by
  simp only [shapeBool, BuiltBoolShape, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, or_assoc]

def builtBoolChk (c : Nat) : Bool := !Nat.testBit boolMask c || !Nat.testBit builtMask c || shapeBool c

theorem built_bool_all : (List.range colBound).all builtBoolChk = true := by decide +kernel

theorem built_bool_cols : ∀ c ∈ Specie.Machines.LiftCore.boolColsList, c ∈ builtCols → c = 4377 ∨ c = 4379 ∨ c = 5384 ∨ (3690 ≤ c ∧ c < 3721) ∨ c = 5420 ∨ (2887 ≤ c ∧ c < 2919) ∨
      (4829 ≤ c ∧ c < 4841) ∨ (4060 ≤ c ∧ c < 4156) ∨ c = 4156 ∨ c = 4157 ∨
      (544 ≤ c ∧ c < 560) ∨ (3962 ≤ c ∧ c < 4058) ∨ (4842 ≤ c ∧ c < 4958) ∨ (5866 ≤ c ∧ c < 5941) ∨
      (5060 ≤ c ∧ c < 5092) ∨ (5135 ≤ c ∧ c < 5164) ∨ (5165 ≤ c ∧ c < 5381) ∨ (6019 ≤ c ∧ c < 6051) ∨
      (5766 ≤ c ∧ c < 5793) ∨ ((5794 ≤ c ∧ c < 5830) ∨ (6159 ≤ c ∧ c < 6202)) ∨ (5830 ≤ c ∧ c < 5862) ∨ c = 5862 ∨ c = 5863 ∨
      c = 4058 ∨ c = 4059 ∨ c = 5381 ∨ c = 5382 ∨ c = 5383 ∨ c = 5385 ∨ c = 5386 ∨ c = 5387 ∨ c = 6051 ∨ c = 6052 ∨ c = 5793 ∨ (2919 ≤ c ∧ c < 2953) ∨ c = 5945 := by
  intro c hc hb
  have hlt : c < colBound := by
    have := boolCols_lt c hc
    unfold colBound; omega
  have h := List.all_eq_true.1 built_bool_all c (List.mem_range.2 hlt)
  simp only [builtBoolChk, (mem_bool c).1 hc, (mem_built c).1 hb, Bool.not_true, Bool.false_or] at h
  exact (shapeBool_iff c).1 h

theorem bitCols_lt : ∀ c ∈ Specie.Machines.BitSat.bitCols, c < colBound := by decide

def bitChk (c : Nat) : Bool := !Nat.testBit bitMask c || Nat.testBit boolMask c || decide (c = 514) || decide (c = c_MB_IS_REAL) || decide (c = c_XM_BIT)

theorem bit_all : (List.range colBound).all bitChk = true := by decide +kernel

/-- Every `BitSat` column is declared boolean by the AIR or is one of three gated witness bits. -/
theorem bitCols_bool : ∀ c ∈ Specie.Machines.BitSat.bitCols, c ∈ Specie.Machines.LiftCore.boolColsList ∨ c = 514 ∨ c = c_MB_IS_REAL ∨ c = c_XM_BIT := by
  intro c hc
  have hb := (mem_bit c).1 hc
  have hlt : c < colBound := bitCols_lt c hc
  have h := List.all_eq_true.1 bit_all c (List.mem_range.2 hlt)
  simp only [bitChk, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl ((mem_bool c).2 h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end Specie.Machines.HbSplit
