import Specie.Block.AggInterface
import Specie.Machines.WorkSpec

/-!
Work-consistent accumulator witnesses for a joint endpoint instance.
The accumulator constraint acc_split_mod ties the 17-bit split of each work group to
cond * cum[g] + workGroups[g] + carry. A witness with zero cumulative work cannot satisfy it once
the work groups carry a real difficulty, so work groups, cumulative work per height, split bits and
carry must be chosen together.
This module gives concrete values for difficulty W = 2^24 - 1 at two heights: a base step
(cond = 0) whose outgoing work is W, and a recursive step (cond = 1) whose outgoing work is 2W,
with every accumulator obligation discharged by evaluation over sixteen-element lists.
It is not a model: it covers this difficulty and two heights only, with no proof system.
-/

set_option autoImplicit false

namespace Specie.Block.JointAccumulator

open Specie.Block.AggInterface
open Specie.Block.NBitsGadget (bitsVal)

/-- Work groups for W = 2^24 - 1: little-endian byte pairs packed into 16 groups. -/
def workG : List Nat := [65535, 255] ++ List.replicate 14 0

/-- Cumulative work groups after h blocks at this difficulty (W at height 1, 2W at height 2). -/
def cumAt (h : Nat) : List Nat :=
  if h = 1 then [65535, 255] ++ List.replicate 14 0
  else if h = 2 then [65534, 511] ++ List.replicate 14 0
  else List.replicate 16 0

/-- The 17-bit split of group g's sum at height h, least significant bit first. -/
def bitsAt (h g : Nat) : List Nat :=
  if h = 1 then
    (if g = 0 then List.replicate 16 1 ++ [0]
     else if g = 1 then List.replicate 8 1 ++ List.replicate 9 0
     else List.replicate 17 0)
  else if h = 2 then
    (if g = 0 then [0] ++ List.replicate 16 1
     else if g = 1 then List.replicate 9 1 ++ List.replicate 8 0
     else List.replicate 17 0)
  else List.replicate 17 0

/-- The carry entering group g; only the recursive step carries, out of group 0. -/
def carryAt (h g : Nat) : Nat := if h = 2 then (if g = 1 then 1 else 0) else 0


theorem workG_len : workG.length = 16 := by decide

theorem workG_bounded : ∀ g, g < 16 → workG.getD g 0 < Specie.Machines.WorkSpec.groupBase := by
  unfold workG Specie.Machines.WorkSpec.groupBase
  decide

theorem cumAt_len (h : Nat) : (cumAt h).length = 16 := by
  unfold cumAt; split_ifs <;> decide

theorem cumAt_bounded (h : Nat) : ∀ x ∈ cumAt h, x < Specie.Machines.WorkSpec.groupBase := by
  unfold cumAt Specie.Machines.WorkSpec.groupBase; split_ifs <;> decide

theorem bitsAt_len (h g : Nat) : (bitsAt h g).length = 17 := by
  unfold bitsAt; split_ifs <;> decide

theorem bitsAt_bool (h g : Nat) : ∀ b ∈ bitsAt h g, b = 0 ∨ b = 1 := by
  unfold bitsAt; split_ifs <;> decide

theorem carryAt_zero (h : Nat) : carryAt h 0 = 0 := by simp [carryAt]

theorem carryAt_final (h : Nat) : carryAt h 16 = 0 := by simp [carryAt]

/-- The carry into g+1 equals bit 16 of group g's split, at both heights. -/
theorem carryAt_step (g : Nat) (hg : g < 16) :
    carryAt 1 (g + 1) = (bitsAt 1 g).getD 16 0 ∧ carryAt 2 (g + 1) = (bitsAt 2 g).getD 16 0 := by
  revert g; decide

/-- Base step: the split reconstructs the work group itself. -/
theorem split_base (g : Nat) (hg : g < 16) :
    bitsVal (bitsAt 1 g) % Specie.Block.AggInterface.p
      = (0 * (cumAt 1).getD g 0 + workG.getD g 0 + carryAt 1 g) % Specie.Block.AggInterface.p := by
  revert g
  unfold Specie.Block.AggInterface.p Specie.Poseidon2.p
  decide

/-- Base step: outgoing cumulative work is the low sixteen split bits. -/
theorem out_base (g : Nat) (hg : g < 16) :
    (cumAt 1).getD g 0 = bitsVal ((bitsAt 1 g).take 16) % Specie.Block.AggInterface.p := by
  revert g
  unfold Specie.Block.AggInterface.p Specie.Poseidon2.p
  decide

/-- Recursive step: the split reconstructs cum + work + carry. -/
theorem split_rec (g : Nat) (hg : g < 16) :
    bitsVal (bitsAt 2 g) % Specie.Block.AggInterface.p
      = (1 * (cumAt 1).getD g 0 + workG.getD g 0 + carryAt 2 g) % Specie.Block.AggInterface.p := by
  revert g
  unfold Specie.Block.AggInterface.p Specie.Poseidon2.p
  decide

/-- Recursive step: outgoing cumulative work is 2W exactly. -/
theorem out_rec (g : Nat) (hg : g < 16) :
    (cumAt 2).getD g 0 = bitsVal ((bitsAt 2 g).take 16) % Specie.Block.AggInterface.p := by
  revert g
  unfold Specie.Block.AggInterface.p Specie.Poseidon2.p
  decide

/-- The cumulative work lists evaluate to W and 2W for W = 2^24 - 1. -/
theorem cum_values :
    Specie.Machines.WorkSpec.ofGroups (cumAt 1) = 16777215
      ∧ Specie.Machines.WorkSpec.ofGroups (cumAt 2) = 2 * 16777215 := by
  unfold cumAt
  constructor <;> decide

/-- The work groups evaluate to the same W. -/
theorem workG_value : Specie.Machines.WorkSpec.ofGroups workG = 16777215 := by decide

end Specie.Block.JointAccumulator
