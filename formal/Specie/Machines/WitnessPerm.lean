-- Emit formal/Specie/Machines/WitnessPerm.lean: a free assignment that CARRIES every perm block.
--
-- The builder reads 363 columns it does not define, the decoder's whole input surface. Of these, 228
-- columns over 19 perm blocks are Poseidon2 outputs of wired inputs. `PermComplete.cellsOf`
-- constructs those cells, and `PermWiring.PermCarried` states that a free assignment agrees with them.
--
-- `frOfPerm` is the prover's own witness everywhere except a perm block's 215 columns, where it is the
-- constructed cell. `PermCarried` then holds for each base by definition, and `block_canonical` gives
-- `0 <= cell < p` for every carried column. The 19 bases are at least 215 apart, which makes the
-- piecewise definition well defined; the generator checks this instead of assuming it.
import Specie.Machines.PermWiring

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.WitnessPerm

open Specie.Machines.PermWiring Specie.Machines.PermComplete Specie.Poseidon2

/-- the 30 perm-block bases, pairwise separated by at least 215 -/
def permBases : List Nat := [72, 287, 576, 791, 1078, 1305, 1544, 1774, 2001, 2443, 2672, 3001, 3216, 3459, 3733, 4158, 4393, 4609, 5551, 6215, 6430, 6645, 6891, 7118, 7348, 7575, 7790, 8061, 8276, 8503]

/-- **THE CARRIER.** The prover's witness everywhere except a perm block's 215 columns, where
    it is the cell `PermComplete` constructs from that row's wired input. -/
def frOfPerm (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    Nat → Specie.Machines.ColBuilder.Row := fun r c =>
  if 72 ≤ c ∧ c < 287 then toInt (cellsOf (wired 72 r) 72 c) else
  if 287 ≤ c ∧ c < 502 then toInt (cellsOf (wired 287 r) 287 c) else
  if 576 ≤ c ∧ c < 791 then toInt (cellsOf (wired 576 r) 576 c) else
  if 791 ≤ c ∧ c < 1006 then toInt (cellsOf (wired 791 r) 791 c) else
  if 1078 ≤ c ∧ c < 1293 then toInt (cellsOf (wired 1078 r) 1078 c) else
  if 1305 ≤ c ∧ c < 1520 then toInt (cellsOf (wired 1305 r) 1305 c) else
  if 1544 ≤ c ∧ c < 1759 then toInt (cellsOf (wired 1544 r) 1544 c) else
  if 1774 ≤ c ∧ c < 1989 then toInt (cellsOf (wired 1774 r) 1774 c) else
  if 2001 ≤ c ∧ c < 2216 then toInt (cellsOf (wired 2001 r) 2001 c) else
  if 2443 ≤ c ∧ c < 2658 then toInt (cellsOf (wired 2443 r) 2443 c) else
  if 2672 ≤ c ∧ c < 2887 then toInt (cellsOf (wired 2672 r) 2672 c) else
  if 3001 ≤ c ∧ c < 3216 then toInt (cellsOf (wired 3001 r) 3001 c) else
  if 3216 ≤ c ∧ c < 3431 then toInt (cellsOf (wired 3216 r) 3216 c) else
  if 3459 ≤ c ∧ c < 3674 then toInt (cellsOf (wired 3459 r) 3459 c) else
  if 3733 ≤ c ∧ c < 3948 then toInt (cellsOf (wired 3733 r) 3733 c) else
  if 4158 ≤ c ∧ c < 4373 then toInt (cellsOf (wired 4158 r) 4158 c) else
  if 4393 ≤ c ∧ c < 4608 then toInt (cellsOf (wired 4393 r) 4393 c) else
  if 4609 ≤ c ∧ c < 4824 then toInt (cellsOf (wired 4609 r) 4609 c) else
  if 5551 ≤ c ∧ c < 5766 then toInt (cellsOf (wired 5551 r) 5551 c) else
  if 6215 ≤ c ∧ c < 6430 then toInt (cellsOf (wired 6215 r) 6215 c) else
  if 6430 ≤ c ∧ c < 6645 then toInt (cellsOf (wired 6430 r) 6430 c) else
  if 6645 ≤ c ∧ c < 6860 then toInt (cellsOf (wired 6645 r) 6645 c) else
  if 6891 ≤ c ∧ c < 7106 then toInt (cellsOf (wired 6891 r) 6891 c) else
  if 7118 ≤ c ∧ c < 7333 then toInt (cellsOf (wired 7118 r) 7118 c) else
  if 7348 ≤ c ∧ c < 7563 then toInt (cellsOf (wired 7348 r) 7348 c) else
  if 7575 ≤ c ∧ c < 7790 then toInt (cellsOf (wired 7575 r) 7575 c) else
  if 7790 ≤ c ∧ c < 8005 then toInt (cellsOf (wired 7790 r) 7790 c) else
  if 8061 ≤ c ∧ c < 8276 then toInt (cellsOf (wired 8061 r) 8061 c) else
  if 8276 ≤ c ∧ c < 8491 then toInt (cellsOf (wired 8276 r) 8276 c) else
  if 8503 ≤ c ∧ c < 8718 then toInt (cellsOf (wired 8503 r) 8503 c) else
  wit r c

/-- **IT CARRIES EVERY BLOCK.** One theorem per base; the separation above is what makes the
    branch for `off + d` be `off`'s own. -/
theorem carried_72 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 72 (wired 72) := by
  intro r d hd
  unfold frOfPerm
  rw [if_pos (by omega)]

theorem carried_287 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 287 (wired 287) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_pos (by omega)]

theorem carried_576 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 576 (wired 576) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_791 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 791 (wired 791) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_1078 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 1078 (wired 1078) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_1305 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 1305 (wired 1305) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_1544 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 1544 (wired 1544) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_1774 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 1774 (wired 1774) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_2001 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 2001 (wired 2001) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_2443 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 2443 (wired 2443) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_2672 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 2672 (wired 2672) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_3001 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 3001 (wired 3001) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_3216 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 3216 (wired 3216) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_3459 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 3459 (wired 3459) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_3733 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 3733 (wired 3733) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_4158 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 4158 (wired 4158) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_4393 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 4393 (wired 4393) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_4609 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 4609 (wired 4609) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_5551 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 5551 (wired 5551) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_6215 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 6215 (wired 6215) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_6430 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 6430 (wired 6430) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_6645 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 6645 (wired 6645) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_6891 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 6891 (wired 6891) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_7118 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 7118 (wired 7118) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_7348 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 7348 (wired 7348) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_7575 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 7575 (wired 7575) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_7790 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 7790 (wired 7790) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_8061 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 8061 (wired 8061) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_8276 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 8276 (wired 8276) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem carried_8503 (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    PermCarried (frOfPerm wired wit) 8503 (wired 8503) := by
  intro r d hd
  unfold frOfPerm
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

/-- the same fact over the base list, which is the shape `carried_bases` consumes. -/
theorem carried_all (wired : Nat → Nat → Specie.Poseidon2.St) (wit : Nat → Specie.Machines.ColBuilder.Row) :
    ∀ off ∈ permBases, PermCarried (frOfPerm wired wit) off (wired off) := by
  intro off hoff
  simp only [permBases, List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact carried_72 wired wit
  · exact carried_287 wired wit
  · exact carried_576 wired wit
  · exact carried_791 wired wit
  · exact carried_1078 wired wit
  · exact carried_1305 wired wit
  · exact carried_1544 wired wit
  · exact carried_1774 wired wit
  · exact carried_2001 wired wit
  · exact carried_2443 wired wit
  · exact carried_2672 wired wit
  · exact carried_3001 wired wit
  · exact carried_3216 wired wit
  · exact carried_3459 wired wit
  · exact carried_3733 wired wit
  · exact carried_4158 wired wit
  · exact carried_4393 wired wit
  · exact carried_4609 wired wit
  · exact carried_5551 wired wit
  · exact carried_6215 wired wit
  · exact carried_6430 wired wit
  · exact carried_6645 wired wit
  · exact carried_6891 wired wit
  · exact carried_7118 wired wit
  · exact carried_7348 wired wit
  · exact carried_7575 wired wit
  · exact carried_7790 wired wit
  · exact carried_8061 wired wit
  · exact carried_8276 wired wit
  · exact carried_8503 wired wit
/-- **THE CARRIED CELLS ARE CANONICAL**, with nothing assumed: 6450 cells over 30 blocks.
    `CanonCells.main` asks `0 ≤ cell < p` of every column, and `Specie.Machines.PermWiring.block_canonical`
    settles it for each carried block from the carrying alone. -/
theorem carrier_canonical (wired : Nat → Nat → Specie.Poseidon2.St)
    (wit : Nat → Specie.Machines.ColBuilder.Row) :
    ∀ off ∈ permBases, ∀ r d, d < 215 →
      0 ≤ frOfPerm wired wit r (off + d) ∧
      frOfPerm wired wit r (off + d) < 2130706433 := by
  intro off hoff r d hd
  exact block_canonical (carried_all wired wit off hoff) r d hd


end Specie.Machines.WitnessPerm
