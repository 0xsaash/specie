import Specie.Machines.PermFaithful
import Specie.Gen.GenPermConnect
import Specie.Machines.StateRail
import Specie.Machines.MsgLane
import Specie.Machines.DigFold
import Specie.Machines.V1Authorization
import Specie.Machines.OpDigest
import Specie.Machines.RprevRail
import Specie.Machines.BridgeOpFold
import Mathlib.Tactic

/-!
Derives the block AIR's Poseidon2 perm faithfulness from its compression-block equations.
`block_tx24::eval` emits one perm per compression. For each block this module states the
equations mod p with the input wiring `eval` gives, then derives the matching `*PermFaithful`
premise with `P` the concrete `Poseidon2.PZ`, via `PermFaithful.perm_block_faithful`.
The state-rail perms take the bit-ordered (node, sibling) pair already placed in the input
columns. That these equations are the AIR's own is checked by the executable twin
`prover/validity/tests/pq_w24_perm_model.rs` (modelled residuals must be a sub-multiset of the AIR's).
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.BlockPermLift

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Gen.GenPerm

/-- The old and new state-rail fold perms satisfy the production AIR's equations on every row. -/
structure RailPermBlocks (t : Trace) : Prop where
  old : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 72 (packW (ofWord (word t r 0)) (ofWord (word t r 12)))
  new : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 287 (packW (ofWord (word t r 24)) (ofWord (word t r 36)))

/-- The lock, digest, change-word and message-fold blocks satisfy their AIR equations on every row. -/
structure BlockPermBlocks (t : Trace) : Prop where
  lk : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 1774 (packW (ofWord (word t r 1762)) (ofWord (word t r 3431)))
  lk2 : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 2001 (packW (ofWord (word t r 1989)) (ofWord (word t r 5396)))
  dig : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 3001 (packW (ofWord (word t r 2977)) (ofWord (word t r 3431)))
  cwtag : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 5551 (packW (ofWord (Specie.Machines.LockAuth.lastOutW)) (ofWord (word t r 3446)))
  cw : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 3216 (packW (ofWord (word t r 5742)) (ofWord (word t r 12)))
  mfold : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 3733 (packW (ofWord (word t r 3721)) (ofWord (Specie.Machines.MsgLane.single (Specie.Machines.MsgLane.lowWord t r))))

/-- The word `[height, 0^11]` used as a salt perm input. -/
def heightW (t : Trace) : Word := fun i : Fin 12 => if i.val = 0 then t.pub_ 118 + t.pub_ 119 * 65536 else 0
/-- The word `[k, 0^11]` used as a salt perm input. -/
def indexW (k : Nat) : Word := fun i : Fin 12 => if i.val = 0 then (k : Int) else 0

-- Three perm blocks are not modelled: one nothing reads, one whose output no premise reads (the
-- fee is welded by the division gadget), and a 16-lane expansion that is not a 2-to-1 compression.
/-- The remaining compression blocks the composition reads, with the wirings `eval` gives. -/
structure BlockPermBlocks2 (t : Trace) : Prop where
  rprev : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 1078 (packW (ofWord (word t r 1054)) (ofWord (word t r 1066)))
  leaf : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 576 (packW (ofWord (Specie.Machines.OpDigest.opWord t r)) (ofWord (word t r 1018)))
  fold : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 791 (packW (ofWord (word t r 1006)) (ofWord (word t r 767)))
  bd : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 4393 (packW (ofWord (word t r 4381)) (ofWord (word t r 767)))
  owner : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 1305 (packW (ofWord (word t r 1293)) (ofWord (word t r 12)))
  msg : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 1544 (packW (ofWord (word t r 1532)) (ofWord (word t r 1520)))
  salt : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 4158 (packW (ofWord (heightW t)) (ofWord ZERO))
  relpair : ∀ r, r < t.T → Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 2443 (packW (ofWord (word t r 263)) (ofWord (word t r 2216)))
  salt1 : ∀ r, r < t.T →
    Specie.Gen.GenPermRaw.RawPermBlock (cellK t r) 4609 (packW (ofWord (heightW t)) (ofWord (indexW 1)))

/-- Derives the R_prev rail's perm faithfulness from the blocks' equations. -/
theorem rprev_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : BlockPermBlocks2 t) :
    Specie.Machines.RprevRail.RpPermFaithful t PZ := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.rprev r hr))

/-- Derives the op-digest perms' faithfulness from the blocks' equations. -/
theorem op_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : BlockPermBlocks2 t) :
    Specie.Machines.OpDigest.OpPermFaithful t PZ where
  leaf := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.leaf r hr))
  fold := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.fold r hr))

/-- Derives the bridge-op-digest fold perm's faithfulness from the blocks' equations. -/
theorem bd_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : BlockPermBlocks2 t) :
    Specie.Machines.BridgeOpFold.BdPermFaithful t PZ where
  fold := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.bd r hr))

/-- Derives the lock-fold perms' faithfulness from the blocks' equations. -/
theorem lock_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : BlockPermBlocks t) :
    Specie.Machines.LockAuth.PermFaithful t PZ where
  lk := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.lk r hr))
  lk2 := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.lk2 r hr))

/-- Derives the digest fold's perm faithfulness from the blocks' equations. -/
theorem dig_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : BlockPermBlocks t) :
    Specie.Machines.DigFold.DigPermFaithful t PZ := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.dig r hr))

/-- Derives both change-word perms (inner tag block, outer salt fold) from their blocks. -/
theorem cw_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : BlockPermBlocks t) :
    V1.CwPermFaithful t PZ where
  tag := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.cwtag r hr))
  outer := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.cw r hr))

/-- Derives the message fold's perm faithfulness from the blocks' equations. -/
theorem mfold_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : BlockPermBlocks t) :
    Specie.Machines.MsgLane.MFoldFaithful t PZ := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.mfold r hr))

/-- Derives the state rail's perm faithfulness from the blocks' equations. -/
theorem rail_perm_of_blocks {t : Trace} (C : Specie.Machines.LiftCore.CanonCells t) (B : RailPermBlocks t) :
    Specie.Machines.StateRail.RailPermFaithful t PZ where
  old := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.old r hr))
  new := fun r hr => by simpa using block_word C (Specie.Gen.GenPermConnect.raw_to_perm (B.new r hr))

end Specie.Machines.BlockPermLift
