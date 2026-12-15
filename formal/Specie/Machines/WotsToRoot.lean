import Specie.Machines.WotsEndsFold
import Specie.Machines.AuthPathFold
import Mathlib.Tactic

/-!
Joins the XMSS and WOTS halves: the owner root is the tree fold of a reconstructed public key.

`Specie.Machines.SigState.paired_root_is_xmss_root` gives the verified root as the 16-level tree
fold from the `compress_pk` output on the group's last chain row, taking that column as given.
`Specie.Machines.WotsEndsFold.group_pk` supplies what is below it: that column is `compress_pk`
of the ordered fold of the group's 133 chain endpoints.
Row layout: a group occupies rows base..base+255, chains are locals 0..132, the auth path is
locals 133..148, `q = base + 148`, and the leaf column `base + 132` is the last chain row.
This composes two halves; it does not package the endpoint relations into one predicate.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.WotsToRoot

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.SigState

variable {t : Trace} {P : Word → Word → Word} {n : Nat}

/-- The verified XMSS root is the tree fold of compress_pk of the ordered fold of the 133 endpoints. -/
theorem root_is_xmss_of_ordered_pk
    (hs : ApSat t) (AL : AuthLayout t n) (BL : BatchLayout t n) (hM : MsdSat t)
    (F : ApPermFaithful t P) (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (Fe : Specie.Machines.WotsEndsFold.EndsFoldMod t) (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t)
    (i : Nat) (hi : i < (groupRows t t.T).length) {base : Nat}
    (hbase : (groupRows t t.T)[i] = base + 148)
    (G : Specie.Machines.WotsChecksum.GroupLayout t base) :
    rootAt t ((groupRows t t.T)[i])
      = xnode P (apKp t (base + 133))
          (PZ (Specie.Machines.WotsEndsFold.efold t base 132) (Specie.Machines.WotsPermLiftRaw.pkTweak t (base + 132)))
          (apSibs t (base + 133)) (apBits t (base + 133)) (apIdx t (base + 133)) 16 := by
  have h := (paired_root_is_xmss_root hs AL BL hM F i hi).1
  rw [hbase] at h ⊢
  rw [show base + 148 - 15 = base + 133 from by omega] at h
  rw [show base + 133 - 1 = base + 132 from by omega] at h
  rw [h, Specie.Machines.WotsEndsFold.group_pk Cc C Fe B G]

end Specie.Machines.WotsToRoot
