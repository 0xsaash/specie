import Specie.Block.CompactAuthSeam
import Specie.Machines.BlockPermLift
import Specie.Machines.ExpandLiftRaw

/-!
Compact block AIR: lifting the compact permutation windows to the ledger's integer trace.
Proves that a satisfying compact matrix supplies every permutation the ledger trace relies on
(state rails, lock, digest, change-word and message permutations, and the operation-leaf
commitment on releases, including both gross-amount limbs of a release), and that the two
public digests bind the owners and transaction messages of the same ordered active deletion
rows before the last row.
-/

namespace Specie.Block.CompactLedger
set_option maxHeartbeats 2400000
open Specie.Poseidon2 Specie.Machines.PermFaithful Specie.Machines.LockAuth
open Specie.Gen.GenPermRaw Specie.Machines.BlockPermLift Specie.Machines.ExpandLiftRaw
open CompactSoundness (Matrix WideSat)
open Specie.Trace (Trace)

abbrev WidePermutations (wide fixed : Matrix T) (pi : Nat → K) :=
  ∀ n s, RawPermBlock (wide n) (CompactWide.position s) (CompactWide.input (wide n) (fixed n) pi s)

private theorem at_site {wide fixed : Matrix T} (g : WidePermutations wide fixed pi) (s : CompactWide.Site) (n : Fin T) {x : St}
    (hi : EqOn24 (CompactWide.input (wide n) (fixed n) pi s) x) :
    RawPermBlock (cellK (trace wide fixed pi) n.val) (CompactWide.position s) x := by
  rw [cells]
  exact PermRawComplete.perm_to_raw
    (CompactChangeWord.withInput (Specie.Gen.GenPermConnect.raw_to_perm (g n s)) hi)

-- Identifies the actual 24 operands at a named site: scalar and word positions reduce
-- definitionally, and casts distribute over integer word sums.
local macro "wired_perm" g:term:max site:term : tactic => `(tactic|
  (intro r hr
   simp only [trace] at hr
   apply at_site $g $site (⟨r, hr⟩ : Fin _)
   intro j hj
   interval_cases j <;> simp (config := { decide := true }) [CompactWide.input,
     CompactConsumers.wideOperand, CompactLane3Operands.operand, CompactLane4.operand,
     CompactLane4.wideReads, CompactLane5.operand, CompactLane6.operand, CompactLane6.wideReads,
     CompactDedicated.placement, packW, ofWord, word, trace, extend, hr,
     domDigestW, DOM_DIGEST, lastOutW, Specie.Machines.MsgLane.lowWord,
     Specie.Machines.MsgLane.single, heightW, indexW, ZERO, Specie.Machines.OpDigest.opWord, Specie.Machines.OpDigest.opType] <;> first
       | rfl
       | (ring_nf <;> rfl)
       | (norm_num [CompactLane3Witness.wideColumn, CompactLane3Witness.wideBases, List.foldl] <;> ring)))

local macro "wired_site" g:ident site:term : tactic => `(tactic| wired_perm (WideSat.permutations $g) $site)

theorem rails (g : WideSat wide fixed pi) : RailPermBlocks (trace wide fixed pi) where
  old := by wired_site g (.dedicated .oldNode)
  new := by wired_site g (.dedicated .newNode)

theorem expansion (g : WideSat wide fixed pi) : ExpandPermBlock (trace wide fixed pi) where
  mexp := by wired_site g (.shared (.lane3 .expand))

theorem hashBlocks (g : WideSat wide fixed pi) : BlockPermBlocks (trace wide fixed pi) where
  lk := by wired_site g (.shared (.lane3 .extra))
  lk2 := by wired_site g (.shared (.lane6 .key))
  dig := by wired_site g (.shared (.lane5 .digest))
  cwtag := by wired_site g (.shared (.lane6 .tag))
  cw := by wired_site g (.shared .change)
  mfold := by wired_site g (.shared (.lane4 .wordFold))

theorem operation_leaf (g : WideSat wide fixed pi) :
    let t := trace wide fixed pi
    ∀ r, r < t.T → RawPermBlock (cellK t r) 576 (packW (ofWord (Specie.Machines.OpDigest.opWord t r)) (ofWord (word t r 1018))) := by
  dsimp only
  wired_site g (.shared (.lane3 .leaf))

private theorem owner_block (g : WidePermutations wide fixed pi) :
    ∀ r, r < (trace wide fixed pi).T → RawPermBlock (cellK (trace wide fixed pi) r) 1305
      (packW (ofWord (word (trace wide fixed pi) r 1293)) (ofWord (word (trace wide fixed pi) r 12))) := by
  wired_perm g (.shared (.lane3 .owner))

private theorem message_block (g : WidePermutations wide fixed pi) :
    ∀ r, r < (trace wide fixed pi).T → RawPermBlock (cellK (trace wide fixed pi) r) 1544
      (packW (ofWord (word (trace wide fixed pi) r 1532)) (ofWord (word (trace wide fixed pi) r 1520))) := by
  wired_perm g (.shared (.lane4 .message))

/-- The block's owner and message permutations hold on every row, releases included. -/
theorem deletePermutations_of_windows (g : WidePermutations wide fixed pi) :
    Specie.Machines.SigState.BlkPermFaithful (trace wide fixed pi) PZ where
  owner r hr := block_word (canonical ..) (Specie.Gen.GenPermConnect.raw_to_perm (owner_block g r hr))
  msg r hr := block_word (canonical ..) (Specie.Gen.GenPermConnect.raw_to_perm (message_block g r hr))

theorem deletePermutations (g : WideSat wide fixed pi) :
    Specie.Machines.SigState.BlkPermFaithful (trace wide fixed pi) PZ :=
  deletePermutations_of_windows g.permutations

/-- The compact windows supply the ledger bundle on all rows, including both release gross limbs. -/
theorem hashBlocks2 {wide fixed : Matrix T} (g : WideSat wide fixed pi) :
    BlockPermBlocks2 (trace wide fixed pi) where
  rprev := by wired_site g (.dedicated .previousRoot)
  leaf := operation_leaf g
  fold := by wired_site g (.shared (.lane4 .digest))
  bd := by wired_site g (.shared (.lane5 .bridge))
  owner := owner_block g.permutations
  msg := message_block g.permutations
  salt := by wired_site g (.shared (.lane3 .salt0))
  relpair := by wired_site g (.shared (.lane6 .release))
  salt1 := by wired_site g (.shared (.lane3 .salt1))

/-- A satisfying compact matrix supplies every ledger permutation, release leaf commitment included. -/
theorem ledger_hashes_of_compact (h : CompactSoundness.CompactSat compact fixed pi) :
    let t := trace (CompactWide.matrix compact fixed pi) fixed pi
    Specie.Machines.StateRail.RailPermFaithful t PZ ∧
    Specie.Machines.LockAuth.PermFaithful t PZ ∧ Specie.Machines.DigFold.DigPermFaithful t PZ ∧
    Specie.V1.CwPermFaithful t PZ ∧ Specie.Machines.MsgLane.MFoldFaithful t PZ ∧
    Specie.Machines.MsgLane.ExpandFaithful t EZ ∧
    (∀ r, r < t.T → word t r 767 = PZ (Specie.Machines.OpDigest.opWord t r) (word t r 1018)) := by
  let wide := CompactWide.matrix compact fixed pi
  have g := CompactSoundness.wide_of_compact h
  have C := canonical wide fixed pi
  have B := hashBlocks g
  exact ⟨rail_perm_of_blocks C (rails g), lock_perm_of_blocks C B, dig_perm_of_blocks C B,
    cw_perm_of_blocks C B, mfold_perm_of_blocks C B, expand_of_blocks C (expansion g),
    fun r hr => block_word C (Specie.Gen.GenPermConnect.raw_to_perm (operation_leaf g r hr))⟩

open Specie.Machines.SigState in
/-- The two public digests bind owners and messages of the ordered active deletion rows. -/
theorem delete_digests_of_block {wide fixed : Matrix T} {pi : Nat → K}
    (perm : WidePermutations wide fixed pi)
    (block : ∀ r (j : Fin 2638), CompactSoundness.nodeValue (CompactSoundness.rowInputs true wide fixed pi r)
      (CompactRetainedProgram.root j.val) = 0) (hT : 0 < T) :
    let t := trace wide fixed pi
    let rows := delRows t (T - 1)
    (fun i : Fin 12 => t.pub_ (54 + i)) = (rows.map (ownerAt t)).foldl PZ ZERO ∧
    (fun i : Fin 12 => t.pub_ (78 + i)) = (rows.map (fun r => word t r 3948)).foldl PZ ZERO := by
  intro t rows
  have hs := CompactAuthSeam.blkSat_of_block block
  have p := deletePermutations_of_windows perm
  have messages : rows.map (msgAt t) = rows.map (fun r => word t r 3948) := by
    apply List.map_congr_left
    intro r hr
    obtain ⟨before, active⟩ := delRows_elem (t := t) (T - 1) r hr
    exact delete_msg_is_txmsg hs r (Nat.lt_of_lt_of_le before (Nat.sub_le T 1)) active
  exact ⟨owner_digest_is_owner_set p hs hT, (msg_digest_is_msg_set p hs hT).trans
    (congrArg (fun words => words.foldl PZ ZERO) messages)⟩

open Specie.Machines.SigState in
/-- The same digest binding, stated for a satisfying compact matrix. -/
theorem delete_digests_of_compact {compact fixed : Matrix T} {pi : Nat → K}
    (h : CompactSoundness.CompactSat compact fixed pi) (hT : 0 < T) :
    let t := trace (CompactWide.matrix compact fixed pi) fixed pi
    let rows := delRows t (T - 1)
    (fun i : Fin 12 => t.pub_ (54 + i)) = (rows.map (ownerAt t)).foldl PZ ZERO ∧
    (fun i : Fin 12 => t.pub_ (78 + i)) = (rows.map (fun r => word t r 3948)).foldl PZ ZERO := by
  have wide := CompactSoundness.wide_of_compact h
  apply delete_digests_of_block wide.permutations _ hT
  intro r j
  have bound : j.val < CompactRetainedProgram.air.roots.size := by change j.val < 5278; omega
  exact CompactSoundness.asserted_eq_zero (wide.retained r) bound rfl (CompactSignatureSupport.root_bound _ bound)

end Specie.Block.CompactLedger
