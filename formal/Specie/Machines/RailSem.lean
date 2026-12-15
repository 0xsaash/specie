import Specie.Machines.FoldChain
import Specie.Machines.MerklePath

/-!
The semantic end of the fold chains.
On a segment whose path is the real Merkle path of slot `i` in the map `st`, the old chain
(perm 72) ends at the root of `st`, and the new chain (perm 287), started from the new leaf `v`,
ends at the root of `st` with slot `i` rewritten (`Specie.Machines.MerklePath.path_opens_both`).
The last fold row's output cells are those roots.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.RailSem

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain Specie.Machines.LockAuth Specie.Machines.StateRail Specie.Machines.MerklePath Specie.Machines.Merkle Specie.Machines.FoldChain
open Specie.Machines.ColBuilder (col)
open Specie.Gen.PubOfBlock (lb)

/-- `pathRoot PZ` steps by the perm. -/
theorem pathRoot_succ_PZ (leaf : Word) (sibs : Nat → Word) (bits : Nat → Int) (d : Nat) :
    pathRoot PZ leaf sibs bits (d + 1)
      = PZ (orderL (bits d) (pathRoot PZ leaf sibs bits d) (sibs d)) (orderR (bits d) (pathRoot PZ leaf sibs bits d) (sibs d)) := rfl

/-- The old perm's output on the segment's last fold row is the root of `st`. -/
theorem old_chain_root (segs h n j : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hjs : j < segs)
    (W : Nat → St) (hP : PermCarried fr 72 W)
    (hW : ∀ r, W r = wired_72 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (st : Nat → Word) (i : Nat) (hi : i < 2 ^ (h - 2))
    (hsib : ∀ d, d < h - 2 → ∀ l, l < 12 → fr (j * h + 2 + d) (502 + l) = lb (sibsOf PZ st i d) l)
    (hbit : ∀ d, d < h - 2 → fr (j * h + 2 + d) 514 = bitsOf i d)
    (hino : ∀ d, d < h - 2 → ∀ l, l < 2 →
      fr (j * h + 2 + d) l = lb (orderL (bitsOf i d) (pathRoot PZ (st i) (sibsOf PZ st i) (bitsOf i) d) (sibsOf PZ st i d)) l)
    (hbase : ∀ l, l < 12 → col (48 + l) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb (st i) l) :
    ∀ l, l < 12 → fr (j * h + 2 + (h - 3)) (263 + l) = lb (merkle PZ (h - 2) st) l := by
  intro l hl
  have := (fold_chain segs h n j fr pub hh hjs W hP hW (pathRoot PZ (st i) (sibsOf PZ st i) (bitsOf i)) (sibsOf PZ st i) (bitsOf i)
    (fun d => pathRoot_succ_PZ _ _ _ d) hsib hbit hino (fun l hl => by simpa [pathRoot] using hbase l hl) (h - 3) (by omega)).2 l hl
  rw [this, show h - 3 + 1 = h - 2 by omega, (path_opens_both PZ st (h - 2) i (st i) hi).1]

/-- At fold row `d` the old latch `c48..c59` holds the node `d` levels up from the old leaf. -/
theorem old_latch_chain (segs h n j : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hjs : j < segs)
    (W : Nat → St) (hP : PermCarried fr 72 W)
    (hW : ∀ r, W r = wired_72 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (st : Nat → Word) (i : Nat)
    (hsib : ∀ d, d < h - 2 → ∀ l, l < 12 → fr (j * h + 2 + d) (502 + l) = lb (sibsOf PZ st i d) l)
    (hbit : ∀ d, d < h - 2 → fr (j * h + 2 + d) 514 = bitsOf i d)
    (hino : ∀ d, d < h - 2 → ∀ l, l < 2 →
      fr (j * h + 2 + d) l = lb (orderL (bitsOf i d) (pathRoot PZ (st i) (sibsOf PZ st i) (bitsOf i) d) (sibsOf PZ st i d)) l)
    (hbase : ∀ l, l < 12 → col (48 + l) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb (st i) l) :
    ∀ d, d < h - 2 → ∀ l, l < 12 →
      col (48 + l) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d) = lb (pathRoot PZ (st i) (sibsOf PZ st i) (bitsOf i) d) l := by
  intro d hd l hl
  exact (fold_chain segs h n j fr pub hh hjs W hP hW (pathRoot PZ (st i) (sibsOf PZ st i) (bitsOf i)) (sibsOf PZ st i) (bitsOf i)
    (fun d => pathRoot_succ_PZ _ _ _ d) hsib hbit hino (fun l hl => by simpa [pathRoot] using hbase l hl) d hd).1 l hl

/-- The new perm's output on the last fold row is the root of `st` with slot `i` set to `v`. -/
theorem new_chain_root (segs h n j : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hjs : j < segs)
    (W : Nat → St) (hP : PermCarried fr 287 W)
    (hW : ∀ r, W r = wired_287 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (st : Nat → Word) (i : Nat) (v : Word) (hi : i < 2 ^ (h - 2))
    (hsib : ∀ d, d < h - 2 → ∀ l, l < 12 → fr (j * h + 2 + d) (502 + l) = lb (sibsOf PZ st i d) l)
    (hbit : ∀ d, d < h - 2 → fr (j * h + 2 + d) 514 = bitsOf i d)
    (hbase : ∀ l, l < 12 → col (60 + l) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb v l) :
    ∀ l, l < 12 → fr (j * h + 2 + (h - 3)) (478 + l) = lb (merkle PZ (h - 2) (fun k => if k = i then v else st k)) l := by
  intro l hl
  have := (nfold_chain segs h n j fr pub hh hjs W hP hW (pathRoot PZ v (sibsOf PZ st i) (bitsOf i)) (sibsOf PZ st i) (bitsOf i)
    (fun d => pathRoot_succ_PZ _ _ _ d) hsib hbit (fun l hl => by simpa [pathRoot] using hbase l hl) (h - 3) (by omega)).2 l hl
  rw [this, show h - 3 + 1 = h - 2 by omega, (path_opens_both PZ st (h - 2) i v hi).2]

end Specie.Machines.RailSem
