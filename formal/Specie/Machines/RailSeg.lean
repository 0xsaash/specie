import Specie.Machines.RailReg

/-!
The rail induction, abstractly.
If segment `j`'s witness path is the Merkle path of some slot `i` of the live map `st j` (siblings,
bits, free INO lanes, and the two leaf latches), and the next live map is `st j` with that slot
rewritten to the new leaf, then on every segment's last fold row the old perm's output is the
root register (`Specie.Machines.StateRail.old_is_cr`, gates ogc240..251) and the new perm's output
is the next live map's root. The statement does not say which slot a segment uses: state ops use
the block's slot, every other segment a free one.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.RailSeg

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain Specie.Machines.LockAuth Specie.Machines.StateRail Specie.Machines.MerklePath Specie.Machines.Merkle
open Specie.Machines.FoldChain Specie.Machines.RailSem Specie.Machines.RailReg
open Specie.Machines.ColBuilder (col)
open Specie.Gen.PubOfBlock (lb)

theorem rail_induct (segs h n : Nat) (hh : 4 ≤ h) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (W72 W287 : Nat → St) (hP72 : PermCarried fr 72 W72) (hP287 : PermCarried fr 287 W287)
    (hW72 : ∀ r, W72 r = wired_72 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (hW287 : ∀ r, W287 r = wired_287 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (st : Nat → Nat → Word)
    (hpub : ∀ l, l < 12 → pub l = lb (merkle PZ (h - 2) (st 0)) l)
    (sl : Nat → Nat) (lv : Nat → Word)
    (hseg : ∀ j, j < segs → sl j < 2 ^ (h - 2)
      ∧ (∀ d, d < h - 2 → ∀ l, l < 12 → fr (j * h + 2 + d) (502 + l) = lb (sibsOf PZ (st j) (sl j) d) l)
      ∧ (∀ d, d < h - 2 → fr (j * h + 2 + d) 514 = bitsOf (sl j) d)
      ∧ (∀ d, d < h - 2 → ∀ l, l < 2 →
          fr (j * h + 2 + d) l = lb (orderL (bitsOf (sl j) d) (pathRoot PZ (st j (sl j)) (sibsOf PZ (st j) (sl j)) (bitsOf (sl j)) d)
            (sibsOf PZ (st j) (sl j) d)) l)
      ∧ (∀ l, l < 12 → col (48 + l) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb (st j (sl j)) l)
      ∧ (∀ l, l < 12 → col (60 + l) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb (lv j) l)
      ∧ st (j + 1) = fun k => if k = sl j then lv j else st j k) :
    ∀ j, j < segs →
      (∀ l, l < 12 →
        fr (j * h + (h - 1)) (263 + l) = col (515 + l) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + (h - 1))
        ∧ fr (j * h + (h - 1)) (478 + l) = lb (merkle PZ (h - 2) (st (j + 1))) l)
      ∧ (∀ d, d < h - 2 → ∀ l, l < 12 →
        col (48 + l) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d)
          = lb (pathRoot PZ (st j (sl j)) (sibsOf PZ (st j) (sl j)) (bitsOf (sl j)) d) l) := by
  have key : ∀ j, j < segs → ∀ l, l < 12 →
      fr (j * h + (h - 1)) (263 + l) = lb (merkle PZ (h - 2) (st j)) l
      ∧ fr (j * h + (h - 1)) (478 + l) = lb (merkle PZ (h - 2) (st (j + 1))) l := by
    intro j hj l hl
    obtain ⟨hi, hsib, hbit, hino, hb0, hb1, hnext⟩ := hseg j hj
    have e : j * h + 2 + (h - 3) = j * h + (h - 1) := by omega
    refine ⟨?_, ?_⟩
    · have := old_chain_root segs h n j fr pub hh hj W72 hP72 hW72 (st j) (sl j) hi hsib hbit hino hb0 l hl
      rwa [e] at this
    · have := new_chain_root segs h n j fr pub hh hj W287 hP287 hW287 (st j) (sl j) (lv j) hi hsib hbit hb1 l hl
      rw [e] at this
      rw [this, hnext]
  have reg := reg_chain segs h n hh fr pub (fun j => merkle PZ (h - 2) (st j)) hpub (fun j hj l hl => (key j hj l hl).2)
  intro j hj
  refine ⟨fun l hl => ?_, ?_⟩
  · refine ⟨?_, (key j hj l hl).2⟩
    rw [(key j hj l hl).1, reg j hj (h - 1) (by omega) l hl]
  · obtain ⟨hi, hsib, hbit, hino, hb0, hb1, hnext⟩ := hseg j hj
    exact old_latch_chain segs h n j fr pub hh hj W72 hP72 hW72 (st j) (sl j) hsib hbit hino hb0

end Specie.Machines.RailSeg
