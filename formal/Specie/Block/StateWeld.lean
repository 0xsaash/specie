import Specie.Machines.RailCells
import Specie.Block.TxSumsWeld

/-!
Root welds of the `StateRail` component (`Specie.Extracted.StateRail.ogc252 .. ogc275`).
The root register holds the public old root on the first row, where it is loaded from the public
cell. On the last real row the new perm's output is the public new root, given that the header's
root is the Merkle root of the state the ops produce.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.StateWeld

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.LockAuth Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.DerivRest.Structural Specie.Machines.WitnessFold Specie.Machines.LiveSlots Specie.Machines.RailCells Specie.Machines.DigestSpend
open Specie.Gen.PubOfBlock (lb)

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem old_root (l : Nat) (hl : l < 12) (r : Nat) (hr : Specie.Machines.LayoutJoint.ppAll segs h n r 7 = 1) :
    Specie.Machines.ColBuilder.col (515 + l) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub l := by
  rw [Specie.Machines.EnvOf.pp_7] at hr
  have hr0 : r = 0 := by by_contra hc; simp [hc] at hr
  subst hr0
  interval_cases l <;> rfl

theorem new_root (F : RecFacts H b T segs h n s wired pub rest) (hseg2 : 2 ≤ segs)
    (hW287 : ∀ r, wired 287 r = Specie.Machines.PermWired.wired_287 (fun r' c => Specie.Machines.ColBuilder.col c (frOf (witOf s) wired)
      (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (st0 : State) (fs : Nat → Nat) (RR : RailRec H b st0 fs h s)
    (hnd : (stateSlots (opSpecs H b)).Nodup)
    (hdel : ∀ a ∈ opSpecs H b, a.op = 0 → st0 a.slot = a.leaf)
    (hins : ∀ a ∈ opSpecs H b, (a.op = 1 ∨ a.op = 2 ∨ a.op = 4) → st0 a.slot = ZERO)
    (hfs : ∀ j, j < segs → liveBefore H b st0 j (fs j) = ZERO)
    (hslot : ∀ j, j < segs → slotOf H b fs j < 2 ^ (h - 2))
    (hpub : ∀ l, l < 12 → pub l = lb (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ (h - 2) (liveBefore H b st0 0)) l)
    (hfin : ∀ l, l < 12 → pub (12 + l) = lb (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ (h - 2) (liveBefore H b st0 segs)) l)
    (l : Nat) (hl : l < 12) (r : Nat) (hr : Specie.Machines.LayoutJoint.ppAll segs h n r 8 = 1) :
    Specie.Machines.ColBuilder.col (478 + l) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub (12 + l) := by
  have hh := F.hh
  rw [Specie.Block.TxSumsWeld.last_row (by omega) (by omega) r hr]
  have hrg := (Specie.Machines.RailCells.rail_on_record F hW287 st0 fs RR hnd hdel hins hfs hslot hpub (segs - 1) (by omega)).1 l hl
  rw [show segs - 1 + 1 = segs by omega] at hrg
  rw [col_unb _ _ _ _ (478 + l) (by omega) (by interval_cases l <;> decide +kernel), hrg.2, hfin l hl]

end Specie.Block.StateWeld
