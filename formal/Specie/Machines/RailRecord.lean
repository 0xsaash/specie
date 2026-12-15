import Specie.Machines.RailCells

/-!
The witness record that carries the state rail: `rest` with its fold-row sibling (`SIB`),
`INO[0..1]` and non-state `BIT` cells set to the free path, with each state op's own path laid
over it by `Specie.Machines.WitnessFold.withFold`.
Rows 0 and 1 of a segment (the commit rows) keep `rest`'s cells, so the matured-preimage lanes
are untouched. This is the single place the free-slot premise (`fs`, `hfs`) enters.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.RailRecord

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.LockAuth Specie.Machines.WitnessSel Specie.Machines.WitnessFold Specie.Machines.LiveSlots Specie.Machines.RailCells
open Specie.Gen.WitnessBool (SelData)

variable {Sig : Type} (H : Prim) (b : Body Sig) (st0 : State) (fs : Nat → Nat) (h : Nat)

/-- `rest` with the free path on every fold row. -/
noncomputable def railBase (rest : SelData) : SelData :=
  { rest with
    dSIB := fun r l => if 2 ≤ r % h then fsib H b st0 fs h r l else rest.dSIB r l
    dINO := fun r l => if 2 ≤ r % h then fino H b st0 fs h r l else rest.dINO r l
    pBIT := fun r => if 2 ≤ r % h then decide ((fs (r / h) / 2 ^ (r % h - 2)) % 2 = 1) else rest.pBIT r
    dRPSIB := fun r l => if 2 ≤ r % h then limb (Specie.Machines.MerklePath.sibsOf H.P st0 (fs (r / h)) (r % h - 2)) l else rest.dRPSIB r l }

/-- The record with the rail cells: the free path everywhere, the state ops' own paths over it. -/
noncomputable def railRest (rest : SelData) : SelData :=
  withFold H b st0 (segSpecsOf H b) h (railBase H b st0 fs h rest)

theorem railRest_dSIB (rest : SelData) (r l : Nat) (hr : 2 ≤ r % h) :
    (railRest H b st0 fs h rest).dSIB r l = sibOf H b st0 (segSpecsOf H b) h (fsib H b st0 fs h) r l := by
  unfold railRest withFold railBase sibOf
  simp only []
  split <;> simp [hr]

theorem railRest_dINO (rest : SelData) (r l : Nat) (hr : 2 ≤ r % h) :
    (railRest H b st0 fs h rest).dINO r l = inoFoldOf H b st0 (segSpecsOf H b) h (fino H b st0 fs h) r l := by
  unfold railRest withFold railBase inoFoldOf
  simp only []
  split <;> simp [hr]

/-- The commit rows keep `rest`'s INO cells. -/
theorem railRest_dINO_low (rest : SelData) (r l : Nat) (hr : r % h < 2) :
    (railRest H b st0 fs h rest).dINO r l = rest.dINO r l := by
  unfold railRest withFold railBase inoFoldOf foldAt
  have : ¬ (2 ≤ r % h) := by omega
  simp [this]

theorem railRest_pBIT (rest : SelData) : (railRest H b st0 fs h rest).pBIT = (railBase H b st0 fs h rest).pBIT := rfl

/-- A record whose SIB, INO and BIT cells match the rail record's satisfies `RailRec`. -/
theorem railRec_of_cells (rest s : SelData)
    (c1 : ∀ r l, s.dSIB r l = (railRest H b st0 fs h rest).dSIB r l)
    (c2 : ∀ r l, 2 ≤ r % h → s.dINO r l = (railRest H b st0 fs h rest).dINO r l)
    (c3 : ∀ r, hasBlockSlot (segSpecsOf H b) h r = false → s.pBIT r = (railRest H b st0 fs h rest).pBIT r) :
    RailRec H b st0 fs h s :=
  ⟨fun r l hr => by rw [c1, railRest_dSIB _ _ _ _ _ _ _ _ hr],
   fun r l hr => by rw [c2 r l hr, railRest_dINO _ _ _ _ _ _ _ _ hr],
   fun r hr hn => by rw [c3 r hn, railRest_pBIT]; simp [railBase, hr]⟩

/-- The entering-tree sibling cells are a state op's own, and the free slot's elsewhere. -/
theorem rpRec_of_cells (rest s : SelData)
    (c : ∀ r l, 2 ≤ r % h → s.dRPSIB r l = (railRest H b st0 fs h rest).dRPSIB r l) :
    RpRec H b st0 fs h s := by
  refine ⟨fun j d hd hj l => ?_⟩
  have e : j * h + 2 + d = j * h + (2 + d) := by omega
  have hdv : (j * h + 2 + d) / h = j := by rw [e]; exact Specie.Machines.SlotBits.seg_div h j (2 + d) (by omega)
  have hm : (j * h + 2 + d) % h = 2 + d := by rw [e]; exact Specie.Machines.SlotBits.seg_mod h j (2 + d) (by omega)
  rw [c _ _ (by rw [hm]; omega)]
  by_cases hex : ∃ a, (segSpecsOf H b)[j]? = some a ∧ IsStateOp a ∧ b.coinbase.length ≤ j
  · obtain ⟨a, ha, hst⟩ := hex
    rw [slotOf_state fs j a ha hst]
    unfold railRest withFold rpsibOf
    simp only [foldAt_state (h := h) (b := b) (H := H) j d (by omega) hd a ha hst, hdv, foldWords]
  · have hjc : j < b.coinbase.length := by
      rcases hj with hj | ⟨a, ha, hst, hge⟩
      · exact hj
      · exact absurd ⟨a, ha, hst, hge⟩ hex
    rw [slotOf_other fs j hex]
    unfold railRest withFold rpsibOf railBase
    simp only [foldAt_other (h := h) (b := b) (H := H) j d (by omega) hd hex, hdv, hm, show 2 + d - 2 = d by omega]
    simp [show 2 ≤ 2 + d by omega]

end Specie.Machines.RailRecord
