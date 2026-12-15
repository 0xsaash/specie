import Specie.Block.RailPremises

/-!
Rail gates as satisfaction facts on the constructed trace.
Proves that the state-rail constraints hold modulo the field prime: on a segment's last fold row
the old permutation's output equals the root register, and on a fold row the two witnessed INO
lanes equal (1 - bit) * latch + bit * sib. Also bundles the rail's inputs in one structure.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.RailGates

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.LockAuth Specie.Machines.WitnessSel Specie.Machines.WitnessFold Specie.Machines.LiveSlots Specie.Machines.RailCells
open Specie.Machines.ColBuilder (col)
open Specie.Gen.PubOfBlock (lb)

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : Specie.Gen.WitnessBool.SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- Lane l of the ordered pair is the bit-selected combination of the two words' lanes. -/
theorem lb_orderL (bit : Int) (x y : Word) (l : Nat) (hl : l < 12) :
    lb (Specie.Machines.StateRail.orderL bit x y) l = (1 - bit) * lb x l + bit * lb y l := by
  simp [lb, Specie.Machines.StateRail.orderL, hl]

/-- The old-is-root and INO-lane rail gates are satisfied on the constructed trace. -/
theorem rail_gates_sat (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest)
    (hW287 : ∀ r, wired 287 r = Specie.Machines.PermWired.wired_287 (fun r' c => col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired)
      (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (st0 : State) (fs : Nat → Nat) (RR : RailRec H b st0 fs h s)
    (hnd : (stateSlots (opSpecs H b)).Nodup)
    (hdel : ∀ a ∈ opSpecs H b, a.op = 0 → st0 a.slot = a.leaf)
    (hins : ∀ a ∈ opSpecs H b, (a.op = 1 ∨ a.op = 2 ∨ a.op = 4) → st0 a.slot = ZERO)
    (hfs : ∀ j, j < segs → liveBefore H b st0 j (fs j) = ZERO)
    (hslot : ∀ j, j < segs → slotOf H b fs j < 2 ^ (h - 2))
    (hpub : ∀ l, l < 12 → pub l = lb (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ (h - 2) (liveBefore H b st0 0)) l) :
    (let tr := Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub
     Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc240 ∧ Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc241 ∧ Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc242 ∧ Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc243 ∧ Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc244 ∧ Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc245 ∧ Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc246 ∧ Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc247 ∧ Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc248 ∧ Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc249 ∧ Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc250 ∧ Specie.Lift.SatModP tr Specie.Extracted.StateRail.ogc251)
    ∧ Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
        Specie.Extracted.StateRail.ogc192
    ∧ Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
        Specie.Extracted.StateRail.ogc203 := by
  have hh := F.hh
  have hon := rail_on_record F hW287 st0 fs RR hnd hdel hins hfs hslot hpub
  have sem := live_semantics H b st0 fs segs hnd hdel hins hfs
  have cs := cells_sib F st0 fs RR
  have cb := cells_bit F st0 fs RR
  have ci := cells_ino F st0 fs RR (fun j hj => (sem j hj).1) hfs
  have col01 : ∀ (fr : Nat → Specie.Machines.ColBuilder.Row) (i : Nat), i < 2 → col i fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub = fun r => fr r i := by
    intro fr i hi; funext r; interval_cases i <;> rfl
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c
      = col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun r c => rfl
  have fin3 : ∀ i : Nat, i < 12 → ∀ r, r < T →
      ((Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 3 *
        ((Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (263 + i) -
          (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (515 + i))) % 2130706433 = 0 := by
    intro i hi r hr
    rw [mc, mc]
    show (Specie.Machines.LayoutJoint.ppAll segs h n r 3 * _) % 2130706433 = 0
    rw [Specie.Machines.EnvOf.pp_3]
    by_cases hc : r < segs * h ∧ r % h = h - 1
    · obtain ⟨hlt, hm⟩ := hc
      have hr' : r = (r / h) * h + (h - 1) := by
        have := Nat.div_add_mod r h; rw [hm] at this; rw [Nat.mul_comm]; omega
      have hjs : r / h < segs := by
        by_contra hge
        have : segs * h ≤ (r / h) * h := Nat.mul_le_mul_right h (by omega)
        omega
      have e := (hon (r / h) hjs).1 i hi
      rw [hr']
      have : Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired (r / h * h + (h - 1)) (263 + i)
          = col (515 + i) (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r / h * h + (h - 1)) := e.1
      have h263 : col (263 + i) (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r / h * h + (h - 1))
          = Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired (r / h * h + (h - 1)) (263 + i) := by
        exact Specie.Machines.DigestMR.col_unb _ _ _ _ _ (Or.inl ⟨by omega, by omega⟩)
      rw [h263, this]; simp
    · simp [hc]
  have u514 : ∀ r, col 514 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired r 514 :=
    fun r => Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)
  have u502 : ∀ r, col 502 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired r 502 :=
    fun r => Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)
  have u503 : ∀ r, col 503 (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired r 503 :=
    fun r => Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)
  have fin2 : ∀ i : Nat, i < 2 → ∀ r, r < T →
      ((Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 2 *
        ((Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r i -
          ((1 - (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 514) * (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (48 + i) + (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 514 * (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (502 + i)))) % 2130706433 = 0 := by
    intro i hi r hr
    simp only [mc]
    rw [congrFun (col01 _ i hi) r, u514 r]
    show (Specie.Machines.LayoutJoint.ppAll segs h n r 2 * _) % 2130706433 = 0
    rw [Specie.Machines.EnvOf.pp_2]
    by_cases hc : r < segs * h ∧ 2 ≤ r % h
    · obtain ⟨hlt, hm⟩ := hc
      have hr' : r = (r / h) * h + 2 + (r % h - 2) := by
        have := Nat.div_add_mod r h; rw [Nat.mul_comm] at this; omega
      have hjs : r / h < segs := by
        by_contra hge
        have : segs * h ≤ (r / h) * h := Nat.mul_le_mul_right h (by omega)
        omega
      have hd : r % h - 2 < h - 2 := by have := Nat.mod_lt r (show 0 < h by omega); omega
      obtain ⟨j, d, hjs', hd', rfl⟩ : ∃ j d, j < segs ∧ d < h - 2 ∧ r = j * h + 2 + d := ⟨r / h, r % h - 2, hjs, hd, hr'⟩
      have hi12 : i < 12 := by omega
      have e1 := (hon j hjs').2 d hd' i hi12
      have e2 := ci j hjs' d hd' i hi
      have e3 := cb j hjs' d hd'
      have e4 : Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired (j * h + 2 + d) (502 + i)
          = lb (Specie.Machines.MerklePath.sibsOf Specie.Poseidon2.PZ (liveBefore H b st0 j) (slotOf H b fs j) d) i := cs j hjs' d hd' i hi12
      have u5 : col (502 + i) (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d)
          = Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired (j * h + 2 + d) (502 + i) := by
        interval_cases i
        · exact u502 _
        · exact u503 _
      rw [u5, e1, e2, e3, e4, lb_orderL _ _ _ i hi12]
      simp only [if_true, hjs', hlt]
      ring_nf <;> simp
    · simp [hc]
  have fin2s : ∀ i : Nat, i < 2 → ∀ r, r < T →
      ((Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 2 *
        ((Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r i -
          ((1 - (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 514) * (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (48 + i) + (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 514 * (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (502 + i)))) % 2130706433 = 0 := fin2
  refine ⟨?_, fun r hr => fin2 0 (by omega) r hr, fun r hr => fin2 1 (by omega) r hr⟩
  dsimp only
  exact ⟨fun r hr => fin3 0 (by omega) r hr, fun r hr => fin3 1 (by omega) r hr, fun r hr => fin3 2 (by omega) r hr, fun r hr => fin3 3 (by omega) r hr, fun r hr => fin3 4 (by omega) r hr, fun r hr => fin3 5 (by omega) r hr, fun r hr => fin3 6 (by omega) r hr, fun r hr => fin3 7 (by omega) r hr, fun r hr => fin3 8 (by omega) r hr, fun r hr => fin3 9 (by omega) r hr, fun r hr => fin3 10 (by omega) r hr, fun r hr => fin3 11 (by omega) r hr⟩

/-- Bundle of the wiring, slot, free-slot and parent-root premises of the state rail. -/
structure RailIn (H : Prim) {Sig : Type} (b : Body Sig) (segs h n : Nat) (s : Specie.Gen.WitnessBool.SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row) (st0 : State) (fs : Nat → Nat) : Prop where
  hW287 : ∀ r, wired 287 r = Specie.Machines.PermWired.wired_287 (fun r' c => col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired)
    (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
  RR : RailRec H b st0 fs h s
  hnd : (stateSlots (opSpecs H b)).Nodup
  hdel : ∀ a ∈ opSpecs H b, a.op = 0 → st0 a.slot = a.leaf
  hins : ∀ a ∈ opSpecs H b, (a.op = 1 ∨ a.op = 2 ∨ a.op = 4) → st0 a.slot = ZERO
  hfs : ∀ j, j < segs → liveBefore H b st0 j (fs j) = ZERO
  hslot : ∀ j, j < segs → slotOf H b fs j < 2 ^ (h - 2)
  hpub : ∀ l, l < 12 → pub l = lb (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ (h - 2) (liveBefore H b st0 0)) l
  hW1078 : ∀ r, wired 1078 r = Specie.Machines.PermWired.wired_1078 (fun r' c => col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired)
    (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
  RP : RpRec H b st0 fs h s

end Specie.Block.RailGates
