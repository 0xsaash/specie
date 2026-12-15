import Specie.Block.RpChain
import Specie.Block.RailGates
import Specie.Machines.GateLedger
import Specie.Machines.RailInst
import Specie.Machines.RailLeafSeg

/-!
The entering-tree rail (R_PREV) on the constructed trace.
On the last fold row of a segment whose op flags (delete, insert, matured) are set, the third
rail's perm output is the parent root. The rail folds the same slot path through the entering
state: a delete's seed is its coin, and an insert, matured or coinbase segment's seed is empty
(a coinbase segment's free slot is empty because no state op precedes it). Segments with no
flag set are unconstrained.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.RpRail

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.LockAuth Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Machines.LiveSlots Specie.Machines.RailCells
open Specie.Machines.RailLeafSeg Specie.Machines.MerklePath Specie.Machines.Merkle Specie.Machines.StateRail Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Block.RpChain
open Specie.Machines.ColBuilder (col)
open Specie.Gen.PubOfBlock (lb)

/-- The rail's latch after row 1 is the delete flag times the active flag times the seed. -/
theorem base_rp (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r l : Nat) (hl : l < 12)
    (p1 : pp r 1 = 1) (p2 : pp r 2 = 0) (p3 : pp r 3 = 0) :
    col (1030 + l) fr pp pub (r + 1) = fr r 2954 * fr r 2953 * fr r (263 + l) := by
  interval_cases l <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1030, Specie.Machines.ColBuilder.c1031, Specie.Machines.ColBuilder.c1032, Specie.Machines.ColBuilder.c1033, Specie.Machines.ColBuilder.c1034, Specie.Machines.ColBuilder.c1035, Specie.Machines.ColBuilder.c1036, Specie.Machines.ColBuilder.c1037, Specie.Machines.ColBuilder.c1038, Specie.Machines.ColBuilder.c1039, Specie.Machines.ColBuilder.c1040, Specie.Machines.ColBuilder.c1041, Specie.Machines.ColBuilder.c2957, p1, p2, p3]

/-- The last fold row's perm output is the Merkle root of st when the seed is st i. -/
theorem rp_chain_root (segs h n j : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hjs : j < segs)
    (W : Nat → St) (hP : PermCarried fr 1078 W)
    (hW : ∀ r, W r = wired_1078 (fun r' c => col c fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (st : Nat → Word) (i : Nat) (v : Word) (hi : i < 2 ^ (h - 2))
    (hsib : ∀ d, d < h - 2 → ∀ l, l < 12 → fr (j * h + 2 + d) (1042 + l) = lb (sibsOf PZ st i d) l)
    (hbit : ∀ d, d < h - 2 → fr (j * h + 2 + d) 514 = bitsOf i d)
    (hbase : ∀ l, l < 12 → col (1030 + l) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb v l)
    (hv : v = st i) :
    ∀ l, l < 12 → fr (j * h + (h - 1)) (1269 + l) = lb (merkle PZ (h - 2) st) l := by
  intro l hl
  have := (rpfold_chain segs h n j fr pub hh hjs W hP hW (pathRoot PZ v (sibsOf PZ st i) (bitsOf i)) (sibsOf PZ st i) (bitsOf i)
    (fun d => Specie.Machines.RailSem.pathRoot_succ_PZ _ _ _ d) hsib hbit (fun l hl => by simpa [pathRoot] using hbase l hl) (h - 3) (by omega)).2 l hl
  rw [show j * h + 2 + (h - 3) = j * h + (h - 1) by omega] at this
  rw [this, show h - 3 + 1 = h - 2 by omega, hv]
  exact congrArg (fun w => lb w l) (path_opens_both PZ st (h - 2) i (st i) hi).1

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The rail's seed is the old leaf: the spec's leaf for a delete, empty otherwise. -/
theorem rp_leaf (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs) :
    ∀ l, l < 12 → col (1030 + l) (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2) = lb (Specie.Machines.RailInst.leafOld H b j) l := by
  intro l hl
  have hh := F.hh
  obtain ⟨p0, p1, p2, p3⟩ := Specie.Machines.RailLeaf.row1_pp segs h n j (by omega) hjs
  rw [base_rp _ _ pub _ l hl p1 p2 p3]
  obtain ⟨hD, -, -, -, -, -, hA⟩ := F.hp
  cases ha : (segSpecsOf H b)[j]? with
  | none =>
    have hot : otOf (segSpecsOf H b) h (j * h + 1) = none := by
      simp [otOf, Specie.Machines.SlotBits.seg_div h j 1 (by omega), ha]
    have fACT : frOf (witOf s) wired (j * h + 1) 2953 = 0 := by
      rw [Specie.Machines.WitnessOf.at_2953]; show (if s.pISACT (j * h + 1) then (1 : Int) else 0) = _; rw [hA]; simp [hot]
    simp [Specie.Machines.RailInst.leafOld, ha, fACT, Specie.Machines.RailLeafSeg.lb_zero]
  | some a =>
    obtain ⟨hop5, -⟩ := spec_facts (H := H) (b := b) a (List.mem_of_getElem? ha)
    have hot : otOf (segSpecsOf H b) h (j * h + 1) = some a.op := by
      simp [otOf, Specie.Machines.SlotBits.seg_div h j 1 (by omega), ha]
    have fDEL : frOf (witOf s) wired (j * h + 1) 2954 = if a.op = 0 then 1 else 0 := by
      rw [Specie.Machines.WitnessOf.at_2954]; show (if s.pDEL (j * h + 1) then (1 : Int) else 0) = _; rw [hD]; simp [hot]
    have fACT : frOf (witOf s) wired (j * h + 1) 2953 = 1 := by
      rw [Specie.Machines.WitnessOf.at_2953]; show (if s.pISACT (j * h + 1) then (1 : Int) else 0) = _; rw [hA]; simp [hot]; omega
    rw [fDEL, fACT]
    by_cases h0 : a.op = 0
    · have hc : b.coinbase.length ≤ j := by
        by_contra hc; have := seg_cb_op H b j a ha (by omega); omega
      rw [row1_out_leaf F j hjs hc a ha (Or.inl h0) l hl]
      simp [Specie.Machines.RailInst.leafOld, ha, h0]
    · simp [Specie.Machines.RailInst.leafOld, ha, h0, Specie.Machines.RailLeafSeg.lb_zero]

theorem frOf_rpsib (w : Specie.Machines.WitnessInput.Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r l : Nat) (hl : l < 12) :
    Specie.Machines.WitnessOf.frOf w wired r (1042 + l) = w.RPSIB r l := by
  interval_cases l <;> rfl

theorem col_unb_flags (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 2954 fr pp pub r = fr r 2954 ∧ col 2955 fr pp pub r = fr r 2955 ∧ col 2969 fr pp pub r = fr r 2969 := by
  refine ⟨?_, ?_, ?_⟩ <;> exact Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)

theorem col_unb1269 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) :
    col (1269 + i) fr pp pub r = fr r (1269 + i) := by
  interval_cases i <;> exact Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)

theorem live_zero_st (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) : Specie.Machines.WitnessFold.liveBefore H b st0 0 = st0 := by
  simp [Specie.Machines.WitnessFold.liveBefore]

/-- The twelve op_structure gates hold on the constructed trace. -/
theorem op_structure_sat (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest) {st0 : State} {fs : Nat → Nat}
    (RI : Specie.Block.RailGates.RailIn H b segs h n s wired pub st0 fs) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Machines.GateLedger.residual_op_structure := by
  have hh := F.hh
  have hh4 : 4 ≤ h := by omega
  obtain ⟨hD, hI, hM, -, -, -, hA⟩ := F.hp
  have sem := live_semantics H b st0 fs segs RI.hnd RI.hdel RI.hins RI.hfs
  have cb := cells_bit F st0 fs RI.RR
  have key : ∀ i, i < 12 → ∀ r, r < T →
      ((Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 3 * (((Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 2954 + (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 2955) + (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 2969) * ((Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (1269 + i) - pub i)) % 2130706433 = 0 := by
    intro i hi r hr
    have mc : ∀ c, (Specie.Machines.ConstructProbe.traceOfFree T (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r c = col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := fun c => rfl
    simp only [mc]
    obtain ⟨u54, u55, u69⟩ := col_unb_flags (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
    rw [u54, u55, u69, col_unb1269 _ _ _ _ _ hi]
    show (Specie.Machines.LayoutJoint.ppAll segs h n r 3 * _ * _) % 2130706433 = 0
    rw [Specie.Machines.EnvOf.pp_3]
    by_cases hc : r < segs * h ∧ r % h = h - 1
    · obtain ⟨hlt, hm⟩ := hc
      have hr' : r = (r / h) * h + (h - 1) := by
        have := Nat.div_add_mod r h; rw [hm] at this; rw [Nat.mul_comm]; omega
      have hjs : r / h < segs := by
        by_contra hge
        have : segs * h ≤ (r / h) * h := Nat.mul_le_mul_right h (by omega)
        omega
      rw [if_pos ⟨hlt, hm⟩]
      obtain ⟨j, rfl, hj⟩ : ∃ j, r = j * h + (h - 1) ∧ j < segs := ⟨r / h, hr', hjs⟩
      have hP : H.P = Specie.Poseidon2.PZ := funext fun x => funext fun y => F.hHP x y
      cases ha : (segSpecsOf H b)[j]? with
      | none =>
        have hot : otOf (segSpecsOf H b) h (j * h + (h - 1)) = none := by
          simp [otOf, Specie.Machines.SlotBits.seg_div h j (h - 1) (by omega), ha]
        have fD : frOf (witOf s) wired (j * h + (h - 1)) 2954 = 0 := by
          rw [Specie.Machines.WitnessOf.at_2954]; show (if s.pDEL _ then (1 : Int) else 0) = _; rw [hD]; simp [hot]
        have fI : frOf (witOf s) wired (j * h + (h - 1)) 2955 = 0 := by
          rw [Specie.Machines.WitnessOf.at_2955]; show (if s.pINS _ then (1 : Int) else 0) = _; rw [hI]; simp [hot]
        have fM : frOf (witOf s) wired (j * h + (h - 1)) 2969 = 0 := by
          rw [Specie.Machines.WitnessOf.at_2969]; show (if s.pMAT _ then (1 : Int) else 0) = _; rw [hM]; simp [hot]
        rw [fD, fI, fM]; simp
      | some a =>
        have hot := Specie.Machines.DigestSpend.ot_seg (H := H) (b := b) (h := h) j (h - 1) (by omega) a ha
        have fD : frOf (witOf s) wired (j * h + (h - 1)) 2954 = if a.op = 0 then 1 else 0 := by
          rw [Specie.Machines.WitnessOf.at_2954]; show (if s.pDEL _ then (1 : Int) else 0) = _; rw [hD]; simp [hot]
        have fI : frOf (witOf s) wired (j * h + (h - 1)) 2955 = if a.op = 1 ∨ a.op = 4 then 1 else 0 := by
          rw [Specie.Machines.WitnessOf.at_2955]; show (if s.pINS _ then (1 : Int) else 0) = _; rw [hI]; simp [hot]
        have fM : frOf (witOf s) wired (j * h + (h - 1)) 2969 = if a.op = 2 then 1 else 0 := by
          rw [Specie.Machines.WitnessOf.at_2969]; show (if s.pMAT _ then (1 : Int) else 0) = _; rw [hM]; simp [hot]
        rw [fD, fI, fM]
        by_cases hact : a.op = 0 ∨ a.op = 1 ∨ a.op = 2 ∨ a.op = 4
        ·
          have hsum : ((if a.op = 0 then (1 : Int) else 0) + (if a.op = 1 ∨ a.op = 4 then 1 else 0)) + (if a.op = 2 then 1 else 0) = 1 := by
            rcases hact with h0 | h1 | h2 | h4
            · simp [h0]
            · simp [h1]
            · simp [h2]
            · simp [h4]
          rw [hsum]
          have hold0 : st0 (slotOf H b fs j) = Specie.Machines.RailInst.leafOld H b j := by
            by_cases hjL : j < b.coinbase.length
            · have o1 := seg_cb_op H b j a ha hjL
              have hnst : ¬ ∃ a', (segSpecsOf H b)[j]? = some a' ∧ IsStateOp a' ∧ b.coinbase.length ≤ j := fun ⟨_, _, _, hg⟩ => by omega
              rw [slotOf_other fs j hnst]
              have e0 := (live_early H b st0 j hjL).1
              have := RI.hfs j hj
              rw [e0] at this
              rw [this]; simp [Specie.Machines.RailInst.leafOld, ha, o1]
            · have hge : b.coinbase.length ≤ j := by omega
              have hmem : a ∈ opSpecs H b := List.mem_of_getElem? (by rw [← seg_op_index H b j hge]; exact ha)
              have hst : IsStateOp a := hact
              rw [slotOf_state fs j a ha ⟨hst, hge⟩]
              by_cases h0 : a.op = 0
              · simp [Specie.Machines.RailInst.leafOld, ha, h0]; exact RI.hdel a hmem h0
              · simp [Specie.Machines.RailInst.leafOld, ha, h0]; exact RI.hins a hmem (by unfold IsStateOp at hst; omega)
          have hcond : j < b.coinbase.length ∨ ∃ a', (segSpecsOf H b)[j]? = some a' ∧ IsStateOp a' ∧ b.coinbase.length ≤ j := by
            by_cases hjL : j < b.coinbase.length
            · exact Or.inl hjL
            · exact Or.inr ⟨a, ha, hact, by omega⟩
          have hsibP : ∀ d, d < h - 2 → ∀ l, l < 12 →
              frOf (witOf s) wired (j * h + 2 + d) (1042 + l) = lb (sibsOf Specie.Poseidon2.PZ st0 (slotOf H b fs j) d) l := by
            intro d hd l hl
            rw [frOf_rpsib _ _ _ _ hl]
            show s.dRPSIB _ l = _
            rw [RI.RP.crp j d hd hcond l, limb_eq_lb, hP]
          have hbitP : ∀ d, d < h - 2 → frOf (witOf s) wired (j * h + 2 + d) 514 = bitsOf (slotOf H b fs j) d := fun d hd => cb j hj d hd
          have root := rp_chain_root segs h n j (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) pub hh4 hj (wired 1078)
            (Specie.Machines.WitnessOf.frOf_carries (witOf s) wired 1078 (by decide)) RI.hW1078 st0 (slotOf H b fs j) (Specie.Machines.RailInst.leafOld H b j)
            (RI.hslot j hj) hsibP hbitP (rp_leaf F j hj) hold0.symm i hi
          rw [root, RI.hpub i hi, live_zero_st H b st0]
          simp
        · have h0 : ¬ a.op = 0 := fun e => hact (Or.inl e)
          have h14 : ¬ (a.op = 1 ∨ a.op = 4) := fun e => hact (by omega)
          have h2 : ¬ a.op = 2 := fun e => hact (Or.inr (Or.inr (Or.inl e)))
          simp [h0, h14, h2]
    · simp [hc]
  intro g hg
  simp only [Specie.Machines.GateLedger.residual_op_structure, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun r hr => key 0 (by omega) r hr
  · exact fun r hr => key 1 (by omega) r hr
  · exact fun r hr => key 2 (by omega) r hr
  · exact fun r hr => key 3 (by omega) r hr
  · exact fun r hr => key 4 (by omega) r hr
  · exact fun r hr => key 5 (by omega) r hr
  · exact fun r hr => key 6 (by omega) r hr
  · exact fun r hr => key 7 (by omega) r hr
  · exact fun r hr => key 8 (by omega) r hr
  · exact fun r hr => key 9 (by omega) r hr
  · exact fun r hr => key 10 (by omega) r hr
  · exact fun r hr => key 11 (by omega) r hr

end Specie.Block.RpRail
