import Specie.Machines.LiveSlots

/-!
The record's rail cells: the sibling, bit and INO cells of every fold row.

These are the cells `RailInst.rail_gates` consumes. A state op's cells are `WitnessFold`'s (the
path of its own slot through the live map). Every other segment's cells are the path of a free
slot, supplied by the record's `rest`; that is the single place the free-slot premise enters.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.RailCells

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.LockAuth Specie.Machines.WitnessSel Specie.Machines.WitnessFold Specie.Machines.LiveSlots

variable {Sig : Type} {H : Prim} {b : Body Sig}

/-- A post-coinbase output spec carries a transaction index of at least 1. -/
theorem opSpecs_txi (a : OpSpec) (ha : a ∈ opSpecs H b) (hop : a.op = 1) : 1 ≤ a.txi := by
  unfold opSpecs at ha
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at ha
  rcases ha with (⟨m, -, rfl⟩ | ⟨k, -, hk⟩) | ⟨r, -, rfl⟩
  · simp at hop
  · cases hkk : b.txs[k]? with
    | none => simp [hkk] at hk
    | some tx =>
      obtain ⟨kind, ins, outs, fm, ex⟩ := tx
      simp only [hkk, txSpecs, List.mem_append, List.mem_map] at hk
      rcases hk with (⟨i, -, rfl⟩ | ⟨o, -, rfl⟩) | hk
      · simp at hop
      · simp
      · cases kind with
        | spend => simp at hk
        | lock a' x mc => simp at hk; subst hk; simp at hop
        | register cid x => simp at hk; subst hk; simp at hop
  · simp at hop

/-- The coinbase segments' specs have transaction index 0. -/
theorem seg_cb_txi (j : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a) (hj : j < b.coinbase.length) : a.txi = 0 := by
  have hlen : j < (b.coinbase.map (fun c => (⟨1, 0, 0, commit H c, commit H c, 0⟩ : OpSpec))).length := by simpa using hj
  unfold segSpecsOf at ha
  rw [List.getElem?_append_left hlen] at ha
  simp [List.getElem?_map, List.getElem?_eq_getElem hj] at ha
  rw [← ha]

/-- `hasBlockSlot` holds exactly for a state op past the coinbase. -/
theorem hbs_iff (j i : Nat) (hh : 0 < h) (hi : i < h) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a) :
    hasBlockSlot (segSpecsOf H b) h (j * h + i) = decide (IsStateOp a ∧ b.coinbase.length ≤ j) := by
  have hd : (j * h + i) / h = j := Specie.Machines.SlotBits.seg_div h j i hi
  simp only [hasBlockSlot, hd, ha]
  by_cases hj : j < b.coinbase.length
  · have o1 := seg_cb_op H b j a ha hj
    have t0 := seg_cb_txi j a ha hj
    simp [o1, t0, IsStateOp, show ¬ b.coinbase.length ≤ j by omega]
  · have hge : b.coinbase.length ≤ j := by omega
    have hmem : a ∈ opSpecs H b := List.mem_of_getElem? (by rw [← seg_op_index H b j hge]; exact ha)
    by_cases h1 : a.op = 1
    · have := opSpecs_txi a hmem h1
      simp [h1, this, IsStateOp, hge]
    · simp [IsStateOp, hge, h1]

open Specie.Gen.PubOfBlock (lb) in
theorem limb_eq_lb (w : Word) (l : Nat) : limb w l = lb w l := by
  by_cases hl : l < 12 <;> simp [limb, Specie.Gen.PubOfBlock.lb, hl]

/-- Sibling cells of a free path: the siblings of the free slot through the live map. -/
noncomputable def fsib (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (fs : Nat → Nat) (h : Nat) : Nat → Nat → Int :=
  fun r l => limb (Specie.Machines.MerklePath.sibsOf H.P (liveBefore H b st0 (r / h)) (fs (r / h)) (r % h - 2)) l

/-- INO lanes 0 and 1 of a free path: left half of the bit-ordered (node, sibling) pair. -/
noncomputable def fino (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (fs : Nat → Nat) (h : Nat) : Nat → Nat → Int :=
  fun r l => if l < 2 then limb (Specie.Machines.StateRail.orderL (Specie.Machines.MerklePath.bitsOf (fs (r / h)) (r % h - 2))
      (Specie.Machines.StateRail.pathRoot H.P ZERO (Specie.Machines.MerklePath.sibsOf H.P (liveBefore H b st0 (r / h)) (fs (r / h)))
        (Specie.Machines.MerklePath.bitsOf (fs (r / h))) (r % h - 2))
      (Specie.Machines.MerklePath.sibsOf H.P (liveBefore H b st0 (r / h)) (fs (r / h)) (r % h - 2))) l else 0

/-- The record's SIB, INO and BIT cells: WitnessFold's for state ops, the free path otherwise. -/
structure RailRec (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (fs : Nat → Nat) (h : Nat) (s : Specie.Gen.WitnessBool.SelData) : Prop where
  csib : ∀ r l, 2 ≤ r % h → s.dSIB r l = sibOf H b st0 (segSpecsOf H b) h (fsib H b st0 fs h) r l
  cino : ∀ r l, 2 ≤ r % h → s.dINO r l = inoFoldOf H b st0 (segSpecsOf H b) h (fino H b st0 fs h) r l
  cbit : ∀ r, 2 ≤ r % h → hasBlockSlot (segSpecsOf H b) h r = false →
    s.pBIT r = decide ((fs (r / h) / 2 ^ (r % h - 2)) % 2 = 1)

/-- The entering-tree siblings the R_PREV rail folds, for coinbase and state-op segments. -/
structure RpRec (H : Prim) {Sig : Type} (b : Body Sig) (st0 : State) (fs : Nat → Nat) (h : Nat) (s : Specie.Gen.WitnessBool.SelData) : Prop where
  crp : ∀ j d, d < h - 2 → (j < b.coinbase.length ∨ ∃ a, (segSpecsOf H b)[j]? = some a ∧ IsStateOp a ∧ b.coinbase.length ≤ j) →
    ∀ l, s.dRPSIB (j * h + 2 + d) l = limb (Specie.Machines.MerklePath.sibsOf H.P st0 (slotOf H b fs j) d) l

theorem foldAt_state (j d : Nat) (hh : 0 < h) (hd : d < h - 2) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a)
    (hst : IsStateOp a ∧ b.coinbase.length ≤ j) :
    foldAt (segSpecsOf H b) h (j * h + 2 + d) = some (a, d) := by
  have e : j * h + 2 + d = j * h + (2 + d) := by omega
  have hb := hbs_iff (b := b) (H := H) j (2 + d) hh (by omega) a ha
  have hdv := Specie.Machines.SlotBits.seg_div h j (2 + d) (by omega)
  have hm := Specie.Machines.SlotBits.seg_mod h j (2 + d) (by omega)
  unfold foldAt
  rw [e, hb, hdv, hm]
  simp [hst, ha]

theorem foldAt_other (j d : Nat) (hh : 0 < h) (hd : d < h - 2)
    (hst : ¬ ∃ a, (segSpecsOf H b)[j]? = some a ∧ IsStateOp a ∧ b.coinbase.length ≤ j) :
    foldAt (segSpecsOf H b) h (j * h + 2 + d) = none := by
  have e : j * h + 2 + d = j * h + (2 + d) := by omega
  have hdv := Specie.Machines.SlotBits.seg_div h j (2 + d) (by omega)
  unfold foldAt
  rw [e]
  have : hasBlockSlot (segSpecsOf H b) h (j * h + (2 + d)) = false := by
    cases ha : (segSpecsOf H b)[j]? with
    | none => simp [hasBlockSlot, hdv, ha]
    | some a =>
      rw [hbs_iff (b := b) (H := H) j (2 + d) hh (by omega) a ha]
      simp only [decide_eq_false_iff_not]
      exact fun hc => hst ⟨a, ha, hc⟩
  simp [this]

theorem frOf_sib (w : Specie.Machines.WitnessInput.Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r l : Nat) (hl : l < 12) :
    Specie.Machines.WitnessOf.frOf w wired r (502 + l) = w.SIB r l := by
  interval_cases l <;> rfl

theorem slotOf_state (fs : Nat → Nat) (j : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a)
    (hst : IsStateOp a ∧ b.coinbase.length ≤ j) : slotOf H b fs j = a.slot := by
  unfold slotOf; rw [ha]; simp [hst]

theorem slotOf_other (fs : Nat → Nat) (j : Nat) (hst : ¬ ∃ a, (segSpecsOf H b)[j]? = some a ∧ IsStateOp a ∧ b.coinbase.length ≤ j) :
    slotOf H b fs j = fs j := by
  unfold slotOf
  cases ha : (segSpecsOf H b)[j]? with
  | none => rfl
  | some a => simp only []; rw [if_neg (fun hc => hst ⟨a, ha, hc⟩)]

variable {T segs n : Nat} {s : Specie.Gen.WitnessBool.SelData} {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row}
  {rest : Nat → Nat → Int}

open Specie.Gen.PubOfBlock (lb) in
/-- Sibling cells of every fold row are the path of the segment's slot through its live map. -/
theorem cells_sib (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest) (st0 : State) (fs : Nat → Nat)
    (RR : RailRec H b st0 fs h s) :
    ∀ j, j < segs → ∀ d, d < h - 2 → ∀ l, l < 12 →
      Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired (j * h + 2 + d) (502 + l)
        = lb (Specie.Machines.MerklePath.sibsOf Specie.Poseidon2.PZ (liveBefore H b st0 j) (slotOf H b fs j) d) l := by
  have hh := F.hh
  have hP : H.P = Specie.Poseidon2.PZ := funext fun x => funext fun y => F.hHP x y
  intro j hj d hd l hl
  have e : j * h + 2 + d = j * h + (2 + d) := by omega
  have hdv : (j * h + 2 + d) / h = j := by rw [e]; exact Specie.Machines.SlotBits.seg_div h j (2 + d) (by omega)
  have hm : (j * h + 2 + d) % h = 2 + d := by rw [e]; exact Specie.Machines.SlotBits.seg_mod h j (2 + d) (by omega)
  rw [frOf_sib _ _ _ _ hl]
  show s.dSIB _ l = _
  rw [RR.csib _ _ (by rw [hm]; omega), ← limb_eq_lb]
  by_cases hex : ∃ a, (segSpecsOf H b)[j]? = some a ∧ IsStateOp a ∧ b.coinbase.length ≤ j
  · obtain ⟨a, ha, hst⟩ := hex
    rw [slotOf_state fs j a ha hst]
    simp only [sibOf, foldAt_state j d (by omega) hd a ha hst, hdv, foldWords, hP]
  · rw [slotOf_other fs j hex]
    simp only [sibOf, foldAt_other (b := b) (H := H) j d (by omega) hd hex, fsib, hdv, hm, hP, show 2 + d - 2 = d by omega]

theorem hbs_other (j d : Nat) (hh : 0 < h) (hd : d < h - 2)
    (hst : ¬ ∃ a, (segSpecsOf H b)[j]? = some a ∧ IsStateOp a ∧ b.coinbase.length ≤ j) :
    hasBlockSlot (segSpecsOf H b) h (j * h + 2 + d) = false := by
  have e : j * h + 2 + d = j * h + (2 + d) := by omega
  have hdv := Specie.Machines.SlotBits.seg_div h j (2 + d) (by omega)
  rw [e]
  cases ha : (segSpecsOf H b)[j]? with
  | none => simp [hasBlockSlot, hdv, ha]
  | some a =>
    rw [hbs_iff (b := b) (H := H) j (2 + d) hh (by omega) a ha]
    simp only [decide_eq_false_iff_not]
    exact fun hc => hst ⟨a, ha, hc⟩

/-- Path bits of every fold row are the bits of the segment's slot. -/
theorem cells_bit (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest) (st0 : State) (fs : Nat → Nat)
    (RR : RailRec H b st0 fs h s) :
    ∀ j, j < segs → ∀ d, d < h - 2 →
      Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired (j * h + 2 + d) 514 = Specie.Machines.MerklePath.bitsOf (slotOf H b fs j) d := by
  have hh := F.hh
  intro j hj d hd
  have e : j * h + 2 + d = j * h + (2 + d) := by omega
  have hdv : (j * h + 2 + d) / h = j := by rw [e]; exact Specie.Machines.SlotBits.seg_div h j (2 + d) (by omega)
  have hm : (j * h + 2 + d) % h = 2 + d := by rw [e]; exact Specie.Machines.SlotBits.seg_mod h j (2 + d) (by omega)
  rw [Specie.Machines.WitnessOf.at_514]
  show (if s.pBIT _ then (1 : Int) else 0) = _
  by_cases hex : ∃ a, (segSpecsOf H b)[j]? = some a ∧ IsStateOp a ∧ b.coinbase.length ≤ j
  · obtain ⟨a, ha, hst⟩ := hex
    rw [slotOf_state fs j a ha hst]
    have hbs : hasBlockSlot (segSpecsOf H b) h (j * h) = true := by
      have := hbs_iff (b := b) (H := H) (h := h) j 0 (by omega) (by omega) a ha
      simpa [hst] using this
    rw [Specie.Machines.SlotBits.pbit_slot s (segSpecsOf H b) h j a ha (by omega) F.hbit hbs d (by omega)]
    simp [Specie.Machines.MerklePath.bitsOf, Nat.shiftRight_eq_div_pow]
  · rw [slotOf_other fs j hex, RR.cbit _ (by rw [hm]; omega) (hbs_other j d (by omega) hd hex)]
    simp [Specie.Machines.MerklePath.bitsOf, Nat.shiftRight_eq_div_pow, hdv, hm]

open Specie.Gen.PubOfBlock (lb) in
/-- Fold-row INO lanes 0 and 1 are the left half of the bit-ordered (node, sibling) pair. -/
theorem cells_ino (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest) (st0 : State) (fs : Nat → Nat)
    (RR : RailRec H b st0 fs h s)
    (hhold : ∀ j, j < segs → liveBefore H b st0 j (slotOf H b fs j) = Specie.Machines.RailInst.leafOld H b j)
    (hfs : ∀ j, j < segs → liveBefore H b st0 j (fs j) = ZERO) :
    ∀ j, j < segs → ∀ d, d < h - 2 → ∀ l, l < 2 →
      Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired (j * h + 2 + d) l
        = lb (Specie.Machines.StateRail.orderL (Specie.Machines.MerklePath.bitsOf (slotOf H b fs j) d)
            (Specie.Machines.StateRail.pathRoot Specie.Poseidon2.PZ (liveBefore H b st0 j (slotOf H b fs j))
              (Specie.Machines.MerklePath.sibsOf Specie.Poseidon2.PZ (liveBefore H b st0 j) (slotOf H b fs j)) (Specie.Machines.MerklePath.bitsOf (slotOf H b fs j)) d)
            (Specie.Machines.MerklePath.sibsOf Specie.Poseidon2.PZ (liveBefore H b st0 j) (slotOf H b fs j) d)) l := by
  have hh := F.hh
  have hP : H.P = Specie.Poseidon2.PZ := funext fun x => funext fun y => F.hHP x y
  intro j hj d hd l hl
  have e : j * h + 2 + d = j * h + (2 + d) := by omega
  have hdv : (j * h + 2 + d) / h = j := by rw [e]; exact Specie.Machines.SlotBits.seg_div h j (2 + d) (by omega)
  have hm : (j * h + 2 + d) % h = 2 + d := by rw [e]; exact Specie.Machines.SlotBits.seg_mod h j (2 + d) (by omega)
  rw [Specie.Machines.CommitAtWitness.frOf_ino _ _ _ l (by omega) (by omega)]
  show s.dINO _ l = _
  rw [RR.cino _ _ (by rw [hm]; omega), ← limb_eq_lb]
  by_cases hex : ∃ a, (segSpecsOf H b)[j]? = some a ∧ IsStateOp a ∧ b.coinbase.length ≤ j
  · obtain ⟨a, ha, hst⟩ := hex
    rw [slotOf_state fs j a ha hst]
    have hl' := hhold j hj
    rw [slotOf_state fs j a ha hst] at hl'
    simp only [Specie.Machines.RailInst.leafOld, ha] at hl'
    simp only [inoFoldOf, foldAt_state j d (by omega) hd a ha hst, hl, if_true, hdv, foldWords, hP, hl']
  · rw [slotOf_other fs j hex]
    simp only [inoFoldOf, foldAt_other (b := b) (H := H) j d (by omega) hd hex, fino, hl, if_true, hdv, hm, hP, hfs j hj,
      show 2 + d - 2 = d by omega]

open Specie.Gen.PubOfBlock (lb) in
/-- On each segment's last fold row the old perm gives the root register, the new the next root. -/
theorem rail_on_record (F : Specie.Machines.DigestSpend.RecFacts H b T segs h n s wired pub rest)
    (hW287 : ∀ r, wired 287 r = Specie.Machines.PermWired.wired_287 (fun r' c => Specie.Machines.ColBuilder.col c (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired)
      (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (st0 : State) (fs : Nat → Nat) (RR : RailRec H b st0 fs h s)
    (hnd : (stateSlots (opSpecs H b)).Nodup)
    (hdel : ∀ a ∈ opSpecs H b, a.op = 0 → st0 a.slot = a.leaf)
    (hins : ∀ a ∈ opSpecs H b, (a.op = 1 ∨ a.op = 2 ∨ a.op = 4) → st0 a.slot = ZERO)
    (hfs : ∀ j, j < segs → liveBefore H b st0 j (fs j) = ZERO)
    (hslot : ∀ j, j < segs → slotOf H b fs j < 2 ^ (h - 2))
    (hpub : ∀ l, l < 12 → pub l = lb (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ (h - 2) (liveBefore H b st0 0)) l) :
    ∀ j, j < segs →
      (∀ l, l < 12 →
        Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired (j * h + (h - 1)) (263 + l)
          = Specie.Machines.ColBuilder.col (515 + l) (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + (h - 1))
        ∧ Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired (j * h + (h - 1)) (478 + l)
          = lb (Specie.Machines.Merkle.merkle Specie.Poseidon2.PZ (h - 2) (liveBefore H b st0 (j + 1))) l)
      ∧ (∀ d, d < h - 2 → ∀ l, l < 12 →
        Specie.Machines.ColBuilder.col (48 + l) (Specie.Machines.WitnessOf.frOf (Specie.Gen.WitnessBool.witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2 + d)
          = lb (Specie.Machines.StateRail.pathRoot Specie.Poseidon2.PZ (liveBefore H b st0 j (slotOf H b fs j))
              (Specie.Machines.MerklePath.sibsOf Specie.Poseidon2.PZ (liveBefore H b st0 j) (slotOf H b fs j))
              (Specie.Machines.MerklePath.bitsOf (slotOf H b fs j)) d) l) := by
  have sem := live_semantics H b st0 fs segs hnd hdel hins hfs
  exact Specie.Machines.RailInst.rail_gates F hW287 (fun j => liveBefore H b st0 j) (slotOf H b fs) hpub hslot
    (fun j hj => (sem j hj).1) (fun j hj => (sem j hj).2)
    (cells_sib F st0 fs RR) (cells_bit F st0 fs RR) (cells_ino F st0 fs RR (fun j hj => (sem j hj).1) hfs)

end Specie.Machines.RailCells
