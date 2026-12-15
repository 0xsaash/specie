import Specie.Machines.StateSeq
import Specie.Machines.DigestStructural
import Mathlib.Tactic

/-!
Block-wide slot uniqueness, derived from the constraints.
Proves the three native uniqueness rules of block composition: consumedSlots has no duplicate,
writtenSlots has no duplicate, and no insertion (tx output, matured coin, release) uses a
slot consumed in the block. They follow from the per-op openings the block AIR enforces:
the parent read (a delete's slot holds its commitment C in the entering state R, an insert's
slot is empty in R) and the running
read (the running map advances by one leaf per segment).
Two ops at one slot contradict these openings. Commitments may coincide at distinct slots.
Premises beyond the trace: every op's commitment is non-ZERO, and the two trace-local path-collision
exclusions (RunPathCollision, RpPathCollision) carried by the composition.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.SlotUniqueness
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Protocol Specie.Machines.StateSeq Specie.Layout

variable {Sig : Type} {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- Segment j's leaf commitment, the rail's C. -/
def segC (P : Word → Word → Word) (t : Trace) (h j : Nat) : Word := P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)

/-- A delete row's parent opening: the R_prev rail's leaf is C and its path opens R. -/
theorem op_seg_rprev_delete (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (hdel : t.main (j * h + 1) 2954 = 1) :
    Specie.Machines.RprevRail.rpLeaf t j h = segC P t h j
    ∧ Specie.Machines.StateRail.pathRoot P (segC P t h j) (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) (h - 2) = fun i : Fin 12 => t.pub_ i := by
  have L := M.layout
  have hT := hT M
  have S := parseSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  obtain ⟨ha, _, _, _⟩ := op_seg_class M j hj hg
  have hop : t.main (j * h + h - 1) 2954 + t.main (j * h + h - 1) 2955 + t.main (j * h + h - 1) 2969 ≠ 0 := by
    rw [Specie.Machines.Grammar.del_const L (S.carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hj hT _ (by omega) (by omega),
      ← Specie.Machines.Grammar.del_const L (S.carries Specie.Extracted.OpStructure.ogc305 (by simp)) j hj hT (j * h + 1) (by omega) (by omega), hdel]
    have b1 := (bools M).b 2955 (by decide) (j * h + h - 1) (by omega)
    have b2 := (bools M).b 2969 (by decide) (j * h + h - 1) (by omega)
    rcases b1 with i | i <;> rcases b2 with m | m <;> rw [i, m] <;> norm_num
  obtain ⟨hpath, hleaf⟩ := Specie.Machines.RprevRail.consistent_read L FR R h3 j hj hT hop
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by
    rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have hsd1 : t.main (j * h + 1) 2957 = 1 := by
    have hg' := ((sat_op_selectors M) Specie.Extracted.OpSelectors.ogc5 (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])).row (j * h + 1) (by omega)
    simp only [Specie.Extracted.OpSelectors.ogc5, hsc1, hdel] at hg'; linarith
  have lc := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 j hj hT
  have hC : word t (j * h + 1) 263 = segC P t h j := lc.2.2.1
  have hrp : Specie.Machines.RprevRail.rpLeaf t j h = segC P t h j := by
    rw [hleaf, ← hC]; funext i; simp [word, hsd1, ha]
  rw [hrp] at hpath; exact ⟨hrp, hpath⟩


/-- The insert flag that the running-map step tests. -/
def insFlag (t : Trace) (h j : Nat) : Int :=
  (t.main (j * h + 1) 2955 - t.pp (j * h + 1) 32 - t.main (j * h + 1) 4608 + t.main (j * h + 1) 2969) * t.main (j * h + 1) 2953

/-- An op row's class from its spec: delete has DEL = ISACT = 1, insert has INS or MAT. -/
theorem op_row_class (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (Pl : SatAll t Specie.Machines.TxToState.placementGates)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) :
    (sp.op = 0 → t.main (j * h + 1) 2954 = 1 ∧ t.main (j * h + 1) 2953 = 1 ∧ slotJ t h j = sp.slot)
    ∧ ((sp.op = 1 ∨ sp.op = 2 ∨ sp.op = 4) → t.main (j * h + 1) 2954 = 0 ∧ insFlag t h j = 1 ∧ (t.main (j * h + 1) 2955 = 1 ∨ t.main (j * h + 1) 2969 = 1)
        ∧ slotJ t h j = sp.slot) := by
  have L := M.layout
  have hT := hT M
  have S := parseSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hr1 : j * h + 1 < t.T := by omega
  obtain ⟨ha, hp6, hs2, hj1⟩ := op_seg_class M j hj hg
  obtain ⟨hopt, hlo, hhi⟩ := opWord_limbs t (j * h + 1) sp hword
  obtain ⟨_, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h + 1) hr1
  have hsum := (Specie.Machines.Grammar.one_hot S.bools S.partition (j * h + 1) hr1).2.1 ha
  have hrel := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (j * h + 1) hr1).2
  simp only [Specie.Machines.OpDigest.opType, hp6, hs2] at hopt
  have hdec := optype_lemma _ _ _ _ _ _ bi bm bl brel bg bd hsum hrel (sp.op : Int) (by rw [← hopt]; ring)
  have hslot : t.main (j * h + 1) 4374 = 0 → t.main (j * h + 1) 4376 = 0 → slotJ t h j = sp.slot := by
    intro hlk hrg
    have := op_seg_slot M h3 Pl j hj hg hlk hrg
    rw [hlo, hhi] at this
    have h2' : ((sp.slot % 65536 : Nat) : Int) + 65536 * ((sp.slot / 65536 : Nat) : Int) = (sp.slot : Int) := by
      have := Nat.mod_add_div sp.slot 65536; push_cast; omega
    rw [h2'] at this; exact_mod_cast this.symm
  have hp32 : t.pp (j * h + 1) 32 = 0 := by
    rw [L.scbc1]; rw [if_neg]; intro ⟨h1, _⟩
    have : 1 * h ≤ j * h := Nat.mul_le_mul_right h hj1; omega
  constructor
  · intro h0
    rcases hdec with ⟨_, d, i, m, l, g, r⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩
    · exact ⟨d, ha, hslot l g⟩
    all_goals (exfalso; rw [h0] at o; norm_num at o)
  · intro h1
    have hflag : ∀ i m : Int, t.main (j * h + 1) 2955 = i → t.main (j * h + 1) 2969 = m → i + m = 1 → insFlag t h j = 1 := by
      intro i m hi hm him; simp only [insFlag, hi, hm, hp32, hs2, ha]; linarith
    rcases hdec with ⟨o, _⟩ | ⟨_, i, r, d, m, l, g⟩ | ⟨_, m, d, i, l, g, r⟩ | ⟨o, _⟩ | ⟨_, i, r, d, m, l, g⟩ | ⟨o, _⟩
    · exfalso; rcases h1 with h1 | h1 | h1 <;> rw [h1] at o <;> norm_num at o
    · exact ⟨d, hflag _ _ i m (by norm_num), Or.inl i, hslot l g⟩
    · exact ⟨d, hflag _ _ i m (by norm_num), Or.inr m, hslot l g⟩
    · exfalso; rcases h1 with h1 | h1 | h1 <;> rw [h1] at o <;> norm_num at o
    · exact ⟨d, hflag _ _ i m (by norm_num), Or.inl i, hslot l g⟩
    · exfalso; rcases h1 with h1 | h1 | h1 <;> rw [h1] at o <;> norm_num at o

theorem parent_of_rp (M : ModPremises t segs h E P) (st : State) (hR : (fun i : Fin 12 => t.pub_ i) = Specie.Machines.Merkle.merkle P (h - 2) st)
    (hncrp : ¬ RpPathCollision t P h st segs) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (leaf : Word)
    (hleaf : Specie.Machines.RprevRail.rpLeaf t j h = leaf)
    (hpath : Specie.Machines.StateRail.pathRoot P leaf (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) (h - 2) = fun i : Fin 12 => t.pub_ i) :
    st (slotJ t h j) = leaf := by
  have hb : ∀ l, l < h - 2 → Specie.Machines.StateRail.bits t j h l = 0 ∨ Specie.Machines.StateRail.bits t j h l = 1 := fun l hl => Specie.Protocol.ExecLink.bit01 M j hj l (by omega)
  rw [hR] at hpath
  rcases Specie.Machines.Merkle.path_opens (P := P) leaf _ _ st (h - 2) hb hpath with heq | hcol
  · exact heq.symm
  · exfalso; apply hncrp
    refine ⟨j, Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hj (by have := M.layout.two_le; omega)), ?_⟩
    rw [hleaf]; exact hcol

/-- A delete row's slot holds C in the parent map and the entered running map, and is cleared. -/
theorem delete_row_facts (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (st : State) (hR : (fun i : Fin 12 => t.pub_ i) = Specie.Machines.Merkle.merkle P (h - 2) st)
    (hnc : ¬ RunPathCollision t P h st segs) (hncrp : ¬ RpPathCollision t P h st segs)
    (j : Nat) (hjlt : j < segs) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) (h0 : sp.op = 0) :
    slotJ t h j = sp.slot ∧ st (slotJ t h j) = segC P t h j ∧ stSeq t h st j (slotJ t h j) = segC P t h j
    ∧ stSeq t h st (j + 1) = (stSeq t h st j).clear (slotJ t h j) := by
  have hj : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjlt
  obtain ⟨hdel, ha, hslot⟩ := (op_row_class M h3 Pl j hj hg sp hword).1 h0
  obtain ⟨hrp, hpath⟩ := op_seg_rprev_delete M h3 R FR j hj hg hdel
  refine ⟨hslot, parent_of_rp M st hR hncrp j hj _ hrp hpath, ?_, ?_⟩
  · have hold := (roots_are_stSeq M h3 st hR hnc j hjlt.le).2 hjlt
    rw [← hold, (seg_leaves M h3 j hj).1]; funext i; simp [hdel, ha, segC]
  · rcases stSeq_step M h3 st hR hnc j hjlt with ⟨_, _, hc⟩ | ⟨_, hd, _⟩ | ⟨hnd, _, _⟩
    · exact hc
    · exfalso; rw [hd] at hdel; norm_num at hdel
    · exact absurd ⟨hdel, ha⟩ hnd

/-- An insert row's slot is empty in the parent and running maps, and receives C. -/
theorem insert_row_facts (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (st : State) (hR : (fun i : Fin 12 => t.pub_ i) = Specie.Machines.Merkle.merkle P (h - 2) st)
    (hnc : ¬ RunPathCollision t P h st segs) (hncrp : ¬ RpPathCollision t P h st segs)
    (j : Nat) (hjlt : j < segs) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) (h1 : sp.op = 1 ∨ sp.op = 2 ∨ sp.op = 4) :
    slotJ t h j = sp.slot ∧ st (slotJ t h j) = ZERO ∧ stSeq t h st j (slotJ t h j) = ZERO
    ∧ stSeq t h st (j + 1) = (stSeq t h st j).write (slotJ t h j) (segC P t h j) := by
  have hj : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjlt
  obtain ⟨hdel, hflag, hins, hslot⟩ := (op_row_class M h3 Pl j hj hg sp hword).2 h1
  obtain ⟨hrp, hpath⟩ := op_seg_rprev_empty M h3 R FR j hj hg hdel hins
  refine ⟨hslot, parent_of_rp M st hR hncrp j hj _ hrp hpath, ?_, ?_⟩
  · have hold := (roots_are_stSeq M h3 st hR hnc j hjlt.le).2 hjlt
    rw [← hold, (seg_leaves M h3 j hj).1]; funext i; simp [hdel, ZERO]
  · rcases stSeq_step M h3 st hR hnc j hjlt with ⟨hd, _, _⟩ | ⟨_, _, hw⟩ | ⟨_, hnf, _⟩
    · exfalso; rw [hd] at hdel; norm_num at hdel
    · exact hw
    · exact absurd hflag hnf


/-- A segment with DEL = ISACT = 1 on commit-row 1 is an op row. -/
theorem opGate_of_del_flag (M : ModPremises t segs h E P) (j : Nat) (hjlt : j < segs)
    (hdel : t.main (j * h + 1) 2954 = 1) (ha : t.main (j * h + 1) 2953 = 1) : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 := by
  have L := M.layout; have hT := hT M; have h2 := L.two_le
  have hj : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjlt
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hr1 : j * h + 1 < t.T := by omega
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by
    rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have hs32 : t.pp (j * h + 1) 32 = 0 := by
    rw [L.scbc1]; rw [if_neg]; intro ⟨h1, _⟩
    have h6 : t.pp (j * h + 1) 6 = 1 := by rw [L.scb, if_pos (by omega)]
    have := Specie.Machines.TxParse.pin_cb_not_del (pinSat M).cb_not_del (j * h + 1) hr1 h6
    rw [this] at hdel; norm_num at hdel
  have hs2 : t.main (j * h + 1) 4608 = 0 := by
    have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc473
      (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (j * h + 1) hr1
    simp only [Specie.Extracted.OpStructure.ogc473] at hg
    have hb2 := Specie.Machines.LemmasCore.bool_of (by have := (pinSat M).scb2_bool.row (j * h + 1) hr1; simp only [Specie.Extracted.OpStructure.ogc476] at this; linear_combination this)
    obtain ⟨_, _, _, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h + 1) hr1
    rcases hb2 with z | o
    · exact z
    · exfalso; rw [o, hdel] at hg; linarith [Specie.Machines.TxWindows.b01 brel, Specie.Machines.TxWindows.b01 bm, Specie.Machines.TxWindows.b01 bl, Specie.Machines.TxWindows.b01 bg]
  have h4824 : t.main (j * h + 1) 4824 = 0 := by
    have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477
      (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (j * h + 1) hr1
    simp only [Specie.Extracted.OpStructure.ogc477, hsc1, hs2] at hg; linarith
  simp only [Specie.Machines.OpDigest.opGate, hsc1, hs32, h4824, ha]; norm_num

/-- A segment with the insert flag 1 on commit-row 1 is an op row. -/
theorem opGate_of_ins_flag (M : ModPremises t segs h E P) (j : Nat) (hjlt : j < segs) (hf : insFlag t h j = 1) :
    Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 := by
  have L := M.layout; have hT := hT M; have h2 := L.two_le
  have hj : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjlt
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hr1 : j * h + 1 < t.T := by omega
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by
    rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  obtain ⟨ba, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h + 1) hr1
  have hpart := Specie.Machines.Grammar.partition (parseSat M).partition (j * h + 1) hr1
  have hb2 := Specie.Machines.LemmasCore.bool_of (by have := (pinSat M).scb2_bool.row (j * h + 1) hr1; simp only [Specie.Extracted.OpStructure.ogc476] at this; linear_combination this)
  have hp32 : t.pp (j * h + 1) 32 = 0 ∨ t.pp (j * h + 1) 32 = 1 := by rw [L.scbc1]; split_ifs <;> simp
  simp only [insFlag] at hf
  have ha : t.main (j * h + 1) 2953 = 1 := by
    rcases ba with h0 | h1
    · exfalso; rw [h0] at hf; simp at hf
    · exact h1
  rw [ha] at hf hpart
  have h32 : t.pp (j * h + 1) 32 = 0 := by
    rcases hp32 with z | o
    · exact z
    · exfalso; rw [o] at hf
      rcases hb2 with z | o'
      · rw [z] at hf; linarith [Specie.Machines.TxWindows.b01 bi, Specie.Machines.TxWindows.b01 bm, Specie.Machines.TxWindows.b01 bd, Specie.Machines.TxWindows.b01 bl, Specie.Machines.TxWindows.b01 bg]
      · rw [o'] at hf; linarith [Specie.Machines.TxWindows.b01 bi, Specie.Machines.TxWindows.b01 bm, Specie.Machines.TxWindows.b01 bd, Specie.Machines.TxWindows.b01 bl, Specie.Machines.TxWindows.b01 bg]
  have hs2 : t.main (j * h + 1) 4608 = 0 := by
    rcases hb2 with z | o
    · exact z
    · exfalso; rw [o, h32] at hf; linarith [Specie.Machines.TxWindows.b01 bi, Specie.Machines.TxWindows.b01 bm, Specie.Machines.TxWindows.b01 bd, Specie.Machines.TxWindows.b01 bl, Specie.Machines.TxWindows.b01 bg]
  have h4824 : t.main (j * h + 1) 4824 = 0 := by
    have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477
      (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (j * h + 1) hr1
    simp only [Specie.Extracted.OpStructure.ogc477, hsc1, hs2] at hg; linarith
  simp only [Specie.Machines.OpDigest.opGate, hsc1, h32, h4824, ha]; norm_num

/-- An op row's spec op follows from its class flags. -/
theorem op_of_class (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) :
    (t.main (j * h + 1) 2954 = 1 → sp.op = 0)
    ∧ ((t.main (j * h + 1) 2955 = 1 ∨ t.main (j * h + 1) 2969 = 1) → sp.op = 1 ∨ sp.op = 2 ∨ sp.op = 4) := by
  have S := parseSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hT := hT M
  have h2 := M.layout.two_le
  have hr1 : j * h + 1 < t.T := by omega
  obtain ⟨ha, hp6, hs2, hj1⟩ := op_seg_class M j hj hg
  obtain ⟨hopt, _, _⟩ := opWord_limbs t (j * h + 1) sp hword
  obtain ⟨_, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h + 1) hr1
  have hsum := (Specie.Machines.Grammar.one_hot S.bools S.partition (j * h + 1) hr1).2.1 ha
  have hrel := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (j * h + 1) hr1).2
  simp only [Specie.Machines.OpDigest.opType, hp6, hs2] at hopt
  have hdec := optype_lemma _ _ _ _ _ _ bi bm bl brel bg bd hsum hrel (sp.op : Int) (by rw [← hopt]; ring)
  refine ⟨fun hd => ?_, fun hi => ?_⟩
  · rcases hdec with ⟨o, _⟩ | ⟨_, _, _, d, _⟩ | ⟨_, _, d, _⟩ | ⟨_, _, d, _⟩ | ⟨_, _, _, d, _⟩ | ⟨_, _, d, _⟩
    · exact_mod_cast o
    all_goals (exfalso; rw [d] at hd; norm_num at hd)
  · rcases hdec with ⟨_, _, i, m, _⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨_, _, _, i, m, _⟩ | ⟨o, _⟩ | ⟨_, _, _, i, m, _⟩
    · exfalso; rcases hi with hi | hi
      · rw [i] at hi; norm_num at hi
      · rw [m] at hi; norm_num at hi
    · left; exact_mod_cast o
    · right; left; exact_mod_cast o
    · exfalso; rcases hi with hi | hi
      · rw [i] at hi; norm_num at hi
      · rw [m] at hi; norm_num at hi
    · right; right; exact_mod_cast o
    · exfalso; rcases hi with hi | hi
      · rw [i] at hi; norm_num at hi
      · rw [m] at hi; norm_num at hi


/-- The insert flag forces INS = 1 or MAT = 1. -/
theorem ins_of_flag (M : ModPremises t segs h E P) (j : Nat) (hjlt : j < segs) (hf : insFlag t h j = 1) :
    t.main (j * h + 1) 2955 = 1 ∨ t.main (j * h + 1) 2969 = 1 := by
  have L := M.layout; have hT := hT M; have h2 := L.two_le
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hj : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjlt
  have hr1 : j * h + 1 < t.T := by omega
  obtain ⟨ba, _, bi, bm, _, _, _⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h + 1) hr1
  have hb2 := Specie.Machines.LemmasCore.bool_of (by have := (pinSat M).scb2_bool.row (j * h + 1) hr1; simp only [Specie.Extracted.OpStructure.ogc476] at this; linear_combination this)
  have hp32 : t.pp (j * h + 1) 32 = 0 ∨ t.pp (j * h + 1) 32 = 1 := by rw [L.scbc1]; split_ifs <;> simp
  simp only [insFlag] at hf
  rcases bi with i | i
  · rcases bm with m | m
    · exfalso; rw [i, m] at hf
      rcases ba with a | a <;> rw [a] at hf <;> rcases hp32 with z | z <;> rcases hb2 with y | y <;> rw [z, y] at hf <;> norm_num at hf
    · exact Or.inr m
  · exact Or.inl i

section Induction
variable (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
  (Pl : SatAll t Specie.Machines.TxToState.placementGates) (H : Prim) (hP : H.P = P) (b : Body Sig)
  (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
  (st : State) (hR : (fun i : Fin 12 => t.pub_ i) = Specie.Machines.Merkle.merkle P (h - 2) st)
  (hnc : ¬ RunPathCollision t P h st segs) (hncrp : ¬ RpPathCollision t P h st segs)
  (hnz : ∀ m sp, m < segs → Specie.Machines.OpDigest.opGate t (m * h + 1) ≠ 0 → Specie.Machines.OpDigest.opWord t (m * h + 1) = Specie.Protocol.ExecLink.specWord sp →
    (sp.op = 0 ∨ sp.op = 1 ∨ sp.op = 2 ∨ sp.op = 4) → segC P t h m ≠ ZERO)
include M h3 R FR Pl hP hlink hncl hR hnc hncrp hnz

/-- After a delete of slot s, the running slot s stays empty through later segments. -/
theorem run_zero_after_delete (j : Nat) (hjlt : j < segs) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) (h0 : sp.op = 0) :
    ∀ d, j + 1 + d ≤ segs → stSeq t h st (j + 1 + d) (slotJ t h j) = ZERO := by
  intro d
  induction d with
  | zero =>
    intro _
    obtain ⟨_, _, _, hc⟩ := delete_row_facts M h3 R FR Pl st hR hnc hncrp j hjlt hg sp hword h0
    rw [Nat.add_zero, hc]; simp [State.clear]
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    have hmlt : j + 1 + d < segs := by omega
    have hpar := (delete_row_facts M h3 R FR Pl st hR hnc hncrp j hjlt hg sp hword h0).2.1
    have hnzj := hnz j sp hjlt hg hword (Or.inl h0)
    rw [show j + 1 + (d + 1) = j + 1 + d + 1 by omega]
    rcases stSeq_step M h3 st hR hnc (j + 1 + d) hmlt with ⟨_, _, hc⟩ | ⟨hf, _, hw⟩ | ⟨_, _, hu⟩
    · rw [hc]; simp only [State.clear]; split_ifs
      · rfl
      · exact ih'
    · rw [hw]; simp only [State.write]; split_ifs with hs
      · exfalso
        have hgm := opGate_of_ins_flag M (j + 1 + d) hmlt hf
        obtain ⟨hi, hwm, _⟩ := Specie.Machines.DigestStructural.spec_at_segment M H hP b hlink hncl (j + 1 + d) (Nat.mul_le_mul_right h hmlt) hgm
        have hop := (op_of_class M (j + 1 + d) (Nat.mul_le_mul_right h hmlt) hgm _ hwm).2 (ins_of_flag M (j + 1 + d) hmlt hf)
        obtain ⟨_, hparm, _, _⟩ := insert_row_facts M h3 R FR Pl st hR hnc hncrp (j + 1 + d) hmlt hgm _ hwm hop
        rw [← hs] at hparm
        exact hnzj (hpar.symm.trans hparm)
      · exact ih'
    · rw [hu]; exact ih'

/-- After an insert of slot s, the running slot s stays non-empty through later segments. -/
theorem run_nonzero_after_insert (j : Nat) (hjlt : j < segs) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) (h1 : sp.op = 1 ∨ sp.op = 2 ∨ sp.op = 4) :
    ∀ d, j + 1 + d ≤ segs → stSeq t h st (j + 1 + d) (slotJ t h j) ≠ ZERO := by
  intro d
  induction d with
  | zero =>
    intro _
    obtain ⟨_, _, _, hw⟩ := insert_row_facts M h3 R FR Pl st hR hnc hncrp j hjlt hg sp hword h1
    rw [Nat.add_zero, hw]; simp [State.write]; exact hnz j sp hjlt hg hword (Or.inr h1)
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    have hmlt : j + 1 + d < segs := by omega
    have hpar := (insert_row_facts M h3 R FR Pl st hR hnc hncrp j hjlt hg sp hword h1).2.1
    rw [show j + 1 + (d + 1) = j + 1 + d + 1 by omega]
    rcases stSeq_step M h3 st hR hnc (j + 1 + d) hmlt with ⟨hdel, ha, hc⟩ | ⟨_, _, hw⟩ | ⟨_, _, hu⟩
    · rw [hc]; simp only [State.clear]; split_ifs with hs
      · exfalso
        have hgm := opGate_of_del_flag M (j + 1 + d) hmlt hdel ha
        obtain ⟨hi, hwm, _⟩ := Specie.Machines.DigestStructural.spec_at_segment M H hP b hlink hncl (j + 1 + d) (Nat.mul_le_mul_right h hmlt) hgm
        have hop := (op_of_class M (j + 1 + d) (Nat.mul_le_mul_right h hmlt) hgm _ hwm).1 hdel
        obtain ⟨_, hparm, _, _⟩ := delete_row_facts M h3 R FR Pl st hR hnc hncrp (j + 1 + d) hmlt hgm _ hwm hop
        rw [← hs] at hparm
        exact hnz (j + 1 + d) _ hmlt hgm hwm (Or.inl hop) (hparm.symm.trans hpar)
      · exact ih'
    · rw [hw]; simp only [State.write]; split_ifs with hs
      · have hgm := opGate_of_ins_flag M (j + 1 + d) hmlt (by simpa [insFlag] using ‹_›)
        obtain ⟨_, hwm, _⟩ := Specie.Machines.DigestStructural.spec_at_segment M H hP b hlink hncl (j + 1 + d) (Nat.mul_le_mul_right h hmlt) hgm
        have hop := (op_of_class M (j + 1 + d) (Nat.mul_le_mul_right h hmlt) hgm _ hwm).2 (ins_of_flag M (j + 1 + d) hmlt (by simpa [insFlag] using ‹_›))
        exact hnz (j + 1 + d) _ hmlt hgm hwm (Or.inr hop)
      · exact ih'
    · rw [hu]; exact ih'

/-- No two deletes share a slot. -/
theorem no_double_delete (j j' : Nat) (hjj : j < j') (hj' : j' < segs)
    (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (hg' : Specie.Machines.OpDigest.opGate t (j' * h + 1) ≠ 0)
    (sp sp' : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp)
    (hword' : Specie.Machines.OpDigest.opWord t (j' * h + 1) = Specie.Protocol.ExecLink.specWord sp') (h0 : sp.op = 0) (h0' : sp'.op = 0) :
    slotJ t h j ≠ slotJ t h j' := by
  intro heq
  have hz := run_zero_after_delete M h3 R FR Pl H hP b hlink hncl st hR hnc hncrp hnz j (by omega) hg sp hword h0 (j' - (j + 1)) (by omega)
  rw [show j + 1 + (j' - (j + 1)) = j' by omega, heq] at hz
  obtain ⟨_, _, hrun, _⟩ := delete_row_facts M h3 R FR Pl st hR hnc hncrp j' hj' hg' sp' hword' h0'
  exact hnz j' sp' hj' hg' hword' (Or.inl h0') (hrun.symm.trans hz)

/-- No two inserts share a slot. -/
theorem no_double_insert (j j' : Nat) (hjj : j < j') (hj' : j' < segs)
    (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (hg' : Specie.Machines.OpDigest.opGate t (j' * h + 1) ≠ 0)
    (sp sp' : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp)
    (hword' : Specie.Machines.OpDigest.opWord t (j' * h + 1) = Specie.Protocol.ExecLink.specWord sp')
    (h1 : sp.op = 1 ∨ sp.op = 2 ∨ sp.op = 4) (h1' : sp'.op = 1 ∨ sp'.op = 2 ∨ sp'.op = 4) :
    slotJ t h j ≠ slotJ t h j' := by
  intro heq
  have hnz' := run_nonzero_after_insert M h3 R FR Pl H hP b hlink hncl st hR hnc hncrp hnz j (by omega) hg sp hword h1 (j' - (j + 1)) (by omega)
  rw [show j + 1 + (j' - (j + 1)) = j' by omega, heq] at hnz'
  obtain ⟨_, _, hrun, _⟩ := insert_row_facts M h3 R FR Pl st hR hnc hncrp j' hj' hg' sp' hword' h1'
  exact hnz' hrun

/-- An insert never uses a deleted slot, in either order. -/
theorem no_insert_at_delete (j j' : Nat) (hj : j < segs) (hj' : j' < segs)
    (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (hg' : Specie.Machines.OpDigest.opGate t (j' * h + 1) ≠ 0)
    (sp sp' : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp)
    (hword' : Specie.Machines.OpDigest.opWord t (j' * h + 1) = Specie.Protocol.ExecLink.specWord sp') (h0 : sp.op = 0) (h1' : sp'.op = 1 ∨ sp'.op = 2 ∨ sp'.op = 4) :
    slotJ t h j ≠ slotJ t h j' := by
  intro heq
  obtain ⟨_, hpar, _, _⟩ := delete_row_facts M h3 R FR Pl st hR hnc hncrp j hj hg sp hword h0
  obtain ⟨_, hpar', _, _⟩ := insert_row_facts M h3 R FR Pl st hR hnc hncrp j' hj' hg' sp' hword' h1'
  rw [heq] at hpar
  exact hnz j sp hj hg hword (Or.inl h0) (hpar.symm.trans hpar')

end Induction


theorem flatMap_range_getElem {α β : Type} (f : α → List β) : ∀ (l : List α),
    (List.range l.length).flatMap (fun k => match l[k]? with | some x => f x | none => []) = l.flatMap f
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getElem?_cons_zero, Function.comp_def, List.getElem?_cons_succ]
    rw [flatMap_range_getElem f xs, List.flatMap_cons]

theorem txSpecs_filter_del (H : Prim) (m : Nat) (tx : Tx Sig) :
    ((Specie.Protocol.ExecLink.txSpecs H m tx).filter (fun s => decide (s.op = 0))).map (·.slot) = tx.inputs.map (·.slot) := by
  cases hk : tx.kind <;> simp [Specie.Protocol.ExecLink.txSpecs, hk, List.filter_append, List.filter_map, Function.comp_def]

theorem txSpecs_filter_ins (H : Prim) (m : Nat) (tx : Tx Sig) :
    ((Specie.Protocol.ExecLink.txSpecs H m tx).filter (fun s => decide (s.op = 1 ∨ s.op = 2 ∨ s.op = 4))).map (·.slot) = tx.outputs.map (·.slot) := by
  cases hk : tx.kind <;> simp [Specie.Protocol.ExecLink.txSpecs, hk, List.filter_append, List.filter_map, Function.comp_def]

/-- The consumed slots are the op table's delete slots, in order. -/
theorem consumedSlots_eq (H : Prim) (b : Body Sig) :
    consumedSlots b = ((Specie.Protocol.ExecLink.opSpecs H b).filter (fun s => decide (s.op = 0))).map (·.slot) := by
  unfold Specie.Protocol.ExecLink.opSpecs
  rw [List.filter_append, List.filter_append, List.filter_flatMap, List.filter_map, List.filter_map,
    List.map_append, List.map_append, List.map_flatMap]
  have hm : List.filter ((fun s : Specie.Protocol.ExecLink.OpSpec => decide (s.op = 0)) ∘ fun m : Word × Nat => (⟨2, 0, m.2, m.1, m.1, 0⟩ : Specie.Protocol.ExecLink.OpSpec)) b.matured = [] := by
    apply List.filter_eq_nil_iff.mpr; intro m _; simp
  have hr : List.filter ((fun s : Specie.Protocol.ExecLink.OpSpec => decide (s.op = 0)) ∘ fun r : Release =>
      (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : Specie.Protocol.ExecLink.OpSpec)) b.releases = [] := by
    apply List.filter_eq_nil_iff.mpr; intro r _; simp
  simp only [hm, hr, List.map_nil, List.nil_append, List.append_nil]
  show b.txs.flatMap (fun tx => tx.inputs.map (·.slot)) = _
  rw [← flatMap_range_getElem (fun tx : Tx Sig => tx.inputs.map (·.slot)) b.txs]
  apply congrArg (fun f => List.flatMap f (List.range b.txs.length)); funext k
  cases b.txs[k]? with
  | none => simp
  | some tx => simp only [txSpecs_filter_del]

/-- The written slots are a permutation of the op table's insert slots. -/
theorem writtenSlots_perm (H : Prim) (b : Body Sig) :
    (writtenSlots b).Perm (((Specie.Protocol.ExecLink.opSpecs H b).filter (fun s => decide (s.op = 1 ∨ s.op = 2 ∨ s.op = 4))).map (·.slot)) := by
  have hR : ((Specie.Protocol.ExecLink.opSpecs H b).filter (fun s => decide (s.op = 1 ∨ s.op = 2 ∨ s.op = 4))).map (·.slot)
      = b.matured.map (·.2) ++ b.txs.flatMap (fun tx => tx.outputs.map (·.slot)) ++ b.releases.map (·.slot) := by
    unfold Specie.Protocol.ExecLink.opSpecs
    rw [List.filter_append, List.filter_append, List.filter_flatMap, List.filter_map, List.filter_map,
      List.map_append, List.map_append, List.map_flatMap]
    have hm : List.filter ((fun s : Specie.Protocol.ExecLink.OpSpec => decide (s.op = 1 ∨ s.op = 2 ∨ s.op = 4)) ∘ fun m : Word × Nat => (⟨2, 0, m.2, m.1, m.1, 0⟩ : Specie.Protocol.ExecLink.OpSpec)) b.matured = b.matured := by
      apply List.filter_eq_self.mpr; intro m _; simp
    have hr : List.filter ((fun s : Specie.Protocol.ExecLink.OpSpec => decide (s.op = 1 ∨ s.op = 2 ∨ s.op = 4)) ∘ fun r : Release =>
        (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : Specie.Protocol.ExecLink.OpSpec)) b.releases = b.releases := by
      apply List.filter_eq_self.mpr; intro r _; simp
    rw [hm, hr]
    congr 1
    · congr 1
      · simp
      · rw [← flatMap_range_getElem (fun tx : Tx Sig => tx.outputs.map (·.slot)) b.txs]
        apply congrArg (fun f => List.flatMap f (List.range b.txs.length)); funext k
        cases b.txs[k]? with
        | none => simp
        | some tx => simp only [txSpecs_filter_ins]
    · simp
  rw [hR]
  simp only [writtenSlots]
  exact List.perm_append_comm.append_right _

/-- A filtered map is duplicate-free when any two selected positions map differently. -/
theorem nodup_filter_map_of_pairwise {α β : Type} (p : α → Bool) (f : α → β) : ∀ (l : List α),
    (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → p (l[i]'hi) = true → p (l[j]'hj) = true → f (l[i]'hi) ≠ f (l[j]'hj)) →
    ((l.filter p).map f).Nodup
  | [], _ => by simp
  | x :: xs, hpw => by
    have ih := nodup_filter_map_of_pairwise p f xs (fun i j hi hj hij hpi hpj =>
      hpw (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) (by simpa using hpi) (by simpa using hpj))
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hmem
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
      obtain ⟨hyxs, hpy⟩ := List.mem_filter.mp hy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyxs
      exact hpw 0 (j + 1) (by simp) (by simpa using hj) (by omega) (by simpa using hx) (by simpa using hpy) (by simpa using hfy.symm)
    · rw [List.filter_cons_of_neg (by simpa using hx)]; exact ih

/-- Two positions of the op table are two distinct op rows. -/
theorem rows_of_positions (M : ModPremises t segs h E P) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b) (i i' : Nat) (hi : i < (Specie.Protocol.ExecLink.opSpecs H b).length) (hi' : i' < (Specie.Protocol.ExecLink.opSpecs H b).length) (hne : i ≠ i') :
    ∃ j j', j < segs ∧ j' < segs ∧ j ≠ j' ∧ Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 ∧ Specie.Machines.OpDigest.opGate t (j' * h + 1) ≠ 0
      ∧ Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord (Specie.Protocol.ExecLink.opSpecs H b)[i]
      ∧ Specie.Machines.OpDigest.opWord t (j' * h + 1) = Specie.Protocol.ExecLink.specWord (Specie.Protocol.ExecLink.opSpecs H b)[i'] := by
  have h2 := M.layout.two_le
  obtain ⟨j, hj, hg, hpos, hw, _⟩ := Specie.Machines.DigestStructural.segment_at_position M H hP b hlink hncl i hi
  obtain ⟨j', hj', hg', hpos', hw', _⟩ := Specie.Machines.DigestStructural.segment_at_position M H hP b hlink hncl i' hi'
  refine ⟨j, j', Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hj (by omega)), Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hj' (by omega)), ?_, hg, hg', hw, hw'⟩
  intro e; subst e; exact hne (hpos.symm.trans hpos')

section Wire
variable (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
  (Pl : SatAll t Specie.Machines.TxToState.placementGates) (H : Prim) (hP : H.P = P) (b : Body Sig)
  (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
  (st : State) (hR : (fun i : Fin 12 => t.pub_ i) = Specie.Machines.Merkle.merkle P (h - 2) st)
  (hnc : ¬ RunPathCollision t P h st segs) (hncrp : ¬ RpPathCollision t P h st segs)
  (hnz : ∀ m sp, m < segs → Specie.Machines.OpDigest.opGate t (m * h + 1) ≠ 0 → Specie.Machines.OpDigest.opWord t (m * h + 1) = Specie.Protocol.ExecLink.specWord sp →
    (sp.op = 0 ∨ sp.op = 1 ∨ sp.op = 2 ∨ sp.op = 4) → segC P t h m ≠ ZERO)
include M h3 R FR Pl hP hlink hncl hR hnc hncrp hnz

/-- The consumed slots have no duplicate. -/
theorem consumed_nodup : (consumedSlots b).Nodup := by
  rw [consumedSlots_eq H b]
  apply nodup_filter_map_of_pairwise
  intro i i' hi hi' hlt hp hp' heq
  obtain ⟨j, j', hjlt, hjlt', hne, hg, hg', hw, hw'⟩ := rows_of_positions M H hP b hlink hncl i i' hi hi' (by omega)
  have hp0 : (Specie.Protocol.ExecLink.opSpecs H b)[i].op = 0 := by simpa using hp
  have hp0' : (Specie.Protocol.ExecLink.opSpecs H b)[i'].op = 0 := by simpa using hp'
  have hs := (delete_row_facts M h3 R FR Pl st hR hnc hncrp j hjlt hg _ hw hp0).1
  have hs' := (delete_row_facts M h3 R FR Pl st hR hnc hncrp j' hjlt' hg' _ hw' hp0').1
  rcases Nat.lt_or_gt_of_ne hne with hjj | hjj
  · exact no_double_delete M h3 R FR Pl H hP b hlink hncl st hR hnc hncrp hnz j j' hjj hjlt' hg hg' _ _ hw hw' hp0 hp0' (by rw [hs, hs']; exact heq)
  · exact no_double_delete M h3 R FR Pl H hP b hlink hncl st hR hnc hncrp hnz j' j hjj hjlt hg' hg _ _ hw' hw hp0' hp0 (by rw [hs', hs]; exact heq.symm)

/-- The written slots have no duplicate. -/
theorem written_nodup : (writtenSlots b).Nodup := by
  rw [(writtenSlots_perm H b).nodup_iff]
  apply nodup_filter_map_of_pairwise
  intro i i' hi hi' hlt hp hp' heq
  obtain ⟨j, j', hjlt, hjlt', hne, hg, hg', hw, hw'⟩ := rows_of_positions M H hP b hlink hncl i i' hi hi' (by omega)
  have hp1 : (Specie.Protocol.ExecLink.opSpecs H b)[i].op = 1 ∨ (Specie.Protocol.ExecLink.opSpecs H b)[i].op = 2 ∨ (Specie.Protocol.ExecLink.opSpecs H b)[i].op = 4 := by simpa using hp
  have hp1' : (Specie.Protocol.ExecLink.opSpecs H b)[i'].op = 1 ∨ (Specie.Protocol.ExecLink.opSpecs H b)[i'].op = 2 ∨ (Specie.Protocol.ExecLink.opSpecs H b)[i'].op = 4 := by simpa using hp'
  have hs := (insert_row_facts M h3 R FR Pl st hR hnc hncrp j hjlt hg _ hw hp1).1
  have hs' := (insert_row_facts M h3 R FR Pl st hR hnc hncrp j' hjlt' hg' _ hw' hp1').1
  rcases Nat.lt_or_gt_of_ne hne with hjj | hjj
  · exact no_double_insert M h3 R FR Pl H hP b hlink hncl st hR hnc hncrp hnz j j' hjj hjlt' hg hg' _ _ hw hw' hp1 hp1' (by rw [hs, hs']; exact heq)
  · exact no_double_insert M h3 R FR Pl H hP b hlink hncl st hR hnc hncrp hnz j' j hjj hjlt hg' hg _ _ hw' hw hp1' hp1 (by rw [hs', hs]; exact heq.symm)

/-- No insertion uses a consumed slot: outputs, matured coins and releases alike. -/
theorem written_not_consumed : ∀ s ∈ writtenSlots b, s ∉ consumedSlots b := by
  intro s hs hc
  rw [(writtenSlots_perm H b).mem_iff] at hs
  rw [consumedSlots_eq H b] at hc
  obtain ⟨y, hy, hys⟩ := List.mem_map.mp hs
  obtain ⟨hyl, hpy⟩ := List.mem_filter.mp hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyl
  obtain ⟨z, hz, hzs⟩ := List.mem_map.mp hc
  obtain ⟨hzl, hpz⟩ := List.mem_filter.mp hz
  obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp hzl
  have hne : i ≠ i' := by
    intro e; subst e; simp at hpy hpz; omega
  obtain ⟨j, j', hjlt, hjlt', _, hg, hg', hw, hw'⟩ := rows_of_positions M H hP b hlink hncl i i' hi hi' hne
  have hp1 : (Specie.Protocol.ExecLink.opSpecs H b)[i].op = 1 ∨ (Specie.Protocol.ExecLink.opSpecs H b)[i].op = 2 ∨ (Specie.Protocol.ExecLink.opSpecs H b)[i].op = 4 := by simpa using hpy
  have hp0 : (Specie.Protocol.ExecLink.opSpecs H b)[i'].op = 0 := by simpa using hpz
  have hsi := (insert_row_facts M h3 R FR Pl st hR hnc hncrp j hjlt hg _ hw hp1).1
  have hsd := (delete_row_facts M h3 R FR Pl st hR hnc hncrp j' hjlt' hg' _ hw' hp0).1
  exact no_insert_at_delete M h3 R FR Pl H hP b hlink hncl st hR hnc hncrp hnz j' j hjlt' hjlt hg' hg _ _ hw' hw hp0 hp1
    (by rw [hsd, hsi, hzs, hys])

end Wire


/-- Bridge selectors of an op row: off for ops 0, 1, 2; SREL = 1 for a release. -/
theorem bridge_flags_of_op (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) :
    ((sp.op = 0 ∨ sp.op = 1 ∨ sp.op = 2) → t.main (j * h + 1) 4375 = 0 ∧ t.main (j * h + 1) 4374 = 0 ∧ t.main (j * h + 1) 4376 = 0)
    ∧ (sp.op = 4 → t.main (j * h + 1) 4375 = 1 ∧ t.main (j * h + 1) 4374 = 0 ∧ t.main (j * h + 1) 4376 = 0) := by
  have S := parseSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hT := hT M
  have h2 := M.layout.two_le
  have hr1 : j * h + 1 < t.T := by omega
  obtain ⟨ha, hp6, hs2, hj1⟩ := op_seg_class M j hj hg
  obtain ⟨hopt, _, _⟩ := opWord_limbs t (j * h + 1) sp hword
  obtain ⟨_, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h + 1) hr1
  have hsum := (Specie.Machines.Grammar.one_hot S.bools S.partition (j * h + 1) hr1).2.1 ha
  have hrel := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (j * h + 1) hr1).2
  simp only [Specie.Machines.OpDigest.opType, hp6, hs2] at hopt
  have hdec := optype_lemma _ _ _ _ _ _ bi bm bl brel bg bd hsum hrel (sp.op : Int) (by rw [← hopt]; ring)
  refine ⟨fun h012 => ?_, fun h4 => ?_⟩
  · rcases hdec with ⟨_, _, _, _, l, g, r⟩ | ⟨_, _, r, _, _, l, g⟩ | ⟨_, _, _, _, l, g, r⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩
    · exact ⟨r, l, g⟩
    · exact ⟨r, l, g⟩
    · exact ⟨r, l, g⟩
    all_goals (exfalso; rcases h012 with e | e | e <;> rw [e] at o <;> norm_num at o)
  · rcases hdec with ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨_, _, r, _, _, l, g⟩ | ⟨o, _⟩
    all_goals (first | exact ⟨r, l, g⟩ | (exfalso; rw [h4] at o; norm_num at o))

/-- Every op segment's leaf commitment is non-ZERO, from the wire's non-zero commitment rules. -/
theorem segC_nonzero (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (Od : Specie.Machines.OpDigest.OdSat t) (RP : RelPairFaithful t P)
    (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
    (hncrel : ¬ RelPairCollision t P H h segs b)
    (hin : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ inp ∈ tx.inputs, commit H inp.coin ≠ ZERO)
    (hout : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ o ∈ tx.outputs, commit H o.coin ≠ ZERO)
    (hmat : ∀ m ∈ b.matured, m.1 ≠ ZERO) (hrel : ∀ r ∈ b.releases, commit H (releaseCoin H r) ≠ ZERO) :
    ∀ m sp, m < segs → Specie.Machines.OpDigest.opGate t (m * h + 1) ≠ 0 → Specie.Machines.OpDigest.opWord t (m * h + 1) = Specie.Protocol.ExecLink.specWord sp →
      (sp.op = 0 ∨ sp.op = 1 ∨ sp.op = 2 ∨ sp.op = 4) → segC P t h m ≠ ZERO := by
  intro m sp hm hg hword hop
  have hj : (m + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hm
  have hT := hT M
  have h2 := M.layout.two_le
  have hhs : (m + 1) * h = m * h + h := Nat.succ_mul m h
  have hr1 : m * h + 1 < t.T := by omega
  obtain ⟨hi, hw', hr'⟩ := Specie.Machines.DigestStructural.spec_at_segment M H hP b hlink hncl m hj hg
  set sp' := (Specie.Protocol.ExecLink.opSpecs H b)[(opSegs t h m).length] with hsp'
  have hmem : sp' ∈ Specie.Protocol.ExecLink.opSpecs H b := List.getElem_mem hi
  have hopeq : sp'.op = sp.op := by
    have e1 := (opWord_limbs t (m * h + 1) sp hword).1
    have e2 := (opWord_limbs t (m * h + 1) sp' hw').1
    exact_mod_cast e2.symm.trans e1
  have hC : word t (m * h + 1) 263 = segC P t h m := (Specie.Machines.StateRail.leaf_commitments M.layout (AuthModP.perm_rail M) (railSat M) h3 m hj hT).2.2.1
  have hsel := Specie.Machines.OpDigest.rightb_sel Od (m * h + 1) hr1
  have hflags := bridge_flags_of_op M m hj hg sp' hw'
  have hrightC : (sp'.op = 0 ∨ sp'.op = 1 ∨ sp'.op = 2) → segC P t h m = sp'.right := by
    intro h012
    obtain ⟨r0, l0, g0⟩ := hflags.1 h012
    rw [← hr', hsel, ← hC]; funext i; simp [word, r0, l0, g0]
  rcases hop with h0 | h1 | h2' | h4
  · rw [← hopeq] at h0
    obtain ⟨k, tx, htx, inp, hinp, hspec⟩ := Specie.Protocol.ExecLink.spec_of_op0 H b sp' hmem h0
    rw [hrightC (Or.inl h0), hspec]; exact hin k tx htx inp hinp
  · rw [← hopeq] at h1
    obtain ⟨k, tx, htx, o, ho, hspec⟩ := Specie.Protocol.ExecLink.spec_of_op1 H b sp' hmem h1
    rw [hrightC (Or.inr (Or.inl h1)), hspec]; exact hout k tx htx o ho
  · rw [← hopeq] at h2'
    obtain ⟨mc, hmc, hspec⟩ := Specie.Protocol.ExecLink.spec_of_op2 H b sp' hmem h2'
    rw [hrightC (Or.inr (Or.inr h2')), hspec]; exact hmat mc hmc
  · rw [← hopeq] at h4
    obtain ⟨r, hr, hspec⟩ := Specie.Protocol.ExecLink.spec_of_op4 H b sp' hmem h4
    obtain ⟨r1, l0, g0⟩ := hflags.2 h4
    have hpair : P (segC P t h m) (word t (m * h + 1) 2216) = H.P (commit H (releaseCoin H r)) r.nf := by
      have e : word t (m * h + 1) 1018 = word t (m * h + 1) 2634 := by
        rw [hsel]; funext i; simp [word, r1, l0, g0]
      rw [← hC, ← RP.rel (m * h + 1) hr1, ← e, hr', hspec]
    intro hz
    apply hncrel
    refine ⟨m, r, hr, hj, hpair, Or.inl ?_⟩
    show segC P t h m ≠ commit H (releaseCoin H r)
    rw [hz]; exact fun h => hrel r hr h.symm

end Specie.Machines.SlotUniqueness
