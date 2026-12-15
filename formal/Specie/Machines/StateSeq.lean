import Specie.Machines.TxToState
import Specie.Protocol.ExecLink
import Specie.Machines.Merkle
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
State sequence: the running root of a block trace is the Merkle root of the running slot map.
Each real segment writes its new rail leaf at the slot its path walks (`stSeq`). The rail's
per-segment transition plus `Specie.Machines.Merkle.path_update` carry `roots j = merkle (stSeq j)`
from the public start root (segment 0) to the end root, unless some segment's path is a concrete
Merkle collision against the running map (`RunPathCollision`).
The per-segment effect (`stSeq_step`): a delete clears the walked slot, an insert or matured
insert writes its commitment, and every other segment (coinbase, lock, register, inactive)
leaves the map unchanged. The final theorems tie the map to the wire fold of the op table.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.StateSeq

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Layout Specie.Protocol Specie.Machines.LiftCore

variable {t : Trace} {P : Word → Word → Word} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}

/-- The new-leaf coefficient is boolean under the op-class one-hot (integer arithmetic). -/
theorem coef01 (i p s m d l g : Int) (bi : i = 0 ∨ i = 1) (bp : p = 0 ∨ p = 1) (bs : s = 0 ∨ s = 1) (bm : m = 0 ∨ m = 1)
    (bd : d = 0 ∨ d = 1) (bl : l = 0 ∨ l = 1) (bg : g = 0 ∨ g = 1)
    (hsi : s * (1 - i) = 0) (hcb : p * (1 - i) = 0) (hcx : p * s = 0) (hsum : d + i + l + g + m = 1) :
    i - p - s + m = 0 ∨ i - p - s + m = 1 := by
  rcases bi with rfl | rfl <;> rcases bp with rfl | rfl <;> rcases bs with rfl | rfl <;> rcases bm with rfl | rfl <;>
    rcases bd with rfl | rfl <;> rcases bl with rfl | rfl <;> rcases bg with rfl | rfl <;> omega

/-- With the op gate off on an active row the segment is a coinbase: no delete or insert fires. -/
theorem gate0_lemma (i p q m d l g : Int) (bi : i = 0 ∨ i = 1) (bp : p = 0 ∨ p = 1) (bq : q = 0 ∨ q = 1) (bm : m = 0 ∨ m = 1)
    (bd : d = 0 ∨ d = 1) (bl : l = 0 ∨ l = 1) (bg : g = 0 ∨ g = 1)
    (hsi : q * (1 - i) = 0) (hcb : p * (1 - i) = 0) (hsum : d + i + l + g + m = 1) (hgate : 1 - p - q = 0) :
    d ≠ 1 ∧ i - p - q + m ≠ 1 := by
  rcases bi with rfl | rfl <;> rcases bp with rfl | rfl <;> rcases bq with rfl | rfl <;> rcases bm with rfl | rfl <;>
    rcases bd with rfl | rfl <;> rcases bl with rfl | rfl <;> rcases bg with rfl | rfl <;> omega

/-- The slot that segment j's rail path walks. -/
def slotJ (t : Trace) (h j : Nat) : Nat := Specie.Machines.Merkle.idx (Specie.Machines.StateRail.bits t j h) (h - 2)

/-- The running slot map after the first j segments, each writing its new rail leaf. -/
def stSeq (t : Trace) (h : Nat) (st : State) : Nat → State
  | 0 => st
  | j + 1 => fun k => if k = slotJ t h j then Specie.Machines.StateRail.leafNew t j h else stSeq t h st j k

/-- Some real segment's previous-root path is a Merkle collision against the parent map. -/
def RpPathCollision (t : Trace) (P : Word → Word → Word) (h : Nat) (st : State) (segs : Nat) : Prop :=
  ∃ j, j < segs ∧ Specie.Machines.Merkle.PathCollision P (Specie.Machines.RprevRail.rpLeaf t j h) (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) st 0 (h - 2)

/-- Some real segment's rail path is a Merkle collision against the running map it enters. -/
def RunPathCollision (t : Trace) (P : Word → Word → Word) (h : Nat) (st : State) (segs : Nat) : Prop :=
  ∃ j, j < segs ∧ Specie.Machines.Merkle.PathCollision P (Specie.Machines.StateRail.leafOld t j h) (Specie.Machines.StateRail.sibs t j h) (Specie.Machines.StateRail.bits t j h) (stSeq t h st j) 0 (h - 2)

/-- The running root is the root of the running map; each old leaf is what the map holds. -/
theorem roots_are_stSeq (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (st : State)
    (hR : (fun i : Fin 12 => t.pub_ i) = Specie.Machines.Merkle.merkle P (h - 2) st) (hnc : ¬ RunPathCollision t P h st segs) :
    ∀ j, j ≤ segs → Specie.Machines.StateRail.roots t P h j = Specie.Machines.Merkle.merkle P (h - 2) (stSeq t h st j)
      ∧ (j < segs → Specie.Machines.StateRail.leafOld t j h = stSeq t h st j (slotJ t h j)) := by
  have hT := hT M
  have hpos : 0 < segs := Nat.pos_of_ne_zero (fun h0 => by have := M.hpos; rw [h0, Nat.zero_mul] at this; omega)
  have hb : ∀ j, j < segs → ∀ l, l < h - 2 → Specie.Machines.StateRail.bits t j h l = 0 ∨ Specie.Machines.StateRail.bits t j h l = 1 :=
    fun j hj l hl => Specie.Protocol.ExecLink.bit01 M j (Nat.mul_le_mul_right h hj) l (by omega)
  have hnc' : ∀ j, j < segs → ¬ Specie.Machines.Merkle.PathCollision P (Specie.Machines.StateRail.leafOld t j h) (Specie.Machines.StateRail.sibs t j h) (Specie.Machines.StateRail.bits t j h) (stSeq t h st j) 0 (h - 2) :=
    fun j hj hc => hnc ⟨j, hj, hc⟩
  have hold := (Specie.Machines.StateRail.state_transition M.layout (AuthModP.perm_rail M) (railSat M) h3 hT hpos).1
  intro j; induction j with
  | zero =>
    intro _
    refine ⟨by simpa [Specie.Machines.StateRail.roots, stSeq] using hR, ?_⟩
    intro h0
    rcases Specie.Machines.Merkle.path_opens (Specie.Machines.StateRail.leafOld t 0 h) (Specie.Machines.StateRail.sibs t 0 h) (Specie.Machines.StateRail.bits t 0 h) st (h - 2) (hb 0 h0)
        (by have := hold 0 h0; simp only [Specie.Machines.StateRail.roots] at this; rw [hR] at this; exact this) with he | hc
    · exact he
    · exact absurd hc (hnc' 0 h0)
  | succ j ih =>
    intro hj
    obtain ⟨ihr, _⟩ := ih (by omega)
    have hupd := Specie.Machines.Merkle.path_update (Specie.Machines.StateRail.leafOld t j h) (Specie.Machines.StateRail.leafNew t j h) (Specie.Machines.StateRail.sibs t j h) (Specie.Machines.StateRail.bits t j h)
      (stSeq t h st j) (h - 2) (hb j (by omega)) (by rw [← ihr]; exact hold j (by omega)) (hnc' j (by omega))
    have hroot : Specie.Machines.StateRail.roots t P h (j + 1) = Specie.Machines.Merkle.merkle P (h - 2) (stSeq t h st (j + 1)) := by
      simp only [Specie.Machines.StateRail.roots, Specie.Machines.StateRail.newRoot, stSeq, slotJ]; exact hupd
    refine ⟨hroot, ?_⟩
    intro hj1
    rcases Specie.Machines.Merkle.path_opens (Specie.Machines.StateRail.leafOld t (j + 1) h) (Specie.Machines.StateRail.sibs t (j + 1) h) (Specie.Machines.StateRail.bits t (j + 1) h) (stSeq t h st (j + 1)) (h - 2)
        (hb (j + 1) hj1) (by rw [← hroot]; exact hold (j + 1) hj1) with he | hc
    · exact he
    · exact absurd hc (hnc' (j + 1) hj1)

/-- The rail's old and new leaves on a real segment, in terms of the op row's selectors. -/
theorem seg_leaves (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    Specie.Machines.StateRail.leafOld t j h = (fun i : Fin 12 => t.main (j * h + 1) c_DEL * t.main (j * h + 1) c_ISACT
        * P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) i)
    ∧ Specie.Machines.StateRail.leafNew t j h = (fun i : Fin 12 =>
        (t.main (j * h + 1) c_INS - t.pp (j * h + 1) 32 - t.main (j * h + 1) c_SCB2 + t.main (j * h + 1) c_MAT) * t.main (j * h + 1) c_ISACT
        * P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) i) := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by
    rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have lc := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 j hj hT
  have hC := lc.2.2.1
  have hdcm1 : t.main (j * h + 1) c_DCM1 = t.main (j * h + 1) c_DEL := by
    have hg := ((sat_op_selectors M) Specie.Extracted.OpSelectors.ogc5 (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])).row (j * h + 1) (by omega)
    simp only [Specie.Extracted.OpSelectors.ogc5, hsc1] at hg; linarith
  have hsicm1 : t.main (j * h + 1) c_ICM1 = t.main (j * h + 1) c_INS := by
    have hg := ((sat_op_selectors_direct M) Specie.Extracted.OpSelectors.ogc6 (by simp)).row (j * h + 1) (by omega)
    simp only [Specie.Extracted.OpSelectors.ogc6, hsc1] at hg; linarith
  have hmatc1 : t.main (j * h + 1) c_MATC1 = t.main (j * h + 1) c_MAT := by
    have hg := ((sat_op_selectors M) Specie.Extracted.OpSelectors.ogc9 (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])).row (j * h + 1) (by omega)
    simp only [Specie.Extracted.OpSelectors.ogc9, hsc1] at hg; linarith
  have hscb2c1 : t.main (j * h + 1) c_SCB2C1 = t.main (j * h + 1) c_SCB2 := by
    have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477
      (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (j * h + 1) (by omega)
    simp only [Specie.Extracted.OpStructure.ogc477, hsc1] at hg; linarith
  constructor
  · rw [lc.2.2.2]; funext i; rw [hdcm1, ← hC]
  · have hn := Specie.Machines.StateRail.new_leaf_seed (railSat M) (j * h + 1) (by omega) hsc1
    show word t (j * h + 2) 60 = _
    rw [show j * h + 2 = j * h + 1 + 1 by omega, hn]
    funext i; rw [hsicm1, hmatc1, hscb2c1, ← hC]; rfl

/-- Per-segment effect: delete clears the slot, insert writes the commitment, else unchanged. -/
theorem stSeq_step (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (st : State)
    (hR : (fun i : Fin 12 => t.pub_ i) = Specie.Machines.Merkle.merkle P (h - 2) st) (hnc : ¬ RunPathCollision t P h st segs)
    (j : Nat) (hj : j < segs) :
    (t.main (j * h + 1) c_DEL = 1 ∧ t.main (j * h + 1) c_ISACT = 1 ∧ stSeq t h st (j + 1) = (stSeq t h st j).clear (slotJ t h j))
    ∨ ((t.main (j * h + 1) c_INS - t.pp (j * h + 1) 32 - t.main (j * h + 1) c_SCB2 + t.main (j * h + 1) c_MAT) * t.main (j * h + 1) c_ISACT = 1
        ∧ t.main (j * h + 1) c_DEL = 0
        ∧ stSeq t h st (j + 1) = (stSeq t h st j).write (slotJ t h j) (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)))
    ∨ (¬ (t.main (j * h + 1) c_DEL = 1 ∧ t.main (j * h + 1) c_ISACT = 1)
        ∧ (t.main (j * h + 1) c_INS - t.pp (j * h + 1) 32 - t.main (j * h + 1) c_SCB2 + t.main (j * h + 1) c_MAT) * t.main (j * h + 1) c_ISACT ≠ 1
        ∧ stSeq t h st (j + 1) = stSeq t h st j) := by
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have hjh : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hj
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hr1 : j * h + 1 < t.T := by omega
  obtain ⟨hold, hnew⟩ := seg_leaves M h3 j hjh
  have hopen := (roots_are_stSeq M h3 st hR hnc j (le_of_lt hj)).2 hj
  obtain ⟨ba, bd, bi, bm, bl, _, bg⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h + 1) hr1
  have hoh := Specie.Machines.Grammar.one_hot S.bools S.partition (j * h + 1) hr1
  have b2 := (bools M).b 4608 (by decide) (j * h + 1) hr1
  have b6 := (canon M).pp01 (j * h + 1) 6 (by decide)
  have hsi := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (j * h + 1) hr1).1
  have hcb := Specie.Machines.DerivedRanges.cb_ins (canon M) (bools M) M.deriv (j * h + 1) hr1
  have hcx := (Specie.Machines.DerivedRanges.cb_excl (canon M) (bools M) M.layout M.deriv (j * h + 1) hr1).2.2
  have h32 : t.pp (j * h + 1) 32 = t.pp (j * h + 1) 6 := by
    rw [M.layout.scbc1, M.layout.scb]
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.zero_mul, Nat.zero_add]; rw [if_pos (by constructor <;> first | trivial | omega), if_pos (by omega)]
    · have := Nat.mul_le_mul_right h (show 1 ≤ j by omega)
      rw [if_neg (by omega), if_neg (by omega)]
  have hstep : stSeq t h st (j + 1) = fun k => if k = slotJ t h j then Specie.Machines.StateRail.leafNew t j h else stSeq t h st j k := rfl
  by_cases hdel : t.main (j * h + 1) c_DEL = 1 ∧ t.main (j * h + 1) c_ISACT = 1
  · left
    refine ⟨hdel.1, hdel.2, ?_⟩
    have hsum := hoh.2.1 hdel.2
    rw [hdel.1] at hsum
    have hins : t.main (j * h + 1) c_INS = 0 := by
      rcases bi with h0 | h1
      · exact h0
      · exfalso; rcases bm with m0 | m1 <;> rcases bl with l0 | l1 <;> rcases bg with g0 | g1 <;> linarith
    have hmat : t.main (j * h + 1) c_MAT = 0 := by
      rcases bm with m0 | m1
      · exact m0
      · exfalso; rcases bl with l0 | l1 <;> rcases bg with g0 | g1 <;> linarith
    have hs2 : t.main (j * h + 1) c_SCB2 = 0 := by
      rcases b2 with s0 | s1
      · exact s0
      · rw [s1, hins] at hsi; norm_num at hsi
    have hp6 : t.pp (j * h + 1) 6 = 0 := by
      rcases b6 with p0 | p1
      · exact p0
      · rw [p1, hins] at hcb; norm_num at hcb
    have hz : Specie.Machines.StateRail.leafNew t j h = ZERO := by
      rw [hnew]; funext i; simp [hins, hmat, hs2, hp6, h32, ZERO]
    rw [hstep, hz]; rfl
  · by_cases hins : (t.main (j * h + 1) c_INS - t.pp (j * h + 1) 32 - t.main (j * h + 1) c_SCB2 + t.main (j * h + 1) c_MAT) * t.main (j * h + 1) c_ISACT = 1
    · right; left
      refine ⟨hins, ?_, ?_⟩
      · by_contra hd
        have hd1 : t.main (j * h + 1) c_DEL = 1 := by rcases bd with d0 | d1 <;> [exact absurd d0 hd; exact d1]
        have ha1 : t.main (j * h + 1) c_ISACT = 1 := by
          rcases ba with a0 | a1
          · rw [a0, mul_zero] at hins; norm_num at hins
          · exact a1
        exact hdel ⟨hd1, ha1⟩
      · have hc : Specie.Machines.StateRail.leafNew t j h = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) := by
          rw [hnew]; funext i; rw [hins]; ring
        rw [hstep, hc]; rfl
    · right; right
      refine ⟨hdel, hins, ?_⟩
      have hcoef0 : (t.main (j * h + 1) c_INS - t.pp (j * h + 1) 32 - t.main (j * h + 1) c_SCB2 + t.main (j * h + 1) c_MAT) * t.main (j * h + 1) c_ISACT = 0 := by
        rcases ba with a0 | a1
        · rw [a0]; ring
        · rw [a1, mul_one] at hins ⊢
          have hsum := hoh.2.1 a1
          rw [h32] at hins ⊢
          rcases coef01 _ _ _ _ _ _ _ bi b6 b2 bm bd bl bg hsi hcb hcx hsum with h0 | h1
          · exact h0
          · exact absurd h1 hins
      have hdel0 : t.main (j * h + 1) c_DEL * t.main (j * h + 1) c_ISACT = 0 := by
        rcases bd with d0 | d1
        · rw [d0]; ring
        · rcases ba with a0 | a1
          · rw [a0]; ring
          · exact absurd ⟨d1, a1⟩ hdel
      have hz : Specie.Machines.StateRail.leafNew t j h = ZERO := by rw [hnew]; funext i; rw [hcoef0]; simp [ZERO]
      have hz' : Specie.Machines.StateRail.leafOld t j h = ZERO := by rw [hold]; funext i; rw [hdel0]; simp [ZERO]
      rw [hstep, hz]; funext k
      by_cases hk : k = slotJ t h j
      · rw [if_pos hk, hk, ← hopen, hz']
      · rw [if_neg hk]

/-- Off a segment's commit-row-1 the op gate vanishes. -/
theorem opGate_off (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (r : Nat) (hr0 : j * h ≤ r) (hr1 : r < (j + 1) * h) (hne : r ≠ j * h + 1) : Specie.Machines.OpDigest.opGate t r = 0 := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hp1 : t.pp r 1 = 0 := by
    rw [L.sc1]; rw [if_neg]; intro hc
    have hr : r = (r - j * h) + j * h := by omega
    rw [hr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hc; omega
  have hp32 : t.pp r 32 = 0 := by
    rw [L.scbc1]; rw [if_neg]; intro hc
    have := hc.1
    by_cases hj0 : j = 0
    · subst hj0; omega
    · have := Nat.mul_le_mul_right h (show 1 ≤ j by omega); omega
  have h4824 : t.main r c_SCB2C1 = 0 := by
    have hg := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477
      (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row r (by omega)
    simp only [Specie.Extracted.OpStructure.ogc477, hp1] at hg; linarith
  simp only [Specie.Machines.OpDigest.opGate, hp1, hp32, h4824]; ring

/-- The op rows up to a segment boundary: one candidate row per segment. -/
theorem opRows_seg (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) :
    Specie.Protocol.ExecLink.opRows t ((j + 1) * h) = Specie.Protocol.ExecLink.opRows t (j * h) ++ (if Specie.Machines.OpDigest.opGate t (j * h + 1) = 0 then [] else [j * h + 1]) := by
  have h19 := M.h19
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hoff := opGate_off M j hj
  have hrest : ∀ m, 2 ≤ m → m ≤ h → Specie.Protocol.ExecLink.opRows t (j * h + m) = Specie.Protocol.ExecLink.opRows t (j * h + 2) := by
    intro m; induction m with
    | zero => intro h2; omega
    | succ m ih =>
      intro h2 hm
      by_cases hm2 : m + 1 = 2
      · rw [hm2]
      · rw [show j * h + (m + 1) = (j * h + m) + 1 by ring,
          show Specie.Protocol.ExecLink.opRows t ((j * h + m) + 1) = Specie.Protocol.ExecLink.opRows t (j * h + m) ++ (if Specie.Machines.OpDigest.opGate t (j * h + m) = 0 then [] else [j * h + m]) from rfl]
        rw [ih (by omega) (by omega), if_pos (hoff (j * h + m) (by omega) (by omega) (by omega)), List.append_nil]
  rw [hhs, hrest h (by omega) le_rfl]
  have e2 : Specie.Protocol.ExecLink.opRows t (j * h + 2) = Specie.Protocol.ExecLink.opRows t (j * h) ++ (if Specie.Machines.OpDigest.opGate t (j * h) = 0 then [] else [j * h])
      ++ (if Specie.Machines.OpDigest.opGate t (j * h + 1) = 0 then [] else [j * h + 1]) := by
    rw [show j * h + 2 = (j * h + 1) + 1 from rfl]
    simp only [Specie.Protocol.ExecLink.opRows]
  rw [e2, if_pos (hoff (j * h) le_rfl (by omega) (by omega)), List.append_nil]

/-- The op segments below n: those whose commit-row-1 carries the op gate. -/
def opSegs (t : Trace) (h : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => opSegs t h n ++ (if Specie.Machines.OpDigest.opGate t (n * h + 1) = 0 then [] else [n])

theorem opRows_eq_opSegs (M : ModPremises t segs h E P) : ∀ n, n ≤ segs →
    Specie.Protocol.ExecLink.opRows t (n * h) = (opSegs t h n).map (fun j => j * h + 1) := by
  intro n; induction n with
  | zero => intro _; simp [Specie.Protocol.ExecLink.opRows, opSegs]
  | succ n ih =>
    intro hn
    rw [opRows_seg M n (Nat.mul_le_mul_right h hn), ih (by omega)]
    simp only [opSegs, List.map_append]
    split_ifs <;> simp

/-- The op rows of the whole trace are those of the real segments. -/
theorem opRows_real (M : ModPremises t segs h E P) : Specie.Protocol.ExecLink.opRows t (t.T - 1) = Specie.Protocol.ExecLink.opRows t (segs * h) := by
  have hpad := M.hpad
  have hoff : ∀ r, segs * h ≤ r → r < t.T → Specie.Machines.OpDigest.opGate t r = 0 := by
    intro r hr hrT
    have ha := Specie.Machines.DerivedRanges.isact_tail (canon M) M.layout M.deriv M.hpos (r - segs * h) (by omega)
    rw [show segs * h + (r - segs * h) = r by omega] at ha
    simp only [Specie.Machines.OpDigest.opGate, ha]; ring
  have key : ∀ m, segs * h + m ≤ t.T - 1 → Specie.Protocol.ExecLink.opRows t (segs * h + m) = Specie.Protocol.ExecLink.opRows t (segs * h) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [show segs * h + (m + 1) = (segs * h + m) + 1 by ring]
      simp only [Specie.Protocol.ExecLink.opRows]
      rw [ih (by omega), if_pos (hoff _ (by omega) (by omega)), List.append_nil]
  have := key (t.T - 1 - segs * h) (by omega)
  rw [show segs * h + (t.T - 1 - segs * h) = t.T - 1 by omega] at this; exact this

/-- One segment's effect on the running map (the three cases of `stSeq_step`). -/
def segStep (t : Trace) (P : Word → Word → Word) (h : Nat) (st : State) (j : Nat) : State :=
  if t.main (j * h + 1) c_DEL * t.main (j * h + 1) c_ISACT = 1 then st.clear (slotJ t h j)
  else if (t.main (j * h + 1) c_INS - t.pp (j * h + 1) 32 - t.main (j * h + 1) c_SCB2 + t.main (j * h + 1) c_MAT) * t.main (j * h + 1) c_ISACT = 1
    then st.write (slotJ t h j) (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12))
  else st

/-- The running map is the fold of the op segments' effects; non-op segments change nothing. -/
theorem stSeq_fold (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (st : State)
    (hR : (fun i : Fin 12 => t.pub_ i) = Specie.Machines.Merkle.merkle P (h - 2) st) (hnc : ¬ RunPathCollision t P h st segs) :
    ∀ n, n ≤ segs → stSeq t h st n = (opSegs t h n).foldl (segStep t P h) st := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hT := hT M
    have h19 := M.h19
    have S := parseSat M
    have hjh : (n + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hn
    have hhs : (n + 1) * h = n * h + h := Nat.succ_mul n h
    have hr1 : n * h + 1 < t.T := by omega
    have hstep := stSeq_step M h3 st hR hnc n (by omega)
    obtain ⟨ba, bd, bi, bm, _, _, _⟩ := Specie.Machines.Grammar.class_bools S.bools (n * h + 1) hr1
    simp only [opSegs, List.foldl_append]
    rw [← ih (by omega)]
    by_cases hg : Specie.Machines.OpDigest.opGate t (n * h + 1) = 0
    · rw [if_pos hg]; simp only [List.foldl_nil]
      have hgate : (t.pp (n * h + 1) 1 - t.pp (n * h + 1) 32 - t.main (n * h + 1) c_SCB2C1) * t.main (n * h + 1) c_ISACT = 0 := hg
      have hsc1 : t.pp (n * h + 1) 1 = 1 := by
        rw [M.layout.sc1]; rw [if_pos ⟨by have := Nat.mul_le_mul_right h hn; have : (n + 1) * h = n * h + h := Nat.succ_mul n h; omega,
          by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
      have h4824 : t.main (n * h + 1) c_SCB2C1 = t.main (n * h + 1) c_SCB2 := by
        have hg' := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477
          (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (n * h + 1) hr1
        simp only [Specie.Extracted.OpStructure.ogc477, hsc1] at hg'; linarith
      have hsi := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (n * h + 1) hr1).1
      have hcb := Specie.Machines.DerivedRanges.cb_ins (canon M) (bools M) M.deriv (n * h + 1) hr1
      have hoh := Specie.Machines.Grammar.one_hot S.bools S.partition (n * h + 1) hr1
      have b2 := (bools M).b 4608 (by decide) (n * h + 1) hr1
      have b6 := (canon M).pp01 (n * h + 1) 6 (by decide)
      have h32 : t.pp (n * h + 1) 32 = t.pp (n * h + 1) 6 := by
        rw [M.layout.scbc1, M.layout.scb]
        by_cases hn0 : n = 0
        · subst hn0; simp only [Nat.zero_mul, Nat.zero_add]; rw [if_pos (by constructor <;> first | trivial | omega), if_pos (by omega)]
        · have := Nat.mul_le_mul_right h (show 1 ≤ n by omega)
          rw [if_neg (by omega), if_neg (by omega)]
      rw [hsc1, h32, h4824] at hgate
      obtain ⟨_, _, _, _, bl, _, bg⟩ := Specie.Machines.Grammar.class_bools S.bools (n * h + 1) hr1
      rcases hstep with ⟨hd, ha, he⟩ | ⟨hc, hd0, he⟩ | ⟨_, _, he⟩
      · exfalso
        rw [ha, mul_one] at hgate
        have hsum := hoh.2.1 ha
        exact (gate0_lemma _ _ _ _ _ _ _ bi b6 b2 bm bd bl bg hsi hcb hsum hgate).1 hd
      · exfalso
        have ha : t.main (n * h + 1) c_ISACT = 1 := by
          rcases ba with a0 | a1
          · rw [a0, mul_zero] at hc; norm_num at hc
          · exact a1
        rw [ha, mul_one] at hgate hc
        rw [h32] at hc
        have hsum := hoh.2.1 ha
        exact (gate0_lemma _ _ _ _ _ _ _ bi b6 b2 bm bd bl bg hsi hcb hsum hgate).2 hc
      · exact he
    · rw [if_neg hg]; simp only [List.foldl_cons, List.foldl_nil]
      rcases hstep with ⟨hd, ha, he⟩ | ⟨hc, hd0, he⟩ | ⟨hnd, hnc, he⟩
      · rw [he]; simp only [segStep]; rw [if_pos (by rw [hd, ha]; norm_num)]
      · rw [he]; simp only [segStep]
        rw [if_neg (by
              intro hh
              have ha : t.main (n * h + 1) c_ISACT = 1 := by
                rcases ba with a0 | a1
                · rw [a0, mul_zero] at hc; norm_num at hc
                · exact a1
              rw [ha, mul_one] at hh; rw [hd0] at hh; norm_num at hh), if_pos hc]
      ·
        rw [he]; simp only [segStep]
        rw [if_neg (by
              intro hh
              apply hnd
              rcases bd with d | d <;> rcases ba with a | a <;> simp only [d, a] at hh ⊢ <;> (try norm_num at hh) <;> (try norm_num)), if_neg hnc]

/-- Premise: the release pair column is the Poseidon2 hash of commitment and nullifier. -/
structure RelPairFaithful (t : Trace) (P : Word → Word → Word) : Prop where
  rel : ∀ r, r < t.T → word t r 2634 = P (word t r 263) (word t r 2216)

/-- A release segment's pair equals its wire release's pair with a different preimage. -/
def RelPairCollision (t : Trace) (P : Word → Word → Word) (H : Prim) (h segs : Nat) (b : Body Sig) : Prop :=
  ∃ j : Nat, ∃ r ∈ b.releases, (j + 1) * h ≤ segs * h ∧
    P (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)) (word t (j * h + 1) 2216) = H.P (commit H (releaseCoin H r)) r.nf
    ∧ (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) ≠ commit H (releaseCoin H r) ∨ word t (j * h + 1) 2216 ≠ r.nf)

/-- The op-type value decodes the segment's class (integer arithmetic over the flags). -/
theorem optype_lemma (i m l rel g d : Int) (bi : i = 0 ∨ i = 1) (bm : m = 0 ∨ m = 1) (bl : l = 0 ∨ l = 1)
    (brel : rel = 0 ∨ rel = 1) (bg : g = 0 ∨ g = 1) (bd : d = 0 ∨ d = 1)
    (hsum : d + i + l + g + m = 1) (hrel : rel * (1 - i) = 0) (op : Int) (hop : op = i + 2 * m + 3 * l + 3 * rel + 5 * g) :
    (op = 0 ∧ d = 1 ∧ i = 0 ∧ m = 0 ∧ l = 0 ∧ g = 0 ∧ rel = 0)
    ∨ (op = 1 ∧ i = 1 ∧ rel = 0 ∧ d = 0 ∧ m = 0 ∧ l = 0 ∧ g = 0)
    ∨ (op = 2 ∧ m = 1 ∧ d = 0 ∧ i = 0 ∧ l = 0 ∧ g = 0 ∧ rel = 0)
    ∨ (op = 3 ∧ l = 1 ∧ d = 0 ∧ i = 0 ∧ m = 0 ∧ g = 0 ∧ rel = 0)
    ∨ (op = 4 ∧ i = 1 ∧ rel = 1 ∧ d = 0 ∧ m = 0 ∧ l = 0 ∧ g = 0)
    ∨ (op = 5 ∧ g = 1 ∧ d = 0 ∧ i = 0 ∧ m = 0 ∧ l = 0 ∧ rel = 0) := by
  subst hop
  rcases bi with rfl | rfl <;> rcases bm with rfl | rfl <;> rcases bl with rfl | rfl <;> rcases brel with rfl | rfl <;>
    rcases bg with rfl | rfl <;> rcases bd with rfl | rfl <;> omega

/-- The coinbase flag column on a segment's commit-row-1 is the coinbase flag. -/
theorem scbc1_eq_scb (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) : t.pp (j * h + 1) 32 = t.pp (j * h + 1) 6 := by
  have h19 := M.h19
  rw [M.layout.scbc1, M.layout.scb]
  by_cases hj0 : j = 0
  · subst hj0; simp only [Nat.zero_mul, Nat.zero_add]; rw [if_pos (by constructor <;> first | trivial | omega), if_pos (by omega)]
  · have := Nat.mul_le_mul_right h (show 1 ≤ j by omega)
    rw [if_neg (by omega), if_neg (by omega)]

/-- An op segment is active, not a coinbase, and lies past segment 0. -/
theorem op_seg_class (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) :
    t.main (j * h + 1) c_ISACT = 1 ∧ t.pp (j * h + 1) 6 = 0 ∧ t.main (j * h + 1) c_SCB2 = 0 ∧ 1 ≤ j := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hr1 : j * h + 1 < t.T := by omega
  have hsc1 : t.pp (j * h + 1) 1 = 1 := by
    rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
  have h4824 : t.main (j * h + 1) c_SCB2C1 = t.main (j * h + 1) c_SCB2 := by
    have hg' := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc477 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (j * h + 1) hr1
    simp only [Specie.Extracted.OpStructure.ogc477, hsc1] at hg'; linarith
  have hgate : (1 - t.pp (j * h + 1) 6 - t.main (j * h + 1) c_SCB2) * t.main (j * h + 1) c_ISACT ≠ 0 := by
    simp only [Specie.Machines.OpDigest.opGate, hsc1, scbc1_eq_scb M j hj, h4824] at hg; exact hg
  obtain ⟨ba, _, _, _, _, _, _⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h + 1) hr1
  have b2 := (bools M).b 4608 (by decide) (j * h + 1) hr1
  have b6 := (canon M).pp01 (j * h + 1) 6 (by decide)
  have hcx := (Specie.Machines.DerivedRanges.cb_excl (canon M) (bools M) M.layout M.deriv (j * h + 1) hr1).2.2
  have ha : t.main (j * h + 1) c_ISACT = 1 := by rcases ba with a | a <;> [exact absurd (by rw [a]; ring) hgate; exact a]
  have hp6 : t.pp (j * h + 1) 6 = 0 := by
    rcases b6 with p | p
    · exact p
    · exfalso; rcases b2 with q | q
      · apply hgate; rw [p, q]; ring
      · rw [p, q] at hcx; norm_num at hcx
  have hs2 : t.main (j * h + 1) c_SCB2 = 0 := by
    rcases b2 with q | q
    · exact q
    · exfalso; apply hgate; rw [hp6, q]; ring
  refine ⟨ha, hp6, hs2, ?_⟩
  by_contra hj0
  have : j = 0 := by omega
  subst this
  have : t.pp (0 * h + 1) 6 = 1 := by rw [L.scb]; rw [if_pos (by omega)]
  rw [this] at hp6; norm_num at hp6

/-- The walked slot of a non-bridge op segment is its recorded slot. -/
theorem op_seg_slot (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (Pl : SatAll t Specie.Machines.TxToState.placementGates)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (hlk : t.main (j * h + 1) c_SLOCKW = 0) (hrg : t.main (j * h + 1) c_SREGW = 0) :
    t.main (j * h + 1) c_IDXLO_W + 65536 * t.main (j * h + 1) c_IDXHI_W = (slotJ t h j : Int) := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have Pn := pinSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  obtain ⟨ha, hp6, hs2, hj1⟩ := op_seg_class M j hj hg
  have haE : t.main (j * h + h - 1) c_ISACT = 1 := by
    rw [Specie.Machines.Grammar.isact_const L S.hold_isact j hj hT _ (by omega) (by omega), ← Specie.Machines.Grammar.isact_const L S.hold_isact j hj hT (j * h + 1) (by omega) (by omega)]; exact ha
  have hs2E : t.main (j * h + h - 1) c_SCB2 = 0 := by
    rw [Specie.Machines.Grammar.const_on_segment 4608 Specie.Extracted.OpStructure.ogc314 (fun _ _ _ _ _ _ _ _ => rfl) Pn.hold_scb2 L j hj hT _ (by omega) (by omega),
      ← Specie.Machines.Grammar.const_on_segment 4608 Specie.Extracted.OpStructure.ogc314 (fun _ _ _ _ _ _ _ _ => rfl) Pn.hold_scb2 L j hj hT (j * h + 1) (by omega) (by omega)]; exact hs2
  have hlkE : t.main (j * h + h - 1) c_SLOCKW = 0 := by
    rw [Specie.Machines.Grammar.lock_const L S.hold_lock j hj hT _ (by omega) (by omega), ← Specie.Machines.Grammar.lock_const L S.hold_lock j hj hT (j * h + 1) (by omega) (by omega)]; exact hlk
  have hrgE : t.main (j * h + h - 1) c_SREGW = 0 := by
    rw [Specie.Machines.Grammar.reg_const L S.hold_reg j hj hT _ (by omega) (by omega), ← Specie.Machines.Grammar.reg_const L S.hold_reg j hj hT (j * h + 1) (by omega) (by omega)]; exact hrg
  have hp6E : t.pp (j * h + h - 1) 6 = 0 := by
    rw [L.scb]; rw [if_neg]; have := Nat.mul_le_mul_right h hj1; omega
  have hsop : t.main (j * h + h - 1) c_SOPW = 1 := by
    have hg' := (Pl Specie.Extracted.Placement.ogc12 (by simp [Specie.Machines.TxToState.placementGates])).row (j * h + h - 1) (by omega)
    simp only [Specie.Extracted.Placement.ogc12, haE, hp6E, hs2E, hlkE, hrgE] at hg'; linarith
  have hrec := Specie.Machines.Placement.recorded_slot L (SatAll.of_sub Pl (by simp [Specie.Machines.TxToState.placementGates])) h3 j hj hT hsop
  have hholdLo := Specie.Machines.Grammar.const_on_segment 5389 Specie.Extracted.Placement.ogc6 (fun _ _ _ _ _ _ _ _ => rfl) (Pl _ (by simp [Specie.Machines.TxToState.placementGates])) L j hj hT
  have hholdHi := Specie.Machines.Grammar.const_on_segment 5390 Specie.Extracted.Placement.ogc7 (fun _ _ _ _ _ _ _ _ => rfl) (Pl _ (by simp [Specie.Machines.TxToState.placementGates])) L j hj hT
  have hlo : t.main (j * h + 1) c_IDXLO_W = Specie.Machines.Placement.idxLo t j h (h - 2) := by
    rw [hholdLo (j * h + 1) (by omega) (by omega), ← hholdLo (j * h + h - 1) (by omega) (by omega)]; exact hrec.1
  have hhi : t.main (j * h + 1) c_IDXHI_W = Specie.Machines.Placement.idxHi t j h (h - 2) := by
    rw [hholdHi (j * h + 1) (by omega) (by omega), ← hholdHi (j * h + h - 1) (by omega) (by omega)]; exact hrec.2
  rw [hlo, hhi, slotJ]
  exact Specie.Machines.Merkle.idx_of_limbs t j h (h - 2) (fun l hl => Specie.Protocol.ExecLink.bit01 M j hj l (by omega))

/-- An insert-class op segment opens the previous root at its slot to the empty leaf. -/
theorem op_seg_rprev_empty (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (hdel : t.main (j * h + 1) c_DEL = 0)
    (hins : t.main (j * h + 1) c_INS = 1 ∨ t.main (j * h + 1) c_MAT = 1) :
    Specie.Machines.RprevRail.rpLeaf t j h = ZERO
    ∧ Specie.Machines.StateRail.pathRoot P ZERO (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) (h - 2) = fun i : Fin 12 => t.pub_ i := by
  have L := M.layout
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have Pn := pinSat M
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  obtain ⟨ha, _, _, _⟩ := op_seg_class M j hj hg
  have hop : t.main (j * h + h - 1) c_DEL + t.main (j * h + h - 1) c_INS + t.main (j * h + h - 1) c_MAT ≠ 0 := by
    rcases hins with hi | hm
    · rw [Specie.Machines.Grammar.ins_const L Pn.hold_ins j hj hT _ (by omega) (by omega), ← Specie.Machines.Grammar.ins_const L Pn.hold_ins j hj hT (j * h + 1) (by omega) (by omega), hi]
      have b1 := (bools M).b 2954 (by decide) (j * h + h - 1) (by omega)
      have b2 := (bools M).b 2969 (by decide) (j * h + h - 1) (by omega)
      rcases b1 with d | d <;> rcases b2 with m | m <;> rw [d, m] <;> norm_num
    · rw [Specie.Machines.Grammar.mat_const L ((sat_op_structure M) Specie.Extracted.OpStructure.ogc310 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])) j hj hT _ (by omega) (by omega),
        ← Specie.Machines.Grammar.mat_const L ((sat_op_structure M) Specie.Extracted.OpStructure.ogc310 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])) j hj hT (j * h + 1) (by omega) (by omega), hm]
      have b1 := (bools M).b 2954 (by decide) (j * h + h - 1) (by omega)
      have b2 := (bools M).b 2955 (by decide) (j * h + h - 1) (by omega)
      rcases b1 with d | d <;> rcases b2 with i | i <;> rw [d, i] <;> norm_num
  obtain ⟨hpath, hleaf⟩ := Specie.Machines.RprevRail.consistent_read L FR R h3 j hj hT hop
  have hdcm1 : t.main (j * h + 1) c_DCM1 = 0 := by
    have hsc1 : t.pp (j * h + 1) 1 = 1 := by
      rw [L.sc1]; rw [if_pos ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩]
    have hg' := ((sat_op_selectors M) Specie.Extracted.OpSelectors.ogc5 (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])).row (j * h + 1) (by omega)
    simp only [Specie.Extracted.OpSelectors.ogc5, hsc1, hdel] at hg'; linarith
  have hz : Specie.Machines.RprevRail.rpLeaf t j h = ZERO := by rw [hleaf]; funext i; simp [hdcm1, ZERO]
  rw [hz] at hpath; exact ⟨hz, hpath⟩

/-- The op row's limbs read against the spec word: op type and recorded slot limbs. -/
theorem opWord_limbs (t : Trace) (r : Nat) (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t r = Specie.Protocol.ExecLink.specWord sp) :
    Specie.Machines.OpDigest.opType t r = (sp.op : Int) ∧ t.main r c_IDXLO_W = ((sp.slot % 65536 : Nat) : Int) ∧ t.main r c_IDXHI_W = ((sp.slot / 65536 : Nat) : Int) := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun hword ⟨0, by omega⟩; simpa [Specie.Machines.OpDigest.opWord, Specie.Protocol.ExecLink.specWord, w] using this
  · have := congrFun hword ⟨2, by omega⟩; simpa [Specie.Machines.OpDigest.opWord, Specie.Protocol.ExecLink.specWord, w] using this
  · have := congrFun hword ⟨3, by omega⟩; simpa [Specie.Machines.OpDigest.opWord, Specie.Protocol.ExecLink.specWord, w] using this

/-- Slot 1 of the op word is the transaction index cell, so a matching spec's index is read out. -/
theorem opWord_txi (t : Trace) (r : Nat) (sp : Specie.Protocol.ExecLink.OpSpec)
    (hword : Specie.Machines.OpDigest.opWord t r = Specie.Protocol.ExecLink.specWord sp) : t.main r c_TXIDX = (sp.txi : Int) := by
  have := congrFun hword ⟨1, by omega⟩
  simpa [Specie.Machines.OpDigest.opWord, Specie.Protocol.ExecLink.specWord, w] using this

/-- One op segment's effect on the map is its wire spec's effect. -/
theorem seg_spec_step (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (Od : Specie.Machines.OpDigest.OdSat t) (RP : RelPairFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (H : Prim) (hP : H.P = P) (b : Body Sig) (hncrel : ¬ RelPairCollision t P H h segs b)
    (st : State) (j : Nat) (hj : j < segs) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (sp : Specie.Protocol.ExecLink.OpSpec) (hsp : sp ∈ Specie.Protocol.ExecLink.opSpecs H b)
    (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) (hright : word t (j * h + 1) 1018 = sp.right) :
    segStep t P h st j = Specie.Protocol.ExecLink.specStep st sp := by
  have hT := hT M
  have h19 := M.h19
  have S := parseSat M
  have hjh : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hj
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hr1 : j * h + 1 < t.T := by omega
  obtain ⟨ha, hp6, hs2, hj1⟩ := op_seg_class M j hjh hg
  obtain ⟨hop, hlo, hhi⟩ := opWord_limbs t (j * h + 1) sp hword
  obtain ⟨_, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h + 1) hr1
  have hoh := Specie.Machines.Grammar.one_hot S.bools S.partition (j * h + 1) hr1
  have hsum := hoh.2.1 ha
  have hrel := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (j * h + 1) hr1).2
  have h32 := scbc1_eq_scb M j hjh
  simp only [Specie.Machines.OpDigest.opType, hp6, hs2] at hop
  have hdec := optype_lemma _ _ _ _ _ _ bi bm bl brel bg bd hsum hrel (sp.op : Int) (by rw [← hop]; ring)
  have hslot : t.main (j * h + 1) c_SLOCKW = 0 → t.main (j * h + 1) c_SREGW = 0 → slotJ t h j = sp.slot := by
    intro hlk hrg
    have := op_seg_slot M h3 Pl j hjh hg hlk hrg
    rw [hlo, hhi] at this
    have h2 : ((sp.slot % 65536 : Nat) : Int) + 65536 * ((sp.slot / 65536 : Nat) : Int) = (sp.slot : Int) := by
      have := Nat.mod_add_div sp.slot 65536; push_cast; omega
    rw [h2] at this; exact_mod_cast this.symm
  have hrb := Specie.Machines.OpDigest.rightb_sel Od (j * h + 1) hr1
  simp only [segStep, Specie.Protocol.ExecLink.specStep, h32, hp6, hs2]
  rcases hdec with ⟨o, d, i, m, l, g, r⟩ | ⟨o, i, r, d, m, l, g⟩ | ⟨o, m, d, i, l, g, r⟩ | ⟨o, l, d, i, m, g, r⟩ | ⟨o, i, r, d, m, l, g⟩ | ⟨o, g, d, i, m, l, r⟩
  ·
    have ho : sp.op = 0 := by exact_mod_cast o
    rw [if_pos (by rw [d, ha]; norm_num), if_pos ho, hslot l g]
  ·
    have ho : sp.op = 1 := by exact_mod_cast o
    rw [if_neg (by rw [d, ha]; norm_num), if_pos (by rw [i, m, ha]; norm_num), if_neg (by omega), if_pos (Or.inl ho), hslot l g]
    obtain ⟨k, tx, htx, out, hout, hsp'⟩ := Specie.Protocol.ExecLink.spec_of_op1 H b sp hsp ho
    have lc := Specie.Machines.StateRail.leaf_commitments M.layout (AuthModP.perm_rail M) (railSat M) h3 j hjh hT
    have h1018 : word t (j * h + 1) 1018 = word t (j * h + 1) 263 := by rw [hrb]; funext x; simp [word, r, l, g]
    have hC : word t (j * h + 1) 1018 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) := by
      rw [h1018, lc.2.2.1]
    rw [← hC, hright, hsp']
  ·
    have ho : sp.op = 2 := by exact_mod_cast o
    rw [if_neg (by rw [d, ha]; norm_num), if_pos (by rw [i, m, ha]; norm_num), if_neg (by omega), if_pos (Or.inr (Or.inl ho)), hslot l g]
    obtain ⟨mm, hmm, hsp'⟩ := Specie.Protocol.ExecLink.spec_of_op2 H b sp hsp ho
    have lc := Specie.Machines.StateRail.leaf_commitments M.layout (AuthModP.perm_rail M) (railSat M) h3 j hjh hT
    have h1018 : word t (j * h + 1) 1018 = word t (j * h + 1) 263 := by rw [hrb]; funext x; simp [word, r, l, g]
    have hC : word t (j * h + 1) 1018 = P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) := by
      rw [h1018, lc.2.2.1]
    rw [← hC, hright, hsp']
  ·
    have ho : sp.op = 3 := by exact_mod_cast o
    rw [if_neg (by rw [d, ha]; norm_num), if_neg (by rw [i, m, ha]; norm_num), if_neg (by omega), if_neg (by omega)]
  ·
    have ho : sp.op = 4 := by exact_mod_cast o
    rw [if_neg (by rw [d, ha]; norm_num), if_pos (by rw [i, m, ha]; norm_num), if_neg (by omega), if_pos (Or.inr (Or.inr ho)), hslot l g]
    obtain ⟨rel, hrel', hsp'⟩ := Specie.Protocol.ExecLink.spec_of_op4 H b sp hsp ho
    have lc := Specie.Machines.StateRail.leaf_commitments M.layout (AuthModP.perm_rail M) (railSat M) h3 j hjh hT
    have h1018 : word t (j * h + 1) 1018 = word t (j * h + 1) 2634 := by rw [hrb]; funext x; simp [word, r, l, g]
    have hC : word t (j * h + 1) 1018 = P (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)) (word t (j * h + 1) 2216) := by
      rw [h1018, RP.rel _ hr1, lc.2.2.1]
    rw [hright, hsp'] at hC
    change H.P (commit H (releaseCoin H rel)) rel.nf = _ at hC
    simp only [hsp']
    have hleaf : P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12) = commit H (releaseCoin H rel) := by
      by_contra hne
      exact hncrel ⟨j, rel, hrel', hjh, hC.symm, Or.inl hne⟩
    rw [hleaf]
  ·
    have ho : sp.op = 5 := by exact_mod_cast o
    rw [if_neg (by rw [d, ha]; norm_num), if_neg (by rw [i, m, ha]; norm_num), if_neg (by omega), if_neg (by omega)]

theorem foldl_pointwise {α β γ : Type} (f : γ → α → γ) (g : γ → β → γ) :
    ∀ (l1 : List α) (l2 : List β) (s : γ), l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length) (s : γ), f s l1[i] = g s l2[i]) → l1.foldl f s = l2.foldl g s := by
  intro l1; induction l1 with
  | nil => intro l2 s hl _; cases l2 with | nil => rfl | cons _ _ => simp at hl
  | cons a l1 ih =>
    intro l2 s hl hpt
    cases l2 with
    | nil => simp at hl
    | cons b l2 =>
      simp only [List.foldl_cons]
      have h0 := hpt 0 (by simp) (by simp) s
      simp only [List.getElem_cons_zero] at h0
      rw [h0]
      exact ih l2 _ (by simpa using hl) (fun i h1 h2 s => hpt (i + 1) (by simpa using h1) (by simpa using h2) s)

theorem opSegs_mem (t : Trace) (h : Nat) : ∀ n j, j ∈ opSegs t h n → j < n ∧ Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 := by
  intro n; induction n with
  | zero => intro j hj; simp [opSegs] at hj
  | succ n ih =>
    intro j hj
    simp only [opSegs, List.mem_append] at hj
    rcases hj with hj | hj
    · have := ih j hj; exact ⟨by omega, this.2⟩
    · split_ifs at hj with hg
      · simp at hj
      · simp at hj; subst hj; exact ⟨by omega, hg⟩

/-- The running map after the block is the wire fold of the op table, positionally. -/
theorem stSeq_is_wire (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (Od : Specie.Machines.OpDigest.OdSat t) (RP : RelPairFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b) (hncrel : ¬ RelPairCollision t P H h segs b)
    (st : State) (hR : (fun i : Fin 12 => t.pub_ i) = Specie.Machines.Merkle.merkle P (h - 2) st) (hnc : ¬ RunPathCollision t P h st segs) :
    stSeq t h st segs = (Specie.Protocol.ExecLink.opSpecs H b).foldl Specie.Protocol.ExecLink.specStep st := by
  rw [stSeq_fold M h3 st hR hnc segs le_rfl]
  obtain ⟨hlen, hpt⟩ := Specie.Protocol.ExecLink.op_components H hP b hlink hncl
  have hrows : Specie.Protocol.ExecLink.opRows t (t.T - 1) = (opSegs t h segs).map (fun j => j * h + 1) := by
    rw [opRows_real M, opRows_eq_opSegs M segs le_rfl]
  rw [hrows, List.length_map] at hlen
  apply foldl_pointwise _ _ _ _ st hlen
  intro i h1 h2 s
  have h1' : i < (Specie.Protocol.ExecLink.opRows t (t.T - 1)).length := by rw [hrows, List.length_map]; exact h1
  obtain ⟨hword, hright⟩ := hpt i h1' h2
  have hrow : (Specie.Protocol.ExecLink.opRows t (t.T - 1))[i] = (opSegs t h segs)[i] * h + 1 := by
    simp only [hrows, List.getElem_map]
  rw [hrow] at hword hright
  obtain ⟨hjlt, hg⟩ := opSegs_mem t h segs _ (List.getElem_mem h1)
  exact seg_spec_step M h3 Od RP Pl H hP b hncrel s _ hjlt hg _ (List.getElem_mem h2) hword hright

/-- Every matured or release slot of the op table is empty in the parent state. -/
theorem op_specs_rprev_empty (M : ModPremises t segs h E P) (h3 : 3 ≤ h) (R : Specie.Machines.RprevRail.RpSat t) (FR : Specie.Machines.RprevRail.RpPermFaithful t P)
    (Pl : SatAll t Specie.Machines.TxToState.placementGates) (H : Prim) (hP : H.P = P) (b : Body Sig)
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b) :
    ∀ sp ∈ Specie.Protocol.ExecLink.opSpecs H b, (sp.op = 2 ∨ sp.op = 4) →
      ∃ j, (j + 1) * h ≤ segs * h ∧ slotJ t h j = sp.slot ∧ Specie.Machines.RprevRail.rpLeaf t j h = ZERO
        ∧ Specie.Machines.StateRail.pathRoot P ZERO (Specie.Machines.RprevRail.rpSibs t j h) (Specie.Machines.StateRail.bits t j h) (h - 2) = fun i : Fin 12 => t.pub_ i := by
  intro sp hsp hop
  have hT := hT M
  have h19 := M.h19
  obtain ⟨hlen, hpt⟩ := Specie.Protocol.ExecLink.op_components H hP b hlink hncl
  have hrows : Specie.Protocol.ExecLink.opRows t (t.T - 1) = (opSegs t h segs).map (fun j => j * h + 1) := by
    rw [opRows_real M, opRows_eq_opSegs M segs le_rfl]
  obtain ⟨i, h2, hi⟩ := List.mem_iff_getElem.mp hsp
  have h1' : i < (Specie.Protocol.ExecLink.opRows t (t.T - 1)).length := by rw [hlen]; exact h2
  obtain ⟨hword, hright⟩ := hpt i h1' h2
  have h1 : i < (opSegs t h segs).length := by rw [hrows, List.length_map] at h1'; exact h1'
  have hrow : (Specie.Protocol.ExecLink.opRows t (t.T - 1))[i] = (opSegs t h segs)[i] * h + 1 := by simp only [hrows, List.getElem_map]
  rw [hrow, hi] at hword
  set j := (opSegs t h segs)[i] with hj
  obtain ⟨hjlt, hg⟩ := opSegs_mem t h segs j (List.getElem_mem h1)
  have hjh : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjlt
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hr1 : j * h + 1 < t.T := by omega
  obtain ⟨ha, hp6, hs2, hj1⟩ := op_seg_class M j hjh hg
  obtain ⟨hopt, hlo, hhi⟩ := opWord_limbs t (j * h + 1) sp hword
  obtain ⟨_, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h + 1) hr1
  have hsum := (Specie.Machines.Grammar.one_hot (parseSat M).bools (parseSat M).partition (j * h + 1) hr1).2.1 ha
  have hrel := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (j * h + 1) hr1).2
  simp only [Specie.Machines.OpDigest.opType, hp6, hs2] at hopt
  have hdec := optype_lemma _ _ _ _ _ _ bi bm bl brel bg bd hsum hrel (sp.op : Int) (by rw [← hopt]; ring)
  have hslot : t.main (j * h + 1) c_SLOCKW = 0 → t.main (j * h + 1) c_SREGW = 0 → slotJ t h j = sp.slot := by
    intro hlk hrg
    have := op_seg_slot M h3 Pl j hjh hg hlk hrg
    rw [hlo, hhi] at this
    have h2' : ((sp.slot % 65536 : Nat) : Int) + 65536 * ((sp.slot / 65536 : Nat) : Int) = (sp.slot : Int) := by
      have := Nat.mod_add_div sp.slot 65536; push_cast; omega
    rw [h2'] at this; exact_mod_cast this.symm
  rcases hdec with ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, m, d, i', l, g, r⟩ | ⟨o, _⟩ | ⟨o, i', r, d, m, l, g⟩ | ⟨o, _⟩
  · exfalso; have : sp.op = 0 := by exact_mod_cast o
    omega
  · exfalso; have : sp.op = 1 := by exact_mod_cast o
    omega
  · obtain ⟨hz, hp⟩ := op_seg_rprev_empty M h3 R FR j hjh hg d (Or.inr m); exact ⟨j, hjh, hslot l g, hz, hp⟩
  · exfalso; have : sp.op = 3 := by exact_mod_cast o
    omega
  · obtain ⟨hz, hp⟩ := op_seg_rprev_empty M h3 R FR j hjh hg d (Or.inl i'); exact ⟨j, hjh, hslot l g, hz, hp⟩
  · exfalso; have : sp.op = 5 := by exact_mod_cast o
    omega

end Specie.Machines.StateSeq
