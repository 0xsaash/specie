import Specie.Machines.CompositionOccupancy
import Specie.Machines.AuthorizationModP
import Specie.Machines.DigestStructural
import Specie.Machines.BridgeOpFold
import Specie.Machines.StateSeq
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
The trace's release accumulator as a count over segments. The coinbase emission identity needs
`2 * (RELACC + SREL) = body.releases.length * F_FEE`, which crosses a row mismatch: the bridge-op
lemmas read the release selector SREL at each segment's sc1 row, while the accumulator step reads
it at segment-end rows. They agree because the AIR holds SREL constant off segment ends. This
module turns that gate into a segment-indexed release total and decides each segment's flag from
its op limb. It does not mention the body; matching the count to the body is done elsewhere.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.ReleaseCount

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.Layout Specie.AuthModP Specie.Machines.LiftCore

variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- Where the segment-end selector is 0, the next row's release flag equals this row's. -/
theorem srel_hold (M : ModPremises t segs h E P) (r : Nat) (hr : r + 1 < t.T) (h0 : t.pp r 3 = 0) :
    t.main (r + 1) c_SRELW = t.main r c_SRELW := by
  have g := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc312
    (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0,
              Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row r (by omega)
  simp only [Specie.Extracted.OpStructure.ogc312, nextRow_of_lt hr, trans_of_lt hr, h0,
             sub_zero, one_mul] at g
  omega

/-- Every row of a segment carries the release flag of the segment's first row. -/
theorem srel_seg (M : ModPremises t segs h E P) (L : Layout segs h t.pp) (j : Nat)
    (hj : (j + 1) * h ≤ segs * h) :
    ∀ k, k < h → t.main (j * h + k) c_SRELW = t.main (j * h) c_SRELW := by
  have h19 := M.h19
  have hpad := M.hpad
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hik := ih (by omega)
    have hmod : (j * h + k) % h = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have h0 : t.pp (j * h + k) 3 = 0 := by
      rw [L.smlast]; rw [if_neg]; intro hc; rw [hmod] at hc; omega
    have hstep := srel_hold M (j * h + k) (by omega) h0
    rw [show j * h + (k + 1) = j * h + k + 1 from rfl, hstep, hik]

/-- Segment-indexed release total: one flag per segment end. -/
def segTotal (t : Trace) (h : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => segTotal t h n + t.main (n * h + h - 1) c_SRELW

/-- The release flag at segment `j`'s last row. -/
def segFlag (t : Trace) (h j : Nat) : Int := t.main (j * h + h - 1) c_SRELW

theorem segTotal_succ (t : Trace) (h n : Nat) :
    segTotal t h (n + 1) = segTotal t h n + segFlag t h n := rfl

/-- No release segment gives a total of zero. -/
theorem segTotal_zero (n : Nat) (hz : ∀ j, j < n → segFlag t h j = 0) : segTotal t h n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segTotal_succ, hz n (by omega), add_zero]
    exact ih (fun j hj => hz j (by omega))

/-- Exactly one release segment gives a total of one. -/
theorem segTotal_one (n j0 : Nat) (hj0 : j0 < n) (h1 : segFlag t h j0 = 1)
    (hz : ∀ j, j < n → j ≠ j0 → segFlag t h j = 0) : segTotal t h n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [segTotal_succ]
    by_cases he : j0 = n
    · subst he
      rw [h1, segTotal_zero (hz := fun j hj => hz j (by omega) (by omega))]
      ring
    · rw [hz n (by omega) (fun hc => he hc.symm), add_zero]
      exact ih (by omega) (fun j hj hne => hz j (by omega) hne)

/-- A window in which every step vanishes leaves the accumulator unchanged. -/
theorem relSum_const_of_zero (m k : Nat)
    (hz : ∀ i, m ≤ i → i < m + k → Composition.relStep t i = 0) :
    Composition.relSum t (m + k) = Composition.relSum t m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : Composition.relSum t (m + (k + 1))
        = Composition.relSum t (m + k) + Composition.relStep t (m + k) := rfl
    rw [he, hz (m + k) (by omega) (by omega), add_zero]
    exact ih (fun i h1 h2 => hz i h1 (by omega))

/-- The row-indexed running release sum at a segment boundary is the segment total. -/
theorem relSum_seg (M : ModPremises t segs h E P) (L : Layout segs h t.pp) :
    ∀ n, n ≤ segs → Composition.relSum t (n * h) = segTotal t h n := by
  have h19 := M.h19
  intro n
  induction n with
  | zero => intro _; simp [segTotal, Composition.relSum]
  | succ n ih =>
    intro hn
    have hih := ih (by omega)
    have hz : ∀ i, n * h ≤ i → i < n * h + (h - 1) → Composition.relStep t i = 0 := by
      intro i h1 h2
      have hrw : i = (i - n * h) + n * h := by omega
      have hmod : i % h = i - n * h := by
        conv_lhs => rw [hrw]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hz0 : t.pp i 3 = 0 := by rw [L.smlast]; rw [if_neg]; intro hc; rw [hmod] at hc; omega
      simp only [Composition.relStep, hz0, zero_mul]
    have hwin : Composition.relSum t (n * h + (h - 1)) = Composition.relSum t (n * h) :=
      relSum_const_of_zero (n * h) (h - 1) hz
    have hrw2 : n * h + (h - 1) = (h - 1) + n * h := by omega
    have hlastmod : (n * h + (h - 1)) % h = h - 1 := by
      rw [hrw2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmul : (n + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hn
    have hlt : n * h + (h - 1) < segs * h := by rw [Nat.succ_mul] at hmul; omega
    have hpp : t.pp (n * h + (h - 1)) 3 = 1 := by
      rw [L.smlast]; rw [if_pos ⟨hlt, hlastmod⟩]
    have hsucc : (n + 1) * h = n * h + (h - 1) + 1 := by rw [Nat.succ_mul]; omega
    have he : Composition.relSum t (n * h + (h - 1) + 1)
        = Composition.relSum t (n * h + (h - 1)) + Composition.relStep t (n * h + (h - 1)) := rfl
    rw [hsucc, he, hwin, hih]
    simp only [Composition.relStep, hpp, one_mul, segTotal]
    rw [show n * h + h - 1 = n * h + (h - 1) from by omega]

/-- The release accumulator is the running count of release segments. -/
theorem relacc_eq_relSum (M : ModPremises t segs h E P) (L : Layout segs h t.pp) :
    ∀ r, r < t.T → t.main r c_BFN_COL_HI = Composition.relSum t r := by
  obtain ⟨h0, hstep, hhold⟩ := Specie.Machines.AccumulatorRanges.relacc_rec (canon M) (bools M) L M.acc_gates
    (by have := segs_le_class M; omega)
  intro r
  induction r with
  | zero => intro hT; rw [h0 hT]; rfl
  | succ r ih =>
    intro hr
    have hih := ih (by omega)
    have he : Composition.relSum t (r + 1) = Composition.relSum t r + Composition.relStep t r := rfl
    rcases (canon M).pp01 r 3 (by decide) with e | e
    · rw [hhold r hr e, hih, he]
      simp only [Composition.relStep, e, zero_mul, add_zero]
    · rw [hstep r hr e, hih, he]
      simp only [Composition.relStep, e, one_mul]

/-- `RELACC + SREL` on the last real row is the number of release segments. -/
theorem relacc_plus_srel (M : ModPremises t segs h E P) (L : Layout segs h t.pp) (hpos : 0 < segs * h) :
    t.main (segs * h - 1) c_BFN_COL_HI + t.main (segs * h - 1) c_SRELW = segTotal t h segs := by
  have h19 := M.h19
  have hpad := M.hpad
  have hacc := relacc_eq_relSum M L (segs * h - 1) (by omega)
  have hpp := L.smlast_last_real hpos
  have he : Composition.relSum t (segs * h - 1 + 1)
      = Composition.relSum t (segs * h - 1) + Composition.relStep t (segs * h - 1) := rfl
  have hfix : segs * h - 1 + 1 = segs * h := by omega
  rw [hfix] at he
  have htot := relSum_seg M L segs le_rfl
  simp only [Composition.relStep, hpp, one_mul] at he
  rw [hacc, ← he, htot]


/-- The sc1 row of a segment carries the preprocessed selector. -/
theorem sc1_of_seg (L : Layout segs h t.pp) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (h19 : 19 ≤ h) :
    t.pp (j * h + 1) 1 = 1 := by
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hmod : (j * h + 1) % h = 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [L.sc1]; rw [if_pos ⟨by omega, hmod⟩]

/-- The segment flag equals the release selector on the segment's sc1 row. -/
theorem segFlag_eq_row1 (M : ModPremises t segs h E P) (L : Layout segs h t.pp) (j : Nat)
    (hj : (j + 1) * h ≤ segs * h) : segFlag t h j = t.main (j * h + 1) c_SRELW := by
  have h19 := M.h19
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have e1 := srel_seg M L j hj 1 (by omega)
  have e2 := srel_seg M L j hj (h - 1) (by omega)
  simp only [segFlag]
  rw [show j * h + h - 1 = j * h + (h - 1) from by omega, e2, ← e1]

/-- A zero bridge gate at a segment's sc1 row forces SREL = 0 there. -/
theorem srel_zero_of_bdGate (M : ModPremises t segs h E P) (L : Layout segs h t.pp) (j : Nat)
    (hj : (j + 1) * h ≤ segs * h) (hbd : Specie.Machines.BridgeOpFold.bdGate t (j * h + 1) = 0) :
    t.main (j * h + 1) c_SRELW = 0 := by
  have h19 := M.h19
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hr1 : j * h + 1 < t.T := by have := M.hpad; omega
  simp only [Specie.Machines.BridgeOpFold.bdGate, sc1_of_seg L j hj h19, one_mul] at hbd
  have b74 := b01_range ((bools M).b 4374 (by decide) (j * h + 1) hr1)
  have b75 := b01_range ((bools M).b 4375 (by decide) (j * h + 1) hr1)
  have b76 := b01_range ((bools M).b 4376 (by decide) (j * h + 1) hr1)
  omega

/-- A set release selector fires the bridge gate. -/
theorem bdGate_ne_zero_of_srel (M : ModPremises t segs h E P) (L : Layout segs h t.pp) (j : Nat)
    (hj : (j + 1) * h ≤ segs * h) (h1 : t.main (j * h + 1) c_SRELW = 1) :
    Specie.Machines.BridgeOpFold.bdGate t (j * h + 1) ≠ 0 := by
  have h19 := M.h19
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hr1 : j * h + 1 < t.T := by have := M.hpad; omega
  simp only [Specie.Machines.BridgeOpFold.bdGate, sc1_of_seg L j hj h19, one_mul]
  have b74 := b01_range ((bools M).b 4374 (by decide) (j * h + 1) hr1)
  have b76 := b01_range ((bools M).b 4376 (by decide) (j * h + 1) hr1)
  omega


/-- If no segment carries a release, the total is 0. -/
theorem segTotal_eq_zero (t : Trace) (h : Nat) :
    ∀ n, (∀ j, j < n → segFlag t h j = 0) → segTotal t h n = 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hz
    have hn : segFlag t h n = 0 := hz n (by omega)
    simp only [segTotal, ih (fun j hj => hz j (by omega))]
    simp only [segFlag] at hn
    omega

/-- If exactly one segment carries a release, the total is 1. -/
theorem segTotal_eq_one (t : Trace) (h j0 : Nat) :
    ∀ n, j0 < n → segFlag t h j0 = 1 → (∀ j, j < n → j ≠ j0 → segFlag t h j = 0) →
      segTotal t h n = 1 := by
  intro n
  induction n with
  | zero => intro hlt; omega
  | succ n ih =>
    intro hlt h1 hz
    by_cases hj : j0 = n
    · subst hj
      have hrest := segTotal_eq_zero t h j0 (fun j hj => hz j (by omega) (by omega))
      simp only [segTotal, hrest]
      simp only [segFlag] at h1
      omega
    · have hprev := ih (by omega) h1 (fun j hj => hz j (by omega))
      have hn : segFlag t h n = 0 := hz n (by omega) (fun hc => hj hc.symm)
      simp only [segTotal, hprev]
      simp only [segFlag] at hn
      omega


/-- The matched wire spec's op is 4 exactly when the segment's release selector is set. -/
theorem spec_op_release (M : ModPremises t segs h E P) (j : Nat) (hj : (j + 1) * h ≤ segs * h)
    (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) (sp : Specie.Protocol.ExecLink.OpSpec)
    (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) :
    sp.op = 4 ↔ t.main (j * h + 1) c_SRELW = 1 := by
  have hr1 : j * h + 1 < t.T := Specie.Machines.TxWindows.row1_lt M j hj
  obtain ⟨ha, hp6, hs2, _⟩ := Specie.Machines.StateSeq.op_seg_class M j hj hg
  obtain ⟨hopt, _, _⟩ := Specie.Machines.StateSeq.opWord_limbs t (j * h + 1) sp hword
  obtain ⟨_, bd, bi, bm, bl, brel, bg⟩ := Specie.Machines.Grammar.class_bools (parseSat M).bools (j * h + 1) hr1
  have hsum := (Specie.Machines.Grammar.one_hot (parseSat M).bools (parseSat M).partition (j * h + 1) hr1).2.1 ha
  have hrel := (Specie.Machines.DerivedRanges.ins_impl (canon M) (bools M) M.deriv (j * h + 1) hr1).2
  simp only [Specie.Machines.OpDigest.opType, hp6, hs2] at hopt
  have hdec := Specie.Machines.StateSeq.optype_lemma _ _ _ _ _ _ bi bm bl brel bg bd hsum hrel (sp.op : Int)
    (by rw [← hopt]; ring)
  rcases hdec with ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩
    | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ | ⟨o, a1, a2, a3, a4, a5, a6⟩ <;>
    constructor <;> intro _ <;> omega

end Specie.Machines.ReleaseCount
