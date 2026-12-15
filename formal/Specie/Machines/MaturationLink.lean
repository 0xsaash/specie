import Specie.Machines.SlotUniqueness
import Specie.Machines.CoinbaseLink
import Specie.Machines.MaturationGates
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Derives the block's matured-coinbase list from the AIR constraints.
MAT marks a matured segment, and the sticky carry PREVMAT records whether one fired earlier, so
the first matured segment's leaf is welded to the public `mcb0` and a later one's to `mcb1`. The
count of later ones (MAT2ACC) is welded on the last row to the boolean `has2_mat`, so a block
matures 0, 1 or 2 segments, and the fold's popped leaf is `leaf_of` the matured leaves in trace
order. On the wire side, the op-2 positions of the op table are exactly the matured segments, so
the body's matured list equals the matured segments' leaves, with count, order and multiplicity.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Machines.MaturationLink

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Protocol Specie.Machines.StateSeq Specie.Layout Specie.Machines.LiftCore Specie.Machines.MaturationGates Specie.Machines.DerivedRanges

variable {Sig : Type} {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- The matured segments among the first `n`, in order (MAT read on commit row 1). -/
def matSegs (t : Trace) (h : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => matSegs t h n ++ (if t.main (n * h + 1) c_MAT = 1 then [n] else [])

/-- Whether a matured segment fired among the first `n`, as the carry value. -/
def anyMat (t : Trace) (h n : Nat) : Int := if matSegs t h n = [] then 0 else 1

/-- The number of matured segments among the first `n` after the first one. -/
def laterMat (t : Trace) (h n : Nat) : Nat := (matSegs t h n).length - 1

theorem matSegs_length_succ (n : Nat) :
    (matSegs t h (n + 1)).length = (matSegs t h n).length + (if t.main (n * h + 1) c_MAT = 1 then 1 else 0) := by
  simp only [matSegs, List.length_append]; split_ifs <;> simp

theorem anyMat_bool (n : Nat) : anyMat t h n = 0 ∨ anyMat t h n = 1 := by
  unfold anyMat; split_ifs <;> simp

theorem anyMat_succ (n : Nat) (hb : t.main (n * h + 1) c_MAT = 0 ∨ t.main (n * h + 1) c_MAT = 1) :
    anyMat t h (n + 1) = t.main (n * h + 1) c_MAT + anyMat t h n - t.main (n * h + 1) c_MAT * anyMat t h n := by
  rcases hb with e | e
  · simp [anyMat, matSegs, e]
  · have hne : matSegs t h n ++ [n] ≠ [] := by simp
    simp only [anyMat, matSegs, e, if_true, one_mul, if_neg hne]
    split_ifs <;> norm_num

/-- The matured segments are exactly the segments below `n` with MAT = 1. -/
theorem matSegs_mem (n : Nat) : ∀ j, j ∈ matSegs t h n ↔ j < n ∧ t.main (j * h + 1) c_MAT = 1 := by
  induction n with
  | zero => intro j; simp [matSegs]
  | succ n ih =>
    intro j
    simp only [matSegs, List.mem_append]
    constructor
    · rintro (hj | hj)
      · obtain ⟨h1, h2⟩ := (ih j).1 hj; exact ⟨by omega, h2⟩
      · split_ifs at hj with hm
        · simp at hj; subst hj; exact ⟨by omega, hm⟩
        · simp at hj
    · rintro ⟨hj, hm⟩
      by_cases he : j = n
      · subst he; right; rw [if_pos hm]; simp
      · left; exact (ih j).2 ⟨by omega, hm⟩

theorem laterMat_succ (n : Nat) :
    laterMat t h (n + 1) = laterMat t h n + (if t.main (n * h + 1) c_MAT = 1 ∧ matSegs t h n ≠ [] then 1 else 0) := by
  unfold laterMat; rw [matSegs_length_succ]
  by_cases hm : t.main (n * h + 1) c_MAT = 1
  · by_cases hn : matSegs t h n = []
    · simp [hm, hn]
    · have : 0 < (matSegs t h n).length := List.length_pos_of_ne_nil hn
      simp [hm, hn]; omega
  · simp [hm]

/-- The first matured segment has no earlier one. -/
theorem matSegs_head : ∀ n (j0 : Nat) (rest : List Nat), matSegs t h n = j0 :: rest →
    matSegs t h j0 = [] ∧ t.main (j0 * h + 1) c_MAT = 1 ∧ j0 < n := by
  intro n
  induction n with
  | zero => intro j0 rest he; simp [matSegs] at he
  | succ n ih =>
    intro j0 rest he
    simp only [matSegs] at he
    rcases hn : matSegs t h n with _ | ⟨j0', rest'⟩
    · rw [hn, List.nil_append] at he
      rcases Decidable.em (t.main (n * h + 1) c_MAT = 1) with hm | hm
      · rw [if_pos hm] at he
        simp only [List.cons.injEq] at he
        obtain ⟨h1, _⟩ := he
        rw [← h1]; exact ⟨hn, hm, by omega⟩
      · rw [if_neg hm] at he; simp at he
    · rw [hn, List.cons_append] at he
      simp only [List.cons.injEq] at he
      obtain ⟨hj, _⟩ := he
      obtain ⟨h1, h2, h3⟩ := ih j0' rest' hn
      rw [← hj]; exact ⟨h1, h2, by omega⟩

/-- A second matured segment has exactly the first before it. -/
theorem matSegs_second : ∀ n (j0 j1 : Nat), matSegs t h n = [j0, j1] →
    matSegs t h j1 = [j0] ∧ t.main (j1 * h + 1) c_MAT = 1 ∧ j1 < n := by
  intro n
  induction n with
  | zero => intro j0 j1 he; simp [matSegs] at he
  | succ n ih =>
    intro j0 j1 he
    simp only [matSegs] at he
    rcases hn : matSegs t h n with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rw [hn, List.nil_append] at he
      rcases Decidable.em (t.main (n * h + 1) c_MAT = 1) with hm | hm
      · rw [if_pos hm] at he; simp at he
      · rw [if_neg hm] at he; simp at he
    · rw [hn] at he
      split_ifs at he with hm
      · simp only [List.singleton_append, List.cons.injEq, and_true] at he
        obtain ⟨h1, h2⟩ := he
        rw [← h2, ← h1]; exact ⟨hn, hm, by omega⟩
      · simp at he
    · rw [hn] at he
      split_ifs at he with hm
      · exfalso; have := congrArg List.length he; simp at this
      · rw [List.append_nil] at he
        obtain ⟨h1, h2, h3⟩ := ih j0 j1 (hn.trans he)
        exact ⟨h1, h2, by omega⟩

/-- Second-fire indicator of segment `j`: it is matured and an earlier one is. -/
def fireInd (t : Trace) (h j : Nat) : Int := if t.main (j * h + 1) c_MAT = 1 ∧ matSegs t h j ≠ [] then 1 else 0

theorem laterMat_succ_int (n : Nat) : ((laterMat t h (n + 1) : Nat) : Int) = laterMat t h n + fireInd t h n := by
  rw [laterMat_succ]; unfold fireInd; split_ifs <;> push_cast <;> ring

section trace
variable (M : ModPremises t segs h E P)
include M

/-- MAT is constant over a segment. -/
theorem mat_row (j : Nat) (hj : (j + 1) * h ≤ segs * h) (r : Nat) (hr1 : j * h ≤ r) (hr2 : r < (j + 1) * h) :
    t.main r c_MAT = t.main (j * h + 1) c_MAT := by
  have hs := (sat_op_structure M) Specie.Extracted.OpStructure.ogc310 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])
  have h2 := M.layout.two_le
  have hsh : (j + 1) * h = j * h + h := by ring
  rw [Specie.Machines.Grammar.mat_const M.layout hs j hj (hT M) r hr1 hr2, Specie.Machines.Grammar.mat_const M.layout hs j hj (hT M) (j * h + 1) (by omega) (by omega)]

/-- `MATC1 = sc1·MAT` over ℤ. -/
theorem matc1_eq (r : Nat) (hr : r < t.T) : t.main r c_MATC1 = t.pp r 1 * t.main r c_MAT := by
  have C := canon M; have B := bools M
  have h := M.deriv.matc1 r hr
  simp only [Specie.Machines.DerivedRanges.g_matc1, Specie.Extracted.OpSelectors.ogc9] at h
  have p1 := C.pp01 r 1 (by decide); have b := B.b 2969 (by decide) r hr; have c := C.main r c_MATC1
  have r1 := b01_range p1; have rb := b01_range b
  have z := lift1 C.prime h (by constructor <;> nlinarith [c.1, c.2, r1.1, r1.2, rb.1, rb.2])
  linarith

/-- Segment 0 (the coinbase) is not matured. -/
theorem mat_not_seg0 (r : Nat) (hr : r < t.T) (h6 : t.pp r 6 = 1) : t.main r c_MAT = 0 := by
  have C := canon M; have B := bools M
  have h := M.deriv.pin4 r hr
  simp only [Specie.Machines.DerivedRanges.g_pin4, Specie.Extracted.OpStructure.ogc479, h6] at h
  have b1 := b01_range (B.b 4374 (by decide) r hr); have b2 := b01_range (B.b 4376 (by decide) r hr)
  have b3 := b01_range (B.b 4375 (by decide) r hr); have b4 := b01_range (B.b 2969 (by decide) r hr)
  have z := lift1 C.prime h (by omega)
  omega

/-- PREVMAT inside segment `j` and on the first row after it. -/
theorem prevmat_seg : ∀ j, (j + 1) * h ≤ segs * h →
    (∀ r, j * h ≤ r → r < (j + 1) * h → t.main r c_PREVMAT = anyMat t h j)
    ∧ t.main ((j + 1) * h) 4825 = anyMat t h (j + 1) := by
  have C := canon M; have B := bools M; have G := M.mat_gates; have L := M.layout
  have hT := hT M; have hpad := M.hpad; have h2 := L.two_le
  have hold : ∀ j, (j + 1) * h ≤ segs * h → ∀ k, k < h → t.main (j * h + k) c_PREVMAT = t.main (j * h) c_PREVMAT := by
    intro j hj k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hkh : k < h := by omega
      have hs : (j + 1) * h = j * h + h := Nat.succ_mul j h
      rw [show j * h + (k + 1) = (j * h + k) + 1 by omega, prevmat_hold C G (j * h + k) (by omega) ?_, ih hkh]
      rw [L.smlast, if_neg]; intro hc; have := hc.2
      rw [show j * h + k = k + j * h by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkh] at this; omega
  have bnd : ∀ j, (j + 1) * h ≤ segs * h → t.main (j * h) c_PREVMAT = anyMat t h j → t.main ((j + 1) * h) 4825 = anyMat t h (j + 1) := by
    intro j hj hv
    have hs : (j + 1) * h = j * h + h := by ring
    have hlast : t.pp (j * h + (h - 1)) 3 = 1 := by
      rw [L.smlast, if_pos]; constructor
      · omega
      · rw [show j * h + (h - 1) = (h - 1) + j * h by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hstep := prevmat_set C B G (j * h + (h - 1)) (by omega) hlast
    rw [show j * h + (h - 1) + 1 = (j + 1) * h by omega] at hstep
    rw [hstep, hold j hj (h - 1) (by omega), hv, mat_row M j hj (j * h + (h - 1)) (by omega) (by omega)]
    rw [anyMat_succ j (B.b 2969 (by decide) (j * h + 1) (by omega))]
  intro j
  induction j with
  | zero =>
    intro hj
    have h0 : t.main 0 4825 = 0 := first_zero_of C G.prevmat0 rfl (by omega)
    have hin : ∀ r, 0 * h ≤ r → r < (0 + 1) * h → t.main r c_PREVMAT = anyMat t h 0 := by
      intro r _ hr
      have := hold 0 hj r (by omega)
      simp only [Nat.zero_mul, Nat.zero_add] at this
      rw [this, h0]; rfl
    exact ⟨hin, bnd 0 hj (by simp only [Nat.zero_mul]; rw [h0]; rfl)⟩
  | succ j ih =>
    intro hj
    have hs2 : (j + 1 + 1) * h = (j + 1) * h + h := by ring
    have hj' : (j + 1) * h ≤ segs * h := by omega
    obtain ⟨_, hb⟩ := ih hj'
    have hin : ∀ r, (j + 1) * h ≤ r → r < (j + 1 + 1) * h → t.main r c_PREVMAT = anyMat t h (j + 1) := by
      intro r hr1 hr2
      have := hold (j + 1) hj (r - (j + 1) * h) (by omega)
      rw [show (j + 1) * h + (r - (j + 1) * h) = r by omega] at this
      rw [this, hb]
    exact ⟨hin, bnd (j + 1) hj hb⟩

/-- On the padding tail PREVMAT is the block-wide carry. -/
theorem prevmat_tail : ∀ r, segs * h ≤ r → r < t.T → t.main r c_PREVMAT = anyMat t h segs := by
  have C := canon M; have G := M.mat_gates; have L := M.layout
  have hpos := M.hpos; have h2 := L.two_le
  have hseg : 0 < segs := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hpos; omega)
  have hfirst : t.main (segs * h) c_PREVMAT = anyMat t h segs := by
    obtain ⟨_, hb⟩ := prevmat_seg M (segs - 1) (by rw [Nat.sub_add_cancel hseg])
    rw [Nat.sub_add_cancel hseg] at hb; exact hb
  intro r hr
  induction r with
  | zero => intro _; have : segs * h = 0 := by omega
            rw [this] at hfirst; exact hfirst
  | succ r ih =>
    intro hrT
    by_cases he : segs * h = r + 1
    · rw [← he]; exact hfirst
    · rw [prevmat_hold C G r hrT (L.smlast_padding r (by omega)), ih (by omega) (by omega)]

/-- The second fire `MATC1·PREVMAT` on a row, in terms of the segment structure. -/
theorem fire_row (j : Nat) (hj : (j + 1) * h ≤ segs * h) (k : Nat) (hk : k < h) :
    t.main (j * h + k) c_MATC1 * t.main (j * h + k) c_PREVMAT = if k = 1 then fireInd t h j else 0 := by
  have C := canon M; have B := bools M; have L := M.layout
  have hT := hT M; have h2 := L.two_le
  have hsh : (j + 1) * h = j * h + h := by ring
  have hr : j * h + k < t.T := by omega
  rw [matc1_eq M (j * h + k) hr]
  have hmod : (j * h + k) % h = k := by
    rw [show j * h + k = k + j * h by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have hpm := (prevmat_seg M j hj).1 (j * h + k) (by omega) (by omega)
  rw [hpm, L.sc1]
  by_cases hk1 : k = 1
  · subst hk1
    rw [if_pos ⟨by omega, hmod⟩, if_pos rfl, one_mul]
    rw [mat_row M j hj (j * h + 1) (by omega) (by omega)]
    unfold fireInd anyMat
    rcases B.b 2969 (by decide) (j * h + 1) (by omega) with e | e <;> rw [e] <;> split_ifs <;> simp_all
  · rw [if_neg (fun hc => hk1 (by rw [← hmod]; exact hc.2)), if_neg hk1, zero_mul, zero_mul]

/-- MAT2ACC inside segment `j` and on the first row after it. -/
theorem mat2acc_seg : ∀ j, (j + 1) * h ≤ segs * h →
    (∀ k, k < h → t.main (j * h + k) c_MAT2ACC = laterMat t h j + (if 2 ≤ k then fireInd t h j else 0))
    ∧ t.main ((j + 1) * h) 4826 = laterMat t h (j + 1) := by
  have C := canon M; have B := bools M; have D := dranges M; have G := M.mat_gates; have L := M.layout
  have hT := hT M; have hpad := M.hpad; have h19 := M.h19; have hH := M.hH
  have step : ∀ r, r + 1 < t.T → t.main (r + 1) c_MAT2ACC = t.main r c_MAT2ACC + t.main r c_MATC1 * t.main r c_PREVMAT :=
    fun r hr => mat2acc_step C B D G hH r hr (mat2acc_range C B D G hH r (by omega))
  have inside : ∀ j, (j + 1) * h ≤ segs * h → t.main (j * h) c_MAT2ACC = laterMat t h j →
      ∀ k, k < h → t.main (j * h + k) c_MAT2ACC = laterMat t h j + (if 2 ≤ k then fireInd t h j else 0) := by
    intro j hj h0 k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      have hsh : (j + 1) * h = j * h + h := by ring
      rw [show j * h + (k + 1) = (j * h + k) + 1 by omega, step (j * h + k) (by omega), ih (by omega),
        fire_row M j hj k (by omega)]
      by_cases hk1 : k = 1
      · subst hk1; simp
      · rw [if_neg hk1]
        by_cases hk2 : 2 ≤ k
        · rw [if_pos hk2, if_pos (show 2 ≤ k + 1 by omega)]; ring
        · rw [if_neg hk2, if_neg (show ¬ (2 ≤ k + 1) by omega)]; ring
  have bnd : ∀ j, (j + 1) * h ≤ segs * h → t.main (j * h) c_MAT2ACC = laterMat t h j → t.main ((j + 1) * h) 4826 = laterMat t h (j + 1) := by
    intro j hj h0
    have hsh : (j + 1) * h = j * h + h := by ring
    rw [show (j + 1) * h = (j * h + (h - 1)) + 1 by omega, step _ (by omega), inside j hj h0 (h - 1) (by omega),
      fire_row M j hj (h - 1) (by omega), if_neg (show ¬ (h - 1 = 1) by omega), if_pos (show 2 ≤ h - 1 by omega), laterMat_succ_int]
    ring
  intro j
  induction j with
  | zero =>
    intro hj
    have h0 : t.main (0 * h) c_MAT2ACC = laterMat t h 0 := by
      simp only [Nat.zero_mul]; rw [first_zero_of C G.mat2acc0 rfl (by omega)]; rfl
    exact ⟨inside 0 hj h0, bnd 0 hj h0⟩
  | succ j ih =>
    intro hj
    have hs2 : (j + 1 + 1) * h = (j + 1) * h + h := by ring
    obtain ⟨_, hb⟩ := ih (by omega)
    exact ⟨inside (j + 1) hj hb, bnd (j + 1) hj hb⟩

/-- On the padding tail MAT2ACC is the block's later-matured count. -/
theorem mat2acc_tail : ∀ r, segs * h ≤ r → r < t.T → t.main r c_MAT2ACC = laterMat t h segs := by
  have C := canon M; have B := bools M; have D := dranges M; have G := M.mat_gates; have L := M.layout
  have hpos := M.hpos; have h2 := L.two_le; have hH := M.hH
  have hseg : 0 < segs := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hpos; omega)
  have hfirst : t.main (segs * h) c_MAT2ACC = laterMat t h segs := by
    obtain ⟨_, hb⟩ := mat2acc_seg M (segs - 1) (by rw [Nat.sub_add_cancel hseg])
    rw [Nat.sub_add_cancel hseg] at hb; exact hb
  intro r hr
  induction r with
  | zero => intro _; have : segs * h = 0 := by omega
            rw [this] at hfirst; exact hfirst
  | succ r ih =>
    intro hrT
    by_cases he : segs * h = r + 1
    · rw [← he]; exact hfirst
    · rw [mat2acc_step C B D G hH r hrT (mat2acc_range C B D G hH r (by omega)), ih (by omega) (by omega),
        matc1_eq M r (by omega), L.sc1, if_neg (by omega)]
      ring

/-- The public `has2_mat` is the later-matured count. -/
theorem has2mat_val : t.pub_ 157 = (laterMat t h segs : Int) := by
  have C := canon M; have B := bools M; have D := dranges M; have G := M.mat_gates; have L := M.layout
  have hpad := M.hpad; have hH := M.hH
  rw [has2mat_eq C B D G hH (t.T - 1) (by omega), mat2acc_tail M (t.T - 1) (by omega) (by omega),
    matc1_eq M (t.T - 1) (by omega), L.sc1, if_neg (by omega)]
  ring

/-- A block matures at most two segments. -/
theorem matSegs_len : (matSegs t h segs).length ≤ 2 := by
  have C := canon M; have G := M.mat_gates
  have hv := has2mat_val M
  rcases has2mat_bool C G (by have := M.hpad; omega) with e | e <;> rw [e] at hv <;> unfold laterMat at hv <;> omega

/-- The first matured segment's leaf is `mcb0`. -/
theorem mcb0_eq (j0 : Nat) (rest : List Nat) (he : matSegs t h segs = j0 :: rest) :
    (fun i : Fin 12 => t.pub_ (106 + i)) = Specie.Machines.SlotUniqueness.segC P t h j0 := by
  have C := canon M; have G := M.mat_gates; have L := M.layout
  have hT := hT M; have h19 := M.h19
  obtain ⟨hnil, hm, hj⟩ := matSegs_head (t := t) (h := h) segs j0 rest he
  have hj' : (j0 + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hj
  have hsh : (j0 + 1) * h = j0 * h + h := by ring
  have hr : j0 * h + 1 < t.T := by omega
  have hmod : (j0 * h + 1) % h = 1 := by
    rw [show j0 * h + 1 = 1 + j0 * h by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h1 : t.main (j0 * h + 1) c_MATC1 = 1 := by rw [matc1_eq M _ hr, L.sc1, if_pos ⟨by omega, hmod⟩, hm]; norm_num
  have h0 : t.main (j0 * h + 1) c_PREVMAT = 0 := by
    rw [(prevmat_seg M j0 hj').1 (j0 * h + 1) (by omega) (by omega)]; unfold anyMat; rw [if_pos hnil]
  rw [← first_weld C G (j0 * h + 1) hr h1 h0]
  exact (Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) (by omega) j0 hj' hT).2.2.1

/-- The second matured segment's leaf is `mcb1`. -/
theorem mcb1_eq (j0 j1 : Nat) (he : matSegs t h segs = [j0, j1]) :
    (fun i : Fin 12 => t.pub_ (145 + i)) = Specie.Machines.SlotUniqueness.segC P t h j1 := by
  have C := canon M; have G := M.mat_gates; have L := M.layout
  have hT := hT M; have h19 := M.h19
  obtain ⟨hprev, hm, hj⟩ := matSegs_second (t := t) (h := h) segs j0 j1 he
  have hj' : (j1 + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hj
  have hsh : (j1 + 1) * h = j1 * h + h := by ring
  have hr : j1 * h + 1 < t.T := by omega
  have hmod : (j1 * h + 1) % h = 1 := by
    rw [show j1 * h + 1 = 1 + j1 * h by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h1 : t.main (j1 * h + 1) c_MATC1 = 1 := by rw [matc1_eq M _ hr, L.sc1, if_pos ⟨by omega, hmod⟩, hm]; norm_num
  have hp : t.main (j1 * h + 1) c_PREVMAT = 1 := by
    rw [(prevmat_seg M j1 hj').1 (j1 * h + 1) (by omega) (by omega)]; unfold anyMat; rw [if_neg (by rw [hprev]; simp)]
  rw [← second_weld C G (j1 * h + 1) hr h1 hp]
  exact (Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) (by omega) j1 hj' hT).2.2.1

/-- With no matured segment, `mcb0` is zero. -/
theorem mcb0_zero (he : matSegs t h segs = []) : (fun i : Fin 12 => t.pub_ (106 + i)) = ZERO := by
  have C := canon M; have G := M.mat_gates; have L := M.layout
  have hpad := M.hpad; have hpos := M.hpos
  have S := parseSat M
  have hp : t.main (t.T - 1) c_PREVMAT = 0 := by
    rw [prevmat_tail M (t.T - 1) (by omega) (by omega)]; unfold anyMat; rw [if_pos he]
  have hia : t.main (t.T - 1) c_ISACT = 0 := by
    have := isact_tail C L M.deriv hpos (t.T - 1 - segs * h) (by omega)
    rwa [show segs * h + (t.T - 1 - segs * h) = t.T - 1 by omega] at this
  have hm : t.main (t.T - 1) c_MAT = 0 := ((Specie.Machines.Grammar.one_hot S.bools S.partition (t.T - 1) (by omega)).1 hia).2.2.2.2
  exact none_pin C G (t.T - 1) (by omega) hp hm

/-- On a matured segment SREGW = 0. -/
theorem mat_seg_sregw_zero (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hm : t.main (j * h + 1) c_MAT = 1) :
    t.main (j * h) c_SREGW = 0 := by
  have S := parseSat M; have B := bools M; have L := M.layout
  have hT := hT M; have h2 := L.two_le
  have hsh : (j + 1) * h = j * h + h := by ring
  have hr : j * h + 1 < t.T := by omega
  have hs := (sat_op_structure M) Specie.Extracted.OpStructure.ogc313 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])
  have hc := Specie.Machines.Grammar.reg_const L hs j hj hT (j * h + 1) (by omega) (by omega)
  have hia : t.main (j * h + 1) c_ISACT = 1 := by
    have hp := Specie.Machines.Grammar.partition S.partition (j * h + 1) hr
    have b1 := b01_range (B.b 2954 (by decide) _ hr); have b2 := b01_range (B.b 2955 (by decide) _ hr)
    have b3 := b01_range (B.b 4374 (by decide) _ hr); have b4 := b01_range (B.b 4376 (by decide) _ hr)
    rcases B.b 2953 (by decide) _ hr with e | e
    · exfalso; rw [e, hm] at hp; linarith
    · exact e
  have hsum := (Specie.Machines.Grammar.one_hot S.bools S.partition (j * h + 1) hr).2.1 hia
  have b1 := b01_range (B.b 2954 (by decide) _ hr); have b2 := b01_range (B.b 2955 (by decide) _ hr)
  have b3 := b01_range (B.b 4374 (by decide) _ hr); have b4 := b01_range (B.b 4376 (by decide) _ hr)
  rw [← hc]; linarith

/-- A non-register segment's amount word is `amountWord`: two 16-bit limbs, ten zero limbs. -/
theorem word0_eq_amountWord_of_noreg (Ec : Specie.Machines.TxEconomics.EconSat t) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hreg : t.main (j * h) c_SREGW = 0) :
    word t (j * h) 0 = amountWord (Specie.Machines.TxEconomics.amt t h j) := by
  have C := canon M; have G := M.mat_gates; have L := M.layout
  have hT := hT M; have h2 := L.two_le
  have hsh : (j + 1) * h = j * h + h := by ring
  obtain ⟨⟨l0, l1⟩, ⟨h0, h1⟩⟩ := Specie.Machines.TxEconomics.segment_amount_canonical M Ec j hj hreg
  have hp0 : t.pp (j * h) 0 = 1 := by rw [L.sc0, if_pos ⟨by omega, by simp⟩]
  have htail := amt_tail_zero C G (j * h) (by omega) hp0 hreg
  funext i
  simp only [word, amountWord, w, Specie.Machines.TxEconomics.amt, lo16, hi16]
  fin_cases i
  · simp; omega
  · simp; omega
  all_goals (simp; exact htail _ (by decide) (by decide))

theorem word0_eq_amountWord (Ec : Specie.Machines.TxEconomics.EconSat t) (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hm : t.main (j * h + 1) c_MAT = 1) :
    word t (j * h) 0 = amountWord (Specie.Machines.TxEconomics.amt t h j) :=
  word0_eq_amountWord_of_noreg M Ec j hj (mat_seg_sregw_zero M j hj hm)

/-- The popped leaf is `leaf_of` the matured segments' leaves, in trace order. -/
theorem leafOld_eq : Specie.Machines.CoinbaseLink.leafOld t P = RingModel.leafOf P ((matSegs t h segs).map (Specie.Machines.SlotUniqueness.segC P t h)) := by
  have hv := has2mat_val M
  have hlen := matSegs_len M
  unfold Specie.Machines.CoinbaseLink.leafOld
  rcases he : matSegs t h segs with _ | ⟨j0, _ | ⟨j1, _ | ⟨j2, rest⟩⟩⟩
  · have : t.pub_ 157 = 0 := by rw [hv]; unfold laterMat; rw [he]; rfl
    rw [if_neg (by rw [this]; norm_num), mcb0_zero M he]; rfl
  · have : t.pub_ 157 = 0 := by rw [hv]; unfold laterMat; rw [he]; rfl
    rw [if_neg (by rw [this]; norm_num), mcb0_eq M j0 [] he]; rfl
  · have : t.pub_ 157 = 1 := by rw [hv]; unfold laterMat; rw [he]; rfl
    rw [if_pos this, mcb0_eq M j0 [j1] he, mcb1_eq M j0 j1 he]; rfl
  · exfalso; rw [he] at hlen; simp at hlen

end trace

/-- A list whose predicate holds exactly on the first `n` indices filters to its first `n`. -/
theorem filter_eq_take (p : Nat → Bool) : ∀ (l : List Nat) (n : Nat), (∀ i (hi : i < l.length), p l[i] = decide (i < n)) →
    l.filter p = l.take n := by
  intro l
  induction l with
  | nil => intro n _; simp
  | cons a l ih =>
    intro n hp
    have h0 := hp 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    cases n with
    | zero =>
      have hl : l.filter p = [] := by
        rw [ih 0 (fun i hi => by have := hp (i + 1) (by simp; omega); simpa using this)]; simp
      simp only [List.filter_cons, h0]; simpa using hl
    | succ m =>
      have hl : l.filter p = l.take m := ih m (fun i hi => by have := hp (i + 1) (by simp; omega); simpa using this)
      simp only [List.filter_cons, h0, decide_true, List.take_succ_cons, hl]
      simp

/-- The specs of a transaction are never op 2. -/
theorem txSpecs_op_ne2 (H : Prim) (k : Nat) (tx : Tx Sig) : ∀ sp ∈ Specie.Protocol.ExecLink.txSpecs H k tx, sp.op ≠ 2 := by
  intro sp hsp
  simp only [Specie.Protocol.ExecLink.txSpecs, List.mem_append, List.mem_map] at hsp
  rcases hsp with (⟨i, _, rfl⟩ | ⟨o, _, rfl⟩) | hk
  · simp
  · simp
  · revert hk
    cases tx.kind <;> intro hk
    · simp at hk
    · simp only [List.mem_singleton] at hk; subst hk; simp
    · simp only [List.mem_singleton] at hk; subst hk; simp

/-- In `A ++ B` with `p` on all of `A` and none of `B`, `p` holds at `i` iff `i < |A|`. -/
theorem getElem_append_iff {α : Type} (p : α → Prop) : ∀ (A B : List α), (∀ a ∈ A, p a) → (∀ b ∈ B, ¬ p b) →
    ∀ i (hi : i < (A ++ B).length), (p (A ++ B)[i] ↔ i < A.length) := by
  intro A
  induction A with
  | nil => intro B _ hB i hi; simp only [List.nil_append] at hi ⊢; exact ⟨fun hp => absurd hp (hB _ (List.getElem_mem hi)), fun h => by simp at h⟩
  | cons a A ih =>
    intro B hA hB i hi
    cases i with
    | zero => simp only [List.cons_append, List.getElem_cons_zero, List.length_cons]; exact ⟨fun _ => by omega, fun _ => hA a (by simp)⟩
    | succ i =>
      simp only [List.cons_append, List.getElem_cons_succ, List.length_cons]
      rw [ih B (fun x hx => hA x (by simp [hx])) hB i (by simp at hi; simpa using hi)]
      omega

/-- Position `i` of the op table is an op-2 spec iff it is a matured position. -/
theorem opSpecs_op2_iff (H : Prim) (b : Body Sig) (i : Nat) (hi : i < (Specie.Protocol.ExecLink.opSpecs H b).length) :
    ((Specie.Protocol.ExecLink.opSpecs H b)[i]).op = 2 ↔ i < b.matured.length := by
  have e : Specie.Protocol.ExecLink.opSpecs H b = b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : Specie.Protocol.ExecLink.OpSpec))
      ++ ((List.range b.txs.length).flatMap (fun k => match b.txs[k]? with | some tx => Specie.Protocol.ExecLink.txSpecs H (k + 1) tx | none => [])
        ++ b.releases.map (fun r => ⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩)) := by
    unfold Specie.Protocol.ExecLink.opSpecs; exact List.append_assoc _ _ _
  have hA : ∀ sp ∈ b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : Specie.Protocol.ExecLink.OpSpec)), sp.op = 2 := by
    intro sp hsp; simp only [List.mem_map] at hsp; obtain ⟨m, _, rfl⟩ := hsp; rfl
  have hB : ∀ sp ∈ (List.range b.txs.length).flatMap (fun k => match b.txs[k]? with | some tx => Specie.Protocol.ExecLink.txSpecs H (k + 1) tx | none => [])
        ++ b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : Specie.Protocol.ExecLink.OpSpec)), ¬ sp.op = 2 := by
    intro sp hsp
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hsp
    rcases hsp with ⟨k, _, hk⟩ | ⟨r, _, hr⟩
    · rcases hb : b.txs[k]? with _ | tx
      · rw [hb] at hk; simp at hk
      · rw [hb] at hk; exact txSpecs_op_ne2 H (k + 1) tx _ hk
    · rw [← hr]; simp
  have := getElem_append_iff (fun sp : Specie.Protocol.ExecLink.OpSpec => sp.op = 2) _ _ hA hB i (by rw [← e]; exact hi)
  simp only [List.length_map] at this
  convert this using 2
  simp only [e]

/-- The spec at a matured position. -/
theorem opSpecs_getElem_matured (H : Prim) (b : Body Sig) (i : Nat) (hi : i < (Specie.Protocol.ExecLink.opSpecs H b).length) (hlt : i < b.matured.length) :
    (Specie.Protocol.ExecLink.opSpecs H b)[i] = ⟨2, 0, (b.matured[i]).2, (b.matured[i]).1, (b.matured[i]).1, 0⟩ := by
  simp only [Specie.Protocol.ExecLink.opSpecs, List.append_assoc]
  rw [List.getElem_append_left (by simp; omega), List.getElem_map]

section wire
variable (M : ModPremises t segs h E P) (Od : Specie.Machines.OpDigest.OdSat t) (H : Prim) (hP : H.P = P) (b : Body Sig)
  (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b) (hncl : ¬ Specie.Protocol.ExecLink.LeafCollision t P H b)
include M

/-- Op class from the op word: op 2 iff MAT, and an op-2 row has the bridge selectors off. -/
theorem class_of_opWord (j : Nat) (hj : (j + 1) * h ≤ segs * h) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0)
    (sp : Specie.Protocol.ExecLink.OpSpec) (hword : Specie.Machines.OpDigest.opWord t (j * h + 1) = Specie.Protocol.ExecLink.specWord sp) :
    (sp.op = 2 ↔ t.main (j * h + 1) c_MAT = 1)
    ∧ (sp.op = 2 → t.main (j * h + 1) c_SRELW = 0 ∧ t.main (j * h + 1) c_SLOCKW = 0 ∧ t.main (j * h + 1) c_SREGW = 0) := by
  have S := parseSat M
  have hhs : (j + 1) * h = j * h + h := by ring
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
  constructor
  · constructor
    · intro h2'
      rcases hdec with ⟨o, _⟩ | ⟨o, _⟩ | ⟨_, m, _⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩
      all_goals (first | exact m | (exfalso; rw [h2'] at o; norm_num at o))
    · intro hm
      rcases hdec with ⟨o, _, _, m, _⟩ | ⟨o, _, _, _, m, _⟩ | ⟨o, _⟩ | ⟨o, _, _, _, m, _⟩ | ⟨o, _, _, _, m, _⟩ | ⟨o, _, _, _, m, _⟩
      all_goals (first | exact_mod_cast o | (exfalso; rw [hm] at m; norm_num at m))
  · intro h2'
    rcases hdec with ⟨o, _⟩ | ⟨o, _⟩ | ⟨_, _, _, _, l, g, r⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩
    all_goals (first | exact ⟨r, l, g⟩ | (exfalso; rw [h2'] at o; norm_num at o))

/-- `SCB2C1 = sc1·SCB2` over ℤ. -/
theorem scb2c1_eq (r : Nat) (hr : r < t.T) : t.main r c_SCB2C1 = t.pp r 1 * t.main r c_SCB2 := by
  have C := canon M; have B := bools M
  have h := M.deriv.scb2c1 r hr
  simp only [Specie.Machines.DerivedRanges.g_scb2c1, Specie.Extracted.OpStructure.ogc477] at h
  have p1 := b01_range (C.pp01 r 1 (by decide)); have b := b01_range (B.b 4608 (by decide) r hr); have c := C.main r c_SCB2C1
  have z := lift1 C.prime h (by constructor <;> nlinarith [c.1, c.2, p1.1, p1.2, b.1, b.2])
  linarith

/-- A matured segment is an op segment (its op gate fires). -/
theorem gate_of_mat (j : Nat) (hj : j < segs) (hm : t.main (j * h + 1) c_MAT = 1) : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0 := by
  have S := parseSat M; have C := canon M; have B := bools M; have L := M.layout
  have hT := hT M; have h2 := L.two_le
  have hj' : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hj
  have hhs : (j + 1) * h = j * h + h := by ring
  have hr : j * h + 1 < t.T := by omega
  have hmod : (j * h + 1) % h = 1 := by
    rw [show j * h + 1 = 1 + j * h by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have p1 : t.pp (j * h + 1) 1 = 1 := by rw [L.sc1, if_pos ⟨by omega, hmod⟩]
  have hj0 : j ≠ 0 := by
    intro h0; subst h0
    have h6 : t.pp (0 * h + 1) 6 = 1 := by rw [L.scb]; simp only [Nat.zero_mul, Nat.zero_add]; rw [if_pos (by omega)]
    have := mat_not_seg0 M (0 * h + 1) hr h6
    rw [this] at hm; norm_num at hm
  have p32 : t.pp (j * h + 1) 32 = 0 := by rw [L.scbc1, if_neg]; intro hc; have := hc.1; have : j * h ≥ h := Nat.le_mul_of_pos_left h (by omega); omega
  have hscb2 : t.main (j * h + 1) c_SCB2 = 0 := by
    have g := ((sat_op_structure M) Specie.Extracted.OpStructure.ogc473 (by simp [Specie.Gen.LiftOpStructure.gates, Specie.Gen.LiftOpStructure.gates0, Specie.Gen.LiftOpStructure.gates1, Specie.Gen.LiftOpStructure.gates2])).row (j * h + 1) hr
    simp only [Specie.Extracted.OpStructure.ogc473, hm] at g
    have b1 := b01_range (B.b 4375 (by decide) _ hr); have b2 := b01_range (B.b 2954 (by decide) _ hr)
    have b3 := b01_range (B.b 4374 (by decide) _ hr); have b4 := b01_range (B.b 4376 (by decide) _ hr)
    have b5 := B.b 4608 (by decide) _ hr
    rcases b5 with e | e
    · exact e
    · exfalso; rw [e] at g; nlinarith
  have h4824 : t.main (j * h + 1) c_SCB2C1 = 0 := by rw [scb2c1_eq M _ hr, hscb2, mul_zero]
  have hia : t.main (j * h + 1) c_ISACT = 1 := by
    have hp := Specie.Machines.Grammar.partition S.partition (j * h + 1) hr
    have b1 := b01_range (B.b 2954 (by decide) _ hr); have b2 := b01_range (B.b 2955 (by decide) _ hr)
    have b3 := b01_range (B.b 4374 (by decide) _ hr); have b4 := b01_range (B.b 4376 (by decide) _ hr)
    rcases B.b 2953 (by decide) _ hr with e | e
    · exfalso; rw [e, hm] at hp; linarith
    · exact e
  simp only [Specie.Machines.OpDigest.opGate, p1, p32, h4824, hia]; norm_num

include Od hP hlink hncl

/-- An op segment is matured iff its position is a matured position. -/
theorem mat_iff_pos (j : Nat) (hj : j < segs) (hg : Specie.Machines.OpDigest.opGate t (j * h + 1) ≠ 0) :
    t.main (j * h + 1) c_MAT = 1 ↔ (opSegs t h j).length < b.matured.length := by
  have hj' : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hj
  obtain ⟨hi, hword, _⟩ := Specie.Machines.DigestStructural.spec_at_segment M H hP b hlink hncl j hj' hg
  rw [← (class_of_opWord M j hj' hg _ hword).1, opSpecs_op2_iff H b _ hi]

/-- The matured segments are the op segments at the matured positions. -/
theorem matSegs_eq_take : matSegs t h segs = (opSegs t h segs).take b.matured.length := by
  have hf : ∀ n, n ≤ segs → matSegs t h n = (opSegs t h n).filter (fun j => decide (t.main (j * h + 1) c_MAT = 1)) := by
    intro n
    induction n with
    | zero => intro _; simp [matSegs, opSegs]
    | succ n ih =>
      intro hn
      simp only [matSegs, opSegs, List.filter_append, ih (by omega)]
      congr 1
      by_cases hm : t.main (n * h + 1) c_MAT = 1
      · rw [if_pos hm, if_neg (gate_of_mat M n (by omega) hm)]; simp [hm]
      · rw [if_neg hm]; split_ifs <;> simp [hm]
  rw [hf segs le_rfl]
  apply filter_eq_take
  intro i hi
  obtain ⟨hjs, hg⟩ := opSegs_mem t h segs _ (List.getElem_mem hi)
  have hpos := Specie.Machines.DigestStructural.opSegs_index_inv t h segs i hi
  exact decide_eq_decide.mpr (by rw [mat_iff_pos M Od H hP b hlink hncl _ hjs hg, hpos])

/-- The wire matured list is the matured segments' leaves, with count, order and multiplicity. -/
theorem matured_list : b.matured.map (·.1) = (matSegs t h segs).map (Specie.Machines.SlotUniqueness.segC P t h) := by
  have L := M.layout; have hT := hT M; have h19 := M.h19
  obtain ⟨hlen, _⟩ := Specie.Protocol.ExecLink.op_components H hP b hlink hncl
  have hrows : Specie.Protocol.ExecLink.opRows t (t.T - 1) = (opSegs t h segs).map (fun j => j * h + 1) := by
    rw [opRows_real M, opRows_eq_opSegs M segs le_rfl]
  have hlen' : (opSegs t h segs).length = (Specie.Protocol.ExecLink.opSpecs H b).length := by rw [← hlen, hrows, List.length_map]
  have hn : b.matured.length ≤ (Specie.Protocol.ExecLink.opSpecs H b).length := by simp [Specie.Protocol.ExecLink.opSpecs]
  rw [matSegs_eq_take M Od H hP b hlink hncl]
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_map, List.length_take] <;> omega
  intro i hi1 hi2
  simp only [List.length_map] at hi1
  simp only [List.getElem_map, List.getElem_take]
  have hi : i < (Specie.Protocol.ExecLink.opSpecs H b).length := by omega
  obtain ⟨j, hj, hg, hpos, hword, hright⟩ := Specie.Machines.DigestStructural.segment_at_position M H hP b hlink hncl i hi
  have hi' : i < (opSegs t h segs).length := by omega
  obtain ⟨hjs, hg'⟩ := opSegs_mem t h segs _ (List.getElem_mem hi')
  have hjeq : j = (opSegs t h segs)[i] := by
    apply Specie.Machines.DigestStructural.pos_inj M j _ hj (Nat.mul_le_mul_right h hjs) hg hg'
    rw [hpos, Specie.Machines.DigestStructural.opSegs_index_inv t h segs i hi']
  have hspec : (Specie.Protocol.ExecLink.opSpecs H b)[i] = ⟨2, 0, (b.matured[i]).2, (b.matured[i]).1, (b.matured[i]).1, 0⟩ :=
    opSpecs_getElem_matured H b i hi hi1
  have hop : ((Specie.Protocol.ExecLink.opSpecs H b)[i]).op = 2 := by rw [hspec]
  obtain ⟨r0, l0, g0⟩ := (class_of_opWord M j hj hg _ hword).2 hop
  have hC : word t (j * h + 1) 263 = Specie.Machines.SlotUniqueness.segC P t h j :=
    (Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) (by omega) j hj hT).2.2.1
  have hpad := M.hpad
  have hsh : (j + 1) * h = j * h + h := by ring
  have hsel := Specie.Machines.OpDigest.rightb_sel Od (j * h + 1) (by omega)
  rw [hspec] at hright
  simp only at hright
  rw [← hjeq, ← hC, ← hright, hsel]
  funext k; simp [word, r0, l0, g0]

end wire

end Specie.Machines.MaturationLink
