import Specie.Machines.TraceSemantics
import Specie.Machines.KoalaLift
import Specie.Gen.LiftBoolCols
import Specie.Machines.CanonicalLayout
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Field-lift core: from gates checked modulo p to gates over the integers.
The deployed AIR checks each gate modulo p = 2^31 - 2^24 + 1 over canonical cells, while the
authorization theorems consume the gates over the integers. A factor bounded by |f| < p that
vanishes mod p vanishes over the integers; a product of such factors does too, because p is prime.
The generated per-region lift proofs are built from `bounded_liftable` and `mul_liftable`.
The file also fixes the range tables and the canonical-cell, boolean and derived-range structures
that those proofs read.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.LiftCore

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

open Specie.Trace

def P : Int := Specie.Poseidon2.p

/-- x is liftable: vanishing mod p implies vanishing over the integers. -/
def Liftable (x : Int) : Prop := x % 2130706433 = 0 → x = 0

/-- A value strictly inside (-p, p) is liftable. -/
theorem bounded_liftable (x : Int) (h : -2130706433 < x ∧ x < 2130706433) : Liftable x := by
  intro hm
  exact Int.eq_zero_of_abs_lt_dvd (Int.dvd_of_emod_eq_zero hm) (by rw [abs_lt]; omega)

/-- A product is liftable when one factor is, and the other only when the first is non-zero. -/
theorem mul_liftable_gated (hp : Nat.Prime 2130706433) {a b : Int} (ha : Liftable a) (hb : a ≠ 0 → Liftable b) : Liftable (a * b) := by
  intro hm
  by_cases ha0 : a = 0
  · rw [ha0]; ring
  · have hd : ((2130706433 : ℕ) : Int) ∣ a * b := by push_cast; exact Int.dvd_of_emod_eq_zero hm
    rcases Int.Prime.dvd_mul' hp hd with h | h
    · have h' : a % 2130706433 = 0 := Int.emod_eq_zero_of_dvd (by exact_mod_cast h)
      exact absurd (ha h') ha0
    · have h' : b % 2130706433 = 0 := Int.emod_eq_zero_of_dvd (by exact_mod_cast h)
      rw [hb ha0 h']; ring

theorem mul_liftable_gated' (hp : Nat.Prime 2130706433) {a b : Int} (hb : Liftable b) (ha : b ≠ 0 → Liftable a) : Liftable (a * b) := by
  rw [mul_comm]; exact mul_liftable_gated hp hb ha

theorem mul_liftable (hp : Nat.Prime 2130706433) {a b : Int} (ha : Liftable a) (hb : Liftable b) : Liftable (a * b) := by
  intro hm
  have hd : ((2130706433 : ℕ) : Int) ∣ a * b := by push_cast; exact Int.dvd_of_emod_eq_zero hm
  rcases Int.Prime.dvd_mul' hp hd with h | h
  · have h' : a % 2130706433 = 0 := Int.emod_eq_zero_of_dvd (by exact_mod_cast h)
    rw [ha h']; ring
  · have h' : b % 2130706433 = 0 := Int.emod_eq_zero_of_dvd (by exact_mod_cast h)
    rw [hb h']; ring

-- Modular satisfaction is defined once, in `Specie.Lift`; two distinct but equal predicates
-- would not unify with each other's lemmas.
export Specie.Lift (SatModP SatAllModP)

theorem nextRow_lt {T r : Nat} (hr : r < T) : nextRow T r < T := by
  unfold nextRow; exact Nat.mod_lt _ (by omega)

/-- Derived 0/1 columns whose booleanity follows from other lifted gates, not their own gate. -/
def derived01Cols : List Nat := [2963, 2957, 2958, 2970, 4824, 3444, 2962, 3445, 2960, 2961, 2965, 2959, 2967, 2968, 5395]
/-- Derived small ranges (column, lo, hi) that follow from other lifted gates. -/
def derivedRangeTable : List (Nat × Int × Int) :=
  [(3443, 0, 2), (4827, 0, 1073741824), (4828, 0, 1073741824), (531, 0, 131070), (532, 0, 131070),
   (538, 0, 904264930), (539, 0, 904264930), (540, 0, 904264930), (541, 0, 904264930),
   (527, 0, 904264930), (528, 0, 904264930), (529, 0, 904264930), (530, 0, 904264930), (4373, 0, 13798)]

/-- Gated booleans (column, preprocessed selector): 0/1 on rows where the selector is 1. -/
def gatedBoolTable : List (Nat × Nat) := [(514, 2), (514, 39), (514, 3)]
/-- Public-input ranges (index, lo, hi) that hold on the whole trace. -/
def pubRangeTable : List (Nat × Int × Int) := [(24, 0, 581876), (25, 0, 1517), (90, 0, 65537), (91, 0, 65535)]
/-- Preprocessed weight ranges (column, lo, hi) that hold on every row. -/
def ppRangeTable : List (Nat × Int × Int) := [(37, 0, 32768), (38, 0, 8192)]
/-- Ranges (column, preprocessed selector, lo, hi) that hold where the selector is 1. -/
def gatedPpRangeTable : List (Nat × Nat × Int × Int) :=
  [(5391, 39, 0, 65535), (5392, 39, 0, 16383), (5391, 3, 0, 65535), (5392, 3, 0, 16383),
   (0, 7, 0, 65535), (1, 7, 0, 65535)]
def fdloHighCols : List Nat := (List.range 9).map (551 + ·)
/-- Ranges (column, main selector, lo, hi) that hold where the selector is non-zero. -/
def gatedRangeTable : List (Nat × Nat × Int × Int) :=
  [(3960, 2963, 0, 65535), (3961, 2963, 0, 65535), (2658, 2963, 0, 65535), (2659, 2963, 0, 65535),
   (2975, 3444, 0, 65535), (2976, 3444, 0, 65535), (2966, 2959, 0, 1), (4827, 2963, 0, 32), (4828, 2963, 0, 32),
   (1759, 4377, 0, 65535), (1760, 4377, 0, 65535),
   (5864, 2963, 0, 65535), (5865, 2963, 0, 65535)] ++ fdloHighCols.map (fun c => (c, 2963, 0, 0))

/-- The 0/1 preprocessed columns the lifts read, those the Layout gives closed forms for. -/
def pp01Cols : List Nat := [0, 1, 2, 3, 6, 7, 8, 32, 33, 34, 35, 36, 39, 40, 41, 42]
/-- Public-input ranges (index, selector, lo, hi) that hold where the main selector is non-zero. -/
def gatedPubTable : List (Nat × Nat × Int × Int) := [(118, 3444, 0, 65535), (119, 3444, 0, 65535)]

/-- Canonical decoding: p is prime and every main cell and public input is in [0, p). -/
structure CanonCells (t : Trace) : Prop where
  prime : Nat.Prime 2130706433
  main : ∀ r c, 0 ≤ t.main r c ∧ t.main r c < 2130706433
  pub : ∀ i, 0 ≤ t.pub_ i ∧ t.pub_ i < 2130706433

/-- What the generated lifts read: canonical cells plus 0/1-ness of the selector columns. -/
structure Canon (t : Trace) : Prop where
  prime : Nat.Prime 2130706433
  main : ∀ r c, 0 ≤ t.main r c ∧ t.main r c < 2130706433
  pp01 : ∀ r c, c ∈ pp01Cols → t.pp r c = 0 ∨ t.pp r c = 1
  pub : ∀ i, 0 ≤ t.pub_ i ∧ t.pub_ i < 2130706433

theorem canon_of_layout {segs h : Nat} (K : CanonCells t) (L : Specie.Layout.Layout segs h t.pp) : Canon t :=
  ⟨K.prime, K.main, fun r c hc => by
    simp only [pp01Cols, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [L.sc0]; split <;> simp
    · rw [L.sc1]; split <;> simp
    · rw [L.sm]; split <;> simp
    · rw [L.smlast]; split <;> simp
    · rw [L.scb]; split <;> simp
    · rw [L.sgen]; split <;> simp
    · rw [L.sfin]; split <;> simp
    · rw [L.scbc1]; split <;> simp
    · rw [L.lexp]; split <;> simp
    · rw [L.lfold]; split <;> simp
    · rw [L.lcmp]; split <;> simp
    · rw [L.is_seg1]; split <;> simp
    · rw [L.fmid]; split <;> simp
    · rw [L.p2]; split <;> simp
    · rw [L.p3]; split <;> simp
    · rw [L.p4]; split <;> simp, K.pub⟩

/-- The booleanity gate of column c: l c * (l c - 1). -/
def bgate (c : Nat) : Gate := fun l _ _ _ _ _ _ _ => (l c) * ((l c) - (1))

/-- For every boolean column, every row's cell is 0 or 1. -/
structure Bools (t : Trace) : Prop where
  b : ∀ c, c ∈ boolColsList → ∀ r, r < t.T → t.main r c = 0 ∨ t.main r c = 1

/-- Derived 0/1 and range facts for columns with no booleanity gate of their own. -/
structure DRanges (t : Trace) : Prop where
  b01 : ∀ c, c ∈ derived01Cols → ∀ r, r < t.T → t.main r c = 0 ∨ t.main r c = 1
  rg : ∀ c lo hi, (c, lo, hi) ∈ derivedRangeTable → ∀ r, r < t.T → lo ≤ t.main r c ∧ t.main r c ≤ hi
  gb : ∀ col sel, (col, sel) ∈ gatedBoolTable → ∀ r, r < t.T → t.pp r sel = 1 → t.main r col = 0 ∨ t.main r col = 1
  ppr : ∀ c lo hi, (c, lo, hi) ∈ ppRangeTable → ∀ r, lo ≤ t.pp r c ∧ t.pp r c ≤ hi
  pubr : ∀ i lo hi, (i, lo, hi) ∈ pubRangeTable → lo ≤ t.pub_ i ∧ t.pub_ i ≤ hi
  gpr : ∀ col sel lo hi, (col, sel, lo, hi) ∈ gatedPpRangeTable → ∀ r, r < t.T → t.pp r sel = 1 → lo ≤ t.main r col ∧ t.main r col ≤ hi
  gr : ∀ col sel lo hi, (col, sel, lo, hi) ∈ gatedRangeTable → ∀ r, r < t.T → t.main r sel ≠ 0 → lo ≤ t.main r col ∧ t.main r col ≤ hi
  gp : ∀ i sel lo hi, (i, sel, lo, hi) ∈ gatedPubTable → ∀ r, r < t.T → t.main r sel ≠ 0 → lo ≤ t.pub_ i ∧ t.pub_ i ≤ hi
  excl : ∀ r, r < t.T → t.main r c_SLKTX * t.main r c_SRGTX = 0
  onehot : ∀ r, r < t.T → t.main r c_DEL + t.main r c_INS + t.main r c_MAT + t.main r c_SLOCKW + t.main r c_SREGW ≤ 1

/-- Hand-lift form for one factor, with the modular hypothesis first. -/
theorem lift1 (hp : Nat.Prime 2130706433) {a : Int} (h : a % 2130706433 = 0) (ha : -2130706433 < a ∧ a < 2130706433) : a = 0 :=
  bounded_liftable a ha h
/-- Hand-lift form for a product of two bounded factors. -/
theorem lift2 (hp : Nat.Prime 2130706433) {a b : Int} (h : (a * b) % 2130706433 = 0)
    (ha : -2130706433 < a ∧ a < 2130706433) (hb : -2130706433 < b ∧ b < 2130706433) : a * b = 0 :=
  mul_liftable hp (bounded_liftable a ha) (bounded_liftable b hb) h
/-- The twelve spent-input public-input limbs, indices 66 to 77. -/
def spentCinPis : List Nat := (List.range 12).map (66 + ·)

/-- Hand-lift form for a product of three bounded factors. -/
theorem lift3 (hp : Nat.Prime 2130706433) {a b c : Int} (h : (a * (b * c)) % 2130706433 = 0)
    (ha : -2130706433 < a ∧ a < 2130706433) (hb : -2130706433 < b ∧ b < 2130706433) (hc : -2130706433 < c ∧ c < 2130706433) : a * (b * c) = 0 :=
  mul_liftable hp (bounded_liftable a ha) (mul_liftable hp (bounded_liftable b hb) (bounded_liftable c hc)) h

/-- If |a| <= A and |b| <= B then |a*b| <= A*B, stated as an interval. -/
theorem mul_abs_bounds {a b A B : Int} (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) : -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 : |a| ≤ A := abs_le.mpr ha; have h2 : |b| ≤ B := abs_le.mpr hb
  have h3 : |a * b| ≤ A * B := by rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
  exact abs_le.mp h3

/-- A boolean fact as an interval, which omega consumes without a case split. -/
theorem b01_range {x : Int} (h : x = 0 ∨ x = 1) : 0 ≤ x ∧ x ≤ 1 := by rcases h with rfl | rfl <;> simp

theorem bool_of_modp (C : Canon t) (c r : Nat) (hr : r < t.T) (hm : SatModP t (bgate c)) :
    t.main r c = 0 ∨ t.main r c = 1 := by
  have h := hm r hr
  simp only [bgate] at h
  have hc := C.main r c
  have hz := mul_liftable C.prime (bounded_liftable _ (by omega)) (bounded_liftable (t.main r c - 1) (by omega)) h
  rcases mul_eq_zero.mp hz with h0 | h1
  · left; exact h0
  · right; linarith

/-- The booleanity gates lift with canonical cells alone, since both factors are bounded. -/
theorem bools_of_modp (C : Canon t) (hm : ∀ c, c ∈ boolColsList → SatModP t (bgate c)) : Bools t :=
  ⟨fun c hc r hr => bool_of_modp C c r hr (hm c hc)⟩

end Specie.Machines.LiftCore
