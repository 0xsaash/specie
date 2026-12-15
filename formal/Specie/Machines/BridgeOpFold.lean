import Specie.Gen.ExtractedBridgeOpDigest
import Specie.Machines.OpDigest
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Bridge-op digest fold: what the block's bridge-op digest public input equals.
The digest is the Merkle-Damgard fold, seeded with zero, of the same op leaves the execution
root folds, taken over only the bridge rows (gate = sc1 * (SLOCKW + SRELW + SREGW)). It is derived
from the machine-extracted accumulator gates (seed on the first row, public-input weld on the
last, hold off gate rows, advance on gate rows) under the satisfaction hypothesis, with the fold
permutation as the named premise `BdPermFaithful` and the leaf permutation from `OpPermFaithful`.
With one gate row r0 the digest is exactly P ZERO (P (opWord r0) (RIGHTB r0)); with none it is ZERO.
Columns: 4381..4392 accumulator, 4584..4595 fold-permutation output, 767..778 leaf permutation
output, 4374/4375/4376 lock/release/register selectors, public inputs 120..131 the digest.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace Specie.Machines.BridgeOpFold

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.Extracted.BridgeOpDigest

structure BdSat (t : Trace) : Prop where
  seed : SatAll t [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11]
  weld : SatAll t [ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23]
  hold : SatAll t [ogc24, ogc25, ogc26, ogc27, ogc28, ogc29, ogc30, ogc31, ogc32, ogc33, ogc34, ogc35]
  adv : SatAll t [ogc36, ogc37, ogc38, ogc39, ogc40, ogc41, ogc42, ogc43, ogc44, ogc45, ogc46, ogc47]

/-- Premise: the fold permutation output is P of the accumulator and the leaf on every row. -/
structure BdPermFaithful (t : Trace) (P : Word → Word → Word) : Prop where
  fold : ∀ r, r < t.T → word t r 4584 = P (word t r 4381) (word t r 767)

variable {t : Trace} {P : Word → Word → Word}

/-- The accumulator advance gate sc1 * (SLOCKW + SRELW + SREGW) at row r. -/
def bdGate (t : Trace) (r : Nat) : Int := t.pp r 1 * (t.main r c_SLOCKW + t.main r c_SRELW + t.main r c_SREGW)

-- spec: rule:bridgeposition
/-- At most one bridge op per block: any two bridge-gate rows coincide. -/
def BdUnique (t : Trace) : Prop := ∀ r r', r < t.T → r' < t.T → bdGate t r ≠ 0 → bdGate t r' ≠ 0 → r = r'

theorem BdUnique.k1 {t : Trace} (hU : BdUnique t) (r0 : Nat) (hr0 : r0 < t.T) (hg : bdGate t r0 ≠ 0) :
    ∀ r, r < t.T → bdGate t r ≠ 0 → r = r0 := fun r hr hg' => hU r r0 hr hr0 hg' hg

theorem bdacc_seed (hs : BdSat t) (hT : 0 < t.T) : word t 0 4381 = ZERO := by
  funext i; simp only [ZERO, word]; fin_cases i
  · have hg := (hs.seed ogc0 (by simp)).row 0 hT; simp only [ogc0, first_zero] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed ogc1 (by simp)).row 0 hT; simp only [ogc1, first_zero] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed ogc2 (by simp)).row 0 hT; simp only [ogc2, first_zero] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed ogc3 (by simp)).row 0 hT; simp only [ogc3, first_zero] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed ogc4 (by simp)).row 0 hT; simp only [ogc4, first_zero] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed ogc5 (by simp)).row 0 hT; simp only [ogc5, first_zero] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed ogc6 (by simp)).row 0 hT; simp only [ogc6, first_zero] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed ogc7 (by simp)).row 0 hT; simp only [ogc7, first_zero] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed ogc8 (by simp)).row 0 hT; simp only [ogc8, first_zero] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed ogc9 (by simp)).row 0 hT; simp only [ogc9, first_zero] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed ogc10 (by simp)).row 0 hT; simp only [ogc10, first_zero] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.seed ogc11 (by simp)).row 0 hT; simp only [ogc11, first_zero] at hg; simp at hg ⊢ <;> linarith

theorem bdacc_hold (hs : BdSat t) (r : Nat) (hT : r + 1 < t.T) (hg : bdGate t r = 0) : word t (r + 1) 4381 = word t r 4381 := by
  funext i; simp only [word]; fin_cases i
  · have hg' := (hs.hold ogc24 (by simp)).interior r hT; simp only [ogc24] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc25 (by simp)).interior r hT; simp only [ogc25] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc26 (by simp)).interior r hT; simp only [ogc26] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc27 (by simp)).interior r hT; simp only [ogc27] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc28 (by simp)).interior r hT; simp only [ogc28] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc29 (by simp)).interior r hT; simp only [ogc29] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc30 (by simp)).interior r hT; simp only [ogc30] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc31 (by simp)).interior r hT; simp only [ogc31] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc32 (by simp)).interior r hT; simp only [ogc32] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc33 (by simp)).interior r hT; simp only [ogc33] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc34 (by simp)).interior r hT; simp only [ogc34] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.hold ogc35 (by simp)).interior r hT; simp only [ogc35] at hg'; have e : bdGate t r = 0 := hg; simp only [bdGate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith

theorem bdacc_advance (hs : BdSat t) (r : Nat) (hT : r + 1 < t.T) (hg : bdGate t r ≠ 0) : word t (r + 1) 4381 = word t r 4584 := by
  have e : t.pp r 1 * (t.main r c_SLOCKW + t.main r c_SRELW + t.main r c_SREGW) ≠ 0 := hg
  funext i; simp only [word]; fin_cases i
  · have hg' := (hs.adv ogc36 (by simp)).interior r hT; simp only [ogc36] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith
  · have hg' := (hs.adv ogc37 (by simp)).interior r hT; simp only [ogc37] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith
  · have hg' := (hs.adv ogc38 (by simp)).interior r hT; simp only [ogc38] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith
  · have hg' := (hs.adv ogc39 (by simp)).interior r hT; simp only [ogc39] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith
  · have hg' := (hs.adv ogc40 (by simp)).interior r hT; simp only [ogc40] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith
  · have hg' := (hs.adv ogc41 (by simp)).interior r hT; simp only [ogc41] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith
  · have hg' := (hs.adv ogc42 (by simp)).interior r hT; simp only [ogc42] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith
  · have hg' := (hs.adv ogc43 (by simp)).interior r hT; simp only [ogc43] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith
  · have hg' := (hs.adv ogc44 (by simp)).interior r hT; simp only [ogc44] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith
  · have hg' := (hs.adv ogc45 (by simp)).interior r hT; simp only [ogc45] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith
  · have hg' := (hs.adv ogc46 (by simp)).interior r hT; simp only [ogc46] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith
  · have hg' := (hs.adv ogc47 (by simp)).interior r hT; simp only [ogc47] at hg'; rw [one_mul] at hg'; rcases mul_eq_zero.mp hg' with h | h; exact absurd h e; simp; linarith

/-- The digest public input equals the accumulator on the last row. -/
theorem bdacc_pi (hs : BdSat t) (hT : 0 < t.T) : (fun i : Fin 12 => t.pub_ (120 + i)) = word t (t.T - 1) 4381 := by
  have hl : t.T - 1 + 1 = t.T := by omega
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.weld ogc12 (by simp)).lastRow (t.T - 1) hl; simp only [ogc12] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc13 (by simp)).lastRow (t.T - 1) hl; simp only [ogc13] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc14 (by simp)).lastRow (t.T - 1) hl; simp only [ogc14] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc15 (by simp)).lastRow (t.T - 1) hl; simp only [ogc15] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc16 (by simp)).lastRow (t.T - 1) hl; simp only [ogc16] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc17 (by simp)).lastRow (t.T - 1) hl; simp only [ogc17] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc18 (by simp)).lastRow (t.T - 1) hl; simp only [ogc18] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc19 (by simp)).lastRow (t.T - 1) hl; simp only [ogc19] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc20 (by simp)).lastRow (t.T - 1) hl; simp only [ogc20] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc21 (by simp)).lastRow (t.T - 1) hl; simp only [ogc21] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc22 (by simp)).lastRow (t.T - 1) hl; simp only [ogc22] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weld ogc23 (by simp)).lastRow (t.T - 1) hl; simp only [ogc23] at hg; simp at hg ⊢ <;> linarith

/-- The accumulator stays at its seed up to and including the first gate row. -/
theorem bdacc_zero_below (hs : BdSat t) (r0 : Nat) (hK : ∀ r, r < r0 → bdGate t r = 0) :
    ∀ r, r ≤ r0 → r < t.T → word t r 4381 = ZERO := by
  intro r
  induction r with
  | zero => intro _ hT; exact bdacc_seed hs hT
  | succ r ih => intro hr hT; rw [bdacc_hold hs r hT (hK r (by omega))]; exact ih (by omega) (by omega)

/-- After the gate row the accumulator holds its value. -/
theorem bdacc_hold_above (hs : BdSat t) (r0 : Nat) (hK : ∀ r, r0 < r → r < t.T → bdGate t r = 0) :
    ∀ d, r0 + 1 + d < t.T → word t (r0 + 1 + d) 4381 = word t (r0 + 1) 4381 := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hT
    rw [show r0 + 1 + (d + 1) = r0 + 1 + d + 1 by omega, bdacc_hold hs (r0 + 1 + d) (by omega) (hK _ (by omega) (by omega))]
    exact ih (by omega)

/-- With no gate row the digest public input is zero. -/
theorem bdacc_none (hs : BdSat t) (hT : 0 < t.T) (hno : ∀ r, r < t.T → bdGate t r = 0) :
    (fun i : Fin 12 => t.pub_ (120 + i)) = ZERO := by
  rw [bdacc_pi hs hT]
  exact bdacc_zero_below hs (t.T - 1) (fun r hr => hno r (by omega)) (t.T - 1) le_rfl (by omega)

/-- With exactly one gate row r0 the digest is P ZERO (P (opWord r0) (RIGHTB r0)). -/
theorem bdacc_single (hs : BdSat t) (F : BdPermFaithful t P) (Fo : Specie.Machines.OpDigest.OpPermFaithful t P)
    (r0 : Nat) (hr0 : r0 + 1 < t.T) (hg : bdGate t r0 ≠ 0) (hK1 : ∀ r, r < t.T → bdGate t r ≠ 0 → r = r0) :
    (fun i : Fin 12 => t.pub_ (120 + i)) = P ZERO (P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018)) := by
  have hK : ∀ r, r < t.T → r ≠ r0 → bdGate t r = 0 := fun r hr hne => by
    by_contra h; exact hne (hK1 r hr h)
  rw [bdacc_pi hs (by omega)]
  have hstep : word t (r0 + 1) 4381 = P ZERO (P (Specie.Machines.OpDigest.opWord t r0) (word t r0 1018)) := by
    rw [bdacc_advance hs r0 hr0 hg, F.fold r0 (by omega), Fo.leaf r0 (by omega),
      bdacc_zero_below hs r0 (fun r hr => hK r (by omega) (by omega)) r0 le_rfl (by omega)]
  rw [← hstep]
  have := bdacc_hold_above hs r0 (fun r hr hrT => hK r hrT (by omega)) (t.T - 1 - (r0 + 1)) (by omega)
  rw [show r0 + 1 + (t.T - 1 - (r0 + 1)) = t.T - 1 by omega] at this
  exact this

end Specie.Machines.BridgeOpFold
