import Specie.Gen.ExtractedBridge
import Specie.Machines.TraceSemantics
import Specie.Machines.CanonicalLayout
import Specie.Machines.LockContent
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Lock authorization: the lock digests on the transaction side and the lock-segment side agree.
The tx-side digest LKD and the lock-segment digest LK2D are Merkle-Damgard folds of row-ordered
word lists, modelled from the extracted bridge weld gates under one named premise: the Poseidon2
permutation blocks output P of their wired inputs (PermFaithful).
On a satisfied trace the two fold lists are either equal or form a concrete fold collision
(FoldCollision), so no injectivity of the fold is assumed.
Combined with LockContent, each executed mint, chain_id and amount word is a word the signed
transaction side folded. The last row never folds: it has no transition.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false

namespace Specie.Machines.LockAuth

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Layout Specie.Extracted.Bridge

abbrev Word := Fin 12 → Int
def ZERO : Word := fun _ => 0
/-- The 12-limb word at row r, columns c to c+11. -/
def word (t : Trace) (r c : Nat) : Word := fun i => t.main r (c + i)

/-- The word [DOM_LAST_OUTPUT, 0^11] consumed by the inner change-word compression. -/
def lastOutW : Word := fun i : Fin 12 => if i.val = 0 then 1279349588 else 0

/-- Premise: the perm blocks' output words are P of their wired inputs on every row. -/
structure PermFaithful (t : Trace) (P : Word → Word → Word) : Prop where
  lk  : ∀ r, r < t.T → word t r 1965 = P (word t r 1762) (word t r 3431)
  lk2 : ∀ r, r < t.T → word t r 2192 = P (word t r 1989) (word t r 5396)

/-- Idealised fold injectivity, kept as a name only; no theorem consumes it. -/
def FoldInjective (P : Word → Word → Word) : Prop := ∀ a b : List Word, a.foldl P ZERO = b.foldl P ZERO → a = b

/-- The lock-side fold gate at row r: SLOCKW*(sc0 + sc1 + next smlast) + SREGW*sc0. -/
def lockGate (t : Trace) (r : Nat) : Int :=
  t.main r c_SLOCKW * (t.pp r 0 + t.pp r 1 + t.pp (r + 1) 3) + t.main r c_SREGW * t.pp r 0

/-- The tx-side words folded strictly before row r: CPERM of each earlier SLF row. -/
def txList (t : Trace) : Nat → List Word
  | 0 => []
  | r + 1 => txList t r ++ (if t.main r c_SLF = 0 then [] else [word t r 3431])
/-- The lock-side words folded strictly before row r: LWIN of each earlier lock-gate row. -/
def lockList (t : Trace) : Nat → List Word
  | 0 => []
  | r + 1 => lockList t r ++ (if lockGate t r = 0 then [] else [word t r 5396])

/-- Every gate of the bridge weld region. -/
def bridgeGates : List Gate := [ogc0, ogc1, ogc2, ogc3, ogc4, ogc5, ogc6, ogc7, ogc8, ogc9, ogc10, ogc11, ogc12, ogc13, ogc14, ogc15, ogc16, ogc17, ogc18, ogc19, ogc20, ogc21, ogc22, ogc23, ogc24, ogc25, ogc26, ogc27, ogc28, ogc29, ogc30, ogc31, ogc32, ogc33, ogc34, ogc35, ogc36, ogc37, ogc38, ogc39, ogc40, ogc41, ogc42, ogc43, ogc44, ogc45, ogc46, ogc47, ogc48, ogc49, ogc50, ogc51, ogc52, ogc53, ogc54, ogc55, ogc56, ogc57, ogc58, ogc59, ogc60, ogc61, ogc62, ogc63, ogc64, ogc65, ogc66, ogc67, ogc68, ogc69, ogc70, ogc71, ogc72, ogc73, ogc74, ogc75, ogc76, ogc77, ogc78, ogc79, ogc80, ogc81, ogc82, ogc83]

variable {t : Trace} {P : Word → Word → Word}

theorem foldl_append_single (P : Word → Word → Word) (z : Word) (l : List Word) (w : Word) :
    (l ++ [w]).foldl P z = P (l.foldl P z) w := by simp [List.foldl_append]

/-- LKD at each row is the fold of the tx-side word list so far. -/
theorem lkd_model (F : PermFaithful t P) (hs : SatAll t bridgeGates) :
    ∀ r, r < t.T → word t r 1762 = (txList t r).foldl P ZERO := by
  intro r
  induction r with
  | zero =>
    intro hT; funext i; simp only [txList, List.foldl_nil, ZERO, word]
    fin_cases i
    · have hg := (hs ogc0 (by simp [bridgeGates])).row 0 hT; simp only [ogc0, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc1 (by simp [bridgeGates])).row 0 hT; simp only [ogc1, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc2 (by simp [bridgeGates])).row 0 hT; simp only [ogc2, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc3 (by simp [bridgeGates])).row 0 hT; simp only [ogc3, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc4 (by simp [bridgeGates])).row 0 hT; simp only [ogc4, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc5 (by simp [bridgeGates])).row 0 hT; simp only [ogc5, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc6 (by simp [bridgeGates])).row 0 hT; simp only [ogc6, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc7 (by simp [bridgeGates])).row 0 hT; simp only [ogc7, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc8 (by simp [bridgeGates])).row 0 hT; simp only [ogc8, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc9 (by simp [bridgeGates])).row 0 hT; simp only [ogc9, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc10 (by simp [bridgeGates])).row 0 hT; simp only [ogc10, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc11 (by simp [bridgeGates])).row 0 hT; simp only [ogc11, first_zero] at hg; simp at hg ⊢ <;> linarith
  | succ r ih =>
    intro hT
    have hr : r + 1 < t.T := hT
    have ihr := ih (by omega)
    simp only [txList]
    by_cases hslf : t.main r c_SLF = 0
    · simp only [hslf, if_true, List.append_nil]; rw [← ihr]; funext i; simp only [word]; fin_cases i
      · have hg := (hs ogc60 (by simp [bridgeGates])).interior r hr; simp only [ogc60, hslf] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc61 (by simp [bridgeGates])).interior r hr; simp only [ogc61, hslf] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc62 (by simp [bridgeGates])).interior r hr; simp only [ogc62, hslf] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc63 (by simp [bridgeGates])).interior r hr; simp only [ogc63, hslf] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc64 (by simp [bridgeGates])).interior r hr; simp only [ogc64, hslf] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc65 (by simp [bridgeGates])).interior r hr; simp only [ogc65, hslf] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc66 (by simp [bridgeGates])).interior r hr; simp only [ogc66, hslf] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc67 (by simp [bridgeGates])).interior r hr; simp only [ogc67, hslf] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc68 (by simp [bridgeGates])).interior r hr; simp only [ogc68, hslf] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc69 (by simp [bridgeGates])).interior r hr; simp only [ogc69, hslf] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc70 (by simp [bridgeGates])).interior r hr; simp only [ogc70, hslf] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc71 (by simp [bridgeGates])).interior r hr; simp only [ogc71, hslf] at hg; simp at hg ⊢ <;> linarith
    · simp only [hslf, if_false, foldl_append_single]; rw [← ihr, ← F.lk r (by omega)]; funext i; simp only [word]; fin_cases i
      · have hg := (hs ogc72 (by simp [bridgeGates])).interior r hr; simp only [ogc72] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith
      · have hg := (hs ogc73 (by simp [bridgeGates])).interior r hr; simp only [ogc73] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith
      · have hg := (hs ogc74 (by simp [bridgeGates])).interior r hr; simp only [ogc74] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith
      · have hg := (hs ogc75 (by simp [bridgeGates])).interior r hr; simp only [ogc75] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith
      · have hg := (hs ogc76 (by simp [bridgeGates])).interior r hr; simp only [ogc76] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith
      · have hg := (hs ogc77 (by simp [bridgeGates])).interior r hr; simp only [ogc77] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith
      · have hg := (hs ogc78 (by simp [bridgeGates])).interior r hr; simp only [ogc78] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith
      · have hg := (hs ogc79 (by simp [bridgeGates])).interior r hr; simp only [ogc79] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith
      · have hg := (hs ogc80 (by simp [bridgeGates])).interior r hr; simp only [ogc80] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith
      · have hg := (hs ogc81 (by simp [bridgeGates])).interior r hr; simp only [ogc81] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith
      · have hg := (hs ogc82 (by simp [bridgeGates])).interior r hr; simp only [ogc82] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith
      · have hg := (hs ogc83 (by simp [bridgeGates])).interior r hr; simp only [ogc83] at hg; simp at hg; rcases hg with h | h; exact absurd h hslf; simp at h ⊢ <;> linarith

/-- LK2D at each row is the fold of the lock-side word list so far. -/
theorem lk2d_model (F : PermFaithful t P) (hs : SatAll t bridgeGates) :
    ∀ r, r < t.T → word t r 1989 = (lockList t r).foldl P ZERO := by
  intro r
  induction r with
  | zero =>
    intro hT; funext i; simp only [lockList, List.foldl_nil, ZERO, word]
    fin_cases i
    · have hg := (hs ogc12 (by simp [bridgeGates])).row 0 hT; simp only [ogc12, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc13 (by simp [bridgeGates])).row 0 hT; simp only [ogc13, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc14 (by simp [bridgeGates])).row 0 hT; simp only [ogc14, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc15 (by simp [bridgeGates])).row 0 hT; simp only [ogc15, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc16 (by simp [bridgeGates])).row 0 hT; simp only [ogc16, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc17 (by simp [bridgeGates])).row 0 hT; simp only [ogc17, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc18 (by simp [bridgeGates])).row 0 hT; simp only [ogc18, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc19 (by simp [bridgeGates])).row 0 hT; simp only [ogc19, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc20 (by simp [bridgeGates])).row 0 hT; simp only [ogc20, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc21 (by simp [bridgeGates])).row 0 hT; simp only [ogc21, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc22 (by simp [bridgeGates])).row 0 hT; simp only [ogc22, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs ogc23 (by simp [bridgeGates])).row 0 hT; simp only [ogc23, first_zero] at hg; simp at hg ⊢ <;> linarith
  | succ r ih =>
    intro hT
    have hr : r + 1 < t.T := hT
    have ihr := ih (by omega)
    simp only [lockList]
    by_cases hg0 : lockGate t r = 0
    · simp only [hg0, if_true, List.append_nil]; rw [← ihr]; funext i; simp only [word]; fin_cases i
      · have hg := (hs ogc48 (by simp [bridgeGates])).interior r hr; simp only [ogc48] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc49 (by simp [bridgeGates])).interior r hr; simp only [ogc49] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc50 (by simp [bridgeGates])).interior r hr; simp only [ogc50] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc51 (by simp [bridgeGates])).interior r hr; simp only [ogc51] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc52 (by simp [bridgeGates])).interior r hr; simp only [ogc52] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc53 (by simp [bridgeGates])).interior r hr; simp only [ogc53] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc54 (by simp [bridgeGates])).interior r hr; simp only [ogc54] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc55 (by simp [bridgeGates])).interior r hr; simp only [ogc55] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc56 (by simp [bridgeGates])).interior r hr; simp only [ogc56] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc57 (by simp [bridgeGates])).interior r hr; simp only [ogc57] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc58 (by simp [bridgeGates])).interior r hr; simp only [ogc58] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
      · have hg := (hs ogc59 (by simp [bridgeGates])).interior r hr; simp only [ogc59] at hg; have e : lockGate t r = 0 := hg0; simp only [lockGate] at e; rw [e] at hg; simp at hg ⊢ <;> linarith
    · simp only [hg0, if_false, foldl_append_single]; rw [← ihr, ← F.lk2 r (by omega)]; funext i; simp only [word]; fin_cases i
      · have hg := (hs ogc36 (by simp [bridgeGates])).interior r hr; simp only [ogc36] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith
      · have hg := (hs ogc37 (by simp [bridgeGates])).interior r hr; simp only [ogc37] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith
      · have hg := (hs ogc38 (by simp [bridgeGates])).interior r hr; simp only [ogc38] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith
      · have hg := (hs ogc39 (by simp [bridgeGates])).interior r hr; simp only [ogc39] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith
      · have hg := (hs ogc40 (by simp [bridgeGates])).interior r hr; simp only [ogc40] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith
      · have hg := (hs ogc41 (by simp [bridgeGates])).interior r hr; simp only [ogc41] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith
      · have hg := (hs ogc42 (by simp [bridgeGates])).interior r hr; simp only [ogc42] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith
      · have hg := (hs ogc43 (by simp [bridgeGates])).interior r hr; simp only [ogc43] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith
      · have hg := (hs ogc44 (by simp [bridgeGates])).interior r hr; simp only [ogc44] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith
      · have hg := (hs ogc45 (by simp [bridgeGates])).interior r hr; simp only [ogc45] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith
      · have hg := (hs ogc46 (by simp [bridgeGates])).interior r hr; simp only [ogc46] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith
      · have hg := (hs ogc47 (by simp [bridgeGates])).interior r hr; simp only [ogc47] at hg; have e : lockGate t r ≠ 0 := hg0; simp only [lockGate] at e; simp at hg; rcases hg with h | h; exact absurd h e; simp at h ⊢ <;> linarith

/-- The last-row weld: LKD equals LK2D on row T-1. -/
theorem last_weld (hs : SatAll t bridgeGates) (hT : 0 < t.T) :
    word t (t.T - 1) 1762 = word t (t.T - 1) 1989 := by
  have hl : t.T - 1 + 1 = t.T := by omega
  funext i; simp only [word]; fin_cases i
  · have hg := (hs ogc24 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc24] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc25 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc25] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc26 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc26] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc27 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc27] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc28 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc28] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc29 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc29] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc30 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc30] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc31 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc31] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc32 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc32] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc33 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc33] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc34 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc34] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs ogc35 (by simp [bridgeGates])).lastRow (t.T - 1) hl; simp only [ogc35] at hg; simp at hg ⊢ <;> linarith

/-- A trace whose two fold lists differ yet fold to the same value from ZERO. -/
def FoldCollision (t : Trace) (P : Word → Word → Word) : Prop :=
  txList t (t.T - 1) ≠ lockList t (t.T - 1) ∧ (txList t (t.T - 1)).foldl P ZERO = (lockList t (t.T - 1)).foldl P ZERO

/-- On a satisfied trace the tx-side and lock-side word lists are equal, or collide. -/
theorem lock_words_authorized_or_collision (F : PermFaithful t P) (hs : SatAll t bridgeGates) (hT : 0 < t.T) :
    txList t (t.T - 1) = lockList t (t.T - 1) ∨ FoldCollision t P := by
  have hA := lkd_model F hs (t.T - 1) (by omega)
  have hB := lk2d_model F hs (t.T - 1) (by omega)
  have hW := last_weld hs hT
  by_cases he : txList t (t.T - 1) = lockList t (t.T - 1)
  · exact Or.inl he
  · exact Or.inr ⟨he, by rw [← hA, ← hB]; exact hW⟩

/-- Under the non-collision hypothesis the tx-side and lock-side word lists are equal. -/
theorem lock_words_authorized (F : PermFaithful t P) (hnc : ¬ FoldCollision t P)
    (hs : SatAll t bridgeGates) (hT : 0 < t.T) :
    txList t (t.T - 1) = lockList t (t.T - 1) := by
  rcases lock_words_authorized_or_collision F hs hT with h | h
  · exact h
  · exact absurd h hnc

private theorem retained_at_rank {α : Type} (xs : Nat → List α) (step : Nat → List α)
    (appendRow : ∀ r, xs (r + 1) = xs r ++ step r)
    {r : Nat} {w : α} (atRow : step r = [w]) :
    ∀ m, r < m → (xs m)[(xs r).length]? = some w := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rw [appendRow]
    by_cases eq : r = m
    · subst m
      simp [atRow, List.getElem?_append_right le_rfl]
    · have h := ih (by omega)
      have bound : (xs r).length < (xs m).length := by
        by_contra! hle
        simp [List.getElem?_eq_none hle] at h
      rw [List.getElem?_append_left bound]
      exact h

theorem words_at_same_rank (F : PermFaithful t P) (hnc : ¬ FoldCollision t P)
    (hs : SatAll t bridgeGates) (signed executed : Nat)
    (hSigned : signed < t.T - 1) (hExecuted : executed < t.T - 1)
    (activeSigned : t.main signed c_SLF ≠ 0) (activeExecuted : lockGate t executed ≠ 0)
    (rank : (txList t signed).length = (lockList t executed).length) :
    word t signed 3431 = word t executed 5396 := by
  have signedAt := retained_at_rank (txList t)
    (fun r => if t.main r c_SLF = 0 then [] else [word t r 3431])
    (fun _ => rfl) (r := signed) (w := word t signed 3431) (if_neg activeSigned) _ hSigned
  have executedAt := retained_at_rank (lockList t)
    (fun r => if lockGate t r = 0 then [] else [word t r 5396])
    (fun _ => rfl) (r := executed) (w := word t executed 5396) (if_neg activeExecuted) _ hExecuted
  rw [lock_words_authorized F hnc hs (by omega), rank, executedAt] at signedAt
  exact (Option.some.inj signedAt).symm

/-- A lock-gate row's word belongs to the lock list of every later prefix. -/
theorem lockList_mem (r : Nat) (hg : lockGate t r ≠ 0) : ∀ m, r < m → word t r 5396 ∈ lockList t m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [lockList]
    by_cases hk : r < k
    · exact List.mem_append_left _ (ih hk)
    · have : r = k := by omega
      subst this; simp [hg]

/-- A lock segment's mint, chain_id and amount words are words of the tx-side fold list. -/
theorem executed_lock_words_are_signed_fold_words (L : Layout segs h t.pp) (F : PermFaithful t P) (hnc : ¬ FoldCollision t P)
    (hs : SatAll t bridgeGates) (hT0 : 0 < t.T) (h3 : 3 ≤ h)
    (s : Nat) (hsh : s % h = 0) (hreal : s + h ≤ segs * h) (hT : segs * h ≤ t.T)
    (hlock0 : t.main s c_SLOCKW = 1) (hlock1 : t.main (s + 1) c_SLOCKW = 1) (hlock2 : t.main (s + h - 2) c_SLOCKW = 1)
    (hsreg0 : t.main s c_SREGW = 0) (hsreg1 : t.main (s + 1) c_SREGW = 0) (hsreg2 : t.main (s + h - 2) c_SREGW = 0) :
    word t s 5396 ∈ txList t (t.T - 1) ∧ word t (s + 1) 5396 ∈ txList t (t.T - 1)
      ∧ word t (s + h - 2) 5396 ∈ txList t (t.T - 1) := by
  have h2 := L.two_le
  rw [lock_words_authorized F hnc hs hT0]
  have hsc0 : t.pp s 0 = 1 := by rw [L.sc0]; simp [hsh]; omega
  have hsc1 : t.pp (s + 1) 1 = 1 := by
    rw [L.sc1]; have : (s + 1) % h = 1 := by rw [Nat.add_mod, hsh, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp [this]; omega
  have hnl : t.pp (s + h - 2 + 1) 3 = 1 := by
    rw [L.smlast]; have e : s + h - 2 + 1 = s + (h - 1) := by omega
    have : (s + (h - 1)) % h = h - 1 := by rw [Nat.add_mod, hsh, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e]; simp [this]; omega
  have nn : ∀ r c, c = 0 ∨ c = 1 ∨ c = 3 → 0 ≤ t.pp r c := by
    intro r c hc; rcases hc with rfl | rfl | rfl
    · rw [L.sc0]; split <;> norm_num
    · rw [L.sc1]; split <;> norm_num
    · rw [L.smlast]; split <;> norm_num
  refine ⟨lockList_mem s ?_ _ (by omega), lockList_mem (s + 1) ?_ _ (by omega), lockList_mem (s + h - 2) ?_ _ (by omega)⟩
  · simp only [lockGate, hlock0, hsreg0, hsc0]; have := nn s 1 (by simp); have := nn (s + 1) 3 (by simp); linarith
  · simp only [lockGate, hlock1, hsreg1, hsc1]; have := nn (s + 1) 0 (by simp); have := nn (s + 1 + 1) 3 (by simp); linarith
  · simp only [lockGate, hlock2, hsreg2, hnl]; have := nn (s + h - 2) 0 (by simp); have := nn (s + h - 2) 1 (by simp); linarith

end Specie.Machines.LockAuth
