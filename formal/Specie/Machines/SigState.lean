import Specie.Gen.AirColumns
import Specie.Gen.ExtractedAuthSeam
import Specie.Gen.ExtractedSig
import Specie.Gen.ExtractedOpSelectors
import Specie.Machines.AuthorizationModP
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols

/-!
Signature to state: proves input authorization of a valid transaction from the composed AIR.
The block trace and the signature batch are joined by two public-input welds. The block folds,
over its active deletes in segment order, the consumed leaves' owner limbs into `owner_digest`
and their signed messages into `msg_digest`; the batch folds, over its real groups in order, the
XMSS root each authentication path reaches and each verified WOTS message into the same digests.
So the root verified at batch position i is the owner limb of the leaf consumed at delete i, and
the message verified there is that delete's message (for a v1 transaction, its signed message),
or this trace exhibits a concrete collision of the Merkle-Damgard fold (`SigFoldCollision`).
No global property of the hash is assumed. WOTS and XMSS verification itself is the standing
Poseidon2 premise, applied per position.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4000000

namespace Specie.Machines.SigState

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth

variable {t : Trace} {P : Word → Word → Word}

/-- Equal mapped lists agree pointwise. -/
theorem map_eq_pointwise {α β : Type} {f g : α → β} {l1 l2 : List α} (h : l1.map f = l2.map g) :
    l1.length = l2.length ∧ ∀ i (h1 : i < l1.length) (h2 : i < l2.length), f l1[i] = g l2[i] := by
  have hl : l1.length = l2.length := by have := congrArg List.length h; simpa using this
  refine ⟨hl, fun i h1 h2 => ?_⟩
  have h' := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some] at h'
  exact Option.some.inj h'

def replayGates : List Gate := [Specie.Extracted.AuthSeam.ogc0, Specie.Extracted.AuthSeam.ogc1, Specie.Extracted.AuthSeam.ogc2, Specie.Extracted.AuthSeam.ogc3, Specie.Extracted.AuthSeam.ogc4, Specie.Extracted.AuthSeam.ogc5, Specie.Extracted.AuthSeam.ogc6, Specie.Extracted.AuthSeam.ogc7, Specie.Extracted.AuthSeam.ogc8, Specie.Extracted.AuthSeam.ogc9, Specie.Extracted.AuthSeam.ogc10, Specie.Extracted.AuthSeam.ogc11]
def seedOGates : List Gate := [Specie.Extracted.AuthSeam.ogc36, Specie.Extracted.AuthSeam.ogc37, Specie.Extracted.AuthSeam.ogc38, Specie.Extracted.AuthSeam.ogc39, Specie.Extracted.AuthSeam.ogc40, Specie.Extracted.AuthSeam.ogc41, Specie.Extracted.AuthSeam.ogc42, Specie.Extracted.AuthSeam.ogc43, Specie.Extracted.AuthSeam.ogc44, Specie.Extracted.AuthSeam.ogc45, Specie.Extracted.AuthSeam.ogc46, Specie.Extracted.AuthSeam.ogc47]
def seedMGates : List Gate := [Specie.Extracted.AuthSeam.ogc48, Specie.Extracted.AuthSeam.ogc49, Specie.Extracted.AuthSeam.ogc50, Specie.Extracted.AuthSeam.ogc51, Specie.Extracted.AuthSeam.ogc52, Specie.Extracted.AuthSeam.ogc53, Specie.Extracted.AuthSeam.ogc54, Specie.Extracted.AuthSeam.ogc55, Specie.Extracted.AuthSeam.ogc56, Specie.Extracted.AuthSeam.ogc57, Specie.Extracted.AuthSeam.ogc58, Specie.Extracted.AuthSeam.ogc59]
def weldOGates : List Gate := [Specie.Extracted.AuthSeam.ogc60, Specie.Extracted.AuthSeam.ogc61, Specie.Extracted.AuthSeam.ogc62, Specie.Extracted.AuthSeam.ogc63, Specie.Extracted.AuthSeam.ogc64, Specie.Extracted.AuthSeam.ogc65, Specie.Extracted.AuthSeam.ogc66, Specie.Extracted.AuthSeam.ogc67, Specie.Extracted.AuthSeam.ogc68, Specie.Extracted.AuthSeam.ogc69, Specie.Extracted.AuthSeam.ogc70, Specie.Extracted.AuthSeam.ogc71]
def weldMGates : List Gate := [Specie.Extracted.AuthSeam.ogc72, Specie.Extracted.AuthSeam.ogc73, Specie.Extracted.AuthSeam.ogc74, Specie.Extracted.AuthSeam.ogc75, Specie.Extracted.AuthSeam.ogc76, Specie.Extracted.AuthSeam.ogc77, Specie.Extracted.AuthSeam.ogc78, Specie.Extracted.AuthSeam.ogc79, Specie.Extracted.AuthSeam.ogc80, Specie.Extracted.AuthSeam.ogc81, Specie.Extracted.AuthSeam.ogc82, Specie.Extracted.AuthSeam.ogc83]
def holdOGates : List Gate := [Specie.Extracted.AuthSeam.ogc84, Specie.Extracted.AuthSeam.ogc85, Specie.Extracted.AuthSeam.ogc86, Specie.Extracted.AuthSeam.ogc87, Specie.Extracted.AuthSeam.ogc88, Specie.Extracted.AuthSeam.ogc89, Specie.Extracted.AuthSeam.ogc90, Specie.Extracted.AuthSeam.ogc91, Specie.Extracted.AuthSeam.ogc92, Specie.Extracted.AuthSeam.ogc93, Specie.Extracted.AuthSeam.ogc94, Specie.Extracted.AuthSeam.ogc95]
def holdMGates : List Gate := [Specie.Extracted.AuthSeam.ogc96, Specie.Extracted.AuthSeam.ogc97, Specie.Extracted.AuthSeam.ogc98, Specie.Extracted.AuthSeam.ogc99, Specie.Extracted.AuthSeam.ogc100, Specie.Extracted.AuthSeam.ogc101, Specie.Extracted.AuthSeam.ogc102, Specie.Extracted.AuthSeam.ogc103, Specie.Extracted.AuthSeam.ogc104, Specie.Extracted.AuthSeam.ogc105, Specie.Extracted.AuthSeam.ogc106, Specie.Extracted.AuthSeam.ogc107]
def advOGates : List Gate := [Specie.Extracted.AuthSeam.ogc120, Specie.Extracted.AuthSeam.ogc121, Specie.Extracted.AuthSeam.ogc122, Specie.Extracted.AuthSeam.ogc123, Specie.Extracted.AuthSeam.ogc124, Specie.Extracted.AuthSeam.ogc125, Specie.Extracted.AuthSeam.ogc126, Specie.Extracted.AuthSeam.ogc127, Specie.Extracted.AuthSeam.ogc128, Specie.Extracted.AuthSeam.ogc129, Specie.Extracted.AuthSeam.ogc130, Specie.Extracted.AuthSeam.ogc131]
def advMGates : List Gate := [Specie.Extracted.AuthSeam.ogc132, Specie.Extracted.AuthSeam.ogc133, Specie.Extracted.AuthSeam.ogc134, Specie.Extracted.AuthSeam.ogc135, Specie.Extracted.AuthSeam.ogc136, Specie.Extracted.AuthSeam.ogc137, Specie.Extracted.AuthSeam.ogc138, Specie.Extracted.AuthSeam.ogc139, Specie.Extracted.AuthSeam.ogc140, Specie.Extracted.AuthSeam.ogc141, Specie.Extracted.AuthSeam.ogc142, Specie.Extracted.AuthSeam.ogc143]

/-- The authorization-seam gates this module reads, satisfied over the integers. -/
structure BlkSat (t : Trace) : Prop where
  replay : SatAll t replayGates
  seedO : SatAll t seedOGates
  seedM : SatAll t seedMGates
  weldO : SatAll t weldOGates
  weldM : SatAll t weldMGates
  holdO : SatAll t holdOGates
  holdM : SatAll t holdMGates
  advO : SatAll t advOGates
  advM : SatAll t advMGates

/-- Premise: the owner-fold and message-fold permutations compute `P` on every row. -/
structure BlkPermFaithful (t : Trace) (P : Word → Word → Word) : Prop where
  owner : ∀ r, r < t.T → word t r 1496 = P (word t r 1293) (word t r 12)
  msg : ∀ r, r < t.T → word t r 1735 = P (word t r 1532) (word t r 1520)

/-- The fold gate `SDCM0 * ISACT` at row `r`. -/
def dgate (t : Trace) (r : Nat) : Int := t.main r c_DCM0 * t.main r c_ISACT
/-- The active-delete commit rows strictly before row `r`, in row order. -/
def delRows (t : Trace) : Nat → List Nat
  | 0 => []
  | r + 1 => delRows t r ++ (if dgate t r = 0 then [] else [r])
/-- The consumed leaf's owner limb on a delete's commit row. -/
def ownerAt (t : Trace) (q : Nat) : Word := word t q 12
/-- The delete's witnessed signed message. -/
def msgAt (t : Trace) (q : Nat) : Word := word t q 1520

theorem delRows_mem (q : Nat) (hg : dgate t q ≠ 0) : ∀ r, q < r → q ∈ delRows t r := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    simp only [delRows]
    by_cases hqr : q = r
    · subst hqr; simp [hg]
    · exact List.mem_append_left _ (ih (by omega))

theorem delRows_elem : ∀ r, ∀ q, q ∈ delRows t r → q < r ∧ dgate t q ≠ 0 := by
  intro r; induction r with
  | zero => intro q h; simp [delRows] at h
  | succ r ih =>
    intro q h; simp only [delRows, List.mem_append] at h
    rcases h with h | h
    · have := ih q h; omega
    · by_cases hg : dgate t r = 0
      · simp [hg] at h
      · simp [hg] at h; subst h; exact ⟨by omega, hg⟩

theorem owd_advance (hs : BlkSat t) (r : Nat) (hT : r + 1 < t.T) (hg : dgate t r ≠ 0) : word t (r + 1) 1293 = word t r 1496 := by
  funext i; simp only [word]; fin_cases i
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc120 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc120] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc121 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc121] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc122 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc122] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc123 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc123] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc124 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc124] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc125 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc125] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc126 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc126] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc127 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc127] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc128 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc128] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc129 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc129] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc130 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc130] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advO Specie.Extracted.AuthSeam.ogc131 (by simp [advOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc131] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
theorem owd_hold (hs : BlkSat t) (r : Nat) (hT : r + 1 < t.T) (hg : dgate t r = 0) : word t (r + 1) 1293 = word t r 1293 := by
  funext i; simp only [word]; fin_cases i
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc84 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc84] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc85 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc85] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc86 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc86] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc87 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc87] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc88 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc88] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc89 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc89] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc90 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc90] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc91 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc91] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc92 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc92] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc93 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc93] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc94 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc94] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdO Specie.Extracted.AuthSeam.ogc95 (by simp [holdOGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc95] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
theorem msgd_advance (hs : BlkSat t) (r : Nat) (hT : r + 1 < t.T) (hg : dgate t r ≠ 0) : word t (r + 1) 1532 = word t r 1735 := by
  funext i; simp only [word]; fin_cases i
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc132 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc132] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc133 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc133] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc134 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc134] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc135 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc135] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc136 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc136] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc137 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc137] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc138 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc138] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc139 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc139] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc140 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc140] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc141 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc141] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc142 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc142] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.advM Specie.Extracted.AuthSeam.ogc143 (by simp [advMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc143] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
theorem msgd_hold (hs : BlkSat t) (r : Nat) (hT : r + 1 < t.T) (hg : dgate t r = 0) : word t (r + 1) 1532 = word t r 1532 := by
  funext i; simp only [word]; fin_cases i
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc96 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc96] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc97 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc97] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc98 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc98] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc99 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc99] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc100 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc100] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc101 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc101] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc102 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc102] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc103 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc103] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc104 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc104] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc105 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc105] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc106 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc106] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.holdM Specie.Extracted.AuthSeam.ogc107 (by simp [holdMGates])).interior r hT; simp only [Specie.Extracted.AuthSeam.ogc107] at hg'; have e : dgate t r = 0 := hg; simp only [dgate] at e; rw [e] at hg'; simp at hg' ⊢ <;> linarith

/-- OWD is the fold of the owners of the active deletes before row `r`. -/
theorem owd_model (F : BlkPermFaithful t P) (hs : BlkSat t) : ∀ r, r < t.T → word t r 1293 = ((delRows t r).map (ownerAt t)).foldl P ZERO := by
  intro r
  induction r with
  | zero =>
    intro hT; funext i; simp only [delRows, List.map_nil, List.foldl_nil, ZERO, word]; fin_cases i
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc36 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc36, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc37 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc37, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc38 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc38, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc39 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc39, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc40 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc40, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc41 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc41, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc42 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc42, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc43 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc43, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc44 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc44, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc45 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc45, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc46 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc46, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedO Specie.Extracted.AuthSeam.ogc47 (by simp [seedOGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc47, first_zero] at hg; simp at hg ⊢ <;> linarith
  | succ r ih =>
    intro hT
    have ihr := ih (by omega)
    simp only [delRows]
    by_cases hg : dgate t r = 0
    · simp only [hg, if_true, List.append_nil]; rw [owd_hold hs r hT hg, ihr]
    · simp only [hg, if_false, List.map_append, List.map_cons, List.map_nil, foldl_append_single]
      rw [owd_advance hs r hT hg, F.owner r (by omega), ihr]; rfl

/-- MSGD is the fold of the messages of the active deletes before row `r`. -/
theorem msgd_model (F : BlkPermFaithful t P) (hs : BlkSat t) : ∀ r, r < t.T → word t r 1532 = ((delRows t r).map (msgAt t)).foldl P ZERO := by
  intro r
  induction r with
  | zero =>
    intro hT; funext i; simp only [delRows, List.map_nil, List.foldl_nil, ZERO, word]; fin_cases i
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc48 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc48, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc49 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc49, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc50 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc50, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc51 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc51, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc52 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc52, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc53 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc53, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc54 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc54, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc55 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc55, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc56 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc56, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc57 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc57, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc58 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc58, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seedM Specie.Extracted.AuthSeam.ogc59 (by simp [seedMGates])).row 0 hT; simp only [Specie.Extracted.AuthSeam.ogc59, first_zero] at hg; simp at hg ⊢ <;> linarith
  | succ r ih =>
    intro hT
    have ihr := ih (by omega)
    simp only [delRows]
    by_cases hg : dgate t r = 0
    · simp only [hg, if_true, List.append_nil]; rw [msgd_hold hs r hT hg, ihr]
    · simp only [hg, if_false, List.map_append, List.map_cons, List.map_nil, foldl_append_single]
      rw [msgd_advance hs r hT hg, F.msg r (by omega), ihr]; rfl

/-- `owner_digest` is the fold of all consumed owners. -/
theorem owner_digest_is_owner_set (F : BlkPermFaithful t P) (hs : BlkSat t) (hT : 0 < t.T) :
    (fun i : Fin 12 => t.pub_ (54 + i)) = ((delRows t (t.T - 1)).map (ownerAt t)).foldl P ZERO := by
  rw [← owd_model F hs (t.T - 1) (by omega)]
  have hl : t.T - 1 + 1 = t.T := by omega
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc60 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc60] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc61 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc61] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc62 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc62] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc63 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc63] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc64 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc64] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc65 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc65] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc66 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc66] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc67 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc67] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc68 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc68] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc69 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc69] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc70 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc70] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldO Specie.Extracted.AuthSeam.ogc71 (by simp [weldOGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc71] at hg; simp at hg ⊢ <;> linarith

/-- `msg_digest` is the fold of all consumed deletes' messages. -/
theorem msg_digest_is_msg_set (F : BlkPermFaithful t P) (hs : BlkSat t) (hT : 0 < t.T) :
    (fun i : Fin 12 => t.pub_ (78 + i)) = ((delRows t (t.T - 1)).map (msgAt t)).foldl P ZERO := by
  rw [← msgd_model F hs (t.T - 1) (by omega)]
  have hl : t.T - 1 + 1 = t.T := by omega
  funext i; simp only [word]; fin_cases i
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc72 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc72] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc73 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc73] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc74 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc74] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc75 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc75] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc76 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc76] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc77 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc77] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc78 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc78] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc79 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc79] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc80 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc80] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc81 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc81] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc82 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc82] at hg; simp at hg ⊢ <;> linarith
  · have hg := (hs.weldM Specie.Extracted.AuthSeam.ogc83 (by simp [weldMGates])).lastRow (t.T - 1) hl; simp only [Specie.Extracted.AuthSeam.ogc83] at hg; simp at hg ⊢ <;> linarith

/-- Anti-replay: on an active delete row the witnessed message is the transaction's latched message. -/
theorem delete_msg_is_txmsg (hs : BlkSat t) (r : Nat) (hT : r < t.T) (hg : dgate t r ≠ 0) : word t r 1520 = word t r 3948 := by
  funext i; simp only [word]; fin_cases i
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc0 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc0] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc1 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc1] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc2 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc2] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc3 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc3] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc4 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc4] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc5 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc5] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc6 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc6] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc7 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc7] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc8 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc8] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc9 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc9] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc10 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc10] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith
  · have hg' := (hs.replay Specie.Extracted.AuthSeam.ogc11 (by simp [replayGates])).row r hT; simp only [Specie.Extracted.AuthSeam.ogc11] at hg'; have e : dgate t r ≠ 0 := hg; simp only [dgate] at e; simp at hg'; rcases hg' with h | h; exact absurd (mul_eq_zero.mpr h) e; simp at h ⊢ <;> linarith

def rseedGates : List Gate := [Specie.Extracted.Sig.ogc0, Specie.Extracted.Sig.ogc1, Specie.Extracted.Sig.ogc2, Specie.Extracted.Sig.ogc3, Specie.Extracted.Sig.ogc4, Specie.Extracted.Sig.ogc5, Specie.Extracted.Sig.ogc6, Specie.Extracted.Sig.ogc7, Specie.Extracted.Sig.ogc8, Specie.Extracted.Sig.ogc9, Specie.Extracted.Sig.ogc10, Specie.Extracted.Sig.ogc11]
def rholdGates : List Gate := [Specie.Extracted.Sig.ogc12, Specie.Extracted.Sig.ogc13, Specie.Extracted.Sig.ogc14, Specie.Extracted.Sig.ogc15, Specie.Extracted.Sig.ogc16, Specie.Extracted.Sig.ogc17, Specie.Extracted.Sig.ogc18, Specie.Extracted.Sig.ogc19, Specie.Extracted.Sig.ogc20, Specie.Extracted.Sig.ogc21, Specie.Extracted.Sig.ogc22, Specie.Extracted.Sig.ogc23]
def radvGates : List Gate := [Specie.Extracted.Sig.ogc24, Specie.Extracted.Sig.ogc25, Specie.Extracted.Sig.ogc26, Specie.Extracted.Sig.ogc27, Specie.Extracted.Sig.ogc28, Specie.Extracted.Sig.ogc29, Specie.Extracted.Sig.ogc30, Specie.Extracted.Sig.ogc31, Specie.Extracted.Sig.ogc32, Specie.Extracted.Sig.ogc33, Specie.Extracted.Sig.ogc34, Specie.Extracted.Sig.ogc35]
def rbindGates : List Gate := [Specie.Extracted.Sig.ogc36, Specie.Extracted.Sig.ogc37, Specie.Extracted.Sig.ogc38, Specie.Extracted.Sig.ogc39, Specie.Extracted.Sig.ogc40, Specie.Extracted.Sig.ogc41, Specie.Extracted.Sig.ogc42, Specie.Extracted.Sig.ogc43, Specie.Extracted.Sig.ogc44, Specie.Extracted.Sig.ogc45, Specie.Extracted.Sig.ogc46, Specie.Extracted.Sig.ogc47]

/-- The signature-batch gates this module reads, satisfied over the integers. -/
structure SigSat (t : Trace) : Prop where
  seed : SatAll t rseedGates
  hold : SatAll t rholdGates
  adv : SatAll t radvGates
  bind : SatAll t rbindGates

/-- Premise: the batch's preprocessed layout and the booleanity it needs around the bind row. -/
structure SigLayout (t : Trace) (b : Nat) : Prop where
  last01 : ∀ r, r < t.T → t.pp r 58 = 0 ∨ t.pp r 58 = 1
  bind_row : b < t.T ∧ t.pp b 62 = 1 ∧ t.pp b 58 = 1
  no_last_after : ∀ r, b < r → r < t.T → t.pp r 58 = 0
  ir01 : ∀ r, r < t.T → t.pp r 58 = 1 → t.main r c_MB_IS_REAL = 0 ∨ t.main r c_MB_IS_REAL = 1

/-- Premise: the root-set permutation computes `P A_RSDL root` on every row. -/
def RsdPermFaithful (t : Trace) (P : Word → Word → Word) : Prop :=
  ∀ r, r < t.T → word t r c_XM_RSDP_191 = P (word t r c_XM_RSDL) (word t r c_XM_OPERM_191)

/-- The batch's fold gate: the last authentication row of a real group. -/
def sgate (t : Trace) (r : Nat) : Int := t.pp r 58 * t.main r c_MB_IS_REAL
/-- The real groups' last authentication rows strictly before row `r`, in group order. -/
def groupRows (t : Trace) : Nat → List Nat
  | 0 => []
  | r + 1 => groupRows t r ++ (if sgate t r = 0 then [] else [r])
/-- The XMSS root the group's authentication path reaches. -/
def rootAt (t : Trace) (q : Nat) : Word := word t q c_XM_OPERM_191

theorem sgate_ne (SL : SigLayout t b) (r : Nat) (hT : r < t.T) (hg : sgate t r ≠ 0) : t.pp r 58 = 1 ∧ t.main r c_MB_IS_REAL = 1 := by
  have h1 : t.pp r 58 = 1 := by
    rcases SL.last01 r hT with h | h
    · exact absurd (by simp [sgate, h]) hg
    · exact h
  refine ⟨h1, ?_⟩
  rcases SL.ir01 r hT h1 with h | h
  · exact absurd (by simp [sgate, h]) hg
  · exact h

theorem rsd_advance (hs : SigSat t) (SL : SigLayout t b) (r : Nat) (hT : r + 1 < t.T) (hg : sgate t r ≠ 0) :
    word t (r + 1) c_XM_RSDL = word t r c_XM_RSDP_191 := by
  obtain ⟨hl, hir⟩ := sgate_ne SL r (by omega) hg
  funext i; simp only [word]; fin_cases i
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc24 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc24, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc25 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc25, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc26 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc26, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc27 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc27, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc28 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc28, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc29 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc29, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc30 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc30, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc31 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc31, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc32 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc32, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc33 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc33, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc34 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc34, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg' := (hs.adv Specie.Extracted.Sig.ogc35 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc35, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
theorem rsd_hold (hs : SigSat t) (SL : SigLayout t b) (r : Nat) (hT : r + 1 < t.T) (hg : sgate t r = 0) :
    word t (r + 1) c_XM_RSDL = word t r c_XM_RSDL := by
  have hcases : t.pp r 58 = 0 ∨ (t.pp r 58 = 1 ∧ t.main r c_MB_IS_REAL = 0) := by
    rcases SL.last01 r (by omega) with h | h
    · exact Or.inl h
    · right; refine ⟨h, ?_⟩; simp only [sgate, h, one_mul] at hg; exact hg
  rcases hcases with hl | ⟨hl, hir⟩
  · funext i; simp only [word]; fin_cases i
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc12 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc12, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc13 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc13, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc14 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc14, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc15 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc15, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc16 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc16, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc17 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc17, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc18 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc18, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc19 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc19, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc20 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc20, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc21 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc21, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc22 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc22, hl] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.hold Specie.Extracted.Sig.ogc23 (by simp [rholdGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc23, hl] at hg'; simp at hg' ⊢ <;> linarith
  · funext i; simp only [word]; fin_cases i
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc24 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc24, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc25 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc25, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc26 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc26, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc27 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc27, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc28 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc28, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc29 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc29, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc30 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc30, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc31 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc31, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc32 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc32, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc33 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc33, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc34 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc34, hl, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.adv Specie.Extracted.Sig.ogc35 (by simp [radvGates])).interior r hT; simp only [Specie.Extracted.Sig.ogc35, hl, hir] at hg'; simp at hg' ⊢ <;> linarith

/-- A_RSDL is the fold of the roots of the real groups before row `r`. -/
theorem rsd_model (F : RsdPermFaithful t P) (hs : SigSat t) (SL : SigLayout t b) :
    ∀ r, r < t.T → word t r c_XM_RSDL = ((groupRows t r).map (rootAt t)).foldl P ZERO := by
  intro r
  induction r with
  | zero =>
    intro hT; funext i; simp only [groupRows, List.map_nil, List.foldl_nil, ZERO, word]; fin_cases i
    · have hg := (hs.seed Specie.Extracted.Sig.ogc0 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc0, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.Sig.ogc1 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc1, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.Sig.ogc2 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc2, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.Sig.ogc3 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc3, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.Sig.ogc4 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc4, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.Sig.ogc5 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc5, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.Sig.ogc6 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc6, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.Sig.ogc7 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc7, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.Sig.ogc8 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc8, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.Sig.ogc9 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc9, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.Sig.ogc10 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc10, first_zero] at hg; simp at hg ⊢ <;> linarith
    · have hg := (hs.seed Specie.Extracted.Sig.ogc11 (by simp [rseedGates])).row 0 hT; simp only [Specie.Extracted.Sig.ogc11, first_zero] at hg; simp at hg ⊢ <;> linarith
  | succ r ih =>
    intro hT
    have ihr := ih (by omega)
    simp only [groupRows]
    by_cases hg : sgate t r = 0
    · simp only [hg, if_true, List.append_nil]; rw [rsd_hold hs SL r hT hg, ihr]
    · simp only [hg, if_false, List.map_append, List.map_cons, List.map_nil, foldl_append_single]
      rw [rsd_advance hs SL r hT hg, F r (by omega), ihr]; rfl

/-- At the bind row, `owner_digest` is the fold including that row's group, if real. -/
theorem bind_value (F : RsdPermFaithful t P) (hs : SigSat t) (SL : SigLayout t b) :
    (fun i : Fin 12 => t.pub_ (54 + i)) = ((groupRows t (b + 1)).map (rootAt t)).foldl P ZERO := by
  obtain ⟨hbT, hb62, hb58⟩ := SL.bind_row
  have hm := rsd_model F hs SL b hbT
  simp only [groupRows]
  rcases SL.ir01 b hbT hb58 with hir | hir
  · have hg : sgate t b = 0 := by simp [sgate, hir]
    simp only [hg, if_true, List.append_nil]; rw [← hm]
    funext i; simp only [word]; fin_cases i
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc36 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc36, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc37 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc37, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc38 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc38, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc39 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc39, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc40 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc40, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc41 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc41, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc42 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc42, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc43 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc43, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc44 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc44, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc45 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc45, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc46 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc46, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc47 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc47, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
  · have hg : sgate t b ≠ 0 := by simp [sgate, hb58, hir]
    simp only [hg, if_false, List.map_append, List.map_cons, List.map_nil, foldl_append_single]
    rw [← hm]; simp only [rootAt]; rw [← F b hbT]
    funext i; simp only [word]; fin_cases i
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc36 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc36, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc37 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc37, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc38 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc38, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc39 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc39, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc40 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc40, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc41 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc41, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc42 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc42, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc43 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc43, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc44 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc44, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc45 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc45, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc46 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc46, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith
    · have hg' := (hs.bind Specie.Extracted.Sig.ogc47 (by simp [rbindGates])).row b hbT; simp only [Specie.Extracted.Sig.ogc47, hb62, hir] at hg'; simp at hg' ⊢ <;> linarith

theorem groupRows_stable (SL : SigLayout t b) : ∀ r, b + 1 ≤ r → r ≤ t.T → groupRows t r = groupRows t (b + 1) := by
  intro r hbr
  induction r with
  | zero => intro _; omega
  | succ r ih =>
    intro hrT
    by_cases he : r + 1 = b + 1
    · rw [he]
    · have hbr' : b + 1 ≤ r := by omega
      have h58 : t.pp r 58 = 0 := SL.no_last_after r (by omega) (by omega)
      have hg : sgate t r = 0 := by simp [sgate, h58]
      simp only [groupRows, hg, if_true, List.append_nil]; exact ih hbr' (by omega)

/-- `owner_digest` is the fold of the verified roots over every real group, in group order. -/
theorem owner_digest_is_root_set (F : RsdPermFaithful t P) (hs : SigSat t) (SL : SigLayout t b) :
    (fun i : Fin 12 => t.pub_ (54 + i)) = ((groupRows t t.T).map (rootAt t)).foldl P ZERO := by
  rw [groupRows_stable SL t.T (by have := SL.bind_row.1; omega) le_rfl]; exact bind_value F hs SL

/-- Premise: `msg_digest` folds each real group's sponge message, over the same rows as roots. -/
structure BatchMsgs (t : Trace) (P : Word → Word → Word) (sigMsg : Nat → Word) : Prop where
  fold : (fun i : Fin 12 => t.pub_ (78 + i)) = ((groupRows t t.T).map sigMsg).foldl P ZERO

/-- The block's owner list and the batch's root list differ but fold to the same digest. -/
def OwnerFoldCollision (t : Trace) (P : Word → Word → Word) : Prop :=
  (delRows t (t.T - 1)).map (ownerAt t) ≠ (groupRows t t.T).map (rootAt t)
  ∧ ((delRows t (t.T - 1)).map (ownerAt t)).foldl P ZERO = ((groupRows t t.T).map (rootAt t)).foldl P ZERO
/-- The block's message list and the batch's message list differ but fold to the same digest. -/
def MsgFoldCollision (t : Trace) (P : Word → Word → Word) (sigMsg : Nat → Word) : Prop :=
  (delRows t (t.T - 1)).map (msgAt t) ≠ (groupRows t t.T).map sigMsg
  ∧ ((delRows t (t.T - 1)).map (msgAt t)).foldl P ZERO = ((groupRows t t.T).map sigMsg).foldl P ZERO
/-- One of the two welded folds exhibits a concrete collision in this trace. -/
def SigFoldCollision (t : Trace) (P : Word → Word → Word) (sigMsg : Nat → Word) : Prop :=
  OwnerFoldCollision t P ∨ MsgFoldCollision t P sigMsg

/-- Unless a fold collision occurs, consumed owners equal verified roots and messages, as lists. -/
theorem lists_paired (hB : BlkSat t) (FB : BlkPermFaithful t P) (hS : SigSat t) (SL : SigLayout t b)
    (FR : RsdPermFaithful t P) (BM : BatchMsgs t P sigMsg) (hnc : ¬ SigFoldCollision t P sigMsg) (hT : 0 < t.T) :
    (delRows t (t.T - 1)).map (ownerAt t) = (groupRows t t.T).map (rootAt t)
    ∧ (delRows t (t.T - 1)).map (msgAt t) = (groupRows t t.T).map sigMsg := by
  have ho := owner_digest_is_owner_set FB hB hT
  have hr := owner_digest_is_root_set FR hS SL
  have hm := msg_digest_is_msg_set FB hB hT
  have hb := BM.fold
  constructor
  · by_contra hne; exact hnc (Or.inl ⟨hne, ho.symm.trans hr⟩)
  · by_contra hne; exact hnc (Or.inr ⟨hne, hm.symm.trans hb⟩)

/-- At each position, the verified root is delete i's owner and the message is delete i's. -/
theorem position_paired (hB : BlkSat t) (FB : BlkPermFaithful t P) (hS : SigSat t) (SL : SigLayout t b)
    (FR : RsdPermFaithful t P) (BM : BatchMsgs t P sigMsg) (hnc : ¬ SigFoldCollision t P sigMsg) (hT : 0 < t.T) :
    let dels := delRows t (t.T - 1); let groups := groupRows t t.T
    dels.length = groups.length ∧
    ∀ i (h1 : i < dels.length) (h2 : i < groups.length),
      rootAt t groups[i] = ownerAt t dels[i] ∧ sigMsg groups[i] = msgAt t dels[i] := by
  intro dels groups
  obtain ⟨ho, hm⟩ := lists_paired hB FB hS SL FR BM hnc hT
  obtain ⟨hl, ho'⟩ := map_eq_pointwise ho
  obtain ⟨_, hm'⟩ := map_eq_pointwise hm
  exact ⟨hl, fun i h1 h2 => ⟨(ho' i h1 h2).symm, (hm' i h1 h2).symm⟩⟩

open Specie.AuthModP in
/-- The block-side gates, obtained from the modular premise bundle. -/
theorem blkSat {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : ModPremises t segs h E P) : BlkSat t :=
  let H := sat_auth_seam M
  ⟨SatAll.of_sub H (by simp [replayGates, Specie.Gen.LiftAuthSeam.gates, Specie.Gen.LiftAuthSeam.gates0, Specie.Gen.LiftAuthSeam.gates1, Specie.Gen.LiftAuthSeam.gates2, Specie.Gen.LiftAuthSeam.gates3, Specie.Gen.LiftAuthSeam.gates4, Specie.Gen.LiftAuthSeam.gates5]),
   SatAll.of_sub H (by simp [seedOGates, Specie.Gen.LiftAuthSeam.gates, Specie.Gen.LiftAuthSeam.gates0, Specie.Gen.LiftAuthSeam.gates1, Specie.Gen.LiftAuthSeam.gates2, Specie.Gen.LiftAuthSeam.gates3, Specie.Gen.LiftAuthSeam.gates4, Specie.Gen.LiftAuthSeam.gates5]),
   SatAll.of_sub H (by simp [seedMGates, Specie.Gen.LiftAuthSeam.gates, Specie.Gen.LiftAuthSeam.gates0, Specie.Gen.LiftAuthSeam.gates1, Specie.Gen.LiftAuthSeam.gates2, Specie.Gen.LiftAuthSeam.gates3, Specie.Gen.LiftAuthSeam.gates4, Specie.Gen.LiftAuthSeam.gates5]),
   SatAll.of_sub H (by simp [weldOGates, Specie.Gen.LiftAuthSeam.gates, Specie.Gen.LiftAuthSeam.gates0, Specie.Gen.LiftAuthSeam.gates1, Specie.Gen.LiftAuthSeam.gates2, Specie.Gen.LiftAuthSeam.gates3, Specie.Gen.LiftAuthSeam.gates4, Specie.Gen.LiftAuthSeam.gates5]),
   SatAll.of_sub H (by simp [weldMGates, Specie.Gen.LiftAuthSeam.gates, Specie.Gen.LiftAuthSeam.gates0, Specie.Gen.LiftAuthSeam.gates1, Specie.Gen.LiftAuthSeam.gates2, Specie.Gen.LiftAuthSeam.gates3, Specie.Gen.LiftAuthSeam.gates4, Specie.Gen.LiftAuthSeam.gates5]),
   SatAll.of_sub H (by simp [holdOGates, Specie.Gen.LiftAuthSeam.gates, Specie.Gen.LiftAuthSeam.gates0, Specie.Gen.LiftAuthSeam.gates1, Specie.Gen.LiftAuthSeam.gates2, Specie.Gen.LiftAuthSeam.gates3, Specie.Gen.LiftAuthSeam.gates4, Specie.Gen.LiftAuthSeam.gates5]),
   SatAll.of_sub H (by simp [holdMGates, Specie.Gen.LiftAuthSeam.gates, Specie.Gen.LiftAuthSeam.gates0, Specie.Gen.LiftAuthSeam.gates1, Specie.Gen.LiftAuthSeam.gates2, Specie.Gen.LiftAuthSeam.gates3, Specie.Gen.LiftAuthSeam.gates4, Specie.Gen.LiftAuthSeam.gates5]),
   SatAll.of_sub H (by simp [advOGates, Specie.Gen.LiftAuthSeam.gates, Specie.Gen.LiftAuthSeam.gates0, Specie.Gen.LiftAuthSeam.gates1, Specie.Gen.LiftAuthSeam.gates2, Specie.Gen.LiftAuthSeam.gates3, Specie.Gen.LiftAuthSeam.gates4, Specie.Gen.LiftAuthSeam.gates5]),
   SatAll.of_sub H (by simp [advMGates, Specie.Gen.LiftAuthSeam.gates, Specie.Gen.LiftAuthSeam.gates0, Specie.Gen.LiftAuthSeam.gates1, Specie.Gen.LiftAuthSeam.gates2, Specie.Gen.LiftAuthSeam.gates3, Specie.Gen.LiftAuthSeam.gates4, Specie.Gen.LiftAuthSeam.gates5])⟩

open Specie.AuthModP in
/-- The gate `SDCM0 = sc0 * DEL`, obtained from the modular premise bundle. -/
theorem sat_sdcm0 {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} (M : ModPremises t segs h E P) : Sat t Specie.Extracted.OpSelectors.ogc4 :=
  (sat_op_selectors M) Specie.Extracted.OpSelectors.ogc4 (by simp [Specie.Gen.LiftOpSelectors.gates, Specie.Gen.LiftOpSelectors.gates0])

open Specie.AuthModP in
/-- Each delete of a v1 transaction has a batch signature under its owner over the tx message. -/
theorem v1_input_authenticated {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes}
    (M : ModPremises t segs h E P) (h3 : 3 ≤ h)
    (FB : BlkPermFaithful t P) (hS : SigSat t) (SL : SigLayout t b)
    (FR : RsdPermFaithful t P) (BM : BatchMsgs t P sigMsg) (hnc : ¬ SigFoldCollision t P sigMsg)
    {j0 jd je : Nat} (Sh : V1.ShapeV1 t h j0 jd je) (hje : (je + 1) * h ≤ segs * h)
    (j : Nat) (hj0 : j0 ≤ j) (hjd : j ≤ jd) :
    let dels := delRows t (t.T - 1); let groups := groupRows t t.T
    let a := j0 * h + 1
    ∃ i, ∃ h1 : i < dels.length, ∃ h2 : i < groups.length,
      dels[i] = j * h
      ∧ rootAt t groups[i] = word t (j * h) 12
      ∧ sigMsg groups[i] = Specie.Machines.MsgLane.txMessage E P ((V1.segWords t h j0 (je - j0 + 1)).foldl P (V1.seedV1 (fun i => t.main a (2971 + i)) (fun i => t.pub_ (Specie.Gen.AirColumns.PI_NETWORK + i)) (fun i => t.main a (Specie.Gen.AirColumns.FD_D + i))))
      ∧ Specie.Machines.StateRail.leafOld t j h = (fun i : Fin 12 => t.main (j * h + 1) c_DCM1 * t.main (j * h + 1) c_ISACT
          * (P (P (word t (j * h) 0) (word t (j * h) 12)) (word t (j * h + 1) 12)) i) := by
  intro dels groups a
  have hB : BlkSat t := blkSat M
  have hsd : Sat t Specie.Extracted.OpSelectors.ogc4 := sat_sdcm0 M
  have L := M.layout
  have hT := hT M
  have hpad := M.hpad
  have h19 := M.h19
  have S := parseSat M
  have _s1 := Sh.j0_pos; have _s2 := Sh.j0_le; have _s3 := Sh.jd_lt
  have hjh : (j + 1) * h ≤ segs * h := le_trans (Nat.mul_le_mul_right h (by omega : j + 1 ≤ je + 1)) hje
  have hhs : (j + 1) * h = j * h + h := Nat.succ_mul j h
  have hjT : j * h < t.T - 1 := by omega
  have hjeT : (je + 1) * h < t.T := lt_of_le_of_lt hje hpad
  have hsc0 : t.pp (j * h) 0 = 1 := by rw [L.sc0]; simp [Nat.mul_mod_left]; omega
  have hdel : t.main (j * h) c_DEL = 1 := Sh.del j hj0 hjd
  have hsd' : t.main (j * h) c_DCM0 = 1 := by
    have := hsd.row (j * h) (by omega); simp only [Specie.Extracted.OpSelectors.ogc4, hsc0, hdel] at this; linarith
  have hia : t.main (j * h) c_ISACT = 1 := by
    obtain ⟨ba, _⟩ := Specie.Machines.Grammar.class_bools S.bools (j * h) (by omega)
    rcases ba with h0 | h1
    · have := (Specie.Machines.Grammar.one_hot S.bools S.partition (j * h) (by omega)).1 h0; rw [this.1] at hdel; exact absurd hdel (by norm_num)
    · exact h1
  have hg : dgate t (j * h) ≠ 0 := by simp [dgate, hsd', hia]
  have hmem : j * h ∈ dels := delRows_mem (j * h) hg (t.T - 1) hjT
  obtain ⟨i, h1, hi⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨hl, hpos⟩ := position_paired hB FB hS SL FR BM hnc (by omega)
  have h2 : i < groups.length := by rw [← hl]; exact h1
  obtain ⟨hroot, hmsg⟩ := hpos i h1 h2
  have htx := (V1.v1_authorized_fields (premises M) S (pinSat M) (v1Sat M) (hostSat M) (sat_w0 M) (sat_cw M) (AuthModP.perm_cw M) (AuthModP.perm_rail M) (railSat M) h3 Sh hje hjeT).1
  have sat_lane : SatAll t Specie.Machines.MsgLane.laneGates := (Specie.Machines.MsgLaneLift.lane_lift (premises M).prime (premises M).lane_canon (premises M).lane_mod).1
  obtain ⟨hstart, hsc00⟩ := V1.v1_tx_start L S Sh hje hT
  have hj0h : j0 * h ≤ j * h := Nat.mul_le_mul_right h hj0
  have hno : ∀ q, j0 * h < q → q ≤ j * h → t.main q c_STXSW * t.pp q 0 = 0 := by
    intro q hq1 hq2
    by_cases hqa : q = j0 * h + 1
    · subst hqa
      have : t.pp (j0 * h + 1) 0 = 0 := by
        rw [L.sc0]; rw [if_neg]; intro hc; have := hc.2; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at this; omega
      rw [this]; ring
    · have hjlt : j * h < (je + 1) * h := by
        have := Nat.mul_le_mul_right h (show j + 1 ≤ je + 1 by omega); rw [Nat.succ_mul j h] at this; omega
      exact (V1.v1_no_start_in_window L S Sh hje hT q (by omega) (by omega)).1
  have hc := Specie.Machines.MsgLane.txmsg_const sat_lane (j0 * h) (by omega) hstart hsc00 (j * h) hj0h (by omega) hno
  have hrep := delete_msg_is_txmsg hB (j * h) (by omega) hg
  have lc := Specie.Machines.StateRail.leaf_commitments L (AuthModP.perm_rail M) (railSat M) h3 j hjh hT
  refine ⟨i, h1, h2, hi, ?_, ?_, lc.2.2.2⟩
  · rw [hroot, hi]; rfl
  · rw [hmsg, hi]; show word t (j * h) 1520 = _; rw [hrep, hc]; exact htx

end Specie.Machines.SigState
