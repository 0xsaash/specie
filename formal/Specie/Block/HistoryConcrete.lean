
import Specie.Block.HistoryAccumulator
import Specie.Machines.Poseidon2Spec
import Mathlib.Tactic

/-!
Concrete history accumulator: the byte-level encodings and the link to the structural model.
Supplies the identifier's 16 little-endian groups, the leaf, node and bag hashes over Poseidon2,
the count-bearing root seed, and a slot-by-slot model of production's fixed 24-peak append.
Occupancy is read from the count, never from a peak's value (an occupied peak may be the zero word).
Appendable is narrower than representable: a frontier with count 2^24 - 1 is valid but cannot accept
another leaf, so the append agreement theorem is stated only on the appendable domain.
Also derives the receipt position data from (count, height), and shows a receipt forgery yields
a node collision. The hash definitions are not checked against the export; only the
positional fixtures are.
-/

namespace Specie.Block.HistoryConcrete

open Specie
open Specie.Machines.LockAuth (Word ZERO)

-- BEGIN GENERATED HISTORY CONSTANTS (ci/lean/gen_history_consts.py) — DO NOT EDIT BY HAND

/-- the history LEAF domain tag, from the export (ASCII "HLEF") -/
def DOM_HIST_LEAF : Int := 0x484c4546

/-- the history NODE domain tag, from the export (ASCII "HNOD") -/
def DOM_HIST_NODE : Int := 0x484e4f44

/-- the history BAG domain tag, from the export (ASCII "HBAG") -/
def DOM_HIST_BAG : Int := 0x48424147

/-- frontier slots, from `history_accumulator_kats.json.hist_peaks` -/
def HIST_PEAKS : Nat := 24

/-- the largest entering count that can accept another leaf, from the export's
    `hist_max_height`. Checked there to equal `2 ^ HIST_PEAKS - 2`. -/
def HIST_MAX_HEIGHT : Nat := 16777214

/-- the largest representable count: every slot occupied. -/
def HIST_MAX_COUNT : Nat := 16777215

/-- the three tags are DISTINCT — leaf, node and bag must not alias. -/
theorem hist_tags_distinct :
    DOM_HIST_LEAF ≠ DOM_HIST_NODE ∧ DOM_HIST_NODE ≠ DOM_HIST_BAG
      ∧ DOM_HIST_LEAF ≠ DOM_HIST_BAG := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- each tag is a canonical field value (below the KoalaBear prime), so it needs no
    canonicality premise where it is injected into a lane. -/
theorem hist_tags_canonical :
    (0 ≤ DOM_HIST_LEAF ∧ DOM_HIST_LEAF < 2130706433)
      ∧ (0 ≤ DOM_HIST_NODE ∧ DOM_HIST_NODE < 2130706433)
      ∧ (0 ≤ DOM_HIST_BAG ∧ DOM_HIST_BAG < 2130706433) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide

/-- the capacity relation the export is checked against: a full frontier holds one more leaf
    than the largest appendable count. -/
theorem hist_capacity : HIST_MAX_COUNT = HIST_MAX_HEIGHT + 1
    ∧ HIST_MAX_COUNT = 2 ^ HIST_PEAKS - 1 := by
  refine ⟨?_, ?_⟩ <;> decide

-- END GENERATED HISTORY CONSTANTS


/-- A header identifier as 32 bytes; indices at or above 32 are never read. -/
abbrev Id32 := Nat → Int

/-- Every byte of the identifier is in [0, 256). -/
def ByteRange (id : Id32) : Prop := ∀ i, i < 32 → 0 ≤ id i ∧ id i < 256

/-- Group j is bytes 2j and 2j+1 read little-endian. -/
def idGroups (id : Id32) (j : Nat) : Int := id (2 * j) + 256 * id (2 * j + 1)

/-- Each group is below 2^16, so it is a canonical field value. -/
theorem idGroups_range {id : Id32} (h : ByteRange id) {j : Nat} (hj : j < 16) :
    0 ≤ idGroups id j ∧ idGroups id j < 65536 := by
  have h0 := h (2 * j) (by omega)
  have h1 := h (2 * j + 1) (by omega)
  unfold idGroups
  constructor <;> [linarith; linarith]

theorem idGroups_canonical {id : Id32} (h : ByteRange id) {j : Nat} (hj : j < 16) :
    0 ≤ idGroups id j ∧ idGroups id j < 2130706433 := by
  obtain ⟨hl, hr⟩ := idGroups_range h hj
  exact ⟨hl, by omega⟩

/-- States the group formula: low byte weight one, high byte 256. -/
theorem idGroups_def (id : Id32) (j : Nat) :
    idGroups id j = id (2 * j) + 256 * id (2 * j + 1) := rfl


/-- A 12-limb word with the tag in lane 0, the second operand for node and bag. -/
def domWord (tag : Int) : Word := fun i => if i.val = 0 then tag else 0

/-- The leaf's 24 input lanes: the tag, the sixteen groups, then zeros. -/
def leafLanes (id : Id32) : Nat → Int := fun i =>
  if i = 0 then DOM_HIST_LEAF
  else if i ≤ 16 then idGroups id (i - 1)
  else 0

/-- The concrete leaf: one width-24 permutation, truncated to 12 limbs. -/
def histLeafZ (id : Id32) : Word := fun k =>
  ((Poseidon2.permute (fun i => ((leafLanes id i : Int) : Poseidon2.K)) k.val).val : Int)

/-- The concrete node: both children compressed, then the node tag in a second permutation. -/
def histNodeZ (l r : Word) : Word := Poseidon2.PZ (Poseidon2.PZ l r) (domWord DOM_HIST_NODE)

/-- One concrete bagging step, the node shape under the bag tag. -/
def histBagZ (peak acc : Word) : Word := Poseidon2.PZ (Poseidon2.PZ peak acc) (domWord DOM_HIST_BAG)

/-- Lane 0 is the tag, lanes 1..16 are the groups in order, lanes 17..23 are zero. -/
theorem leafLanes_layout (id : Id32) :
    leafLanes id 0 = DOM_HIST_LEAF
      ∧ (∀ j, j < 16 → leafLanes id (j + 1) = idGroups id j)
      ∧ (∀ i, 16 < i → leafLanes id i = 0) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro j _
    unfold leafLanes
    simp only [Nat.add_eq_zero, and_false, if_false, Nat.succ_ne_zero]
    rw [if_pos (by omega)]
    simp
  · intro i hi
    unfold leafLanes
    rw [if_neg (by omega), if_neg (by omega)]


theorem peaks_agree : HIST_PEAKS = History.PEAKS := by decide

theorem maxCount_agree : HIST_MAX_COUNT = History.MAX_COUNT := by decide


/-- Below the carry length every bit of the count is set. -/
theorem testBit_of_lt_trailingOnes : ∀ (k n i : Nat), i < History.trailingOnes k n → Nat.testBit n i = true
  | 0, _, _, h => absurd h (by simp [History.trailingOnes])
  | k + 1, n, 0, _ => by
      unfold History.trailingOnes at *
      by_cases hp : n % 2 = 1
      · simpa [Nat.testBit_zero] using hp
      · simp [hp] at *
  | k + 1, n, i + 1, h => by
      unfold History.trailingOnes at h
      by_cases hp : n % 2 = 1
      · rw [if_pos hp] at h
        have := testBit_of_lt_trailingOnes k (n / 2) i (by omega)
        simpa [Nat.testBit_succ] using this
      · rw [if_neg hp] at h; omega

/-- At the carry length, when below the slot count, the bit is clear. -/
theorem testBit_trailingOnes : ∀ (k n : Nat), History.trailingOnes k n < k →
    Nat.testBit n (History.trailingOnes k n) = false
  | 0, _, h => absurd h (by omega)
  | k + 1, n, h => by
      unfold History.trailingOnes at h ⊢
      by_cases hp : n % 2 = 1
      · rw [if_pos hp] at h ⊢
        have := testBit_trailingOnes k (n / 2) (by omega)
        simpa [Nat.testBit_succ] using this
      · rw [if_neg hp]
        simpa [Nat.testBit_zero] using hp

/-- Bits of n + 1: the carry run clears, the landing bit sets, the rest are unchanged. -/
theorem succ_bits : ∀ (k n : Nat), History.trailingOnes k n < k →
    (∀ i, i < History.trailingOnes k n → Nat.testBit (n + 1) i = false)
      ∧ Nat.testBit (n + 1) (History.trailingOnes k n) = true
      ∧ (∀ i, History.trailingOnes k n < i → Nat.testBit (n + 1) i = Nat.testBit n i)
  | 0, _, h => absurd h (by omega)
  | k + 1, n, h => by
      unfold History.trailingOnes at h ⊢
      by_cases hp : n % 2 = 1
      · rw [if_pos hp] at h ⊢
        have hhalf : (n + 1) / 2 = n / 2 + 1 := by omega
        obtain ⟨ih0, ih1, ih2⟩ := succ_bits k (n / 2) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => simp [Nat.testBit_zero]; omega
          | succ i => rw [Nat.testBit_succ, hhalf]; exact ih0 i (by omega)
        · rw [Nat.testBit_succ, hhalf]; exact ih1
        · intro i hi
          cases i with
          | zero => omega
          | succ i =>
            rw [Nat.testBit_succ, Nat.testBit_succ, hhalf]
            exact ih2 i (by omega)
      · rw [if_neg hp]
        have hhalf : (n + 1) / 2 = n / 2 := by omega
        refine ⟨by omega, ?_, ?_⟩
        · simp [Nat.testBit_zero]; omega
        · intro i hi
          cases i with
          | zero => omega
          | succ i => rw [Nat.testBit_succ, Nat.testBit_succ, hhalf]


/-- A count a frontier can represent: every slot may be occupied. -/
def ValidCount (n : Nat) : Prop := n ≤ HIST_MAX_COUNT

/-- A count that can accept another leaf. -/
def CanAppend (n : Nat) : Prop := n ≤ HIST_MAX_HEIGHT

theorem canAppend_validCount {n : Nat} (h : CanAppend n) : ValidCount n := by
  unfold CanAppend ValidCount HIST_MAX_COUNT HIST_MAX_HEIGHT at *
  omega

/-- The full frontier is a valid count but cannot accept another leaf. -/
theorem full_valid_not_canAppend :
    ValidCount HIST_MAX_COUNT ∧ ¬ CanAppend HIST_MAX_COUNT := by
  refine ⟨le_refl _, ?_⟩
  unfold CanAppend HIST_MAX_COUNT HIST_MAX_HEIGHT
  omega


/-- F represents the concrete frontier (peaks, n), reading occupancy from the count. -/
def FrontierRep {α : Type} (F : History.Frontier α) (peaks : Nat → α) (n : Nat) : Prop :=
  F.count = n ∧ ∀ i, i < HIST_PEAKS → F.slot i = if Nat.testBit n i then some (peaks i) else none

theorem rep_occupied {α : Type} {F : History.Frontier α} {peaks : Nat → α} {n i : Nat}
    (R : FrontierRep F peaks n) (hi : i < HIST_PEAKS) (hb : Nat.testBit n i) :
    F.slot i = some (peaks i) := by
  rw [R.2 i hi, if_pos hb]

theorem rep_empty {α : Type} {F : History.Frontier α} {peaks : Nat → α} {n i : Nat}
    (R : FrontierRep F peaks n) (hi : i < HIST_PEAKS) (hb : ¬ Nat.testBit n i) :
    F.slot i = none := by
  rw [R.2 i hi, if_neg hb]

/-- An occupied peak equal to the zero word is still represented faithfully. -/
theorem rep_occupied_zero_peak {n i : Nat} (hb : Nat.testBit n i) :
    ∃ (F : History.Frontier Word) (peaks : Nat → Word),
      FrontierRep F peaks n ∧ peaks i = ZERO ∧ F.slot i = some ZERO := by
  refine ⟨{ slot := fun j => if Nat.testBit n j then some ZERO else none, count := n },
          fun _ => ZERO, ⟨rfl, fun j _ => rfl⟩, rfl, ?_⟩
  simp [hb]

/-- Slot values at or above the peak count do not affect the representation. -/
theorem rep_ignores_beyond {α : Type} {F G : History.Frontier α} {peaks : Nat → α} {n : Nat}
    (R : FrontierRep F peaks n) (hc : G.count = F.count)
    (hsame : ∀ i, i < HIST_PEAKS → G.slot i = F.slot i) :
    FrontierRep G peaks n := by
  refine ⟨hc.trans R.1, fun i hi => ?_⟩
  rw [hsame i hi]
  exact R.2 i hi


/-- The append loop's running state: peak array, carry flag and carry value. -/
structure AppendState (α : Type) where
  peaks : Nat → α
  carry : Bool
  carryVal : α

/-- One slot of the append loop: merge, land or stay inert. -/
def appendStep {α : Type} (zero : α) (node : α → α → α) (n : Nat) (s : AppendState α) (i : Nat) :
    AppendState α :=
  let doMerge := s.carry && Nat.testBit n i
  let doLand := s.carry && !(Nat.testBit n i)
  { peaks := fun j =>
      if j = i then (if doMerge then zero else if doLand then s.carryVal else s.peaks i) else s.peaks j
    carry := doMerge
    carryVal := if doMerge then node (s.peaks i) s.carryVal else s.carryVal }

def appendRun {α : Type} (zero : α) (node : α → α → α) (n : Nat) (s : AppendState α) :
    Nat → AppendState α
  | 0 => s
  | k + 1 => appendStep zero node n (appendRun zero node n s k) k

/-- Append that rejects an entering count above the appendable bound before reading any bit. -/
def concreteAppend {α : Type} (zero : α) (node : α → α → α) (peaks : Nat → α) (n : Nat) (x : α) :
    Option ((Nat → α) × Nat) :=
  if n ≤ HIST_MAX_HEIGHT then
    some ((appendRun zero node n ⟨peaks, true, x⟩ HIST_PEAKS).peaks, n + 1)
  else none

theorem appendStep_carry_false {α : Type} (zero : α) (node : α → α → α) (n : Nat) (s : AppendState α)
    (i : Nat) (hc : s.carry = false) : (appendStep zero node n s i).carry = false := by
  unfold appendStep; simp [hc]

theorem appendStep_peaks_false {α : Type} (zero : α) (node : α → α → α) (n : Nat) (s : AppendState α)
    (i : Nat) (hc : s.carry = false) : (appendStep zero node n s i).peaks = s.peaks := by
  unfold appendStep
  funext j
  simp only [hc, Bool.false_and, Bool.false_eq_true, if_false]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- During the merge phase the carry value is the structural mergeUp and merged slots hold zero. -/
theorem appendRun_merge {α : Type} (zero : α) (node : α → α → α)
    {F : History.Frontier α} {peaks : Nat → α} {n : Nat} (x : α)
    (R : FrontierRep F peaks n) (hlt : History.trailingOnes HIST_PEAKS n < HIST_PEAKS) :
    ∀ j, j ≤ History.trailingOnes HIST_PEAKS n →
      (appendRun zero node n ⟨peaks, true, x⟩ j).carry = true
      ∧ (appendRun zero node n ⟨peaks, true, x⟩ j).carryVal = History.mergeUp node F x j
      ∧ (∀ i, i < j → (appendRun zero node n ⟨peaks, true, x⟩ j).peaks i = zero)
      ∧ (∀ i, j ≤ i → (appendRun zero node n ⟨peaks, true, x⟩ j).peaks i = peaks i) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl, rfl, by omega, fun _ _ => rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨hc, hv, hz, hu⟩ := ih (by omega)
    have hbit : Nat.testBit n j = true := testBit_of_lt_trailingOnes HIST_PEAKS n j (by omega)
    have hslot : F.slot j = some (peaks j) := rep_occupied R (by omega) hbit
    have hstep : appendRun zero node n ⟨peaks, true, x⟩ (j + 1)
        = appendStep zero node n (appendRun zero node n ⟨peaks, true, x⟩ j) j := rfl
    have hmv : History.mergeUp node F x (j + 1)
        = node (peaks j) (History.mergeUp node F x j) := by
      rw [History.mergeUp, hslot]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep]; unfold appendStep; simp [hc, hbit]
    · rw [hstep]; unfold appendStep
      simp only [hc, hbit, Bool.and_true, if_true]
      rw [hu j (le_refl _), hv, hmv]
    · intro i hi
      rw [hstep]; unfold appendStep
      simp only [hc, hbit, Bool.and_true, if_true]
      by_cases h : i = j
      · subst h; simp
      · simp only [h, if_false]; exact hz i (by omega)
    · intro i hi
      rw [hstep]; unfold appendStep
      simp only [hc, hbit, Bool.and_true, if_true]
      have h : i ≠ j := by omega
      simp only [h, if_false]; exact hu i (by omega)

/-- On appendable counts the concrete append agrees with the structural append through FrontierRep. -/
theorem concreteAppend_agrees {α : Type} (zero : α) (node : α → α → α)
    {F : History.Frontier α} {peaks : Nat → α} {n : Nat} (x : α)
    (R : FrontierRep F peaks n) (hn : CanAppend n) {G : History.Frontier α}
    (hG : History.append node F x = some G) :
    ∃ p', concreteAppend zero node peaks n x = some (p', n + 1) ∧ FrontierRep G p' (n + 1) := by
  have hcond : History.trailingOnes History.PEAKS F.count < History.PEAKS := by
    by_contra hc
    rw [History.append, if_neg hc] at hG
    cases hG
  have hlt : History.trailingOnes HIST_PEAKS n < HIST_PEAKS := by
    rw [peaks_agree, ← R.1]; exact hcond
  obtain ⟨hc, hv, hz, hu⟩ := appendRun_merge zero node x R hlt _ (le_refl _)
  set t := History.trailingOnes HIST_PEAKS n with ht
  have hbt : Nat.testBit n t = false := testBit_trailingOnes HIST_PEAKS n hlt
  have hlandC : (appendRun zero node n ⟨peaks, true, x⟩ (t + 1)).carry = false := by
    show (appendStep zero node n (appendRun zero node n ⟨peaks, true, x⟩ t) t).carry = false
    unfold appendStep; simp [hc, hbt]
  have hlandP : ∀ i, (appendRun zero node n ⟨peaks, true, x⟩ (t + 1)).peaks i
      = if i = t then History.mergeUp node F x t else (appendRun zero node n ⟨peaks, true, x⟩ t).peaks i := by
    intro i
    show (appendStep zero node n (appendRun zero node n ⟨peaks, true, x⟩ t) t).peaks i = _
    unfold appendStep
    simp only [hc, hbt, Bool.and_false, Bool.false_eq_true, if_false, Bool.not_false,
      Bool.and_true, if_true]
    by_cases h : i = t
    · subst h; simp [hv]
    · simp [h]
  have htail : ∀ d, (∀ i, (appendRun zero node n ⟨peaks, true, x⟩ (t + 1 + d)).peaks i
        = (appendRun zero node n ⟨peaks, true, x⟩ (t + 1)).peaks i)
      ∧ (appendRun zero node n ⟨peaks, true, x⟩ (t + 1 + d)).carry = false := by
    intro d
    induction d with
    | zero => exact ⟨fun _ => rfl, hlandC⟩
    | succ d ih =>
      obtain ⟨hp, hcf⟩ := ih
      refine ⟨fun i => ?_, ?_⟩
      · show (appendStep zero node n (appendRun zero node n ⟨peaks, true, x⟩ (t + 1 + d)) (t + 1 + d)).peaks i = _
        rw [appendStep_peaks_false zero node n _ _ hcf]; exact hp i
      · show (appendStep zero node n (appendRun zero node n ⟨peaks, true, x⟩ (t + 1 + d)) (t + 1 + d)).carry = false
        exact appendStep_carry_false zero node n _ _ hcf
  have hfull : ∀ i, (appendRun zero node n ⟨peaks, true, x⟩ HIST_PEAKS).peaks i
      = (appendRun zero node n ⟨peaks, true, x⟩ (t + 1)).peaks i := by
    intro i
    have hd : HIST_PEAKS = t + 1 + (HIST_PEAKS - (t + 1)) := by omega
    rw [hd]; exact (htail _).1 i
  refine ⟨(appendRun zero node n ⟨peaks, true, x⟩ HIST_PEAKS).peaks, by unfold concreteAppend; rw [if_pos (show n ≤ HIST_MAX_HEIGHT from hn)], ?_⟩
  have hteq : History.trailingOnes History.PEAKS F.count = t := by rw [R.1, ← peaks_agree]
  have hGshape : G.count = n + 1 ∧ ∀ i, G.slot i =
      if i < t then none else if i = t then some (History.mergeUp node F x t) else F.slot i := by
    rw [History.append, if_pos hcond] at hG
    injection hG with hG'
    subst hG'
    refine ⟨by simp [R.1], fun i => ?_⟩
    simp only [hteq]
  obtain ⟨hGc, hGs⟩ := hGshape
  obtain ⟨s0, s1, s2⟩ := succ_bits HIST_PEAKS n hlt
  refine ⟨hGc, fun i hi => ?_⟩
  rw [hGs i, hfull i, hlandP i]
  by_cases hlt' : i < t
  · simp [hlt', s0 i hlt']
  · by_cases heq : i = t
    · subst heq; simpa [ht] using s1
    · rw [R.2 i hi]
      simp only [hlt', heq, if_false, s2 i (by omega)]
      by_cases hb : Nat.testBit n i
      · simp [hb, hu i (by omega)]
      · simp [hb]

/-- Both appends succeed and agree whenever CanAppend holds, with no success premise. -/
theorem concreteAppend_agrees_of_canAppend {F : History.Frontier Word} {peaks : Nat → Word} {n : Nat}
    (x : Word) (R : FrontierRep F peaks n) (hn : CanAppend n) :
    ∃ G p', History.append histNodeZ F x = some G
      ∧ concreteAppend ZERO histNodeZ peaks n x = some (p', n + 1) ∧ FrontierRep G p' (n + 1) := by
  have hcnt : F.count < History.MAX_COUNT := by
    rw [R.1, ← maxCount_agree]
    unfold CanAppend at hn
    unfold HIST_MAX_COUNT HIST_MAX_HEIGHT at *
    omega
  obtain ⟨G, hG⟩ := History.append_ok_of_lt histNodeZ F x hcnt
  obtain ⟨p', hp, hr⟩ := concreteAppend_agrees ZERO histNodeZ x R hn hG
  exact ⟨G, p', hG, hp, hr⟩

/-- At count 2^24 the structural append succeeds while the concrete one rejects. -/
theorem concreteAppend_off_domain (peaks : Nat → Word) (x : Word)
    (F : History.Frontier Word) (hF : F.count = 2 ^ 24) :
    concreteAppend ZERO histNodeZ peaks (2 ^ 24) x = none
      ∧ (History.append histNodeZ F x).isSome := by
  refine ⟨?_, ?_⟩
  · unfold concreteAppend HIST_MAX_HEIGHT
    rw [if_neg (by norm_num)]
  · rw [History.append, if_pos (by rw [hF]; decide)]
    rfl


/-- The bagging seed: the root tag in lane 0 and the count in lane 1. -/
def rootSeed (n : Nat) : Word := fun i =>
  if i.val = 0 then DOM_HIST_BAG else if i.val = 1 then (n : Int) else 0

/-- Folds slots k-1 down to 0 in descending order, bagging only occupied slots. -/
def bagFrom (peaks : Nat → Word) (n : Nat) : Word → Nat → Word
  | acc, 0 => acc
  | acc, k + 1 => bagFrom peaks n (if Nat.testBit n k then histBagZ (peaks k) acc else acc) k

/-- The concrete root of a frontier. -/
def concreteRoot (peaks : Nat → Word) (n : Nat) : Word := bagFrom peaks n (rootSeed n) HIST_PEAKS

/-- The seed's occupied lanes are the tag, then the count. -/
theorem rootSeed_lanes (n : Nat) :
    rootSeed n ⟨0, by omega⟩ = DOM_HIST_BAG ∧ rootSeed n ⟨1, by omega⟩ = (n : Int)
      ∧ ∀ i : Fin 12, 2 ≤ i.val → rootSeed n i = 0 := by
  refine ⟨rfl, rfl, fun i hi => ?_⟩
  unfold rootSeed
  rw [if_neg (by omega), if_neg (by omega)]

/-- Distinct counts give distinct seeds; this says nothing about distinct roots. -/
theorem rootSeed_injective_in_count {m n : Nat} (h : (m : Int) ≠ (n : Int)) : rootSeed m ≠ rootSeed n := by
  intro heq
  exact h (by simpa [rootSeed] using congrFun heq ⟨1, by omega⟩)

/-- An empty frontier roots to the bare seed. -/
theorem concreteRoot_empty (peaks : Nat → Word) : concreteRoot peaks 0 = rootSeed 0 := by
  rfl

/-- Pins the bagging order on the worked frontier at count 7. -/
theorem concreteRoot_order_seven (peaks : Nat → Word) :
    concreteRoot peaks 7
      = histBagZ (peaks 0) (histBagZ (peaks 1) (histBagZ (peaks 2) (rootSeed 7))) := by
  rfl

/-- At count 5 the unoccupied slot 1 is skipped when bagging. -/
theorem concreteRoot_skips_unoccupied (peaks : Nat → Word) :
    concreteRoot peaks 5 = histBagZ (peaks 0) (histBagZ (peaks 2) (rootSeed 5)) := by
  rfl


/-- Walks slots descending, summing occupied interval sizes, and stops at the interval containing h. -/
def coveringPeakFrom (n h : Nat) : Nat → Nat → Option (Nat × Nat)
  | _, 0 => none
  | start, k + 1 =>
      if Nat.testBit n k then
        (if h < start + 2 ^ k then some (k, start) else coveringPeakFrom n h (start + 2 ^ k) k)
      else coveringPeakFrom n h start k

/-- The covering peak slot and its interval start from (count, height); none unless h < n. -/
def coveringPeak (n h : Nat) : Option (Nat × Nat) :=
  if h < n then coveringPeakFrom n h 0 HIST_PEAKS else none

/-- The required path length: the covering slot's index. -/
def pathLen (n h : Nat) : Option Nat := (coveringPeak n h).map Prod.fst

/-- The required direction sequence: bit l of the offset within the covering interval. -/
def dirSeq (n h : Nat) : Option (List Bool) :=
  (coveringPeak n h).map (fun p => (List.range p.1).map (fun l => Nat.testBit (h - p.2) l))

/-- The covering peak is a function of (count, height) alone. -/
theorem position_derived (n h : Nat) {k₁ s₁ k₂ s₂ : Nat}
    (h1 : coveringPeak n h = some (k₁, s₁)) (h2 : coveringPeak n h = some (k₂, s₂)) :
    k₁ = k₂ ∧ s₁ = s₂ := by
  rw [h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  exact h2

/-- Path length and directions are determined, and the sequence has exactly that length. -/
theorem pathLen_dirSeq_derived {n h k start : Nat} (hcp : coveringPeak n h = some (k, start)) :
    pathLen n h = some k
      ∧ dirSeq n h = some ((List.range k).map (fun l => Nat.testBit (h - start) l))
      ∧ ∀ ds, dirSeq n h = some ds → ds.length = k := by
  refine ⟨by simp [pathLen, hcp], by simp [dirSeq, hcp], ?_⟩
  intro ds hds
  rw [dirSeq, hcp] at hds
  simp only [Option.map_some, Option.some.injEq] at hds
  subst hds
  simp

theorem coveringPeakFrom_occupied (n h : Nat) :
    ∀ k start kk ss, coveringPeakFrom n h start k = some (kk, ss) → Nat.testBit n kk = true := by
  intro k
  induction k with
  | zero => intro _ _ _ hc; exact absurd hc (by simp [coveringPeakFrom])
  | succ k ih =>
    intro start kk ss hc
    unfold coveringPeakFrom at hc
    by_cases hb : Nat.testBit n k
    · rw [if_pos hb] at hc
      by_cases hlt : h < start + 2 ^ k
      · rw [if_pos hlt] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rw [← hc.1]; exact hb
      · rw [if_neg hlt] at hc; exact ih _ _ _ hc
    · rw [if_neg hb] at hc; exact ih _ _ _ hc

/-- The selected slot is occupied in the count. -/
theorem coveringPeak_occupied {n h k start : Nat} (hcp : coveringPeak n h = some (k, start)) :
    Nat.testBit n k = true := by
  unfold coveringPeak at hcp
  by_cases hlt : h < n
  · rw [if_pos hlt] at hcp; exact coveringPeakFrom_occupied n h _ _ _ _ hcp
  · rw [if_neg hlt] at hcp; exact absurd hcp (by simp)

/-- The height lies inside the selected interval. -/
theorem coveringPeakFrom_contains (n h : Nat) :
    ∀ k start kk ss, start ≤ h → coveringPeakFrom n h start k = some (kk, ss) →
      ss ≤ h ∧ h < ss + 2 ^ kk := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hc; exact absurd hc (by simp [coveringPeakFrom])
  | succ k ih =>
    intro start kk ss hstart hc
    unfold coveringPeakFrom at hc
    by_cases hb : Nat.testBit n k
    · rw [if_pos hb] at hc
      by_cases hlt : h < start + 2 ^ k
      · rw [if_pos hlt] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨hk, hs⟩ := hc
        subst hk; subst hs
        exact ⟨hstart, hlt⟩
      · rw [if_neg hlt] at hc; exact ih _ _ _ (by omega) hc
    · rw [if_neg hb] at hc; exact ih _ _ _ hstart hc

theorem coveringPeak_contains {n h k start : Nat} (hcp : coveringPeak n h = some (k, start)) :
    start ≤ h ∧ h < start + 2 ^ k := by
  unfold coveringPeak at hcp
  by_cases hlt : h < n
  · rw [if_pos hlt] at hcp
    exact coveringPeakFrom_contains n h _ _ _ _ (Nat.zero_le _) hcp
  · rw [if_neg hlt] at hcp; exact absurd hcp (by simp)


/-- Leaves covered by the occupied slots below k. -/
def coveredBelow (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if Nat.testBit n k then 2 ^ k else 0) + coveredBelow n k

/-- The low k+1 bits are bit k's weight plus the low k bits. -/
theorem mod_two_pow_succ (n k : Nat) :
    n % 2 ^ (k + 1) = (if Nat.testBit n k then 2 ^ k else 0) + n % 2 ^ k := by
  have hP : 0 < 2 ^ k := Nat.two_pow_pos k
  have hbit : Nat.testBit n k = decide (n / 2 ^ k % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have hdm : 2 ^ k * (n / 2 ^ k) + n % 2 ^ k = n := Nat.div_add_mod n (2 ^ k)
  have hrlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ hP
  have hq : 2 * (n / 2 ^ k / 2) + n / 2 ^ k % 2 = n / 2 ^ k := Nat.div_add_mod _ 2
  have hq2 : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
  have hdecomp : n = 2 ^ (k + 1) * (n / 2 ^ k / 2) + (2 ^ k * (n / 2 ^ k % 2) + n % 2 ^ k) := by
    rw [pow_succ]
    calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := hdm.symm
      _ = 2 ^ k * (2 * (n / 2 ^ k / 2) + n / 2 ^ k % 2) + n % 2 ^ k := by rw [hq]
      _ = 2 ^ k * 2 * (n / 2 ^ k / 2) + (2 ^ k * (n / 2 ^ k % 2) + n % 2 ^ k) := by ring
  have hcase : n / 2 ^ k % 2 = 0 ∨ n / 2 ^ k % 2 = 1 := by omega
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
  have hsmall : 2 ^ k * (n / 2 ^ k % 2) + n % 2 ^ k < 2 ^ (k + 1) := by
    rw [h2]
    rcases hcase with h | h
    · rw [h]; simp only [Nat.mul_zero, Nat.zero_add]; omega
    · rw [h]; simp only [Nat.mul_one]; omega
  calc n % 2 ^ (k + 1)
      = (2 ^ (k + 1) * (n / 2 ^ k / 2) + (2 ^ k * (n / 2 ^ k % 2) + n % 2 ^ k)) % 2 ^ (k + 1) := by
        rw [← hdecomp]
    _ = 2 ^ k * (n / 2 ^ k % 2) + n % 2 ^ k := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsmall]
    _ = (if Nat.testBit n k then 2 ^ k else 0) + n % 2 ^ k := by
        rcases hcase with h | h <;> simp [Nat.testBit_eq_decide_div_mod_eq, h]

/-- The leaves covered below k equal the low k bits of the count. -/
theorem coveredBelow_eq (n : Nat) : ∀ k, coveredBelow n k = n % 2 ^ k
  | 0 => by simp [coveredBelow, Nat.mod_one]
  | k + 1 => by rw [coveredBelow, coveredBelow_eq n k, mod_two_pow_succ]

/-- The walk finds a peak whenever the height is below the remaining covered leaves. -/
theorem coveringPeakFrom_isSome (n h : Nat) :
    ∀ k start, start ≤ h → h < start + n % 2 ^ k → (coveringPeakFrom n h start k).isSome := by
  intro k
  induction k with
  | zero => intro start hs hlt; simp at hlt; omega
  | succ k ih =>
    intro start hstart hlt
    rw [mod_two_pow_succ] at hlt
    unfold coveringPeakFrom
    by_cases hb : Nat.testBit n k
    · rw [if_pos hb]
      by_cases hin : h < start + 2 ^ k
      · rw [if_pos hin]; rfl
      · rw [if_neg hin]
        refine ih _ (by omega) ?_
        rw [if_pos hb] at hlt; omega
    · rw [if_neg hb]
      refine ih _ hstart ?_
      rw [if_neg hb] at hlt; omega

/-- A covering peak exists for every representable count and every height below it. -/
theorem coveringPeak_isSome {n h : Nat} (hv : ValidCount n) (hh : h < n) :
    (coveringPeak n h).isSome := by
  unfold coveringPeak
  rw [if_pos hh]
  refine coveringPeakFrom_isSome n h HIST_PEAKS 0 (Nat.zero_le _) ?_
  have hmod : n % 2 ^ HIST_PEAKS = n := by
    refine Nat.mod_eq_of_lt ?_
    unfold ValidCount HIST_MAX_COUNT at hv
    unfold HIST_PEAKS
    omega
  rw [hmod]; omega


/-- Every limb is a canonical field value. -/
def CanonWord (w : Word) : Prop := ∀ i : Fin 12, 0 ≤ w i ∧ w i < 2130706433

/-- The protocol compression returns canonical limbs. -/
theorem PZ_canonical (a b : Word) : CanonWord (Poseidon2.PZ a b) := by
  haveI : NeZero Poseidon2.p := ⟨by unfold Poseidon2.p; omega⟩
  intro i
  unfold Poseidon2.PZ
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have h := ZMod.val_lt (Poseidon2.compress (Poseidon2.ofWord a) (Poseidon2.ofWord b) i.val)
  exact_mod_cast h

/-- The concrete node returns canonical limbs on any inputs. -/
theorem histNodeZ_canonical (l r : Word) : CanonWord (histNodeZ l r) := PZ_canonical _ _

/-- The type of canonical words. -/
def CWord : Type := {w : Word // CanonWord w}

/-- The concrete node closed on canonical words. -/
def histNodeC (a b : CWord) : CWord := ⟨histNodeZ a.1 b.1, histNodeZ_canonical _ _⟩

/-- A collision in histNodeZ between canonical words with distinct inputs. -/
def CanonNodeCollision : Prop :=
  ∃ a b c d : Word, CanonWord a ∧ CanonWord b ∧ CanonWord c ∧ CanonWord d
    ∧ histNodeZ a b = histNodeZ c d ∧ (a ≠ c ∨ b ≠ d)

/-- A collision at the canonical subtype unpacks to a canonical word collision. -/
theorem canonCollision_of_subtype (h : History.NodeCollision histNodeC) : CanonNodeCollision := by
  obtain ⟨a, b, c, d, heq, hne⟩ := h
  refine ⟨a.1, b.1, c.1, d.1, a.2, b.2, c.2, d.2, ?_, ?_⟩
  · exact congrArg Subtype.val heq
  · rcases hne with h | h
    · exact Or.inl fun hv => h (Subtype.ext hv)
    · exact Or.inr fun hv => h (Subtype.ext hv)


/-- The derived direction sequence's length is the covering slot. -/
theorem dirSeq_length {n h : Nat} {ds : List Bool} (hds : dirSeq n h = some ds) :
    ∃ k start, coveringPeak n h = some (k, start) ∧ ds.length = k := by
  unfold dirSeq at hds
  cases hcp : coveringPeak n h with
  | none => rw [hcp] at hds; exact absurd hds (by simp)
  | some ks =>
    rw [hcp] at hds
    simp only [Option.map_some, Option.some.injEq] at hds
    exact ⟨ks.1, ks.2, rfl, by rw [← hds]; simp⟩

/-- Two distinct openings of one root along the derived path give a histNodeZ collision. -/
theorem receipt_forgery_gives_node_collision {n h : Nat} {ds : List Bool}
    (hds : dirSeq n h = some ds)
    (x y : Word) (p q : List (Word × Bool))
    (hp : p.map Prod.snd = ds) (hq : q.map Prod.snd = ds)
    (hfold : History.foldPath histNodeZ x p = History.foldPath histNodeZ y q)
    (hne : x ≠ y ∨ p ≠ q) :
    History.NodeCollision histNodeZ
      ∧ ∃ k start, coveringPeak n h = some (k, start) ∧ p.length = k ∧ q.length = k := by
  refine ⟨History.collision_of_distinct_openings histNodeZ x y p q (hp.trans hq.symm) hfold hne, ?_⟩
  obtain ⟨k, start, hcp, hlen⟩ := dirSeq_length hds
  refine ⟨k, start, hcp, ?_, ?_⟩
  · calc p.length = (p.map Prod.snd).length := by rw [List.length_map]
      _ = ds.length := by rw [hp]
      _ = k := hlen
  · calc q.length = (q.map Prod.snd).length := by rw [List.length_map]
      _ = ds.length := by rw [hq]
      _ = k := hlen

/-- The same forgery yields a collision between canonical words, the citable form. -/
theorem receipt_forgery_gives_canon_collision {n h : Nat} {ds : List Bool}
    (hds : dirSeq n h = some ds)
    (x y : CWord) (p q : List (CWord × Bool))
    (hp : p.map Prod.snd = ds) (hq : q.map Prod.snd = ds)
    (hfold : History.foldPath histNodeC x p = History.foldPath histNodeC y q)
    (hne : x ≠ y ∨ p ≠ q) :
    CanonNodeCollision
      ∧ ∃ k start, coveringPeak n h = some (k, start) ∧ p.length = k ∧ q.length = k := by
  refine ⟨canonCollision_of_subtype
    (History.collision_of_distinct_openings histNodeC x y p q (hp.trans hq.symm) hfold hne), ?_⟩
  obtain ⟨k, start, hcp, hlen⟩ := dirSeq_length hds
  refine ⟨k, start, hcp, ?_, ?_⟩
  · calc p.length = (p.map Prod.snd).length := by rw [List.length_map]
      _ = ds.length := by rw [hp]
      _ = k := hlen
  · calc q.length = (q.map Prod.snd).length := by rw [List.length_map]
      _ = ds.length := by rw [hq]
      _ = k := hlen


-- BEGIN GENERATED RECEIPT FIXTURES (ci/lean/gen_history_consts.py) — DO NOT EDIT BY HAND

-- 14 exported receipts; each pins the DERIVED covering peak, interval start, path
-- length AND direction sequence against the production-computed vector.
theorem receipt_pos_0 : coveringPeak 7 0 = some (2, 0) := by decide
theorem receipt_len_0 : pathLen 7 0 = some 2 := by decide
theorem receipt_dirs_0 : dirSeq 7 0 = some [false, false] := by decide
theorem receipt_pos_1 : coveringPeak 7 1 = some (2, 0) := by decide
theorem receipt_len_1 : pathLen 7 1 = some 2 := by decide
theorem receipt_dirs_1 : dirSeq 7 1 = some [true, false] := by decide
theorem receipt_pos_2 : coveringPeak 7 2 = some (2, 0) := by decide
theorem receipt_len_2 : pathLen 7 2 = some 2 := by decide
theorem receipt_dirs_2 : dirSeq 7 2 = some [false, true] := by decide
theorem receipt_pos_3 : coveringPeak 7 3 = some (2, 0) := by decide
theorem receipt_len_3 : pathLen 7 3 = some 2 := by decide
theorem receipt_dirs_3 : dirSeq 7 3 = some [true, true] := by decide
theorem receipt_pos_4 : coveringPeak 7 4 = some (1, 4) := by decide
theorem receipt_len_4 : pathLen 7 4 = some 1 := by decide
theorem receipt_dirs_4 : dirSeq 7 4 = some [false] := by decide
theorem receipt_pos_5 : coveringPeak 7 5 = some (1, 4) := by decide
theorem receipt_len_5 : pathLen 7 5 = some 1 := by decide
theorem receipt_dirs_5 : dirSeq 7 5 = some [true] := by decide
theorem receipt_pos_6 : coveringPeak 7 6 = some (0, 6) := by decide
theorem receipt_len_6 : pathLen 7 6 = some 0 := by decide
theorem receipt_dirs_6 : dirSeq 7 6 = some [] := by decide
theorem receipt_pos_7 : coveringPeak 40 0 = some (5, 0) := by decide
theorem receipt_len_7 : pathLen 40 0 = some 5 := by decide
theorem receipt_dirs_7 : dirSeq 40 0 = some [false, false, false, false, false] := by decide
theorem receipt_pos_8 : coveringPeak 40 1 = some (5, 0) := by decide
theorem receipt_len_8 : pathLen 40 1 = some 5 := by decide
theorem receipt_dirs_8 : dirSeq 40 1 = some [true, false, false, false, false] := by decide
theorem receipt_pos_9 : coveringPeak 40 2 = some (5, 0) := by decide
theorem receipt_len_9 : pathLen 40 2 = some 5 := by decide
theorem receipt_dirs_9 : dirSeq 40 2 = some [false, true, false, false, false] := by decide
theorem receipt_pos_10 : coveringPeak 40 7 = some (5, 0) := by decide
theorem receipt_len_10 : pathLen 40 7 = some 5 := by decide
theorem receipt_dirs_10 : dirSeq 40 7 = some [true, true, true, false, false] := by decide
theorem receipt_pos_11 : coveringPeak 40 8 = some (5, 0) := by decide
theorem receipt_len_11 : pathLen 40 8 = some 5 := by decide
theorem receipt_dirs_11 : dirSeq 40 8 = some [false, false, false, true, false] := by decide
theorem receipt_pos_12 : coveringPeak 40 31 = some (5, 0) := by decide
theorem receipt_len_12 : pathLen 40 31 = some 5 := by decide
theorem receipt_dirs_12 : dirSeq 40 31 = some [true, true, true, true, true] := by decide
theorem receipt_pos_13 : coveringPeak 40 39 = some (3, 32) := by decide
theorem receipt_len_13 : pathLen 40 39 = some 3 := by decide
theorem receipt_dirs_13 : dirSeq 40 39 = some [true, true, true] := by decide

-- END GENERATED RECEIPT FIXTURES

end Specie.Block.HistoryConcrete
