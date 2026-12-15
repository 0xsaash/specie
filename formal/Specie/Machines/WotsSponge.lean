import Specie.Machines.WotsPermLiftRaw
import Specie.Machines.WotsPacking
import Specie.Machines.WotsChecksum
import Mathlib.Tactic

/-!
The message sponge: a signature group's signed message is a Poseidon2 sponge over 16 words.

  MACC(0)    = ZERO12                      (reset gate, at the group's first row)
  MACC holds across a word's first 7 rows (hold gate)
  MACC(8j+8) = h2(MACC(8j+7), [WORD_j, 0^11]) at the word's last row (absorb gate)
so after the 128 message rows `MACC = sfold 16`, the ordered absorption of the sixteen words.
Word order is enforced by the preprocessed selectors; a multiset sponge would allow reordering.
This file does not identify the words with the transaction's message; that weld compares each
word with the low 16 bits of the expansion output. Gates: `wotsMaccReset/Hold/Absorb{0..11}`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.WotsSponge

open Specie.Trace Specie.Extracted.Wots Specie.Machines.LockAuth Specie.Poseidon2

/-- Reset gate of the k-th limb, by stable alias. -/
def maccResetGate : Nat → Gate
  | 0 => wotsMaccReset0 | 1 => wotsMaccReset1 | 2 => wotsMaccReset2 | 3 => wotsMaccReset3
  | 4 => wotsMaccReset4 | 5 => wotsMaccReset5 | 6 => wotsMaccReset6 | 7 => wotsMaccReset7
  | 8 => wotsMaccReset8 | 9 => wotsMaccReset9 | 10 => wotsMaccReset10 | _ => wotsMaccReset11

/-- Hold gate of the k-th limb, by stable alias. -/
def maccHoldGate : Nat → Gate
  | 0 => wotsMaccHold0 | 1 => wotsMaccHold1 | 2 => wotsMaccHold2 | 3 => wotsMaccHold3
  | 4 => wotsMaccHold4 | 5 => wotsMaccHold5 | 6 => wotsMaccHold6 | 7 => wotsMaccHold7
  | 8 => wotsMaccHold8 | 9 => wotsMaccHold9 | 10 => wotsMaccHold10 | _ => wotsMaccHold11

/-- Absorb gate of the k-th limb, by stable alias. -/
def maccAbsorbGate : Nat → Gate
  | 0 => wotsMaccAbsorb0 | 1 => wotsMaccAbsorb1 | 2 => wotsMaccAbsorb2 | 3 => wotsMaccAbsorb3
  | 4 => wotsMaccAbsorb4 | 5 => wotsMaccAbsorb5 | 6 => wotsMaccAbsorb6 | 7 => wotsMaccAbsorb7
  | 8 => wotsMaccAbsorb8 | 9 => wotsMaccAbsorb9 | 10 => wotsMaccAbsorb10 | _ => wotsMaccAbsorb11

theorem maccResetGate_eq (k : Nat) (hk : k < 12) (l n lp np pub_ : Specie.Extracted.Wots.Row) (FIRST LAST TRANS : Int) :
    maccResetGate k l n lp np pub_ FIRST LAST TRANS = lp 44 * l (7336 + k) := by
  interval_cases k <;> rfl

theorem maccHoldGate_eq (k : Nat) (hk : k < 12) (l n lp np pub_ : Specie.Extracted.Wots.Row) (FIRST LAST TRANS : Int) :
    maccHoldGate k l n lp np pub_ FIRST LAST TRANS = TRANS * (lp 49 * (n (7336 + k) - l (7336 + k))) := by
  interval_cases k <;> rfl

theorem maccAbsorbGate_eq (k : Nat) (hk : k < 12) (l n lp np pub_ : Specie.Extracted.Wots.Row) (FIRST LAST TRANS : Int) :
    maccAbsorbGate k l n lp np pub_ FIRST LAST TRANS = TRANS * (lp 52 * (n (7336 + k) - l (7539 + k))) := by
  interval_cases k <;> rfl

variable {t : Trace}

/-- What the verified STARK gives for the sponge region, mod p on every row. -/
structure SpongeMod (t : Trace) : Prop where
  reset : ∀ k, k < 12 → Specie.Machines.MsgLane.SatMod t (maccResetGate k)
  hold : ∀ k, k < 12 → Specie.Machines.MsgLane.SatMod t (maccHoldGate k)
  absorb : ∀ k, k < 12 → Specie.Machines.MsgLane.SatMod t (maccAbsorbGate k)

/-- The zero word. -/
def ZW : Word := fun _ => 0

/-- The j-th absorbed block [WORD_j, 0^11], read at that word's last row. -/
def absorbed (t : Trace) (base : Nat) (j : Nat) : Word :=
  Specie.Machines.WotsPermLiftRaw.wordW t (base + 8 * j + 7)

/-- The sponge over a group's first j words, in order. -/
def sfold (t : Trace) (base : Nat) : Nat → Word
  | 0 => ZW
  | j + 1 => PZ (sfold t base j) (absorbed t base j)

/-- Fixed word-boundary preprocessed selectors for a group at base. -/
structure SpongeLayout (t : Trace) (base : Nat) : Prop where
  rows : base + 128 < t.T
  first : t.pp base 44 = 1
  adv : ∀ j m, j < 16 → m < 7 → t.pp (base + 8 * j + m) 49 = 1
  wend : ∀ j, j < 16 → t.pp (base + 8 * j + 7) 52 = 1

/-- A selector-gated difference of canonical cells vanishes only if the cells are equal. -/
theorem eq_of_gate {x y sel tr : Int} (htr : tr = 1) (hsel : sel = 1)
    (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433)
    (h : (tr * (sel * (x - y))) % 2130706433 = 0) : x = y := by
  rw [htr, hsel] at h
  exact Specie.Machines.WotsEndpoint.eq_of_dvd_diff hx hy (Int.dvd_of_emod_eq_zero (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using h))

/-- The sponge starts empty. -/
theorem macc_zero (C : Specie.Machines.MsgLaneLift.LaneCanon t) (S : SpongeMod t) {base : Nat} (L : SpongeLayout t base) :
    word t base 7336 = ZW := by
  have hrows := L.rows
  funext i
  have h := S.reset i.val i.isLt base (by omega)
  rw [maccResetGate_eq i.val i.isLt, L.first, one_mul] at h
  exact Specie.Machines.WotsEndpoint.eq_of_dvd_diff (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using C.main base (7336 + i.val)) (by norm_num [ZW])
    (Int.dvd_of_emod_eq_zero (by simpa [ZW, word, Specie.Machines.MsgLane.KOALA_P] using h))

/-- The sponge state is unchanged across a word's first seven transitions. -/
theorem macc_hold (C : Specie.Machines.MsgLaneLift.LaneCanon t) (S : SpongeMod t) {base : Nat} (L : SpongeLayout t base)
    (j : Nat) (hj : j < 16) : ∀ m, m ≤ 7 → word t (base + 8 * j + m) 7336 = word t (base + 8 * j) 7336 := by
  have hrows := L.rows
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [← ih (by omega)]
    funext i
    have h := S.hold i.val i.isLt (base + 8 * j + m) (by omega)
    rw [maccHoldGate_eq i.val i.isLt] at h
    rw [show nextRow t.T (base + 8 * j + m) = base + 8 * j + m + 1 from Nat.mod_eq_of_lt (by omega)] at h
    have htr : Specie.Trace.trans t.T (base + 8 * j + m) = 1 := by
      simp only [Specie.Trace.trans, if_pos (show base + 8 * j + m + 1 < t.T by omega)]
    have := eq_of_gate (x := t.main (base + 8 * j + m + 1) (7336 + i.val))
      (y := t.main (base + 8 * j + m) (7336 + i.val)) htr
      (L.adv j m hj (by omega))
      (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using C.main (base + 8 * j + m + 1) (7336 + i.val))
      (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using C.main (base + 8 * j + m) (7336 + i.val)) (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using h)
    simpa [word, show base + 8 * j + (m + 1) = base + 8 * j + m + 1 from by omega] using this

/-- At a word's last row the sponge takes h2(MACC, [WORD, 0^11]). -/
theorem macc_absorb (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (S : SpongeMod t)
    (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t) {base : Nat} (L : SpongeLayout t base) (j : Nat) (hj : j < 16) :
    word t (base + 8 * j + 8) 7336 = PZ (word t (base + 8 * j) 7336) (absorbed t base j) := by
  have hrows := L.rows
  have hsp := Specie.Machines.WotsPermLiftRaw.sponge_word Cc B (base + 8 * j + 7) (by omega)
  have hh := macc_hold C S L j hj 7 (by omega)
  have hstep : word t (base + 8 * j + 8) 7336 = word t (base + 8 * j + 7) 7539 := by
    funext i
    have h := S.absorb i.val i.isLt (base + 8 * j + 7) (by omega)
    rw [maccAbsorbGate_eq i.val i.isLt] at h
    rw [show nextRow t.T (base + 8 * j + 7) = base + 8 * j + 7 + 1 from Nat.mod_eq_of_lt (by omega)] at h
    have htr : Specie.Trace.trans t.T (base + 8 * j + 7) = 1 := by
      simp only [Specie.Trace.trans, if_pos (show base + 8 * j + 7 + 1 < t.T by omega)]
    have := eq_of_gate (x := t.main (base + 8 * j + 7 + 1) (7336 + i.val))
      (y := t.main (base + 8 * j + 7) (7539 + i.val)) htr
      (L.wend j hj)
      (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using C.main (base + 8 * j + 7 + 1) (7336 + i.val))
      (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using C.main (base + 8 * j + 7) (7539 + i.val)) (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using h)
    simpa [word, show base + 8 * j + 7 + 1 = base + 8 * j + 8 from by omega] using this
  rw [hstep, hsp, hh]
  rfl

/-- After j words the sponge state is the ordered absorption of those words. -/
theorem macc_is_sponge (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (S : SpongeMod t)
    (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t) {base : Nat} (L : SpongeLayout t base) :
    ∀ j, j ≤ 16 → word t (base + 8 * j) 7336 = sfold t base j := by
  have hrows := L.rows
  intro j
  induction j with
  | zero => intro _; simpa [sfold] using macc_zero C S L
  | succ j ih =>
    intro hj
    have hl := ih (by omega)
    have ha := macc_absorb Cc C S B L j (by omega)
    rw [show base + 8 * (j + 1) = base + 8 * j + 8 from by omega, ha, hl]
    rfl

/-- The sponge output on the last message row is the completed sponge over all 16 words. -/
theorem msp_out_is_sponge (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (S : SpongeMod t)
    (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t) {base : Nat} (L : SpongeLayout t base) :
    word t (base + 127) 7539 = sfold t base 16 := by
  have hrows := L.rows
  have hsp := Specie.Machines.WotsPermLiftRaw.sponge_word Cc B (base + 127) (by omega)
  have hh := macc_hold C S L 15 (by norm_num) 7 (by omega)
  have hm := macc_is_sponge Cc C S B L 15 (by norm_num)
  norm_num at hh hm
  rw [hsp, hh, hm]
  show _ = PZ (sfold t base 15) (absorbed t base 15)
  simp only [absorbed]

end Specie.Machines.WotsSponge
