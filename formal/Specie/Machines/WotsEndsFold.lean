import Specie.Machines.WotsPermLiftRaw
import Specie.Machines.WotsChecksum
import Mathlib.Tactic

/-!
Ordered ends fold: how a signature's 133 chain endpoints combine into its public key.

The fold is a running Poseidon2 compression down the group's rows, so it is ordered by chain index:
  LEFT(1)     = E(0)               (seed gate, at the group's first row)
  LEFT(k+1)   = h2(LEFT(k), E(k))  (advance gate on locals 1..131)
  ends_digest = h2(LEFT(132), E(132))  (the last row's own compression)
so `ends_digest = efold 132`, the left fold of the endpoints in index order. A fold over a set
would let a forger permute endpoints between chains.
This file does not show that the auth path consumes the key computed from this group; that
weld is separate. Gates are the extractor's aliases `wotsLeftSeed{0..11}` / `wotsLeftAdv{0..11}`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.WotsEndsFold

open Specie.Trace Specie.Extracted.Wots Specie.Machines.LockAuth Specie.Poseidon2

/-- Seed gate of the k-th limb, by stable alias. -/
def leftSeedGate : Nat → Gate
  | 0 => wotsLeftSeed0 | 1 => wotsLeftSeed1 | 2 => wotsLeftSeed2 | 3 => wotsLeftSeed3
  | 4 => wotsLeftSeed4 | 5 => wotsLeftSeed5 | 6 => wotsLeftSeed6 | 7 => wotsLeftSeed7
  | 8 => wotsLeftSeed8 | 9 => wotsLeftSeed9 | 10 => wotsLeftSeed10 | _ => wotsLeftSeed11

/-- Advance gate of the k-th limb, by stable alias. -/
def leftAdvGate : Nat → Gate
  | 0 => wotsLeftAdv0 | 1 => wotsLeftAdv1 | 2 => wotsLeftAdv2 | 3 => wotsLeftAdv3
  | 4 => wotsLeftAdv4 | 5 => wotsLeftAdv5 | 6 => wotsLeftAdv6 | 7 => wotsLeftAdv7
  | 8 => wotsLeftAdv8 | 9 => wotsLeftAdv9 | 10 => wotsLeftAdv10 | _ => wotsLeftAdv11

/-- All twelve seed gates share one shape. -/
theorem leftSeedGate_eq (k : Nat) (hk : k < 12) (l n lp np pub_ : Specie.Extracted.Wots.Row) (FIRST LAST TRANS : Int) :
    leftSeedGate k l n lp np pub_ FIRST LAST TRANS = TRANS * (lp 44 * (n (6874 + k) - l (6862 + k))) := by
  interval_cases k <;> rfl

/-- All twelve advance gates share one shape. -/
theorem leftAdvGate_eq (k : Nat) (hk : k < 12) (l n lp np pub_ : Specie.Extracted.Wots.Row) (FIRST LAST TRANS : Int) :
    leftAdvGate k l n lp np pub_ FIRST LAST TRANS = TRANS * (lp 45 * (n (6874 + k) - l (7082 + k))) := by
  interval_cases k <;> rfl

variable {t : Trace}

/-- What the verified STARK gives for the ends-fold region, mod p on every row. -/
structure EndsFoldMod (t : Trace) : Prop where
  seed : ∀ k, k < 12 → Specie.Machines.MsgLane.SatMod t (leftSeedGate k)
  adv : ∀ k, k < 12 → Specie.Machines.MsgLane.SatMod t (leftAdvGate k)

/-- Left fold of a group's chain endpoints 0..k in index order. -/
def efold (t : Trace) (base : Nat) : Nat → Word
  | 0 => word t base 6862
  | k + 1 => PZ (efold t base k) (word t (base + k + 1) 6862)

/-- A selector-gated difference of canonical cells vanishes only if the cells are equal. -/
theorem eq_of_gate {x y sel tr : Int} (htr : tr = 1) (hsel : sel = 1)
    (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433)
    (h : (tr * (sel * (x - y))) % 2130706433 = 0) : x = y := by
  rw [htr, hsel] at h
  exact Specie.Machines.WotsEndpoint.eq_of_dvd_diff hx hy (Int.dvd_of_emod_eq_zero (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using h))

/-- At a group's first row the accumulator becomes that row's own endpoint. -/
theorem seed_word (C : Specie.Machines.MsgLaneLift.LaneCanon t) (S : EndsFoldMod t) {base : Nat}
    (L : Specie.Machines.WotsChecksum.GroupLayout t base) : word t (base + 1) 6874 = word t base 6862 := by
  have hrows := L.rows; simp only [Specie.Machines.WotsChecksum.LAST_CHAIN] at hrows
  funext i
  have h := S.seed i.val i.isLt base (by omega)
  rw [leftSeedGate_eq i.val i.isLt] at h
  rw [show nextRow t.T base = base + 1 from Nat.mod_eq_of_lt (by omega)] at h
  have htr : Specie.Trace.trans t.T base = 1 := by
    simp only [Specie.Trace.trans, if_pos (show base + 1 < t.T by omega)]
  exact eq_of_gate htr L.first
    (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using C.main (base + 1) (6874 + i.val)) (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using C.main base (6862 + i.val))
    (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using h)

/-- On locals 1..131 the accumulator becomes that row's compression output. -/
theorem adv_word (C : Specie.Machines.MsgLaneLift.LaneCanon t) (S : EndsFoldMod t) {base : Nat}
    (L : Specie.Machines.WotsChecksum.GroupLayout t base) (k : Nat) (h1 : 0 < k) (h2 : k < 132) :
    word t (base + k + 1) 6874 = word t (base + k) 7082 := by
  have hrows := L.rows; simp only [Specie.Machines.WotsChecksum.LAST_CHAIN] at hrows
  funext i
  have h := S.adv i.val i.isLt (base + k) (by omega)
  rw [leftAdvGate_eq i.val i.isLt] at h
  rw [show nextRow t.T (base + k) = base + k + 1 from Nat.mod_eq_of_lt (by omega)] at h
  have htr : Specie.Trace.trans t.T (base + k) = 1 := by
    simp only [Specie.Trace.trans, if_pos (show base + k + 1 < t.T by omega)]
  exact eq_of_gate htr
    (L.adv k h1 (by simp only [Specie.Machines.WotsChecksum.LAST_CHAIN]; omega))
    (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using C.main (base + k + 1) (6874 + i.val)) (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using C.main (base + k) (7082 + i.val))
    (by simpa [word, Specie.Machines.MsgLane.KOALA_P] using h)

/-- The running accumulator at row k+1 is the ordered fold of endpoints 0..k. -/
theorem left_is_fold (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (S : EndsFoldMod t) (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t) {base : Nat}
    (L : Specie.Machines.WotsChecksum.GroupLayout t base) :
    ∀ k, k ≤ 131 → word t (base + k + 1) 6874 = efold t base k := by
  have hrows := L.rows; simp only [Specie.Machines.WotsChecksum.LAST_CHAIN] at hrows
  intro k
  induction k with
  | zero => intro _; simpa [efold] using seed_word C S L
  | succ k ih =>
    intro hk
    have hl := ih (by omega)
    have hidx : base + (k + 1) = base + k + 1 := by omega
    have ha := adv_word C S L (k + 1) (by omega) (by omega)
    have he := Specie.Machines.WotsPermLiftRaw.ends_word Cc B (base + (k + 1)) (by omega)
    rw [hidx] at ha he
    rw [hidx]
    rw [ha, he, hl]
    simp only [efold]

/-- The per-signature ends digest is the ordered fold over all 133 endpoints. -/
theorem ends_digest_is_fold (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (S : EndsFoldMod t) (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t) {base : Nat}
    (L : Specie.Machines.WotsChecksum.GroupLayout t base) :
    word t (base + 132) 7082 = efold t base 132 := by
  have hrows := L.rows; simp only [Specie.Machines.WotsChecksum.LAST_CHAIN] at hrows
  have he := Specie.Machines.WotsPermLiftRaw.ends_word Cc B (base + 132) (by omega)
  have hl := left_is_fold Cc C S B L 131 (by omega)
  rw [show base + 131 + 1 = base + 132 from by omega] at hl
  rw [he, hl]
  simp only [efold]

/-- The group's public key is compress_pk of the ordered ends fold with the key-pair tweak. -/
theorem group_pk (Cc : Specie.Machines.LiftCore.CanonCells t) (C : Specie.Machines.MsgLaneLift.LaneCanon t)
    (S : EndsFoldMod t) (B : Specie.Machines.WotsPermLiftRaw.WotsPermBlocks t) {base : Nat}
    (L : Specie.Machines.WotsChecksum.GroupLayout t base) :
    word t (base + 132) 7981 = PZ (efold t base 132) (Specie.Machines.WotsPermLiftRaw.pkTweak t (base + 132)) := by
  have hrows := L.rows; simp only [Specie.Machines.WotsChecksum.LAST_CHAIN] at hrows
  rw [Specie.Machines.WotsPermLiftRaw.pk_word Cc B (base + 132) (by omega), ends_digest_is_fold Cc C S B L]

end Specie.Machines.WotsEndsFold
