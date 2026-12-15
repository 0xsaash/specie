import Specie.Gen.ExtractedWots
import Specie.Machines.MsgLaneLift
import Specie.Machines.WotsEndpoint
import Specie.Gen.AirColumnSymbols
import Mathlib.Tactic

/-!
The Winternitz checksum invariant, derived from the AIR's reset, recurrence and terminal gates.
A WOTS group has 133 chains: 128 message digits (weight 1) then 5 checksum digits (weights 1, 4,
16, 64, 256). The accumulator advances by digit * weight on rows 0 to 131, so the value entering
the last row excludes the final checksum digit; the terminal gate adds it and requires 384. With
digits in {0,1,2,3} the entering value is at most 639 and the complete sum at most 1407, far
below p = 2130706433, so nothing wraps and each congruence is an integer identity.
The preprocessed weight column is the one transcribed input, pinned by the preprocessed
commitment.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace Specie.Machines.WotsChecksum

open Specie.Trace Specie.Extracted.Wots Specie.AirCol

/-- The number of chains in a signature's group. -/
def CHAINS : Nat := 133
/-- The number of message digits; checksum digits start here. -/
def NMSG : Nat := 128
/-- The last chain's local row, where the terminal gate fires. -/
def LAST_CHAIN : Nat := 132

/-- The accumulator weight at a local row: 1 for message digits, 4^j for checksum digit j. -/
def wt (i : Nat) : Int := if i < NMSG then 1 else 4 ^ (i - NMSG)

/-- The sum of the weights of the first k rows. -/
def wsum : Nat → Int
  | 0 => 0
  | k + 1 => wsum k + wt k

/-- The integer prefix the accumulator holds after k advances. -/
def psum (d : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => psum d k + d k * wt k

theorem wsum_entering : wsum 132 = 213 := by decide
theorem wsum_complete : wsum 133 = 469 := by decide

/-- Every weight is positive. -/
theorem wt_pos (i : Nat) : 0 < wt i := by
  unfold wt; split
  · norm_num
  · positivity

/-- The weight sum is monotone. -/
theorem wsum_mono : ∀ a b : Nat, a ≤ b → wsum a ≤ wsum b := by
  intro a b hab
  induction b with
  | zero => simp_all
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · have := ih (by omega)
      have := wt_pos b
      simp only [wsum]; linarith
    · have : a = b + 1 := by omega
      simp [this]

/-- The prefix is at most 3 times the weight sum, given digits in [0, 3] below k. -/
theorem psum_le {d : Nat → Int} : ∀ k, (∀ i, i < k → 0 ≤ d i ∧ d i ≤ 3) → psum d k ≤ 3 * wsum k := by
  intro k
  induction k with
  | zero => intro _; simp [psum, wsum]
  | succ k ih =>
    intro hd
    have h1 : d k * wt k ≤ 3 * wt k := by
      have := (hd k (by omega)).2; have := wt_pos k; nlinarith
    have := ih (fun i hi => hd i (by omega))
    simp only [psum, wsum]; linarith

theorem psum_nonneg {d : Nat → Int} : ∀ k, (∀ i, i < k → 0 ≤ d i ∧ d i ≤ 3) → 0 ≤ psum d k := by
  intro k
  induction k with
  | zero => intro _; simp [psum]
  | succ k ih =>
    intro hd
    have : 0 ≤ d k * wt k := mul_nonneg (hd k (by omega)).1 (le_of_lt (wt_pos k))
    have := ih (fun i hi => hd i (by omega))
    simp only [psum]; linarith

/-- Every prefix up to the last row lies in [0, 639]. -/
theorem entering_bound {d : Nat → Int} {k : Nat} (hk : k ≤ 132)
    (hd : ∀ i, i < k → 0 ≤ d i ∧ d i ≤ 3) : 0 ≤ psum d k ∧ psum d k ≤ 639 := by
  refine ⟨psum_nonneg k hd, ?_⟩
  have h1 := psum_le k hd
  have h2 := wsum_mono k 132 hk
  rw [wsum_entering] at h2
  linarith

/-- The complete weighted sum lies in [0, 1407]. -/
theorem complete_bound {d : Nat → Int} (hd : ∀ i, i < 133 → 0 ≤ d i ∧ d i ≤ 3) :
    0 ≤ psum d 133 ∧ psum d 133 ≤ 1407 := by
  refine ⟨psum_nonneg 133 hd, ?_⟩
  have := psum_le 133 hd
  rw [wsum_complete] at this
  linarith

variable {t : Trace}

/-- What the verified STARK gives for the checksum region, modulo p on every row. -/
structure ChecksumMod (t : Trace) : Prop where
  reset : Specie.Machines.MsgLane.SatMod t wotsTaccReset
  advance : Specie.Machines.MsgLane.SatMod t wotsTaccAdvance
  total : Specie.Machines.MsgLane.SatMod t wotsChecksumTotal

/-- The group's preprocessed rows, transcribed from the AIR's fixed trace. -/
structure GroupLayout (t : Trace) (base : Nat) : Prop where
  rows : base + LAST_CHAIN < t.T
  first : t.pp base 44 = 1
  adv0 : t.pp base 45 = 0
  nfirst : ∀ k, 0 < k → k ≤ LAST_CHAIN → t.pp (base + k) 44 = 0
  adv : ∀ k, 0 < k → k < LAST_CHAIN → t.pp (base + k) 45 = 1
  last : t.pp (base + LAST_CHAIN) 46 = 1
  coef : ∀ k, k ≤ LAST_CHAIN → t.pp (base + k) 51 = wt k

/-- The digit on local row k of the group at base. -/
def dg (t : Trace) (base : Nat) (k : Nat) : Int := Specie.Machines.WotsEndpoint.digit t (base + k)

/-- Two canonical values congruent modulo p are equal. -/
theorem eq_of_mod {x y : Int} (hx : 0 ≤ x ∧ x < 2130706433) (hy : 0 ≤ y ∧ y < 2130706433)
    (h : (x - y) % 2130706433 = 0) : x = y :=
  Specie.Machines.WotsEndpoint.eq_of_dvd_diff hx hy (Int.dvd_of_emod_eq_zero h)

/-- Every digit of the group is in {0,1,2,3}. -/
theorem dg_bounds (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (M : Specie.Machines.WotsEndpoint.EndpointMod t)
    {base : Nat} (L : GroupLayout t base) : ∀ i, i ≤ LAST_CHAIN → 0 ≤ dg t base i ∧ dg t base i ≤ 3 := by
  intro i hi
  have hr : base + i < t.T := by have := L.rows; simp only [LAST_CHAIN] at this hi ⊢; omega
  have hb := Specie.Machines.WotsEndpoint.bits01 hp C M (base + i) hr
  simp only [dg, Specie.Machines.WotsEndpoint.digit]
  rcases hb.1 with h1 | h1 <;> rcases hb.2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- At every local row k <= 132 the accumulator equals the integer prefix sum. -/
theorem tacc_prefix (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (M : Specie.Machines.WotsEndpoint.EndpointMod t)
    (S : ChecksumMod t) {base : Nat} (L : GroupLayout t base) :
    ∀ k, k ≤ LAST_CHAIN → t.main (base + k) c_MB_TACC = psum (dg t base) k := by
  have hrows := L.rows
  simp only [LAST_CHAIN] at hrows
  have hdb := dg_bounds hp C M L
  simp only [LAST_CHAIN] at hdb
  intro k
  induction k with
  | zero =>
    intro _
    simp only [LAST_CHAIN] at *
    have h := S.reset base (by omega)
    rw [wotsTaccReset_eq] at h
    rw [L.first, one_mul] at h
    refine eq_of_mod (by simpa [Specie.Machines.MsgLane.KOALA_P] using C.main base c_MB_TACC) (by norm_num [psum]) ?_
    simpa [psum, Specie.Machines.MsgLane.KOALA_P] using h
  | succ k ih =>
    intro hk
    simp only [LAST_CHAIN] at hk
    have hk' : k ≤ 132 := by omega
    have hl := ih hk'
    have h := S.advance (base + k) (by omega)
    rw [wotsTaccAdvance_eq] at h
    have hnext : nextRow t.T (base + k) = base + k + 1 := Nat.mod_eq_of_lt (by omega)
    have htr : Specie.Trace.trans t.T (base + k) = 1 := by
      simp only [Specie.Trace.trans, if_pos (show base + k + 1 < t.T by omega)]
    have hsel : t.pp (base + k) 44 + t.pp (base + k) 45 = 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp only [Nat.add_zero]
        rw [L.first, L.adv0]; norm_num
      · rw [L.nfirst k hpos (by simp only [LAST_CHAIN]; omega), L.adv k hpos (by simp only [LAST_CHAIN]; omega)]
        norm_num
    rw [hnext, htr, one_mul, hsel, one_mul] at h
    rw [L.coef k (by simp only [LAST_CHAIN]; omega)] at h
    have hd : t.main (base + k) c_MB_D0 + t.main (base + k) c_MB_D1 * 2 = dg t base k := by
      simp only [dg, Specie.Machines.WotsEndpoint.digit]; ring
    rw [hd, hl] at h
    rw [show base + (k + 1) = base + k + 1 from by omega]
    have hb := entering_bound (d := dg t base) (k := k + 1) hk (fun i hi => hdb i (by omega))
    refine eq_of_mod (by simpa using C.main (base + k + 1) c_MB_TACC) (by constructor <;> [linarith [hb.1]; linarith [hb.2]]) ?_
    have : t.main (base + k + 1) c_MB_TACC - psum (dg t base) (k + 1)
         = t.main (base + k + 1) c_MB_TACC - psum (dg t base) k - dg t base k * wt k := by
      simp only [psum]; ring
    rw [this]
    simpa [Specie.Machines.MsgLane.KOALA_P] using h

/-- The group's 133 weighted digits sum to 384 over the integers. -/
theorem checksum_total (hp : Nat.Prime 2130706433) (C : Specie.Machines.MsgLaneLift.LaneCanon t) (M : Specie.Machines.WotsEndpoint.EndpointMod t)
    (S : ChecksumMod t) {base : Nat} (L : GroupLayout t base) :
    psum (dg t base) 133 = 384 := by
  have hrows := L.rows
  simp only [LAST_CHAIN] at hrows
  have hdb := dg_bounds hp C M L
  simp only [LAST_CHAIN] at hdb
  have h := S.total (base + 132) (by omega)
  rw [wotsChecksumTotal_eq] at h
  have hlast : t.pp (base + 132) 46 = 1 := by have := L.last; simpa [LAST_CHAIN] using this
  rw [hlast, one_mul] at h
  rw [L.coef 132 (by simp [LAST_CHAIN])] at h
  have hd : t.main (base + 132) c_MB_D0 + t.main (base + 132) c_MB_D1 * 2 = dg t base 132 := by
    simp only [dg, Specie.Machines.WotsEndpoint.digit]; ring
  rw [hd] at h
  rw [tacc_prefix hp C M S L 132 (by simp [LAST_CHAIN])] at h
  have hb := complete_bound (d := dg t base) (fun i hi => hdb i (by omega))
  refine eq_of_mod (by constructor <;> [linarith [hb.1]; linarith [hb.2]]) (by norm_num) ?_
  have : psum (dg t base) 133 - 384
       = psum (dg t base) 132 + dg t base 132 * wt 132 - 384 := by
    simp only [psum]
  rw [this]
  simpa [Specie.Machines.MsgLane.KOALA_P] using h

end Specie.Machines.WotsChecksum
