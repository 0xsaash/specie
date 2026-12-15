import Specie.Machines.BaseDigits
import Specie.Machines.WotsPacking
import Specie.Machines.WotsChecksum
import Mathlib.Tactic

/-!
The digits are the message's digits.

A signature predicate that carries the 133 digits and only constrains them by the packing and
the checksum would leave open whether another digit vector satisfies the same conjuncts for the
same message. It cannot, and this module proves it in three steps:
1. each bounded message digit is determined by its position in one of the sixteen packed words:
   `d i = (words[i/8] / 4^(i%8)) % 4`;
2. their sum determines the checksum integer `cs = 128*3 - sum_{i<128} d i`;
3. the five bounded checksum digits uniquely encode that integer: `d(128+j) = (cs / 4^j) % 4`.
The conclusion `digits_are_extracted` says the witness's digits equal `digitsOf` of its own words.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.DigitExtraction

open Specie.Machines.BaseDigits

/-- The packing is a base-4 positional sum. -/
theorem pk_eq_bsum (d : Nat → Int) (wb : Nat) :
    ∀ n, Specie.Machines.WotsPacking.pk d wb n = bsum 4 (fun i => d (wb + i)) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Specie.Machines.WotsPacking.pk, bsum, ih]

/-- Reading entry `j` of a sixteen-word list built by mapping over a range. -/
theorem getD_range_map (f : Nat → Int) (j : Nat) (hj : j < 16) :
    ((List.range 16).map f).getD j 0 = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- The protocol's message-digit extraction: `d[j] = (M[j/8] >> 2*(j%8)) & 3`. -/
def msgDigitOf (words : List Int) (j : Nat) : Int :=
  (words.getD (j / 8) 0 / 4 ^ (j % 8)) % 4

/-- The running sum of the first `k` message digits. -/
def msgSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => msgSum f k + f k

theorem msgSum_congr {f g : Nat → Int} : ∀ k, (∀ i, i < k → f i = g i) → msgSum f k = msgSum g k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih => intro h; simp only [msgSum, ih (fun i hi => h i (by omega)), h k (by omega)]

/-- The checksum integer `cs = 128*3 - sum of the 128 message digits`. -/
def csOf (words : List Int) : Int := 384 - msgSum (msgDigitOf words) 128

/-- The protocol's full digit vector: 128 message digits, then 5 base-4 checksum digits. -/
def digitsOf (words : List Int) (i : Nat) : Int :=
  if i < 128 then msgDigitOf words i else (csOf words / 4 ^ (i - 128)) % 4

/-- Below 128 the checksum weight is 1, so `psum` is the plain running sum. -/
theorem psum_eq_msgSum (d : Nat → Int) : ∀ k, k ≤ 128 → Specie.Machines.WotsChecksum.psum d k = msgSum d k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hwt : Specie.Machines.WotsChecksum.wt k = 1 := by
      have hk128 : k < 128 := by omega
      simp only [Specie.Machines.WotsChecksum.wt, Specie.Machines.WotsChecksum.NMSG, hk128, if_true]
    simp only [Specie.Machines.WotsChecksum.psum, msgSum, ih (by omega), hwt, mul_one]

/-- The weighted sum splits into the message part and a base-4 packing of the checksum digits. -/
theorem psum_split (d : Nat → Int) :
    Specie.Machines.WotsChecksum.psum d 133 = Specie.Machines.WotsChecksum.psum d 128 + bsum 4 (fun j => d (128 + j)) 5 := by
  show Specie.Machines.WotsChecksum.psum d 133 = _
  simp only [show (133 : Nat) = 128 + 5 from rfl]
  simp only [Specie.Machines.WotsChecksum.psum, bsum, Specie.Machines.WotsChecksum.wt, Specie.Machines.WotsChecksum.NMSG]
  norm_num
  ring

/-- Under the predicate's conjuncts, the digits equal the protocol's extraction from the words. -/
theorem digits_are_extracted {s : Nat → Int} {words : List Int}
    (hwords : words = (List.range 16).map (fun j => Specie.Machines.WotsPacking.pk s (8 * j) 8))
    (hbound : ∀ i, i < 133 → 0 ≤ s i ∧ s i ≤ 3)
    (hcs : Specie.Machines.WotsChecksum.psum s 133 = 384) :
    ∀ i, i < 133 → s i = digitsOf words i := by
  have hb4 : (2 : Int) ≤ 4 := by norm_num
  have hmsg : ∀ i, i < 128 → s i = msgDigitOf words i := by
    intro i hi
    have hj : i / 8 < 16 := by omega
    have hw : words.getD (i / 8) 0 = Specie.Machines.WotsPacking.pk s (8 * (i / 8)) 8 := by
      rw [hwords]; exact getD_range_map _ _ hj
    have hd : ∀ k, k < 8 → 0 ≤ s (8 * (i / 8) + k) ∧ s (8 * (i / 8) + k) < 4 := by
      intro k hk
      have := hbound (8 * (i / 8) + k) (by omega)
      omega
    have hex : bsum 4 (fun k => s (8 * (i / 8) + k)) 8 / 4 ^ (i % 8) % 4 = s i := by
      have h := bsum_div 4 hb4 (fun k => s (8 * (i / 8) + k)) 8 hd (i % 8) (by omega)
      simpa [show 8 * (i / 8) + i % 8 = i from by omega] using h
    simp only [msgDigitOf, hw, pk_eq_bsum]
    exact hex.symm
  have h1 : msgSum (msgDigitOf words) 128 = msgSum s 128 :=
    msgSum_congr 128 (fun i hi => (hmsg i hi).symm)
  have h2 : Specie.Machines.WotsChecksum.psum s 128 = msgSum s 128 := psum_eq_msgSum s 128 (by omega)
  have hsum : csOf words = 384 - Specie.Machines.WotsChecksum.psum s 128 := by
    simp only [csOf, h1, h2]
  have h3 := psum_split s
  rw [hcs] at h3
  have hcd : bsum 4 (fun j => s (128 + j)) 5 = csOf words := by rw [hsum]; linarith
  intro i hi
  by_cases h128 : i < 128
  · simp only [digitsOf, if_pos h128]; exact hmsg i h128
  · simp only [digitsOf, if_neg h128]
    have hd : ∀ k, k < 5 → 0 ≤ s (128 + k) ∧ s (128 + k) < 4 := by
      intro k hk
      have := hbound (128 + k) (by omega)
      omega
    have hex : bsum 4 (fun j => s (128 + j)) 5 / 4 ^ (i - 128) % 4 = s i := by
      have h := bsum_div 4 hb4 (fun j => s (128 + j)) 5 hd (i - 128) (by omega)
      simpa [show 128 + (i - 128) = i from by omega] using h
    rw [← hcd]
    exact hex.symm

end Specie.Machines.DigitExtraction
