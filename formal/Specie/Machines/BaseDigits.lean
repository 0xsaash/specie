import Mathlib.Tactic

/-!
Base-b digit extraction: positional notation determines its digits.
If x = sum of f k * b^k with every f k in [0, b), then f m = (x / b^m) % b. Without this, a
statement that some words are the packing of some digits only says that some digits work; with it,
the digits are the ones the protocol's own extraction produces.
It is used at base 4 (the WOTS message packing and Winternitz checksum digits) and at base 2
(the XMSS authentication path's direction bits and parent indices, walked as i & 1 and i >> 1).
Nothing here is specific to Specie; it keeps the two call sites from drifting apart.
-/

set_option linter.unusedVariables false

namespace Specie.Machines.BaseDigits

/-- Positional sum of the first n digits of f in base b, least-significant digit first. -/
def bsum (b : Int) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => bsum b f n + f n * b ^ n

theorem bsum_div_digits (b : Int) (hb : 2 ≤ b) (n : Int) :
    ∀ k, bsum b (fun j => n / b ^ j % b) k = n % b ^ k := by
  intro k
  induction k with
  | zero => simp [bsum]
  | succ k ih =>
    show bsum b (fun j => n / b ^ j % b) k + n / b ^ k % b * b ^ k = n % b ^ (k + 1)
    rw [ih]
    have hq : (0 : Int) < b ^ k := pow_pos (by linarith) k
    have hb0 : (0 : Int) < b := by linarith
    set q := b ^ k with hqdef
    have h1 : n % q + q * (n / q) = n := Int.emod_add_mul_ediv n q
    have h2 : n / q % b + b * (n / q / b) = n / q := Int.emod_add_mul_ediv (n / q) b
    have hr0 : 0 ≤ n % q := Int.emod_nonneg n (ne_of_gt hq)
    have hr1 : n % q < q := Int.emod_lt_of_pos n hq
    have ha0 : 0 ≤ n / q % b := Int.emod_nonneg _ (ne_of_gt hb0)
    have ha1 : n / q % b < b := Int.emod_lt_of_pos _ hb0
    have hs1 : n % q + q * (n / q % b) < q * b := by nlinarith
    have hs0 : 0 ≤ n % q + q * (n / q % b) := by nlinarith
    have hn' : n = (n % q + q * (n / q % b)) + (q * b) * (n / q / b) := by
      calc n = n % q + q * (n / q) := h1.symm
        _ = n % q + q * (n / q % b + b * (n / q / b)) := by rw [h2]
        _ = _ := by ring
    have : n % (q * b) = n % q + q * (n / q % b) := by
      conv_lhs => rw [hn']
      rw [Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt hs0 hs1
    rw [pow_succ, this]; ring

/-- A positional sum of n bounded digits lies in [0, b^n). -/
theorem bsum_bounds (b : Int) (hb : 2 ≤ b) (f : Nat → Int) :
    ∀ n, (∀ i, i < n → 0 ≤ f i ∧ f i < b) → 0 ≤ bsum b f n ∧ bsum b f n < b ^ n := by
  intro n
  induction n with
  | zero => intro _; simp [bsum]
  | succ n ih =>
    intro hf
    obtain ⟨h0, h1⟩ := ih (fun i hi => hf i (by omega))
    have hfn := hf n (by omega)
    have hbp : (0 : Int) < b ^ n := pow_pos (by linarith) n
    constructor
    · simp only [bsum]; nlinarith [hfn.1]
    · simp only [bsum, pow_succ]; nlinarith [hfn.2]

/-- Base-b extraction: every digit f m equals (x / b^m) % b. -/
theorem bsum_div (b : Int) (hb : 2 ≤ b) (f : Nat → Int) :
    ∀ n, (∀ i, i < n → 0 ≤ f i ∧ f i < b) → ∀ m, m < n → bsum b f n / b ^ m % b = f m := by
  have hb0 : (0 : Int) < b := by linarith
  intro n
  induction n with
  | zero => intro _ m hm; omega
  | succ n ih =>
    intro hf m hm
    have hbm : (b : Int) ^ m ≠ 0 := ne_of_gt (pow_pos hb0 m)
    rcases Nat.lt_or_ge m n with hlt | hge
    ·
      have hsplit : (b : Int) ^ n = (b ^ (n - m)) * b ^ m := by
        rw [← pow_add]; congr 1; omega
      have hq : bsum b f (n + 1) / b ^ m = bsum b f n / b ^ m + f n * b ^ (n - m) := by
        simp only [bsum, hsplit, ← mul_assoc]
        exact Int.add_mul_ediv_right _ _ hbm
      have hdvd : (b : Int) ∣ b ^ (n - m) := by
        have hk : n - m = 1 + (n - m - 1) := by omega
        rw [hk, pow_add, pow_one]
        exact dvd_mul_right b (b ^ (n - m - 1))
      obtain ⟨c, hc⟩ := hdvd
      rw [hq, hc, show f n * (b * c) = c * f n * b from by ring, Int.add_mul_emod_self_right]
      exact ih (fun i hi => hf i (by omega)) m hlt
    ·
      have hmn : m = n := by omega
      subst hmn
      have hbd := bsum_bounds b hb f m (fun i hi => hf i (by omega))
      have hlow : bsum b f m / b ^ m = 0 := Int.ediv_eq_zero_of_lt hbd.1 hbd.2
      have hq : bsum b f (m + 1) / b ^ m = f m := by
        simp only [bsum]
        rw [Int.add_mul_ediv_right _ _ hbm, hlow, zero_add]
      rw [hq]
      exact Int.emod_eq_of_lt (hf m (by omega)).1 (hf m (by omega)).2

/-- The low digit splits off: the shift view of a positional sum (i & 1, i >> 1). -/
theorem bsum_succ_low (b : Int) (f : Nat → Int) :
    ∀ n, bsum b f (n + 1) = f 0 + b * bsum b (fun j => f (j + 1)) n := by
  intro n
  induction n with
  | zero => simp [bsum]
  | succ n ih =>
    show bsum b f (n + 1) + f (n + 1) * b ^ (n + 1) = _
    rw [ih]
    show _ = f 0 + b * (bsum b (fun j => f (j + 1)) n + f (n + 1) * b ^ n)
    ring

/-- A positional sum splits at any k into its low k digits plus b^k times the rest. -/
theorem bsum_split (b : Int) (f : Nat → Int) :
    ∀ n k, k ≤ n → bsum b f n = bsum b f k + bsum b (fun j => f (k + j)) (n - k) * b ^ k := by
  intro n
  induction n with
  | zero => intro k hk; have hk0 := Nat.le_zero.mp hk; subst hk0; simp [bsum]
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge n k with hlt | hge
    · have : k = n + 1 := by omega
      subst this
      simp only [Nat.sub_self, bsum]
      ring
    · have hn : n + 1 - k = (n - k) + 1 := by omega
      have hpow : (b : Int) ^ k * b ^ (n - k) = b ^ n := by
        rw [← pow_add]; congr 1; omega
      show bsum b f n + f n * b ^ n = _
      rw [ih k hge, hn]
      show _ = bsum b f k + (bsum b (fun j => f (k + j)) (n - k) + f (k + (n - k)) * b ^ (n - k)) * b ^ k
      rw [show k + (n - k) = n from by omega]
      calc bsum b f k + bsum b (fun j => f (k + j)) (n - k) * b ^ k + f n * b ^ n
          = bsum b f k + bsum b (fun j => f (k + j)) (n - k) * b ^ k
              + f n * (b ^ k * b ^ (n - k)) := by rw [hpow]
        _ = bsum b f k + (bsum b (fun j => f (k + j)) (n - k) + f n * b ^ (n - k)) * b ^ k := by ring

/-- Dropping the low k digits of a positional sum is integer division by b^k. -/
theorem bsum_shift_div (b : Int) (hb : 2 ≤ b) (f : Nat → Int) (n : Nat)
    (hf : ∀ i, i < n → 0 ≤ f i ∧ f i < b) :
    ∀ k, k ≤ n → bsum b f n / b ^ k = bsum b (fun j => f (k + j)) (n - k) := by
  have hb0 : (0 : Int) < b := by linarith
  intro k hk
  have hsp := bsum_split b f n k hk
  have hlow := bsum_bounds b hb f k (fun i hi => hf i (by omega))
  rw [hsp, Int.add_mul_ediv_right _ _ (ne_of_gt (pow_pos hb0 k)),
      Int.ediv_eq_zero_of_lt hlow.1 hlow.2, zero_add]

/-- Two bounded digit sequences with the same positional sum agree digit by digit. -/
theorem bsum_inj (b : Int) (hb : 2 ≤ b) (f g : Nat → Int) (n : Nat)
    (hf : ∀ i, i < n → 0 ≤ f i ∧ f i < b) (hg : ∀ i, i < n → 0 ≤ g i ∧ g i < b)
    (h : bsum b f n = bsum b g n) : ∀ m, m < n → f m = g m := by
  intro m hm
  rw [← bsum_div b hb f n hf m hm, ← bsum_div b hb g n hg m hm, h]

end Specie.Machines.BaseDigits
