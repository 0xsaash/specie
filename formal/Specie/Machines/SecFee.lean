import Specie.Machines.CV1Height
import Specie.Gen.ExtractedSecDiv
import Specie.Machines.AuthorizationModP
import Specie.Machines.CompositionEmission
import Mathlib.Tactic
import Specie.Machines.SecFeeRate

/-!
Security-fee connection: the SEC limbs on a transaction-end row equal the protocol's
`sec_fee = ⌊r_bps(height) * Σa_in / 10^4⌋`, from extracted gates. The rate is the era one-hot's
weighted sum, and the one-hot is tied to the height public input on every row, so a prover cannot
pick an earlier era's rate for one transaction. The division gates give
`r_bps * IAMT = SEC * 10^4 + R` with `0 ≤ R ≤ 9999`, forcing SEC to be the floor; with only
`R < 2^14` the identity would also admit a one-unit underpayment on every transaction. The module
also proves the emission schedule is `EMISSION_INITIAL >> era` at the block's height.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Specie.Machines.SecFee

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol
open Specie.Trace Specie.Machines.LockAuth Specie.AuthModP Specie.Machines.LiftCore

-- These binders are load-bearing: without them `P` in `ModPremises t segs h E P` resolves to
-- the field prime through a coercion, and every theorem would be about one degenerate instance.
variable {t : Trace} {segs h : Nat} {E : Word → Specie.Machines.MsgLane.Lanes} {P : Word → Word → Word}

/-- The per-halving-epoch security-fee rate table, in basis points. -/
def SEC_FEE_BPS : List Int := [4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19]

/-- The saturating rate in force from epoch 11 on. -/
def SEC_FEE_BPS_MAX : Int := 20

/-- The rate at an epoch index: the table entry, or `SEC_FEE_BPS_MAX` past the table's end. -/
def bpsAt (k : Int) : Int :=
  if k ≤ 6 then 4 else if k = 7 then 12 else if k = 8 then 16 else if k = 9 then 18
  else if k = 10 then 19 else SEC_FEE_BPS_MAX

/-- `bpsAt` agrees with the table at every index it has. -/
theorem bpsAt_eq_table : ∀ k ∈ List.range 11, bpsAt (k : Int) = SEC_FEE_BPS.getD k SEC_FEE_BPS_MAX := by
  decide

/-- Past the table's end the rate is `SEC_FEE_BPS_MAX`. -/
theorem bpsAt_saturated {k : Int} (hk : 11 ≤ k) : bpsAt k = SEC_FEE_BPS_MAX := by
  simp only [bpsAt]; split_ifs <;> omega

/-- The rate in force at a height. -/
def bpsAtHeight (ht : Int) : Int := bpsAt (ht / CV1.HALVING_INTERVAL)

/-- The security fee `⌊r_bps(height) * sum_in / 10^4⌋` on the gross input. -/
def secFeeOf (ht s : Int) : Int := s * bpsAtHeight ht / 10000

/-- Below epoch 7 the rate is the genesis rate, 4 basis points. -/
theorem bpsAtHeight_eq_four {ht : Int} (h0 : 0 ≤ ht) (hlt : ht < 7 * CV1.HALVING_INTERVAL) :
    bpsAtHeight ht = 4 := by
  have hk : ht / CV1.HALVING_INTERVAL ≤ 6 := by simp only [CV1.HALVING_INTERVAL] at hlt ⊢; omega
  rw [bpsAtHeight, bpsAt, if_pos hk]

/-- The security fee at any height below epoch 7. -/
theorem secFeeOf_below_epoch7 {ht s : Int} (h0 : 0 ≤ ht) (hlt : ht < 7 * CV1.HALVING_INTERVAL) :
    secFeeOf ht s = s * 4 / 10000 := by
  rw [secFeeOf, bpsAtHeight_eq_four h0 hlt]

/-- The one-hot's weighted rate is the protocol's rate at the selected era. -/
theorem rate_eq_bpsAt {fin : Nat → Int} (hb : CV1.EraBools fin) (h1 : CV1.eraSum fin = 1) :
    rateOf fin = bpsAt (CV1.eraOf fin) := by
  simp only [CV1.eraSum] at h1
  have b := fun c (ha : 5766 ≤ c) (hc : c ≤ 5793) => Specie.Machines.LiftCore.b01_range (hb c ha hc)
  have e5766 := b 5766 (by omega) (by omega)
  have e5767 := b 5767 (by omega) (by omega)
  have e5768 := b 5768 (by omega) (by omega)
  have e5769 := b 5769 (by omega) (by omega)
  have e5770 := b 5770 (by omega) (by omega)
  have e5771 := b 5771 (by omega) (by omega)
  have e5772 := b 5772 (by omega) (by omega)
  have e5773 := b 5773 (by omega) (by omega)
  have e5774 := b 5774 (by omega) (by omega)
  have e5775 := b 5775 (by omega) (by omega)
  have e5776 := b 5776 (by omega) (by omega)
  have e5777 := b 5777 (by omega) (by omega)
  have e5778 := b 5778 (by omega) (by omega)
  have e5779 := b 5779 (by omega) (by omega)
  have e5780 := b 5780 (by omega) (by omega)
  have e5781 := b 5781 (by omega) (by omega)
  have e5782 := b 5782 (by omega) (by omega)
  have e5783 := b 5783 (by omega) (by omega)
  have e5784 := b 5784 (by omega) (by omega)
  have e5785 := b 5785 (by omega) (by omega)
  have e5786 := b 5786 (by omega) (by omega)
  have e5787 := b 5787 (by omega) (by omega)
  have e5788 := b 5788 (by omega) (by omega)
  have e5789 := b 5789 (by omega) (by omega)
  have e5790 := b 5790 (by omega) (by omega)
  have e5791 := b 5791 (by omega) (by omega)
  have e5792 := b 5792 (by omega) (by omega)
  have e5793 := b 5793 (by omega) (by omega)
  have k0 : fin c_SECBASE = 1 → CV1.eraOf fin = 0 ∧ rateOf fin = 4 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k1 : fin c_SECBASE_1 = 1 → CV1.eraOf fin = 1 ∧ rateOf fin = 4 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k2 : fin c_SECBASE_2 = 1 → CV1.eraOf fin = 2 ∧ rateOf fin = 4 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k3 : fin c_SECBASE_3 = 1 → CV1.eraOf fin = 3 ∧ rateOf fin = 4 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k4 : fin c_SECBASE_4 = 1 → CV1.eraOf fin = 4 ∧ rateOf fin = 4 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k5 : fin c_SECBASE_5 = 1 → CV1.eraOf fin = 5 ∧ rateOf fin = 4 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k6 : fin c_SECBASE_6 = 1 → CV1.eraOf fin = 6 ∧ rateOf fin = 4 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k7 : fin c_SECBASE_7 = 1 → CV1.eraOf fin = 7 ∧ rateOf fin = 12 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k8 : fin c_SECBASE_8 = 1 → CV1.eraOf fin = 8 ∧ rateOf fin = 16 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k9 : fin c_SECBASE_9 = 1 → CV1.eraOf fin = 9 ∧ rateOf fin = 18 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k10 : fin c_SECBASE_10 = 1 → CV1.eraOf fin = 10 ∧ rateOf fin = 19 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k11 : fin c_SECBASE_11 = 1 → CV1.eraOf fin = 11 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k12 : fin c_SECBASE_12 = 1 → CV1.eraOf fin = 12 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k13 : fin c_SECBASE_13 = 1 → CV1.eraOf fin = 13 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k14 : fin c_SECBASE_14 = 1 → CV1.eraOf fin = 14 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k15 : fin c_SECBASE_15 = 1 → CV1.eraOf fin = 15 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k16 : fin c_SECBASE_16 = 1 → CV1.eraOf fin = 16 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k17 : fin c_SECBASE_17 = 1 → CV1.eraOf fin = 17 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k18 : fin c_SECBASE_18 = 1 → CV1.eraOf fin = 18 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k19 : fin c_SECBASE_19 = 1 → CV1.eraOf fin = 19 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k20 : fin c_SECBASE_20 = 1 → CV1.eraOf fin = 20 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k21 : fin c_SECBASE_21 = 1 → CV1.eraOf fin = 21 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k22 : fin c_SECBASE_22 = 1 → CV1.eraOf fin = 22 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k23 : fin c_SECBASE_23 = 1 → CV1.eraOf fin = 23 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k24 : fin c_SECBASE_24 = 1 → CV1.eraOf fin = 24 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k25 : fin c_SECBASE_25 = 1 → CV1.eraOf fin = 25 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k26 : fin c_SECBASE_26 = 1 → CV1.eraOf fin = 26 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have k27 : fin c_SECBASE_27 = 1 → CV1.eraOf fin = 27 ∧ rateOf fin = 20 := by
    intro hj; simp only [CV1.eraOf, rateOf]; omega
  have hex :
      fin c_SECBASE = 1 ∨ fin c_SECBASE_1 = 1 ∨ fin c_SECBASE_2 = 1 ∨ fin c_SECBASE_3 = 1 ∨ fin c_SECBASE_4 = 1 ∨ fin c_SECBASE_5 = 1 ∨ fin c_SECBASE_6 = 1
      ∨ fin c_SECBASE_7 = 1 ∨ fin c_SECBASE_8 = 1 ∨ fin c_SECBASE_9 = 1 ∨ fin c_SECBASE_10 = 1 ∨ fin c_SECBASE_11 = 1 ∨ fin c_SECBASE_12 = 1 ∨ fin c_SECBASE_13 = 1
      ∨ fin c_SECBASE_14 = 1 ∨ fin c_SECBASE_15 = 1 ∨ fin c_SECBASE_16 = 1 ∨ fin c_SECBASE_17 = 1 ∨ fin c_SECBASE_18 = 1 ∨ fin c_SECBASE_19 = 1 ∨ fin c_SECBASE_20 = 1
      ∨ fin c_SECBASE_21 = 1 ∨ fin c_SECBASE_22 = 1 ∨ fin c_SECBASE_23 = 1 ∨ fin c_SECBASE_24 = 1 ∨ fin c_SECBASE_25 = 1 ∨ fin c_SECBASE_26 = 1 ∨ fin c_SECBASE_27 = 1 := by omega
  rcases hex with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨he, hr⟩ := k0 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k1 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k2 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k3 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k4 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k5 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k6 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k7 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k8 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k9 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k10 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k11 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k12 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k13 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k14 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k15 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k16 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k17 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k18 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k19 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k20 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k21 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k22 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k23 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k24 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k25 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k26 h; rw [hr, he]; decide
  · obtain ⟨he, hr⟩ := k27 h; rw [hr, he]; decide



/-- The per-transaction gross input the division is taken over, from its two limbs. -/
def iamtOf (fin : Nat → Int) : Int := fin c_IAMT + 65536 * fin c_IAMT_1

/-- The SEC limbs a transaction-end row carries, recombined. -/
def secOf (fin : Nat → Int) : Int := fin c_SEC_LO + 65536 * fin c_SEC_HI

/-- The 14-bit division remainder. -/
def remROf (fin : Nat → Int) : Int :=
  fin c_SECR * 1 + fin c_SECR_1 * 2 + fin c_SECR_2 * 4 + fin c_SECR_3 * 8 + fin c_SECR_4 * 16 + fin c_SECR_5 * 32 + fin c_SECR_6 * 64
  + fin c_SECR_7 * 128 + fin c_SECR_8 * 256 + fin c_SECR_9 * 512 + fin c_SECR_10 * 1024 + fin c_SECR_11 * 2048 + fin c_SECR_12 * 4096
  + fin c_SECR_13 * 8192

/-- The remainder's complement; `R + d = 9999` is what bounds `R` below 10^4. -/
def remDOf (fin : Nat → Int) : Int :=
  fin c_SECRD * 1 + fin c_SECRD_1 * 2 + fin c_SECRD_2 * 4 + fin c_SECRD_3 * 8 + fin c_SECRD_4 * 16 + fin c_SECRD_5 * 32 + fin c_SECRD_6 * 64
  + fin c_SECRD_7 * 128 + fin c_SECRD_8 * 256 + fin c_SECRD_9 * 512 + fin c_SECRD_10 * 1024 + fin c_SECRD_11 * 2048 + fin c_SECRD_12 * 4096
  + fin c_SECRD_13 * 8192

/-- The signed inter-limb carry, in `[-16384, 16383]`. -/
def carryOf (fin : Nat → Int) : Int :=
  fin c_SECC * 1 + fin c_SECC_1 * 2 + fin c_SECC_2 * 4 + fin c_SECC_3 * 8 + fin c_SECC_4 * 16 + fin c_SECC_5 * 32 + fin c_SECC_6 * 64
  + fin c_SECC_7 * 128 + fin c_SECC_8 * 256 + fin c_SECC_9 * 512 + fin c_SECC_10 * 1024 + fin c_SECC_11 * 2048 + fin c_SECC_12 * 4096
  + fin c_SECC_13 * 8192 + fin c_SECC_14 * 16384
  - 16384

/-- Low slack limb of the terminal height compare. -/
def tsLo (fin : Nat → Int) : Int :=
  fin c_ERATS * 1 + fin c_ERATS_1 * 2 + fin c_ERATS_2 * 4 + fin c_ERATS_3 * 8 + fin c_ERATS_4 * 16 + fin c_ERATS_5 * 32 + fin c_ERATS_6 * 64
  + fin c_ERATS_7 * 128 + fin c_ERATS_8 * 256 + fin c_ERATS_9 * 512 + fin c_ERATS_10 * 1024 + fin c_ERATS_11 * 2048 + fin c_ERATS_12 * 4096
  + fin c_ERATS_13 * 8192 + fin c_ERATS_14 * 16384 + fin c_ERATS_15 * 32768

/-- High slack limb of the terminal height compare. -/
def tsHi (fin : Nat → Int) : Int :=
  fin c_ERATS_16 * 1 + fin c_ERATS_17 * 2 + fin c_ERATS_18 * 4 + fin c_ERATS_19 * 8 + fin c_ERATS_20 * 16 + fin c_ERATS_21 * 32 + fin c_ERATS_22 * 64
  + fin c_ERATS_23 * 128 + fin c_ERATS_24 * 256 + fin c_ERATS_25 * 512 + fin c_ERATS_26 * 1024 + fin c_ERATS_27 * 2048 + fin c_ERATS_28 * 4096
  + fin c_ERATS_29 * 8192 + fin c_ERATS_30 * 16384 + fin c_ERATS_31 * 32768


/-- The era block's boolean columns, 5766..5863, are boolean columns. -/
theorem sec_cols : ∀ c, c ∈ List.range' 5766 98 → c ∈ boolColsList := by decide

/-- The division witness bits, 5898..5940, are boolean columns. -/
theorem div_cols : ∀ c, c ∈ List.range' 5898 43 → c ∈ boolColsList := by decide

/-- Booleanity of the era one-hot. -/
theorem era_bools_of_M (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T) :
    CV1.EraBools (t.main r) := fun c h1 h2 =>
  (bools M).b c (sec_cols c (by simp only [List.mem_range'_1]; omega)) r hr

/-- Non-negativity of the remainder and borrow bits. -/
theorem bits_nonneg_of_M (M : ModPremises t segs h E P) (r : Nat) (hr : r < t.T) :
    CV1.BitsNonneg (t.main r) := fun c h1 h2 =>
  (b01_range ((bools M).b c (sec_cols c (by simp only [List.mem_range'_1]; omega)) r hr)).1


/-- The era one-hot sums to 1 on every row. -/
theorem onehot_sum (M : ModPremises t segs h E P) (hE : SatAll t Composition.emissionGates)
    (r : Nat) (hr : r < t.T) : CV1.eraSum (t.main r) = 1 := by
  have g := (hE.get (g := Specie.Extracted.Emission.ogc0) (by simp [Composition.emissionGates])).row r hr
  simp only [Specie.Extracted.Emission.ogc0] at g
  simp only [CV1.eraSum]
  omega


/-- With the terminal slot selected, the height is at least the terminal era's start. -/
theorem height_ge_terminal (M : ModPremises t segs h E P) (hE : SatAll t Composition.emissionGates)
    (r : Nat) (hr : r < t.T) (hterm : t.main r c_SECBASE_27 = 1) : 5670000 ≤ CV1.rawHeight t := by
  have g32 := (hE.get (g := Specie.Extracted.Emission.ogc32) (by simp [Composition.emissionGates])).row r hr
  have g33 := (hE.get (g := Specie.Extracted.Emission.ogc33) (by simp [Composition.emissionGates])).row r hr
  have g35 := (hE.get (g := Specie.Extracted.Emission.ogc35) (by simp [Composition.emissionGates])).row r hr
  simp only [Specie.Extracted.Emission.ogc32, Specie.Extracted.Emission.ogc33,
             Specie.Extracted.Emission.ogc35, hterm, one_mul] at g32 g33 g35
  have q5830 := b01_range ((bools M).b 5830 (sec_cols 5830 (by decide)) r hr)
  have q5831 := b01_range ((bools M).b 5831 (sec_cols 5831 (by decide)) r hr)
  have q5832 := b01_range ((bools M).b 5832 (sec_cols 5832 (by decide)) r hr)
  have q5833 := b01_range ((bools M).b 5833 (sec_cols 5833 (by decide)) r hr)
  have q5834 := b01_range ((bools M).b 5834 (sec_cols 5834 (by decide)) r hr)
  have q5835 := b01_range ((bools M).b 5835 (sec_cols 5835 (by decide)) r hr)
  have q5836 := b01_range ((bools M).b 5836 (sec_cols 5836 (by decide)) r hr)
  have q5837 := b01_range ((bools M).b 5837 (sec_cols 5837 (by decide)) r hr)
  have q5838 := b01_range ((bools M).b 5838 (sec_cols 5838 (by decide)) r hr)
  have q5839 := b01_range ((bools M).b 5839 (sec_cols 5839 (by decide)) r hr)
  have q5840 := b01_range ((bools M).b 5840 (sec_cols 5840 (by decide)) r hr)
  have q5841 := b01_range ((bools M).b 5841 (sec_cols 5841 (by decide)) r hr)
  have q5842 := b01_range ((bools M).b 5842 (sec_cols 5842 (by decide)) r hr)
  have q5843 := b01_range ((bools M).b 5843 (sec_cols 5843 (by decide)) r hr)
  have q5844 := b01_range ((bools M).b 5844 (sec_cols 5844 (by decide)) r hr)
  have q5845 := b01_range ((bools M).b 5845 (sec_cols 5845 (by decide)) r hr)
  have q5846 := b01_range ((bools M).b 5846 (sec_cols 5846 (by decide)) r hr)
  have q5847 := b01_range ((bools M).b 5847 (sec_cols 5847 (by decide)) r hr)
  have q5848 := b01_range ((bools M).b 5848 (sec_cols 5848 (by decide)) r hr)
  have q5849 := b01_range ((bools M).b 5849 (sec_cols 5849 (by decide)) r hr)
  have q5850 := b01_range ((bools M).b 5850 (sec_cols 5850 (by decide)) r hr)
  have q5851 := b01_range ((bools M).b 5851 (sec_cols 5851 (by decide)) r hr)
  have q5852 := b01_range ((bools M).b 5852 (sec_cols 5852 (by decide)) r hr)
  have q5853 := b01_range ((bools M).b 5853 (sec_cols 5853 (by decide)) r hr)
  have q5854 := b01_range ((bools M).b 5854 (sec_cols 5854 (by decide)) r hr)
  have q5855 := b01_range ((bools M).b 5855 (sec_cols 5855 (by decide)) r hr)
  have q5856 := b01_range ((bools M).b 5856 (sec_cols 5856 (by decide)) r hr)
  have q5857 := b01_range ((bools M).b 5857 (sec_cols 5857 (by decide)) r hr)
  have q5858 := b01_range ((bools M).b 5858 (sec_cols 5858 (by decide)) r hr)
  have q5859 := b01_range ((bools M).b 5859 (sec_cols 5859 (by decide)) r hr)
  have q5860 := b01_range ((bools M).b 5860 (sec_cols 5860 (by decide)) r hr)
  have q5861 := b01_range ((bools M).b 5861 (sec_cols 5861 (by decide)) r hr)
  have q5862 := b01_range ((bools M).b 5862 (sec_cols 5862 (by decide)) r hr)
  have q5863 := b01_range ((bools M).b 5863 (sec_cols 5863 (by decide)) r hr)
  simp only [CV1.rawHeight]
  omega

/-- The rate at a row is the protocol's rate at the block's height. -/
theorem rate_eq_height (M : ModPremises t segs h E P) (hE : SatAll t Composition.emissionGates)
    (r : Nat) (hr : r < t.T) : rateOf (t.main r) = bpsAtHeight (CV1.rawHeight t) := by
  have hb := era_bools_of_M M r hr
  have hn := bits_nonneg_of_M M r hr
  have h1 := onehot_sum M hE r hr
  have hrb := rate_eq_bpsAt hb h1
  rcases hb 5793 (by omega) (by omega) with h0 | h0
  ·
    have g1 := (hE.get (g := Specie.Extracted.Emission.ogc1) (by simp [Composition.emissionGates])).row r hr
    have g2 := (hE.get (g := Specie.Extracted.Emission.ogc2) (by simp [Composition.emissionGates])).row r hr
    simp only [Specie.Extracted.Emission.ogc1, Specie.Extracted.Emission.ogc2, h0,
               sub_zero, one_mul] at g1 g2
    have hrr : CV1.remOf (t.main r) + CV1.borrowOf (t.main r) = 209999 := by
      simp only [CV1.remOf, CV1.borrowOf]; omega
    have hrange := CV1.rem_range hn hrr
    have hera := CV1.era_range hb h1
    have heq : CV1.rawHeight t = CV1.cH (CV1.eraOf (t.main r)) (CV1.remOf (t.main r)) := by
      simp only [CV1.rawHeight, CV1.cH, CV1.HALVING_INTERVAL, CV1.eraOf, CV1.remOf, h0] at *
      omega
    rw [bpsAtHeight, heq, ← CV1.era_of_cH hera hrange]
    exact hrb
  ·
    have hgt := height_ge_terminal M hE r hr h0
    have hk : (11:Int) ≤ CV1.rawHeight t / CV1.HALVING_INTERVAL := by
      simp only [CV1.HALVING_INTERVAL]; omega
    rw [bpsAtHeight, bpsAt_saturated hk, SEC_FEE_BPS_MAX]
    simp only [rateOf]
    simp only [CV1.eraSum] at h1
    have d5766 := b01_range (hb 5766 (by omega) (by omega))
    have d5767 := b01_range (hb 5767 (by omega) (by omega))
    have d5768 := b01_range (hb 5768 (by omega) (by omega))
    have d5769 := b01_range (hb 5769 (by omega) (by omega))
    have d5770 := b01_range (hb 5770 (by omega) (by omega))
    have d5771 := b01_range (hb 5771 (by omega) (by omega))
    have d5772 := b01_range (hb 5772 (by omega) (by omega))
    have d5773 := b01_range (hb 5773 (by omega) (by omega))
    have d5774 := b01_range (hb 5774 (by omega) (by omega))
    have d5775 := b01_range (hb 5775 (by omega) (by omega))
    have d5776 := b01_range (hb 5776 (by omega) (by omega))
    have d5777 := b01_range (hb 5777 (by omega) (by omega))
    have d5778 := b01_range (hb 5778 (by omega) (by omega))
    have d5779 := b01_range (hb 5779 (by omega) (by omega))
    have d5780 := b01_range (hb 5780 (by omega) (by omega))
    have d5781 := b01_range (hb 5781 (by omega) (by omega))
    have d5782 := b01_range (hb 5782 (by omega) (by omega))
    have d5783 := b01_range (hb 5783 (by omega) (by omega))
    have d5784 := b01_range (hb 5784 (by omega) (by omega))
    have d5785 := b01_range (hb 5785 (by omega) (by omega))
    have d5786 := b01_range (hb 5786 (by omega) (by omega))
    have d5787 := b01_range (hb 5787 (by omega) (by omega))
    have d5788 := b01_range (hb 5788 (by omega) (by omega))
    have d5789 := b01_range (hb 5789 (by omega) (by omega))
    have d5790 := b01_range (hb 5790 (by omega) (by omega))
    have d5791 := b01_range (hb 5791 (by omega) (by omega))
    have d5792 := b01_range (hb 5792 (by omega) (by omega))
    have d5793 := b01_range (hb 5793 (by omega) (by omega))
    linarith


/-- The division remainder is below 10^4. -/
theorem rem_bound (M : ModPremises t segs h E P) (hrem : Sat t Specie.Extracted.SecDiv.ogc2)
    (r : Nat) (hr : r < t.T) (hs : t.main r c_STXEW = 1) :
    0 ≤ remROf (t.main r) ∧ remROf (t.main r) ≤ 9999 := by
  have g := hrem.row r hr
  simp only [Specie.Extracted.SecDiv.ogc2, hs, one_mul] at g
  have p5898 := b01_range ((bools M).b 5898 (div_cols 5898 (by decide)) r hr)
  have p5899 := b01_range ((bools M).b 5899 (div_cols 5899 (by decide)) r hr)
  have p5900 := b01_range ((bools M).b 5900 (div_cols 5900 (by decide)) r hr)
  have p5901 := b01_range ((bools M).b 5901 (div_cols 5901 (by decide)) r hr)
  have p5902 := b01_range ((bools M).b 5902 (div_cols 5902 (by decide)) r hr)
  have p5903 := b01_range ((bools M).b 5903 (div_cols 5903 (by decide)) r hr)
  have p5904 := b01_range ((bools M).b 5904 (div_cols 5904 (by decide)) r hr)
  have p5905 := b01_range ((bools M).b 5905 (div_cols 5905 (by decide)) r hr)
  have p5906 := b01_range ((bools M).b 5906 (div_cols 5906 (by decide)) r hr)
  have p5907 := b01_range ((bools M).b 5907 (div_cols 5907 (by decide)) r hr)
  have p5908 := b01_range ((bools M).b 5908 (div_cols 5908 (by decide)) r hr)
  have p5909 := b01_range ((bools M).b 5909 (div_cols 5909 (by decide)) r hr)
  have p5910 := b01_range ((bools M).b 5910 (div_cols 5910 (by decide)) r hr)
  have p5911 := b01_range ((bools M).b 5911 (div_cols 5911 (by decide)) r hr)
  have p5912 := b01_range ((bools M).b 5912 (div_cols 5912 (by decide)) r hr)
  have p5913 := b01_range ((bools M).b 5913 (div_cols 5913 (by decide)) r hr)
  have p5914 := b01_range ((bools M).b 5914 (div_cols 5914 (by decide)) r hr)
  have p5915 := b01_range ((bools M).b 5915 (div_cols 5915 (by decide)) r hr)
  have p5916 := b01_range ((bools M).b 5916 (div_cols 5916 (by decide)) r hr)
  have p5917 := b01_range ((bools M).b 5917 (div_cols 5917 (by decide)) r hr)
  have p5918 := b01_range ((bools M).b 5918 (div_cols 5918 (by decide)) r hr)
  have p5919 := b01_range ((bools M).b 5919 (div_cols 5919 (by decide)) r hr)
  have p5920 := b01_range ((bools M).b 5920 (div_cols 5920 (by decide)) r hr)
  have p5921 := b01_range ((bools M).b 5921 (div_cols 5921 (by decide)) r hr)
  have p5922 := b01_range ((bools M).b 5922 (div_cols 5922 (by decide)) r hr)
  have p5923 := b01_range ((bools M).b 5923 (div_cols 5923 (by decide)) r hr)
  have p5924 := b01_range ((bools M).b 5924 (div_cols 5924 (by decide)) r hr)
  have p5925 := b01_range ((bools M).b 5925 (div_cols 5925 (by decide)) r hr)
  simp only [remROf]
  omega

/-- The division identity over the full gross input; the carry cancels between limbs. -/
theorem division (M : ModPremises t segs h E P)
    (hlo : Sat t Specie.Extracted.Emission.ogc3) (hhi : Sat t Specie.Extracted.Emission.ogc4)
    (r : Nat) (hr : r < t.T) (hs : t.main r c_STXEW = 1) :
    rateOf (t.main r) * iamtOf (t.main r) = secOf (t.main r) * 10000 + remROf (t.main r) := by
  have g0 := hlo.row r hr
  have g1 := hhi.row r hr
  simp only [Specie.Extracted.Emission.ogc3, Specie.Extracted.Emission.ogc4, hs, one_mul] at g0 g1
  simp only [rateOf, iamtOf, secOf, remROf]
  linear_combination g0 + 65536 * g1

/-- The SEC limbs are the floor of rate times gross input over 10^4. -/
theorem sec_is_floor (M : ModPremises t segs h E P)
    (hlo : Sat t Specie.Extracted.Emission.ogc3) (hhi : Sat t Specie.Extracted.Emission.ogc4)
    (hrem : Sat t Specie.Extracted.SecDiv.ogc2)
    (r : Nat) (hr : r < t.T) (hs : t.main r c_STXEW = 1) :
    secOf (t.main r) = rateOf (t.main r) * iamtOf (t.main r) / 10000 := by
  have hd := division M hlo hhi r hr hs
  have hb := rem_bound M hrem r hr hs
  omega

/-- The SEC limbs on a transaction-end row are `sec_fee` at this height on its gross input. -/
theorem sec_eq_secFeeOf (M : ModPremises t segs h E P) (hE : SatAll t Composition.emissionGates)
    (hrem : Sat t Specie.Extracted.SecDiv.ogc2)
    (r : Nat) (hr : r < t.T) (hs : t.main r c_STXEW = 1) :
    secOf (t.main r) = secFeeOf (CV1.rawHeight t) (iamtOf (t.main r)) := by
  have hf := sec_is_floor M (hE.get (g := Specie.Extracted.Emission.ogc3) (by simp [Composition.emissionGates]))
    (hE.get (g := Specie.Extracted.Emission.ogc4) (by simp [Composition.emissionGates])) hrem r hr hs
  have hrt := rate_eq_height M hE r hr
  simp only [secFeeOf, ← hrt]
  rw [hf, mul_comm]


/-- The emission the AIR weights per era slot; eras from 26 on emit nothing. -/
def schedOf (fin : Nat → Int) : Int :=
  fin c_SECBASE * 50000000 + fin c_SECBASE_1 * 25000000 + fin c_SECBASE_2 * 12500000 + fin c_SECBASE_3 * 6250000 + fin c_SECBASE_4 * 3125000
  + fin c_SECBASE_5 * 1562500 + fin c_SECBASE_6 * 781250 + fin c_SECBASE_7 * 390625 + fin c_SECBASE_8 * 195312 + fin c_SECBASE_9 * 97656
  + fin c_SECBASE_10 * 48828 + fin c_SECBASE_11 * 24414 + fin c_SECBASE_12 * 12207 + fin c_SECBASE_13 * 6103 + fin c_SECBASE_14 * 3051 + fin c_SECBASE_15 * 1525
  + fin c_SECBASE_16 * 762 + fin c_SECBASE_17 * 381 + fin c_SECBASE_18 * 190 + fin c_SECBASE_19 * 95 + fin c_SECBASE_20 * 47 + fin c_SECBASE_21 * 23
  + fin c_SECBASE_22 * 11 + fin c_SECBASE_23 * 5 + fin c_SECBASE_24 * 2 + fin c_SECBASE_25 * 1

/-- The weighted schedule is `EMISSION_INITIAL >> era` at the selected era. -/
theorem sched_eq_schedule {fin : Nat → Int} (hb : CV1.EraBools fin) (h1 : CV1.eraSum fin = 1) :
    schedOf fin = 50000000 / 2 ^ (CV1.eraOf fin).toNat := by
  simp only [CV1.eraSum] at h1
  have b := fun c (ha : 5766 ≤ c) (hc : c ≤ 5793) => Specie.Machines.LiftCore.b01_range (hb c ha hc)
  have e5766 := b 5766 (by omega) (by omega)
  have e5767 := b 5767 (by omega) (by omega)
  have e5768 := b 5768 (by omega) (by omega)
  have e5769 := b 5769 (by omega) (by omega)
  have e5770 := b 5770 (by omega) (by omega)
  have e5771 := b 5771 (by omega) (by omega)
  have e5772 := b 5772 (by omega) (by omega)
  have e5773 := b 5773 (by omega) (by omega)
  have e5774 := b 5774 (by omega) (by omega)
  have e5775 := b 5775 (by omega) (by omega)
  have e5776 := b 5776 (by omega) (by omega)
  have e5777 := b 5777 (by omega) (by omega)
  have e5778 := b 5778 (by omega) (by omega)
  have e5779 := b 5779 (by omega) (by omega)
  have e5780 := b 5780 (by omega) (by omega)
  have e5781 := b 5781 (by omega) (by omega)
  have e5782 := b 5782 (by omega) (by omega)
  have e5783 := b 5783 (by omega) (by omega)
  have e5784 := b 5784 (by omega) (by omega)
  have e5785 := b 5785 (by omega) (by omega)
  have e5786 := b 5786 (by omega) (by omega)
  have e5787 := b 5787 (by omega) (by omega)
  have e5788 := b 5788 (by omega) (by omega)
  have e5789 := b 5789 (by omega) (by omega)
  have e5790 := b 5790 (by omega) (by omega)
  have e5791 := b 5791 (by omega) (by omega)
  have e5792 := b 5792 (by omega) (by omega)
  have e5793 := b 5793 (by omega) (by omega)
  have k0 : fin c_SECBASE = 1 → CV1.eraOf fin = 0 ∧ schedOf fin = 50000000 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k1 : fin c_SECBASE_1 = 1 → CV1.eraOf fin = 1 ∧ schedOf fin = 25000000 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k2 : fin c_SECBASE_2 = 1 → CV1.eraOf fin = 2 ∧ schedOf fin = 12500000 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k3 : fin c_SECBASE_3 = 1 → CV1.eraOf fin = 3 ∧ schedOf fin = 6250000 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k4 : fin c_SECBASE_4 = 1 → CV1.eraOf fin = 4 ∧ schedOf fin = 3125000 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k5 : fin c_SECBASE_5 = 1 → CV1.eraOf fin = 5 ∧ schedOf fin = 1562500 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k6 : fin c_SECBASE_6 = 1 → CV1.eraOf fin = 6 ∧ schedOf fin = 781250 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k7 : fin c_SECBASE_7 = 1 → CV1.eraOf fin = 7 ∧ schedOf fin = 390625 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k8 : fin c_SECBASE_8 = 1 → CV1.eraOf fin = 8 ∧ schedOf fin = 195312 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k9 : fin c_SECBASE_9 = 1 → CV1.eraOf fin = 9 ∧ schedOf fin = 97656 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k10 : fin c_SECBASE_10 = 1 → CV1.eraOf fin = 10 ∧ schedOf fin = 48828 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k11 : fin c_SECBASE_11 = 1 → CV1.eraOf fin = 11 ∧ schedOf fin = 24414 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k12 : fin c_SECBASE_12 = 1 → CV1.eraOf fin = 12 ∧ schedOf fin = 12207 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k13 : fin c_SECBASE_13 = 1 → CV1.eraOf fin = 13 ∧ schedOf fin = 6103 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k14 : fin c_SECBASE_14 = 1 → CV1.eraOf fin = 14 ∧ schedOf fin = 3051 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k15 : fin c_SECBASE_15 = 1 → CV1.eraOf fin = 15 ∧ schedOf fin = 1525 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k16 : fin c_SECBASE_16 = 1 → CV1.eraOf fin = 16 ∧ schedOf fin = 762 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k17 : fin c_SECBASE_17 = 1 → CV1.eraOf fin = 17 ∧ schedOf fin = 381 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k18 : fin c_SECBASE_18 = 1 → CV1.eraOf fin = 18 ∧ schedOf fin = 190 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k19 : fin c_SECBASE_19 = 1 → CV1.eraOf fin = 19 ∧ schedOf fin = 95 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k20 : fin c_SECBASE_20 = 1 → CV1.eraOf fin = 20 ∧ schedOf fin = 47 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k21 : fin c_SECBASE_21 = 1 → CV1.eraOf fin = 21 ∧ schedOf fin = 23 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k22 : fin c_SECBASE_22 = 1 → CV1.eraOf fin = 22 ∧ schedOf fin = 11 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k23 : fin c_SECBASE_23 = 1 → CV1.eraOf fin = 23 ∧ schedOf fin = 5 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k24 : fin c_SECBASE_24 = 1 → CV1.eraOf fin = 24 ∧ schedOf fin = 2 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k25 : fin c_SECBASE_25 = 1 → CV1.eraOf fin = 25 ∧ schedOf fin = 1 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k26 : fin c_SECBASE_26 = 1 → CV1.eraOf fin = 26 ∧ schedOf fin = 0 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have k27 : fin c_SECBASE_27 = 1 → CV1.eraOf fin = 27 ∧ schedOf fin = 0 := by
    intro hj; simp only [CV1.eraOf, schedOf]; omega
  have hex :
      fin c_SECBASE = 1 ∨ fin c_SECBASE_1 = 1 ∨ fin c_SECBASE_2 = 1 ∨ fin c_SECBASE_3 = 1 ∨ fin c_SECBASE_4 = 1 ∨ fin c_SECBASE_5 = 1 ∨ fin c_SECBASE_6 = 1
      ∨ fin c_SECBASE_7 = 1 ∨ fin c_SECBASE_8 = 1 ∨ fin c_SECBASE_9 = 1 ∨ fin c_SECBASE_10 = 1 ∨ fin c_SECBASE_11 = 1 ∨ fin c_SECBASE_12 = 1 ∨ fin c_SECBASE_13 = 1
      ∨ fin c_SECBASE_14 = 1 ∨ fin c_SECBASE_15 = 1 ∨ fin c_SECBASE_16 = 1 ∨ fin c_SECBASE_17 = 1 ∨ fin c_SECBASE_18 = 1 ∨ fin c_SECBASE_19 = 1 ∨ fin c_SECBASE_20 = 1
      ∨ fin c_SECBASE_21 = 1 ∨ fin c_SECBASE_22 = 1 ∨ fin c_SECBASE_23 = 1 ∨ fin c_SECBASE_24 = 1 ∨ fin c_SECBASE_25 = 1 ∨ fin c_SECBASE_26 = 1 ∨ fin c_SECBASE_27 = 1 := by omega
  rcases hex with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨he, hs⟩ := k0 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k1 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k2 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k3 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k4 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k5 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k6 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k7 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k8 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k9 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k10 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k11 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k12 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k13 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k14 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k15 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k16 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k17 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k18 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k19 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k20 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k21 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k22 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k23 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k24 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k25 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k26 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]
  · obtain ⟨he, hs⟩ := k27 h; rw [hs, he]; first | decide | norm_num [Int.toNat_ofNat] | simp [Int.toNat_ofNat]

/-- The emission schedule at a row is the protocol's schedule at the block's height. -/
theorem sched_eq_schedule_at_height (M : ModPremises t segs h E P)
    (hE : SatAll t Composition.emissionGates) (r : Nat) (hr : r < t.T) :
    schedOf (t.main r) = 50000000 / 2 ^ (CV1.rawHeight t / CV1.HALVING_INTERVAL).toNat := by
  have hb := era_bools_of_M M r hr
  have hn := bits_nonneg_of_M M r hr
  have h1 := onehot_sum M hE r hr
  have hsc := sched_eq_schedule hb h1
  rcases hb 5793 (by omega) (by omega) with h0 | h0
  ·
    have g1 := (hE.get (g := Specie.Extracted.Emission.ogc1) (by simp [Composition.emissionGates])).row r hr
    have g2 := (hE.get (g := Specie.Extracted.Emission.ogc2) (by simp [Composition.emissionGates])).row r hr
    simp only [Specie.Extracted.Emission.ogc1, Specie.Extracted.Emission.ogc2, h0,
               sub_zero, one_mul] at g1 g2
    have hrr : CV1.remOf (t.main r) + CV1.borrowOf (t.main r) = 209999 := by
      simp only [CV1.remOf, CV1.borrowOf]; omega
    have hrange := CV1.rem_range hn hrr
    have hera := CV1.era_range hb h1
    have heq : CV1.rawHeight t = CV1.cH (CV1.eraOf (t.main r)) (CV1.remOf (t.main r)) := by
      simp only [CV1.rawHeight, CV1.cH, CV1.HALVING_INTERVAL, CV1.eraOf, CV1.remOf, h0] at *
      omega
    rw [heq, ← CV1.era_of_cH hera hrange]
    exact hsc
  ·
    have hgt := height_ge_terminal M hE r hr h0
    have hz : schedOf (t.main r) = 0 := by
      simp only [schedOf]
      simp only [CV1.eraSum] at h1
      have d5766 := b01_range (hb 5766 (by omega) (by omega))
      have d5767 := b01_range (hb 5767 (by omega) (by omega))
      have d5768 := b01_range (hb 5768 (by omega) (by omega))
      have d5769 := b01_range (hb 5769 (by omega) (by omega))
      have d5770 := b01_range (hb 5770 (by omega) (by omega))
      have d5771 := b01_range (hb 5771 (by omega) (by omega))
      have d5772 := b01_range (hb 5772 (by omega) (by omega))
      have d5773 := b01_range (hb 5773 (by omega) (by omega))
      have d5774 := b01_range (hb 5774 (by omega) (by omega))
      have d5775 := b01_range (hb 5775 (by omega) (by omega))
      have d5776 := b01_range (hb 5776 (by omega) (by omega))
      have d5777 := b01_range (hb 5777 (by omega) (by omega))
      have d5778 := b01_range (hb 5778 (by omega) (by omega))
      have d5779 := b01_range (hb 5779 (by omega) (by omega))
      have d5780 := b01_range (hb 5780 (by omega) (by omega))
      have d5781 := b01_range (hb 5781 (by omega) (by omega))
      have d5782 := b01_range (hb 5782 (by omega) (by omega))
      have d5783 := b01_range (hb 5783 (by omega) (by omega))
      have d5784 := b01_range (hb 5784 (by omega) (by omega))
      have d5785 := b01_range (hb 5785 (by omega) (by omega))
      have d5786 := b01_range (hb 5786 (by omega) (by omega))
      have d5787 := b01_range (hb 5787 (by omega) (by omega))
      have d5788 := b01_range (hb 5788 (by omega) (by omega))
      have d5789 := b01_range (hb 5789 (by omega) (by omega))
      have d5790 := b01_range (hb 5790 (by omega) (by omega))
      have d5791 := b01_range (hb 5791 (by omega) (by omega))
      have d5792 := b01_range (hb 5792 (by omega) (by omega))
      have d5793 := b01_range (hb 5793 (by omega) (by omega))
      linarith
    have h27 : (27 : Nat) ≤ (CV1.rawHeight t / CV1.HALVING_INTERVAL).toNat := by
      simp only [CV1.HALVING_INTERVAL]; omega
    have hlt : (50000000 : Int) < 2 ^ (CV1.rawHeight t / CV1.HALVING_INTERVAL).toNat := by
      have hmono : (2:Int) ^ 27 ≤ 2 ^ (CV1.rawHeight t / CV1.HALVING_INTERVAL).toNat := by
        first
          | exact pow_le_pow_right₀ (by norm_num) h27
          | exact pow_le_pow_right (by norm_num) h27
          | exact Int.pow_le_pow_right (by norm_num) h27
          | exact one_le_two_pow_iff.mpr h27
      have : (50000000 : Int) < 2 ^ 27 := by norm_num
      omega
    rw [hz, Int.ediv_eq_zero_of_lt (by norm_num) hlt]

/-- A witness that `realizedFee + secFee ≤ feeMax` is stronger than `realizedFee ≤ feeMax`. -/
theorem ceiling_strengthening_is_strict :
    ∃ rf fm : Int, rf ≤ fm ∧ ¬ (rf + secFeeOf 0 50000 ≤ fm) := by
  refine ⟨10, 20, by norm_num, ?_⟩
  rw [secFeeOf_below_epoch7 (by norm_num) (by norm_num [CV1.HALVING_INTERVAL])]
  norm_num




theorem rate_cases (ht : Int) : Specie.Machines.SecFee.bpsAtHeight ht = 4 ∨ Specie.Machines.SecFee.bpsAtHeight ht = 12 ∨ Specie.Machines.SecFee.bpsAtHeight ht = 16
    ∨ Specie.Machines.SecFee.bpsAtHeight ht = 18 ∨ Specie.Machines.SecFee.bpsAtHeight ht = 19 ∨ Specie.Machines.SecFee.bpsAtHeight ht = 20 := by
  unfold Specie.Machines.SecFee.bpsAtHeight Specie.Machines.SecFee.bpsAt Specie.Machines.SecFee.SEC_FEE_BPS_MAX
  split_ifs <;> simp
end Specie.Machines.SecFee
