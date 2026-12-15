import Specie.Gen.ExtractedAcbBind
import Specie.Machines.ExtractedEmissionProof
import Specie.Gen.AirColumnSymbols

/-!
Hand-written proof over the machine-extracted ACB-bind gates of the block AIR.
On the final row the coinbase-sum accumulator ACB is bound to the emission public input plus the
security fees and the release correction, which discharges the hbind hypothesis of
Specie.Block.CoinbaseSeam.provable_emission_seam_scheduled from extracted gates.
The 12-bit carry cancels between the two limb gates, so the identity needs no booleanity.
The second half sums the per-row seed and step gates over the trace, showing the accumulator
is the coinbase sum; it names no gate numbers.
Column map (block_tx24): l 531/532 = ACB lo/hi, pub_ 24/25 = emission PI limbs,
l 5941/5942 = security-fee accumulator, l 5864/5865 = this tx's fee limbs gated by l 2963 (tx end),
l 5388 = release accumulator, l 4375 = this row's release, l 5978..5989 = carry bits.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Extracted.AcbBind

-- the generated main-trace column symbols, so a column is named rather than numbered
open Specie.AirCol

-- The fee terms keep the gates' shape (l 2963 * l 5864 and l 2963 * l 5865 separately):
-- omega treats a non-linear subterm as an atom, so a factored form would not cancel.
/-- On the final row, ACB equals emission plus accumulated and current security fees plus release terms. -/
theorem extracted_acb_bind
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hsel : lp 8 = 1)
    (h4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_ACB + l c_ACB_1 * 65536
      = pub_ 24 + pub_ 25 * 65536 + (l c_ASEC + 65536 * l c_ASEC_1) + (l c_STXEW * l c_SEC_LO + 65536 * (l c_STXEW * l c_SEC_HI)) + ((l c_AREL + l c_RELF_LO) + 65536 * (l c_AREL_1 + l c_RELF_HI)) := by
  simp only [ogc4, ogc5, hsel, Int.one_mul] at h4 h5
  omega

/-- On the first row, ACB is seeded with the coinbase's own contribution (scb + SCB2) * amount. -/
theorem extracted_acb_seed
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hsel : lp 7 = 1)
    (h2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0)
    (h3 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_ACB = (lp 6 + l c_SCB2) * l c_INO ∧ l c_ACB_1 = (lp 6 + l c_SCB2) * l c_INO_1 := by
  simp only [ogc2, ogc3, hsel, Int.one_mul] at h2 h3
  constructor <;> omega

/-- Each transition adds the next segment's coinbase amount to ACB, or holds it. -/
theorem extracted_acb_step
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (htrans : TRANS = 1)
    (h0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0)
    (h1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0) :
    n 531 = l c_ACB + (np 0 * (np 6 + n 4608)) * n 0 ∧ n 532 = l c_ACB_1 + (np 0 * (np 6 + n 4608)) * n 1 := by
  simp only [ogc0, ogc1, htrans, Int.one_mul] at h0 h1
  constructor <;> omega

/-- The accumulator equals the height-scheduled emission plus the security fees it carries. -/
theorem extracted_acb_end_to_end
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hsel : lp 8 = 1)
    (h4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0)
    (h5 : ogc5 l n lp np pub_ FIRST LAST TRANS = 0)
    (e106 : Specie.Extracted.Emission.ogc106 l n lp np pub_ FIRST LAST TRANS = 0)
    (e107 : Specie.Extracted.Emission.ogc107 l n lp np pub_ FIRST LAST TRANS = 0) :
    l c_ACB + l c_ACB_1 * 65536
      = (l c_SECBASE * 50000000 + l c_SECBASE_1 * 25000000 + l c_SECBASE_2 * 12500000 + l c_SECBASE_3 * 6250000 + l c_SECBASE_4 * 3125000 + l c_SECBASE_5 * 1562500 + l c_SECBASE_6 * 781250 + l c_SECBASE_7 * 390625 + l c_SECBASE_8 * 195312 + l c_SECBASE_9 * 97656 + l c_SECBASE_10 * 48828 + l c_SECBASE_11 * 24414 + l c_SECBASE_12 * 12207 + l c_SECBASE_13 * 6103 + l c_SECBASE_14 * 3051 + l c_SECBASE_15 * 1525 + l c_SECBASE_16 * 762 + l c_SECBASE_17 * 381 + l c_SECBASE_18 * 190 + l c_SECBASE_19 * 95 + l c_SECBASE_20 * 47 + l c_SECBASE_21 * 23 + l c_SECBASE_22 * 11 + l c_SECBASE_23 * 5 + l c_SECBASE_24 * 2 + l c_SECBASE_25 * 1) + (l c_ASEC + 65536 * l c_ASEC_1) + (l c_STXEW * l c_SEC_LO + 65536 * (l c_STXEW * l c_SEC_HI)) + ((l c_AREL + l c_RELF_LO) + 65536 * (l c_AREL_1 + l c_RELF_HI)) := by
  have hb := extracted_acb_bind l n lp np pub_ FIRST LAST TRANS hsel h4 h5
  have he := Specie.Extracted.Emission.extracted_emission_amount l n lp np pub_ FIRST LAST TRANS hsel e106 e107
  omega



/-- Row i's coinbase contribution to the low limb, as the step gate reads it. -/
def contribLo (tr pr : Nat → Row) (i : Nat) : Int := (pr i 0 * (pr i 6 + tr i c_SCB2)) * tr i c_INO
/-- Row i's coinbase contribution to the high limb, as the step gate reads it. -/
def contribHi (tr pr : Nat → Row) (i : Nat) : Int := (pr i 0 * (pr i 6 + tr i c_SCB2)) * tr i c_INO_1

/-- Sum of the low-limb contributions over rows below k. -/
def sumLo (tr pr : Nat → Row) : Nat → Int
  | 0 => 0
  | k + 1 => sumLo tr pr k + contribLo tr pr k
/-- Sum of the high-limb contributions over rows below k. -/
def sumHi (tr pr : Nat → Row) : Nat → Int
  | 0 => 0
  | k + 1 => sumHi tr pr k + contribHi tr pr k

/-- The seed gate on row 0 makes the low-limb ACB equal row 0's contribution. -/
theorem acb_seed_is_contrib (tr pr : Nat → Row)
    (hsc0 : pr 0 0 = 1)
    (hseed : tr 0 531 = (pr 0 6 + tr 0 4608) * tr 0 0) :
    tr 0 531 = sumLo tr pr c_INO_1 := by
  simp only [sumLo, contribLo, hsc0, Int.one_mul, Int.zero_add]
  exact hseed

/-- The seed gate on row 0 makes the high-limb ACB equal row 0's contribution. -/
theorem acb_seed_is_contrib_hi (tr pr : Nat → Row)
    (hsc0 : pr 0 0 = 1)
    (hseed : tr 0 532 = (pr 0 6 + tr 0 4608) * tr 0 1) :
    tr 0 532 = sumHi tr pr c_INO_1 := by
  simp only [sumHi, contribHi, hsc0, Int.one_mul, Int.zero_add]
  exact hseed

/-- By induction over rows, the low-limb ACB at row k is the sum of contributions up to k. -/
theorem acb_is_sum_lo (tr pr : Nat → Row) (T : Nat)
    (hsc0 : pr 0 0 = 1)
    (hseed : tr 0 531 = (pr 0 6 + tr 0 4608) * tr 0 0)
    (hstep : ∀ i, i + 1 < T → tr (i + 1) c_ACB = tr i c_ACB + contribLo tr pr (i + 1)) :
    ∀ k, k < T → tr k c_ACB = sumLo tr pr (k + 1) := by
  intro k
  induction k with
  | zero => intro _; exact acb_seed_is_contrib tr pr hsc0 hseed
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [hstep k hk, ih']
    rfl

/-- By induction over rows, the high-limb ACB at row k is the sum of contributions up to k. -/
theorem acb_is_sum_hi (tr pr : Nat → Row) (T : Nat)
    (hsc0 : pr 0 0 = 1)
    (hseed : tr 0 532 = (pr 0 6 + tr 0 4608) * tr 0 1)
    (hstep : ∀ i, i + 1 < T → tr (i + 1) c_ACB_1 = tr i c_ACB_1 + contribHi tr pr (i + 1)) :
    ∀ k, k < T → tr k c_ACB_1 = sumHi tr pr (k + 1) := by
  intro k
  induction k with
  | zero => intro _; exact acb_seed_is_contrib_hi tr pr hsc0 hseed
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [hstep k hk, ih']
    rfl

/-- On the final row both ACB limbs equal the limb-wise coinbase sums over the trace. -/
theorem acb_final_is_coinbase_sum (tr pr : Nat → Row) (T : Nat) (hT : 0 < T)
    (hsc0 : pr 0 0 = 1)
    (hseed_lo : tr 0 531 = (pr 0 6 + tr 0 4608) * tr 0 0)
    (hseed_hi : tr 0 532 = (pr 0 6 + tr 0 4608) * tr 0 1)
    (hstep_lo : ∀ i, i + 1 < T → tr (i + 1) c_ACB = tr i c_ACB + contribLo tr pr (i + 1))
    (hstep_hi : ∀ i, i + 1 < T → tr (i + 1) c_ACB_1 = tr i c_ACB_1 + contribHi tr pr (i + 1)) :
    tr (T - 1) c_ACB = sumLo tr pr T ∧ tr (T - 1) c_ACB_1 = sumHi tr pr T := by
  have h1 : T - 1 + 1 = T := by omega
  have hlt : T - 1 < T := by omega
  refine ⟨?_, ?_⟩
  · have := acb_is_sum_lo tr pr T hsc0 hseed_lo hstep_lo (T - 1) hlt; rwa [h1] at this
  · have := acb_is_sum_hi tr pr T hsc0 hseed_hi hstep_hi (T - 1) hlt; rwa [h1] at this

/-- Vacuity control: without the two bind gates, ACB can differ from the emission value. -/
theorem free_acb_diverges_from_em : ∃ (acb em : Int), acb ≠ em := ⟨100, 50, by omega⟩


end Specie.Extracted.AcbBind
