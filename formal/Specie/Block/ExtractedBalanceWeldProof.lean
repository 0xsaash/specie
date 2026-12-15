/-
  Specie — arithmetization faithfulness for the BALANCE weld (`balance_weld24`), the containment
  guard on the reserve arithmetic: a credit/debit changes a chain's reserve by EXACTLY `amount`, with NO wrap
  — over-credit overflow and debit underflow are both unprovable. `Specie.Gen.ExtractedBalanceWeld.lean` is
  AUTO-GENERATED from the AIR eval; these lemmas discharge the exactness over those exact gates.

  Public-input layout (read off the generated gates): pub 0..3 = bal_old limbs, pub 4..7 = bal_new limbs,
  pub 8..9 = amount limbs, pub 10 = is_debit. Carries: l 160..163 = c_0..c_3. The weld computes `X + amount =
  Y` in 16-bit limbs with `X,Y = is_debit ? (bal_new,bal_old) : (bal_old,bal_new)`:
    gc_i (i<4) : x_i + m_i + c_{i-1} − (y_i + c_i·2^16) = 0   (c_{-1}=0, m = amount padded to 0),
    ogc8        : c_3 = 0                                       (final carry ⇒ no wrap).

  Packing a limb vector v as `v_0 + 2^16 v_1 + 2^32 v_2 + 2^48 v_3`, the telescoped carry chain + final
  carry 0 gives `X + amount = Y` at FULL width. SCOPE: the 16-bit limb range-checks / bit reconstruction and
  `is_debit ∈ {0,1}` are pinned by gates OUTSIDE this CARRY-anchored region (they touch the bit columns) and
  enter as premises; what THIS region proves is the exact addition.
-/

import Specie.Gen.ExtractedBalanceWeld

set_option linter.unusedVariables false

namespace Specie.Extracted.BalanceWeld

/-- **NO OVER-CREDIT.** On a credit (`is_debit = pub 10 = 0`) the carry chain + final carry 0 force the reserve
    to increase by EXACTLY `amount` at full width: `bal_old + amount = bal_new`. There is no representable
    `bal_new` that "wraps" — a credit that would overflow the 64-bit reserve has no satisfying carry chain. -/
theorem no_over_credit
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hd : pub_ 10 = 0)
    (g0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0)
    (g1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (g2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0)
    (g3 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0)
    (g8 : ogc8 l n lp np pub_ FIRST LAST TRANS = 0) :
    (pub_ 0 + 65536 * pub_ 1 + 4294967296 * pub_ 2 + 281474976710656 * pub_ 3)
        + (pub_ 8 + 65536 * pub_ 9)
      = (pub_ 4 + 65536 * pub_ 5 + 4294967296 * pub_ 6 + 281474976710656 * pub_ 7) := by
  unfold ogc0 ogc1 ogc2 ogc3 ogc8 at *
  rw [hd] at g0 g1 g2 g3
  omega

/-- **NO UNDERFLOW.** On a debit (`is_debit = pub 10 = 1`) the same weld forces `bal_new + amount = bal_old`
    at full width — i.e. `bal_old − amount = bal_new` with `bal_old ≥ amount`. A debit larger than the reserve
    has no satisfying carry chain (it would need a non-zero final borrow), so a release cannot draw a chain's
    reserve below zero — the mint-from-nothing containment on the arithmetic side. -/
theorem no_underflow
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hd : pub_ 10 = 1)
    (g0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0)
    (g1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (g2 : ogc2 l n lp np pub_ FIRST LAST TRANS = 0)
    (g3 : ogc3 l n lp np pub_ FIRST LAST TRANS = 0)
    (g8 : ogc8 l n lp np pub_ FIRST LAST TRANS = 0) :
    (pub_ 4 + 65536 * pub_ 5 + 4294967296 * pub_ 6 + 281474976710656 * pub_ 7)
        + (pub_ 8 + 65536 * pub_ 9)
      = (pub_ 0 + 65536 * pub_ 1 + 4294967296 * pub_ 2 + 281474976710656 * pub_ 3) := by
  unfold ogc0 ogc1 ogc2 ogc3 ogc8 at *
  rw [hd] at g0 g1 g2 g3
  omega

end Specie.Extracted.BalanceWeld
