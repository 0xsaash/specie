/-!
Machine-checked arithmetization faithfulness for the three semantic welds.

Shows that the field-limbed AIR constraints imply the integer invariant, with no field wrap:
the balance weld (no over-credit, no debit underflow), the monotonic-counter advance, and the
canonical-limb and lexicographic comparisons. This is the arithmetization half of soundness; the
proof system (FRI, Poseidon2, recursion) is an external premise. Each theorem mirrors the Rust AIR
eval it is named for: same limb count, same carry model, same canonical check.
Proofs use only omega and decide. Some hypotheses (carry booleanity, high-limb bounds) are unused
by the proofs but kept so each theorem reads as 'the AIR's constraints imply the invariant'.
-/

set_option linter.unusedVariables false

namespace Specie


/-- The 64-bit reserve value of four little-endian 16-bit limbs. -/
def reserve (x0 x1 x2 x3 : Nat) : Nat := x0 + x1 * 65536 + x2 * 4294967296 + x3 * 281474976710656

/-- The amount of two 16-bit limbs, at most 32 bits. -/
def amountVal (m0 m1 : Nat) : Nat := m0 + m1 * 65536

/-- Limb equations with final carry 0 imply the integer relation X + amount = Y, no wrap. -/
theorem balance_weld_faithful
    (x0 x1 x2 x3 y0 y1 y2 y3 m0 m1 c0 c1 c2 c3 : Nat)
    (hx0 : x0 < 65536) (hx1 : x1 < 65536) (hx2 : x2 < 65536) (hx3 : x3 < 65536)
    (hy0 : y0 < 65536) (hy1 : y1 < 65536) (hy2 : y2 < 65536) (hy3 : y3 < 65536)
    (hm0 : m0 < 65536) (hm1 : m1 < 65536)
    (hc0 : c0 = 0 ∨ c0 = 1) (hc1 : c1 = 0 ∨ c1 = 1)
    (hc2 : c2 = 0 ∨ c2 = 1) (hc3 : c3 = 0 ∨ c3 = 1)
    (e0 : x0 + m0 + 0  = y0 + c0 * 65536)
    (e1 : x1 + m1 + c0 = y1 + c1 * 65536)
    (e2 : x2 + 0  + c1 = y2 + c2 * 65536)
    (e3 : x3 + 0  + c2 = y3 + c3 * 65536)
    (hfin : c3 = 0) :
    reserve x0 x1 x2 x3 + amountVal m0 m1 = reserve y0 y1 y2 y3 := by
  unfold reserve amountVal
  omega

/-- In a debit the old balance is at least the amount, so the reserve cannot go negative. -/
theorem debit_no_underflow
    (bn0 bn1 bn2 bn3 bo0 bo1 bo2 bo3 m0 m1 c0 c1 c2 c3 : Nat)
    (hx0 : bn0 < 65536) (hx1 : bn1 < 65536) (hx2 : bn2 < 65536) (hx3 : bn3 < 65536)
    (hy0 : bo0 < 65536) (hy1 : bo1 < 65536) (hy2 : bo2 < 65536) (hy3 : bo3 < 65536)
    (hm0 : m0 < 65536) (hm1 : m1 < 65536)
    (hc0 : c0 = 0 ∨ c0 = 1) (hc1 : c1 = 0 ∨ c1 = 1)
    (hc2 : c2 = 0 ∨ c2 = 1) (hc3 : c3 = 0 ∨ c3 = 1)
    (e0 : bn0 + m0 + 0  = bo0 + c0 * 65536)
    (e1 : bn1 + m1 + c0 = bo1 + c1 * 65536)
    (e2 : bn2 + 0  + c1 = bo2 + c2 * 65536)
    (e3 : bn3 + 0  + c2 = bo3 + c3 * 65536)
    (hfin : c3 = 0) :
    amountVal m0 m1 ≤ reserve bo0 bo1 bo2 bo3 := by
  have h := balance_weld_faithful bn0 bn1 bn2 bn3 bo0 bo1 bo2 bo3 m0 m1 c0 c1 c2 c3
    hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 hm0 hm1 hc0 hc1 hc2 hc3 e0 e1 e2 e3 hfin
  omega


/-- The counter value of two 16-bit limbs. -/
def mono (o0 o1 : Nat) : Nat := o0 + o1 * 65536

theorem mono_advance_faithful
    (o0 o1 n0 n1 d0 d1 c0 c1 : Nat)
    (ho0 : o0 < 65536) (ho1 : o1 < 65536)
    (hn0 : n0 < 65536) (hn1 : n1 < 65536)
    (hd0 : d0 < 65536) (hd1 : d1 < 65536)
    (hc0 : c0 = 0 ∨ c0 = 1) (hc1 : c1 = 0 ∨ c1 = 1)
    (e0 : o0 + d0 + 1 + 0  = n0 + c0 * 65536)
    (e1 : o1 + d1 + 0 + c0 = n1 + c1 * 65536)
    (hfin : c1 = 0) :
    mono n0 n1 = mono o0 o1 + 1 + mono d0 d1 := by
  unfold mono
  omega

/-- A passing advance step strictly increases the counter without wrapping. -/
theorem mono_strictly_advances
    (o0 o1 n0 n1 d0 d1 c0 c1 : Nat)
    (ho0 : o0 < 65536) (ho1 : o1 < 65536)
    (hn0 : n0 < 65536) (hn1 : n1 < 65536)
    (hd0 : d0 < 65536) (hd1 : d1 < 65536)
    (hc0 : c0 = 0 ∨ c0 = 1) (hc1 : c1 = 0 ∨ c1 = 1)
    (e0 : o0 + d0 + 1 + 0  = n0 + c0 * 65536)
    (e1 : o1 + d1 + 0 + c0 = n1 + c1 * 65536)
    (hfin : c1 = 0) :
    mono o0 o1 < mono n0 n1 ∧ mono n0 n1 < 4294967296 := by
  have h := mono_advance_faithful o0 o1 n0 n1 d0 d1 c0 c1
    ho0 ho1 hn0 hn1 hd0 hd1 hc0 hc1 e0 e1 hfin
  unfold mono at *
  omega


/-- The KoalaBear prime 2^31 - 2^24 + 1. -/
def kbP : Nat := 2130706433

/-- Value of a 31-bit limb from its high 7 bits and low 24 bits. -/
def limbVal (high low : Nat) : Nat := high * 16777216 + low

/-- If high = 127 implies low = 0 and fields are in range, the limb is below p. -/
theorem canonical_lt_p
    (high low : Nat) (hhigh : high ≤ 127) (hlow : low < 16777216)
    (hcanon : high = 127 → low = 0) :
    limbVal high low < kbP := by
  unfold limbVal kbP
  omega

/-- Every representation v with p <= v < 2^31 violates the canonical check. -/
theorem noncanonical_rejected
    (high low : Nat) (hhigh : high ≤ 127) (hlow : low < 16777216)
    (hbad : kbP ≤ limbVal high low) :
    high = 127 ∧ low ≠ 0 := by
  unfold limbVal kbP at *
  omega


/-- Two canonical limbs packed most-significant first in radix 2^31. -/
def pack2 (hi lo : Nat) : Nat := hi * 2147483648 + lo

/-- The two-limb lexicographic less-than agrees with the integer order of the packed values. -/
theorem lex2_faithful
    (ahi alo bhi blo : Nat)
    (hahi : ahi < kbP) (halo : alo < kbP) (hbhi : bhi < kbP) (hblo : blo < kbP) :
    (pack2 ahi alo < pack2 bhi blo) ↔ (ahi < bhi ∨ (ahi = bhi ∧ alo < blo)) := by
  unfold pack2 kbP at *
  omega

end Specie
