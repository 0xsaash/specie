/-
  Specie — arithmetization faithfulness for the MONO weld (`mono_advance24`): the per-chain anchor
  sequence counter STRICTLY ADVANCES with NO wrap (`mono_old + 1 + d = mono_new`, `d ≥ 0` witnessed bits,
  final carry 0). It is the anti-rewind guard for the DEFERRED anchor-advance op (`π_adv`) — a proof that the
  foreign head can only move FORWARD — verified here ahead of its consumer. `Specie.Gen.ExtractedMonoAdvance.lean` is
  AUTO-GENERATED from the AIR eval.

  Layout (read off the gates): pub 0,1 = mono_old limbs; pub 2,3 = mono_new limbs; `l 64..79` / `l 80..95` =
  the two 16-bit limbs of `d` (the advance beyond +1), as bits; `l 96,97` = carries c_0,c_1.
    ogc0 : mono_old_0 + d_0 + 1 + 0   − (mono_new_0 + c_0·2^16) = 0
    ogc1 : mono_old_1 + d_1 + 0 + c_0 − (mono_new_1 + c_1·2^16) = 0
    ogc4 : c_1 = 0                                                (final carry ⇒ no 32-bit wrap)
  Packing `v = v_0 + 2^16 v_1`, the telescoped carry chain + final carry 0 gives `mono_old + 1 + d = mono_new`
  at full width. SCOPE: the `d`-bit booleanity (hence `d ≥ 0`) is pinned by gates OUTSIDE this CARRY-anchored
  region; it enters the strict-advance corollary as `0 ≤ dPacked`.
-/

import Specie.Gen.ExtractedMonoAdvance

set_option linter.unusedVariables false

namespace Specie.Extracted.MonoAdvance

/-- The packed advance `d = d_0 + 2^16·d_1`, each limb reconstructed from its 16 witnessed bits (`l 64..95`),
    exactly as the carry gates ogc0/ogc1 inline it. -/
def dPacked (l : Row) : Int :=
  (l 64 + 2 * l 65 + 4 * l 66 + 8 * l 67 + 16 * l 68 + 32 * l 69 + 64 * l 70 + 128 * l 71
    + 256 * l 72 + 512 * l 73 + 1024 * l 74 + 2048 * l 75 + 4096 * l 76 + 8192 * l 77 + 16384 * l 78 + 32768 * l 79)
  + 65536 * (l 80 + 2 * l 81 + 4 * l 82 + 8 * l 83 + 16 * l 84 + 32 * l 85 + 64 * l 86 + 128 * l 87
    + 256 * l 88 + 512 * l 89 + 1024 * l 90 + 2048 * l 91 + 4096 * l 92 + 8192 * l 93 + 16384 * l 94 + 32768 * l 95)

/-- **NO WRAP (the exact advance).** The carry chain + final carry 0 force `mono_new = mono_old + 1 + d` at
    full 32-bit width — premise-free, no modular reduction. -/
theorem mono_advance_no_wrap
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (g0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0)
    (g1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (g4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0) :
    (pub_ 2 + 65536 * pub_ 3) = (pub_ 0 + 65536 * pub_ 1) + 1 + dPacked l := by
  unfold ogc0 ogc1 ogc4 dPacked at *
  omega

/-- **STRICT ADVANCE (anti-rewind).** With the advance non-negative (`0 ≤ dPacked`, from the `d`-bit
    booleanity pinned outside this region), the counter strictly increases: `mono_old < mono_new`. The anchor
    head can never be rewound to an equal-or-earlier `mono`. -/
theorem mono_strictly_advances
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (hd : 0 ≤ dPacked l)
    (g0 : ogc0 l n lp np pub_ FIRST LAST TRANS = 0)
    (g1 : ogc1 l n lp np pub_ FIRST LAST TRANS = 0)
    (g4 : ogc4 l n lp np pub_ FIRST LAST TRANS = 0) :
    (pub_ 0 + 65536 * pub_ 1) < (pub_ 2 + 65536 * pub_ 3) := by
  have h := mono_advance_no_wrap l n lp np pub_ FIRST LAST TRANS g0 g1 g4
  omega

end Specie.Extracted.MonoAdvance
