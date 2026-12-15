import Specie.Machines.PowSpec
import Mathlib.Tactic

/-!
Integer model of the normative difficulty calculation (def:asert) and the compact nBits
encoding (def:nbits). Step 1 divides truncating toward zero; step 2 uses a floored arithmetic shift.
The model has no overflow probe: `Nat` is unbounded, so the final clamp to the maximum target gives
the value the node's 512-bit multiply with an overflow probe produces. This is a modelling argument,
not a proof about the node's C++.
Also contains kernel-checked exported difficulty vectors, general encode lemmas (the mantissa is
below 2^24, the sign bit is always clear, decode of an encode never exceeds the target), and an
adapter pinning the height convention (candidate height = parent height + 1).
Nothing here is wired into the endpoint yet.
-/

set_option autoImplicit false

namespace Specie.Block.AsertSpec


/-- Exponent numerator in seconds: (t - tAnchor) - I*(h - 1 - hAnchor), zero when on schedule. -/
def exponentNum (I t tAnchor h hAnchor : Int) : Int := (t - tAnchor) - I * (h - 1 - hAnchor)

/-- Step 1: numerator * 2^16 divided by the half-life, truncating toward zero. -/
def exponent (lam I t tAnchor h hAnchor : Int) : Int :=
  Int.tdiv (exponentNum I t tAnchor h hAnchor * 65536) lam


/-- Step 2: integer part of the exponent, an arithmetic (floored) right shift by 16. -/
def shiftsOf (e : Int) : Int := e / 65536

/-- Step 2: fractional part of the exponent, in [0, 2^16). -/
def fracOf (e : Int) : Int := e % 65536

/-- The fractional part equals e - 2^16 * shifts. -/
theorem fracOf_eq (e : Int) : fracOf e = e - 65536 * shiftsOf e := by
  unfold fracOf shiftsOf; omega

/-- The exponent recomposes from its integer and fractional parts. -/
theorem exponent_recompose (e : Int) : e = 65536 * shiftsOf e + fracOf e := by
  unfold fracOf shiftsOf; omega

theorem fracOf_nonneg (e : Int) : 0 ≤ fracOf e := by unfold fracOf; omega

theorem fracOf_lt (e : Int) : fracOf e < 65536 := by unfold fracOf; omega


/-- Step 3: cubic approximation of 2^16 * 2^(f/2^16) for the fractional exponent f. -/
def cubicFactor (f : Int) : Int :=
  65536 + (195766423245049 * f + 971821376 * f ^ 2 + 5127 * f ^ 3 + 140737488355328) / 281474976710656

/-- The cubic factor is at least 2^16. -/
theorem cubicFactor_lower {f : Int} (h0 : 0 ≤ f) : 65536 ≤ cubicFactor f := by
  unfold cubicFactor
  have h2 : (0 : Int) ≤ f ^ 2 := sq_nonneg f
  have h3 : (0 : Int) ≤ f ^ 3 := by nlinarith
  set N := 195766423245049 * f + 971821376 * f ^ 2 + 5127 * f ^ 3 + 140737488355328 with hN
  have hn : (0 : Int) ≤ N := by rw [hN]; nlinarith
  omega

/-- The cubic factor is below 2^17 for every fractional exponent in range. -/
theorem cubicFactor_upper {f : Int} (h0 : 0 ≤ f) (h1 : f < 65536) : cubicFactor f < 131072 := by
  unfold cubicFactor
  have hf : f ≤ 65535 := by omega
  have h2 : f ^ 2 ≤ 65535 ^ 2 := by nlinarith
  have h3 : f ^ 3 ≤ 65535 ^ 3 := by nlinarith
  set N := 195766423245049 * f + 971821376 * f ^ 2 + 5127 * f ^ 3 + 140737488355328 with hN
  have hb : N < 18446744073709551616 := by rw [hN]; linarith
  omega


/-- Step 4 shift: right by -s when s <= 0, left by s otherwise, exact on unbounded Nat. -/
def shiftApply (prod : Nat) (s : Int) : Nat :=
  if s ≤ 0 then prod / 2 ^ (-s).toNat else prod * 2 ^ s.toNat

/-- Steps 4-5 clamp to the maximum target, before the zero floor. -/
def asertTargetClamped (lam I tAnchor hAnchor : Int) (anchorTarget maxTarget : Nat) (h t : Int) : Nat :=
  min (shiftApply (anchorTarget * (cubicFactor (fracOf (exponent lam I t tAnchor h hAnchor))).toNat)
        (shiftsOf (exponent lam I t tAnchor h hAnchor) - 16)) maxTarget

/-- The prescribed target at height h for parent time t (steps 1-5), floored at 1. -/
def asertTarget (lam I tAnchor hAnchor : Int) (anchorTarget maxTarget : Nat) (h t : Int) : Nat :=
  if asertTargetClamped lam I tAnchor hAnchor anchorTarget maxTarget h t = 0 then 1
  else asertTargetClamped lam I tAnchor hAnchor anchorTarget maxTarget h t

/-- The target never exceeds the configured ceiling when the ceiling is positive. -/
theorem asertTarget_le_max {lam I tAnchor hAnchor : Int} {anchorTarget maxTarget : Nat}
    (hmax : 1 ≤ maxTarget) (h t : Int) :
    asertTarget lam I tAnchor hAnchor anchorTarget maxTarget h t ≤ maxTarget := by
  unfold asertTarget asertTargetClamped
  split
  · exact hmax
  · exact min_le_right _ _

/-- The target is never zero, since a zero target is unsatisfiable. -/
theorem asertTarget_pos {lam I tAnchor hAnchor : Int} {anchorTarget maxTarget : Nat} (h t : Int) :
    0 < asertTarget lam I tAnchor hAnchor anchorTarget maxTarget h t := by
  unfold asertTarget
  split
  · exact Nat.one_pos
  · omega

-- spec: def:nbits

/-- Fuel-bounded byte length: ceil(bitlen t / 8) so kernel evaluation works. -/
def byteLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | (k + 1), t => if t = 0 then 0 else byteLenAux k (t / 256) + 1

def byteLen (t : Nat) : Nat := byteLenAux 33 t

/-- The recursion never exceeds its fuel. -/
theorem byteLenAux_le (k t : Nat) : byteLenAux k t ≤ k := by
  induction k generalizing t with
  | zero => simp [byteLenAux]
  | succ k ih =>
    simp only [byteLenAux]
    split
    · omega
    · have := ih (t / 256); omega

/-- Within the fuelled domain, t fits in byteLenAux k t bytes. -/
theorem byteLenAux_lt (k t : Nat) (h : t < 256 ^ k) : t < 256 ^ byteLenAux k t := by
  induction k generalizing t with
  | zero => simpa [byteLenAux] using h
  | succ k ih =>
    simp only [byteLenAux]
    split
    · next hz => simp [hz]
    · next hz =>
      have he : (256 : Nat) ^ (k + 1) = 256 * 256 ^ k := by ring
      have hq : t / 256 < 256 ^ k := by omega
      have hlt := ih (t / 256) hq
      have hp : (256 : Nat) ^ (byteLenAux k (t / 256) + 1)
          = 256 * 256 ^ byteLenAux k (t / 256) := by ring
      omega

theorem byteLenAux_succ (k t : Nat) (hz : t ≠ 0) :
    byteLenAux (k + 1) t = byteLenAux k (t / 256) + 1 := by
  simp [byteLenAux, hz]

/-- Extra fuel does not change the result inside the fuelled domain. -/
theorem byteLenAux_stable (k t : Nat) (h : t < 256 ^ k) : byteLenAux (k + 1) t = byteLenAux k t := by
  induction k generalizing t with
  | zero =>
    have ht : t = 0 := by simpa using h
    simp [byteLenAux, ht]
  | succ k ih =>
    by_cases hz : t = 0
    · simp [byteLenAux, hz]
    · have he : (256 : Nat) ^ (k + 1) = 256 * 256 ^ k := by ring
      have hq : t / 256 < 256 ^ k := by omega
      rw [byteLenAux_succ (k + 1) t hz, byteLenAux_succ k t hz, ih (t / 256) hq]

/-- byteLenAux_lt at the fuel of 33 used by this module. -/
theorem byteLen_lt {t : Nat} (h : t < 256 ^ 33) : t < 256 ^ byteLen t := byteLenAux_lt 33 t h

theorem byteLen_le (t : Nat) : byteLen t ≤ 33 := byteLenAux_le 33 t

/-- If the ceiling is below 256^33, every asertTarget output is inside the fuelled domain. -/
theorem asertTarget_in_fuel_domain {lam I tAnchor hAnchor : Int} {anchorTarget maxTarget : Nat}
    (hmax : 1 ≤ maxTarget) (hdom : maxTarget < 256 ^ 33) (h t : Int) :
    asertTarget lam I tAnchor hAnchor anchorTarget maxTarget h t < 256 ^ 33 :=
  lt_of_le_of_lt (asertTarget_le_max hmax h t) hdom

-- spec: def:nbits
/-- CompactEncode: three leading bytes with the sign bit reserved (def:nbits). -/
def compactEncode (t : Nat) : Nat :=
  let s := byteLen t
  let m := if s ≤ 3 then t * 256 ^ (3 - s) else t / 256 ^ (s - 3)
  if 8388608 ≤ m then (s + 1) * 16777216 + m / 256 else s * 16777216 + m

/-- The prescribed nBits: CompactEncode of the ASERT target. -/
def asertNBits (lam I tAnchor hAnchor : Int) (anchorTarget maxTarget : Nat) (h t : Int) : Nat :=
  compactEncode (asertTarget lam I tAnchor hAnchor anchorTarget maxTarget h t)


-- BEGIN GENERATED VECTORS (ci/lean/gen_difficulty_vectors.py) — DO NOT EDIT BY HAND

/-- λ, from `difficulty_kats.json.halflife_seconds` -/
def katHalflife : Int := 172800

/-- I, from `difficulty_kats.json.interval_seconds` -/
def katInterval : Int := 600

/-- the anchor, from `difficulty_kats.json.anchor` -/
def katAnchorHeight : Int := 1
def katAnchorTime : Int := 0

/-- the anchor target, decoded from `anchor.target_nbits = 0x1e010000` -/
def katAnchorTarget : Nat := 6901746346790563787434755862277025452451108972170386555162524223799296

/-- the decode this generator performed, re-encoded by the kernel against the export's own
    compact form — so the literal above is checked, not trusted -/
theorem kat_anchor_target_encodes : compactEncode katAnchorTarget = 0x1e010000 :=
  by decide

/-- the configured ceiling is inside `byteLen`'s fuelled domain, so `asertTarget_in_fuel_domain`
    applies to every target these rows exercise -/
theorem kat_anchor_target_in_fuel_domain : katAnchorTarget < 256 ^ 33 := by decide

/-- the exported configuration applied to a parent timestamp at height `h`. The export carries no
    separate ceiling key, so the anchor target serves as both anchor and MAX_TARGET — which is
    the launch configuration the rows were produced under. -/
def nbitsAt (h t : Int) : Nat :=
  asertNBits katHalflife katInterval katAnchorTime katAnchorHeight katAnchorTarget
    katAnchorTarget h t

-- 18 rows, one per exported vector
theorem vec_on_schedule_h2 : nbitsAt 2 0 = 0x1e010000 := by decide
theorem vec_on_schedule_h3 : nbitsAt 3 600 = 0x1e010000 := by decide
theorem vec_on_schedule_h1000 : nbitsAt 1000 598800 = 0x1e010000 := by decide
theorem vec_dt_zero_equals_max : nbitsAt 100 58800 = 0x1e010000 := by decide
theorem vec_fast_half_interval : nbitsAt 3 300 = 0x1e00ffb2 := by decide
theorem vec_very_fast_anchor_time : nbitsAt 3 0 = 0x1e00ff63 := by decide
theorem vec_slow_clamped_to_max : nbitsAt 3 100000 = 0x1e010000 := by decide
theorem vec_shifts7_last_non_overflowing : nbitsAt 3 1210200 = 0x1e010000 := by decide
theorem vec_shifts7_frac_max : nbitsAt 3 1382999 = 0x1e010000 := by decide
theorem vec_shifts8_first_overflow : nbitsAt 3 1383000 = 0x1e010000 := by decide
theorem vec_shifts8_frac_max : nbitsAt 3 1555799 = 0x1e010000 := by decide
theorem vec_shifts9_overflow : nbitsAt 3 1555800 = 0x1e010000 := by decide
theorem vec_shifts16_overflow : nbitsAt 3 2765400 = 0x1e010000 := by decide
theorem vec_shifts20_overflow : nbitsAt 3 3456600 = 0x1e010000 := by decide
theorem vec_neg_shifts1_exact : nbitsAt 3 (-172200) = 0x1e008000 := by decide
theorem vec_neg_shifts4_exact : nbitsAt 3 (-690600) = 0x1d100000 := by decide
theorem vec_neg_shifts4_frac : nbitsAt 3 (-633000) = 0x1d142880 := by decide
theorem vec_neg_shifts20_deep : nbitsAt 3 (-3455400) = 0x1b100000 := by decide

-- 12 CompactDecode BOUNDARY rows, from `difficulty_kats.json.nbits_decode`. These are
-- the DECODE direction, not ASERT: `Specie.Machines.PowSpec.targetOfNBits` against the exported contract at the
-- exponent boundaries the ASERT rows cannot reach (the fixed anchor puts every one of those at
-- exponent 0x1b..0x1e). A `rejected` row must come back `none`, and the two rejections have
-- different causes -- the sign bit, and an exponent past 32 -- so both are pinned.
theorem kat_decode_exp0_decodes_zero_target : Specie.Machines.PowSpec.targetOfNBits 0x007fffff = some 0 := by decide
theorem kat_decode_exp1_target_one : Specie.Machines.PowSpec.targetOfNBits 0x01010000 = some 0x1 := by decide
theorem kat_decode_exp1_mantissa_max : Specie.Machines.PowSpec.targetOfNBits 0x017fffff = some 0x7f := by decide
theorem kat_decode_exp2_shift_eight : Specie.Machines.PowSpec.targetOfNBits 0x02010000 = some 0x100 := by decide
theorem kat_decode_exp3_mantissa_identity : Specie.Machines.PowSpec.targetOfNBits 0x03010000 = some 0x10000 := by decide
theorem kat_decode_exp4_first_multiply : Specie.Machines.PowSpec.targetOfNBits 0x04010000 = some 0x1000000 := by decide
theorem kat_decode_exp32_cut_inclusive_top : Specie.Machines.PowSpec.targetOfNBits 0x20010000 = some 0x100000000000000000000000000000000000000000000000000000000000000 := by decide
theorem kat_decode_exp33_above_core_band : Specie.Machines.PowSpec.targetOfNBits 0x21010000 = none := by decide
theorem kat_decode_exp33_mant_min_core_accepts : Specie.Machines.PowSpec.targetOfNBits 0x21000001 = none := by decide
theorem kat_decode_exp33_mant_max_core_accepts : Specie.Machines.PowSpec.targetOfNBits 0x2100ffff = none := by decide
theorem kat_decode_exp34_mant_min_core_accepts : Specie.Machines.PowSpec.targetOfNBits 0x22000001 = none := by decide
theorem kat_decode_sign_bit_rejected : Specie.Machines.PowSpec.targetOfNBits 0x1e810000 = none := by decide

-- END GENERATED VECTORS


/-- Target 1 encodes to 0x01010000, distinct from the anchor's 0x1e010000. -/
theorem compactEncode_one_is_not_anchor : compactEncode 1 = 0x01010000 := by decide


/-- Witness that encode discards low bytes: anchorTarget + 1 decodes back to anchorTarget. -/
theorem compactEncode_loses_low_bytes :
    Specie.Machines.PowSpec.targetOfNBits (compactEncode (katAnchorTarget + 1)) = some katAnchorTarget := by decide

/-- Witness that the round trip is exact for 2^23 - 1, the largest lossless three-byte target. -/
theorem compactEncode_decode_exact_at_sign_boundary :
    Specie.Machines.PowSpec.targetOfNBits (compactEncode 8388607) = some 8388607 := by decide

/-- 2^23 - 1 encodes to exponent 3, mantissa 0x7fffff, sign bit clear. -/
theorem compactEncode_sign_boundary : compactEncode 8388607 = 0x037fffff := by decide


/-- The encode's significant-byte count. -/
def encSig (t : Nat) : Nat := byteLen t

/-- The encode's mantissa before sign-bit renormalisation. -/
def encMant (t : Nat) : Nat :=
  if encSig t ≤ 3 then t * 256 ^ (3 - encSig t) else t / 256 ^ (encSig t - 3)

/-- compactEncode restated in terms of encSig and encMant. -/
theorem compactEncode_eq (t : Nat) :
    compactEncode t =
      (if 8388608 ≤ encMant t then (encSig t + 1) * 16777216 + encMant t / 256
       else encSig t * 16777216 + encMant t) := rfl

/-- On the fuelled domain the encode's mantissa is below 2^24. -/
theorem encMant_lt (t : Nat) (h : t < 256 ^ 33) : encMant t < 16777216 := by
  have hs : t < 256 ^ encSig t := byteLenAux_lt 33 t h
  simp only [encMant]
  split
  ·
    rename_i hle
    have hpow : (256:Nat) ^ encSig t * 256 ^ (3 - encSig t) = 16777216 := by
      rw [← pow_add]
      have : encSig t + (3 - encSig t) = 3 := by omega
      rw [this]; norm_num
    have hpos : (0:Nat) < 256 ^ (3 - encSig t) := Nat.pow_pos (by norm_num)
    calc t * 256 ^ (3 - encSig t)
        < 256 ^ encSig t * 256 ^ (3 - encSig t) := by
          exact (Nat.mul_lt_mul_right hpos).mpr hs
      _ = 16777216 := hpow
  ·
    rename_i hgt
    have hd : (0:Nat) < 256 ^ (encSig t - 3) := Nat.pow_pos (by norm_num)
    rw [Nat.div_lt_iff_lt_mul hd]
    have hpow : 16777216 * 256 ^ (encSig t - 3) = 256 ^ encSig t := by
      have : (16777216:Nat) = 256 ^ 3 := by norm_num
      rw [this, ← pow_add]
      have : 3 + (encSig t - 3) = encSig t := by omega
      rw [this]
    rw [hpow]; exact hs

/-- The encode never sets the sign bit, for any target on the fuelled domain. -/
theorem compactEncode_sign_clear (t : Nat) (h : t < 256 ^ 33) :
    compactEncode t % 16777216 < 8388608 := by
  have hm := encMant_lt t h
  rw [compactEncode_eq]
  split
  ·
    rename_i hge
    omega
  ·
    rename_i hlt
    omega


theorem enc_renorm_eq (t : Nat) (hge : 8388608 ≤ encMant t) :
    compactEncode t = (encSig t + 1) * 16777216 + encMant t / 256 := by
  rw [compactEncode_eq]; simp [hge]

theorem enc_plain_eq (t : Nat) (hlt : encMant t < 8388608) :
    compactEncode t = encSig t * 16777216 + encMant t := by
  rw [compactEncode_eq]; simp [Nat.not_le.mpr hlt]

theorem enc_renorm_exp (t : Nat) (h : t < 256 ^ 33) (hge : 8388608 ≤ encMant t) :
    compactEncode t / 16777216 = encSig t + 1 := by
  have hm := encMant_lt t h; rw [enc_renorm_eq t hge]; omega

theorem enc_renorm_mant (t : Nat) (h : t < 256 ^ 33) (hge : 8388608 ≤ encMant t) :
    compactEncode t % 8388608 = encMant t / 256 := by
  have hm := encMant_lt t h; rw [enc_renorm_eq t hge]; omega

theorem enc_plain_exp (t : Nat) (h : t < 256 ^ 33) (hlt : encMant t < 8388608) :
    compactEncode t / 16777216 = encSig t := by
  rw [enc_plain_eq t hlt]; omega

theorem enc_plain_mant (t : Nat) (h : t < 256 ^ 33) (hlt : encMant t < 8388608) :
    compactEncode t % 8388608 = encMant t := by
  rw [enc_plain_eq t hlt]; omega

/-- If decoding an encode succeeds, the result is at most the original target. -/
theorem compactEncode_decode_le (t T : Nat) (h : t < 256 ^ 33)
    (hd : Specie.Machines.PowSpec.targetOfNBits (compactEncode t) = some T) : T ≤ t := by
  have hm := encMant_lt t h
  have hsig : t < 256 ^ encSig t := byteLenAux_lt 33 t h
  have hns : ¬ (8388608 ≤ compactEncode t % 16777216) := by
    have := compactEncode_sign_clear t h; omega
  unfold Specie.Machines.PowSpec.targetOfNBits at hd
  rw [if_neg hns] at hd
  by_cases hge : 8388608 ≤ encMant t
  · rw [enc_renorm_exp t h hge, enc_renorm_mant t h hge] at hd
    by_cases h3 : encSig t + 1 ≤ 3
    · -- EXACT: s ≤ 2, the left shift and the two right shifts cancel
      rw [if_pos h3] at hd
      simp only [Option.some.injEq] at hd
      have hs2 : encSig t ≤ 2 := by omega
      have hmdef : encMant t = t * 256 ^ (3 - encSig t) := by
        simp only [encMant]; rw [if_pos (by omega : encSig t ≤ 3)]
      have hsplit : (256:Nat) ^ (3 - encSig t) = 256 ^ (2 - encSig t) * 256 := by
        rw [← pow_succ]; congr 1; omega
      have : encMant t / 256 = t * 256 ^ (2 - encSig t) := by
        rw [hmdef, hsplit, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ (by norm_num)
      rw [← hd, this]
      have hp : (0:Nat) < 256 ^ (3 - (encSig t + 1)) := Nat.pow_pos (by norm_num)
      have he : 3 - (encSig t + 1) = 2 - encSig t := by omega
      rw [he, Nat.mul_div_cancel _ (Nat.pow_pos (by norm_num))]
    · rw [if_neg h3] at hd
      by_cases h32 : encSig t + 1 ≤ 32
      · rw [if_pos h32] at hd
        simp only [Option.some.injEq] at hd
        rw [← hd]
        simp only [encMant]
        by_cases hle3 : encSig t ≤ 3
        ·
          rw [if_pos hle3]
          have hs3 : encSig t = 3 := by omega
          rw [hs3]; norm_num
          exact Nat.div_mul_le_self _ _
        · rw [if_neg hle3]
          have hc : t / 256 ^ (encSig t - 3) / 256 = t / (256 ^ (encSig t - 3) * 256) :=
            Nat.div_div_eq_div_mul _ _ _
          have hp : (256:Nat) ^ (encSig t - 3) * 256 = 256 ^ (encSig t + 1 - 3) := by
            rw [← pow_succ]; congr 1; omega
          rw [hc, hp]
          exact Nat.div_mul_le_self _ _
      · rw [if_neg h32] at hd; simp at hd
  · have hlt : encMant t < 8388608 := by omega
    rw [enc_plain_exp t h hlt, enc_plain_mant t h hlt] at hd
    by_cases h3 : encSig t ≤ 3
    · -- EXACT: the left shift and the decode's right shift cancel
      rw [if_pos h3] at hd
      simp only [Option.some.injEq] at hd
      rw [← hd]
      simp only [encMant]; rw [if_pos h3]
      exact le_of_eq (Nat.mul_div_cancel _ (Nat.pow_pos (by norm_num)))
    · rw [if_neg h3] at hd
      by_cases h32 : encSig t ≤ 32
      · rw [if_pos h32] at hd
        simp only [Option.some.injEq] at hd
        rw [← hd]
        simp only [encMant]; rw [if_neg h3]
        exact Nat.div_mul_le_self _ _
      · rw [if_neg h32] at hd; simp at hd


/-- Witness that the floor is strict: 0x01020304 decodes back as 0x01020300. -/
theorem decode_encode_strictly_below :
    Specie.Machines.PowSpec.targetOfNBits (compactEncode 0x01020304) = some 0x01020300
      ∧ (0x01020300 : Nat) < 0x01020304 := by decide

/-- Witness that the renormalising branch is reachable and leaves the sign bit clear. -/
theorem encode_renormalises_and_stays_clear :
    compactEncode 0x00ffffff = 0x0400ffff
      ∧ (0x0400ffff : Nat) % 16777216 < 8388608 := by decide


/-- Adapter in the argument order of the endpoint's asertNbits, passing candidate height hp + 1. -/
def asertNbitsAdapter (lam I anchorHeight : Int) (anchorTarget maxTarget : Nat)
    (anchorTime parentTime parentHeight : Int) : Int :=
  (asertNBits lam I anchorTime anchorHeight anchorTarget maxTarget (parentHeight + 1) parentTime : Nat)

/-- At anchor height 1 the adapter's numerator is (parentTime - anchorTime) - I*(hp - 1). -/
theorem adapter_exponentNum (I anchorTime parentTime parentHeight : Int) :
    exponentNum I parentTime anchorTime (parentHeight + 1) 1
      = (parentTime - anchorTime) - I * (parentHeight - 1) := by
  unfold exponentNum; ring

/-- The same numerator identity at the exported configuration. -/
theorem adapter_exponentNum_kat (parentTime parentHeight : Int) :
    exponentNum katInterval parentTime katAnchorTime (parentHeight + 1) katAnchorHeight
      = (parentTime - katAnchorTime) - katInterval * (parentHeight - 1) := by
  unfold exponentNum katInterval katAnchorTime katAnchorHeight; ring

/-- On schedule at every parent height, the adapter returns the anchor's nBits. -/
theorem adapter_on_schedule (hp : Int) :
    asertNbitsAdapter katHalflife katInterval katAnchorHeight katAnchorTarget katAnchorTarget
      katAnchorTime (katAnchorTime + katInterval * (hp - 1)) hp = 0x1e010000 := by
  have hnum : exponentNum katInterval (katAnchorTime + katInterval * (hp - 1)) katAnchorTime
      (hp + 1) katAnchorHeight = 0 := by
    unfold exponentNum katInterval katAnchorTime katAnchorHeight; ring
  unfold asertNbitsAdapter asertNBits asertTarget asertTargetClamped exponent
  rw [hnum]
  decide

-- spec: def:asert

/-- On schedule, the wrong height convention agrees too, because the clamp hides the error. -/
theorem adapter_on_schedule_is_masked :
    asertNBits katHalflife katInterval katAnchorTime katAnchorHeight katAnchorTarget katAnchorTarget
      3 (katAnchorTime + katInterval * (3 - 1)) = 0x1e010000
    ∧ asertNBits katHalflife katInterval katAnchorTime katAnchorHeight katAnchorTarget katAnchorTarget
      1000 (katAnchorTime + katInterval * (1000 - 1)) = 0x1e010000 := by
  constructor <;> decide

/-- One interval fast at parent height 3 distinguishes h = hp + 1 from h = hp. -/
theorem adapter_fast_block_pins_offset :
    asertNbitsAdapter katHalflife katInterval katAnchorHeight katAnchorTarget katAnchorTarget
      katAnchorTime (katAnchorTime + katInterval * (3 - 1) - katInterval) 3 = 0x1e00ff63
    ∧ asertNBits katHalflife katInterval katAnchorTime katAnchorHeight katAnchorTarget katAnchorTarget
      3 (katAnchorTime + katInterval * (3 - 1) - katInterval) = 0x1e010000 := by
  constructor <;> decide

/-- The same distinction at parent height 1000. -/
theorem adapter_fast_block_pins_offset_high :
    asertNbitsAdapter katHalflife katInterval katAnchorHeight katAnchorTarget katAnchorTarget
      katAnchorTime (katAnchorTime + katInterval * (1000 - 1) - katInterval) 1000 = 0x1e00ff63
    ∧ asertNBits katHalflife katInterval katAnchorTime katAnchorHeight katAnchorTarget katAnchorTarget
      1000 (katAnchorTime + katInterval * (1000 - 1) - katInterval) = 0x1e010000 := by
  constructor <;> decide

end Specie.Block.AsertSpec
