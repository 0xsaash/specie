import Specie.Machines.ColBuilder
import Specie.Gen.ExtractedRamp
import Mathlib.Tactic

/-!
The Lean construction assigns the 29 RLHD2 slack bits from the block's public height.

Production fills `c_RLHD2[0..28]` on every row with the bits of
`height.saturating_sub(AGG_LAG+1)` (`AGG_LAG = 6`). The extracted packing gate
`Ramp.ogc29` is `SRELW * ((pub_118 + pub_119·65536) − 7 − packed bits)`. Booleanity
`ogc0`–`ogc28` is the same selector times `b·(b−1)`.

Domain: a release is admissible only at height ≥ 7 (`ValidBlock.release_height`;
Rust `bridge_release` rejects `height ≤ AGG_LAG`). The 29-bit packing requires
slack `< 2^29`, i.e. height `< 7 + 2^29`. Production history capacity
`HIST_MAX_HEIGHT = 2^24 − 2` sits inside that width. The block AIR splits height
into two 16-bit public limbs and does not prove `height < 7 + 2^29`; that upper
bound is an assumption of this assignment, discharged in practice by history
capacity.

These theorems derive the bits from the public height used by `ColBuilder`. They
do not assume `ogc29 = 0` and they do not read the Rust trace cells.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 256

namespace Specie.Block.ReleaseHeightBits

open Specie.Machines.ColBuilder
open Specie.Extracted.Ramp (ogc29)

/-- Aggregation lag in the production AIR (`state_machine::AGG_LAG`). -/
def aggLag : Nat := 6

/-- First height at which a release has a covering aggregate: `AGG_LAG + 1`. -/
def firstAdmissibleHeight : Nat := aggLag + 1

/-- Slack width of `c_RLHD2[0..28]`. -/
def rlhd2Width : Nat := 29

/-- Packed public height, matching the ColBuilder limb order. -/
def heightOf (pub : Row) : Int := pub 118 + 65536 * pub 119

/-- Saturating `height - 7`, matching Rust `saturating_sub(AGG_LAG + 1)`. -/
def slackOf (h : Int) : Int := if h < 7 then 0 else h - 7

/-- Bit `k` of the saturating slack. Matches `ColBuilder.c5990`–`c6018`. -/
def rlhd2Bit (h : Int) (k : Nat) : Int :=
  if h < 7 then 0 else (h - 7) / (2 ^ k : Int) % 2

/-- Packed slack reconstructed from a row's RLHD2 cells. -/
def packBits (l : Row) : Nat → Int
  | 0 => 0
  | n + 1 => packBits l n + l (5990 + n) * (2 ^ n : Int)

/-- Packed slack reconstructed from a height. -/
def packedFrom (h : Int) : Nat → Int
  | 0 => 0
  | n + 1 => packedFrom h n + rlhd2Bit h n * (2 ^ n : Int)

/-- Euclidean remainder modulo 2 is a bit. -/
theorem emod_two_bit (x : Int) : x % 2 = 0 ∨ x % 2 = 1 := by
  have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by decide : (2 : Int) ≠ 0)
  have h1 : x % 2 < 2 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2)
  omega

/-- The constructed bits are binary at every height, on every row. -/
theorem rlhd2Bit_binary (h : Int) (k : Nat) :
    rlhd2Bit h k = 0 ∨ rlhd2Bit h k = 1 := by
  unfold rlhd2Bit
  split_ifs
  · simp
  · exact emod_two_bit _

/-- Width-`w` bits of a natural reassemble to `n % 2^w`. -/
private def packedNat (n : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => packedNat n w + n / 2 ^ w % 2 * 2 ^ w

private theorem packedNat_eq (n w : Nat) : packedNat n w = n % 2 ^ w := by
  induction w with
  | zero => simp [packedNat, Nat.mod_one]
  | succ w ih =>
    simp only [packedNat, ih]
    have hpow : (2 : Nat) ^ (w + 1) = 2 ^ w * 2 := by rw [Nat.pow_succ]; try ring
    rw [hpow, Nat.mod_mul]
    try ring

private theorem rlhd2Bit_ofNat (n k : Nat) :
    rlhd2Bit ((n : Int) + 7) k = ((n / 2 ^ k % 2 : Nat) : Int) := by
  unfold rlhd2Bit
  split_ifs with h
  · omega
  · have hsub : (n : Int) + 7 - 7 = (n : Int) := by omega
    have hpow : (2 ^ k : Int) = ((2 ^ k : Nat) : Int) := by simp [Nat.cast_pow]
    have htwo : (2 : Int) = ((2 : Nat) : Int) := rfl
    rw [hsub, hpow, htwo, ← Int.natCast_ediv n (2 ^ k), ← Int.natCast_emod (n / 2 ^ k) 2]

private theorem packedFrom_ofNat (n w : Nat) :
    packedFrom ((n : Int) + 7) w = (packedNat n w : Int) := by
  induction w with
  | zero => simp [packedFrom, packedNat]
  | succ w ih =>
    simp only [packedFrom, packedNat, ih, rlhd2Bit_ofNat, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]

/-- On the packing domain the 29 slack bits reassemble to `height - 7`. -/
theorem packed_eq_slack (h : Int) (hlo : 7 ≤ h) (hhi : h - 7 < 2 ^ 29) :
    packedFrom h 29 = h - 7 := by
  have hn : 0 ≤ h - 7 := by omega
  set n := (h - 7).toNat
  have hnat : (n : Int) = h - 7 := Int.toNat_of_nonneg hn
  have hshape : h = (n : Int) + 7 := by omega
  have hlt : n < 2 ^ 29 := by
    have : (n : Int) < 2 ^ 29 := by simpa [hnat] using hhi
    omega
  rw [hshape, packedFrom_ofNat, packedNat_eq, Nat.mod_eq_of_lt hlt]
  try omega

/-- `ColBuilder` bit `k` is `rlhd2Bit` of the public height, on every row. -/
theorem constructed_bit (free pp : Nat → Row) (pub : Row) (r k : Nat) (hk : k < 29) :
    col (5990 + k) free pp pub r = rlhd2Bit (heightOf pub) k := by
  unfold heightOf rlhd2Bit
  interval_cases k
  · rw [col_5990]; rfl
  · rw [col_5991]; rfl
  · rw [col_5992]; rfl
  · rw [col_5993]; rfl
  · rw [col_5994]; rfl
  · rw [col_5995]; rfl
  · rw [col_5996]; rfl
  · rw [col_5997]; rfl
  · rw [col_5998]; rfl
  · rw [col_5999]; rfl
  · rw [col_6000]; rfl
  · rw [col_6001]; rfl
  · rw [col_6002]; rfl
  · rw [col_6003]; rfl
  · rw [col_6004]; rfl
  · rw [col_6005]; rfl
  · rw [col_6006]; rfl
  · rw [col_6007]; rfl
  · rw [col_6008]; rfl
  · rw [col_6009]; rfl
  · rw [col_6010]; rfl
  · rw [col_6011]; rfl
  · rw [col_6012]; rfl
  · rw [col_6013]; rfl
  · rw [col_6014]; rfl
  · rw [col_6015]; rfl
  · rw [col_6016]; rfl
  · rw [col_6017]; rfl
  · rw [col_6018]; rfl

theorem constructed_bit_binary (free pp : Nat → Row) (pub : Row) (r k : Nat) (hk : k < 29) :
    col (5990 + k) free pp pub r = 0 ∨ col (5990 + k) free pp pub r = 1 := by
  rw [constructed_bit free pp pub r k hk]
  exact rlhd2Bit_binary _ _

private theorem packBits_constructed (free pp : Nat → Row) (pub : Row) (r w : Nat)
    (hw : w ≤ 29) :
    packBits (fun c => col c free pp pub r) w = packedFrom (heightOf pub) w := by
  induction w with
  | zero => simp [packBits, packedFrom]
  | succ w ih =>
    have hw' : w < 29 := Nat.lt_of_succ_le hw
    simp only [packBits, packedFrom, ih (Nat.le_of_succ_le hw)]
    rw [constructed_bit free pp pub r w hw']

/-- The extracted packing polynomial is selector times (`height − 7 − packed bits`). -/
theorem ogc29_formula (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :
    ogc29 l n lp np pub_ FIRST LAST TRANS =
      l 4375 * ((pub_ 118 + pub_ 119 * 65536 - 7) - packBits l 29) := by
  simp [ogc29, packBits]
  try ring

/-- Inactive rows: the packing gate vanishes regardless of the bits. -/
theorem ogc29_inactive (l n lp np pub_ : Row) (FIRST LAST TRANS : Int)
    (h : l 4375 = 0) :
    ogc29 l n lp np pub_ FIRST LAST TRANS = 0 := by
  simp [ogc29, h]

/-- Inactive rows: each booleanity gate vanishes regardless of the bits. -/
theorem ogc_bit_inactive (l : Row) (h : l 4375 = 0) (k : Fin 29) :
    l 4375 * l (5990 + k.val) * (l (5990 + k.val) - 1) = 0 := by
  simp [h]

/-- Booleanity of a constructed bit, with or without the selector. -/
theorem ogc_bit_constructed (free pp : Nat → Row) (pub : Row) (r : Nat) (k : Fin 29) :
    let l := fun c => col c free pp pub r
    l 4375 * l (5990 + k.val) * (l (5990 + k.val) - 1) = 0 := by
  intro l
  have hb := constructed_bit_binary free pp pub r k.val k.isLt
  rcases hb with hb | hb <;> simp [l, hb]

/-- First admissible height and the 29-bit upper bound. -/
theorem domain_bounds :
    firstAdmissibleHeight = 7 ∧ (2 : Nat) ^ rlhd2Width = 536870912 := by
  decide

/-- History capacity `HIST_MAX_HEIGHT = 2^24-2` fits the 29-bit slack.
The AIR does not prove this bound on the public height. -/
theorem hist_max_fits_slack : (16777214 : Int) - 7 < 2 ^ 29 := by
  decide

/-- Zero height-difference boundary: height 7 packs as 0. -/
theorem height_seven_slack : slackOf 7 = 0 := by decide

/-- Nonzero height-difference used by the height-100 release fixture. -/
theorem height_hundred_slack : slackOf 100 = 93 := by decide

/-- On an active constructed row, inside the packing domain, `ogc29` vanishes. -/
theorem ogc29_constructed_active (free pp : Nat → Row) (pub : Row) (r : Nat)
    (hsrel : col 4375 free pp pub r = 1)
    (hlo : 7 ≤ heightOf pub)
    (hhi : heightOf pub - 7 < 2 ^ 29) :
    ogc29 (fun c => col c free pp pub r) (fun _ => 0) (fun _ => 0) (fun _ => 0) pub 0 0 0 = 0 := by
  rw [ogc29_formula]
  have hpack :
      packBits (fun c => col c free pp pub r) 29 = heightOf pub - 7 := by
    rw [packBits_constructed free pp pub r 29 (by decide)]
    exact packed_eq_slack (heightOf pub) hlo hhi
  simp [hsrel, heightOf, hpack]
  try ring

end Specie.Block.ReleaseHeightBits
