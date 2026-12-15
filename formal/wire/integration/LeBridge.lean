import Aeneas

/-!
Value bridge between Aeneas's `BitVec.fromLEBytes` and the model's little-endian sum `leNat`.

`from_le_bytes` is defined through `fromLEBytes`; the decoder model uses the Nat-level sum
`b.toNat + 256 * leNat bs`, which Aeneas does not provide. The proof avoids reasoning about
`|||` (omega cannot) by using the shipped round trip `fromLEBytes_toLEBytes`: the bytes are
the little-endian bytes of their own sum, and each byte is a div/mod that omega can discharge.
Only the widths the decoder reads are proved: eight bytes (`Cur::u64`) and four (`Cur::u32`).
Uses only `propext`, `Classical.choice` and `Quot.sound`; no Rust-side axioms.
-/

namespace Specie.AeneasWire
open Aeneas Aeneas.Std

/-- Little-endian value of a byte list, the model's `leNat` restated over `Std.U8`. -/
def leNatU8 : List Std.U8 → Nat
  | [] => 0
  | b :: bs => b.val + 256 * leNatU8 bs

/-- The little-endian value of eight bytes fits in a u64. -/
theorem leNatU8_8_lt (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) :
    leNatU8 [b0, b1, b2, b3, b4, b5, b6, b7] < 2 ^ 64 := by
  have h : ∀ b : Std.U8, b.val < 256 := fun b => b.hBounds
  have := h b0; have := h b1; have := h b2; have := h b3
  have := h b4; have := h b5; have := h b6; have := h b7
  simp only [leNatU8]
  omega

/-- Eight bytes are the little-endian bytes of their own sum. -/
theorem toLEBytes_leNatU8_8 (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) :
    (BitVec.ofNat 64 (leNatU8 [b0, b1, b2, b3, b4, b5, b6, b7])).toLEBytes
      = [b0, b1, b2, b3, b4, b5, b6, b7].map Std.U8.bv := by
  have h : ∀ b : Std.U8, b.val < 256 := fun b => b.hBounds
  have h0 := h b0; have h1 := h b1; have h2 := h b2; have h3 := h b3
  have h4 := h b4; have h5 := h b5; have h6 := h b6; have h7 := h b7
  simp only [leNatU8, List.map_cons, List.map_nil]
  iterate 9 (unfold BitVec.toLEBytes; norm_num)
  and_intros
  all_goals (apply BitVec.eq_of_toNat_eq)
  all_goals simp only [Std.U8.bv_toNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
                       BitVec.toNat_ushiftRight]
  all_goals omega

/-- `fromLEBytes` of eight bytes has the model's little-endian value. -/
theorem fromLEBytes_toNat_8 (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) :
    (BitVec.fromLEBytes ([b0, b1, b2, b3, b4, b5, b6, b7].map Std.U8.bv)).toNat
      = leNatU8 [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rw [← toLEBytes_leNatU8_8 b0 b1 b2 b3 b4 b5 b6 b7,
      BitVec.fromLEBytes_toLEBytes (by norm_num)]
  simp only [BitVec.toNat_cast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (leNatU8_8_lt b0 b1 b2 b3 b4 b5 b6 b7)

/-- The eight-byte bridge for any list of length eight. -/
theorem fromLEBytes_toNat_of_length_8 (l : List Std.U8) (hl : l.length = 8) :
    (BitVec.fromLEBytes (l.map Std.U8.bv)).toNat = leNatU8 l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact fromLEBytes_toNat_8 b0 b1 b2 b3 b4 b5 b6 b7

/-- The little-endian value of four bytes fits in a u32. -/
theorem leNatU8_4_lt (b0 b1 b2 b3 : Std.U8) : leNatU8 [b0, b1, b2, b3] < 2 ^ 32 := by
  have h : ∀ b : Std.U8, b.val < 256 := fun b => b.hBounds
  have := h b0; have := h b1; have := h b2; have := h b3
  simp only [leNatU8]
  omega

/-- Four bytes are the little-endian bytes of their own sum. -/
theorem toLEBytes_leNatU8_4 (b0 b1 b2 b3 : Std.U8) :
    (BitVec.ofNat 32 (leNatU8 [b0, b1, b2, b3])).toLEBytes = [b0, b1, b2, b3].map Std.U8.bv := by
  have h : ∀ b : Std.U8, b.val < 256 := fun b => b.hBounds
  have h0 := h b0; have h1 := h b1; have h2 := h b2; have h3 := h b3
  simp only [leNatU8, List.map_cons, List.map_nil]
  iterate 5 (unfold BitVec.toLEBytes; norm_num)
  and_intros
  all_goals (apply BitVec.eq_of_toNat_eq)
  all_goals simp only [Std.U8.bv_toNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
                       BitVec.toNat_ushiftRight]
  all_goals omega

/-- `fromLEBytes` of four bytes has the model's little-endian value. -/
theorem fromLEBytes_toNat_4 (b0 b1 b2 b3 : Std.U8) :
    (BitVec.fromLEBytes ([b0, b1, b2, b3].map Std.U8.bv)).toNat = leNatU8 [b0, b1, b2, b3] := by
  rw [← toLEBytes_leNatU8_4 b0 b1 b2 b3, BitVec.fromLEBytes_toLEBytes (by norm_num)]
  simp only [BitVec.toNat_cast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (leNatU8_4_lt b0 b1 b2 b3)

/-- The four-byte bridge for any list of length four. -/
theorem fromLEBytes_toNat_of_length_4 (l : List Std.U8) (hl : l.length = 4) :
    (BitVec.fromLEBytes (l.map Std.U8.bv)).toNat = leNatU8 l := by
  match l, hl with
  | [b0, b1, b2, b3], _ => exact fromLEBytes_toNat_4 b0 b1 b2 b3

end Specie.AeneasWire
