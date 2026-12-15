import Specie.Machines.ConstructProbe
import Specie.Gen.ExtractedLockFloor
import Specie.Machines.HbOf

/-!
Arithmetic of the lock-floor gates `LockFloor.ogc0 / ogc1 / ogc2`.
The gates check `a_lock >= F_FEE + FLOOR = 21002` as a two-limb borrow comparison at the first row
of a lock segment, selected by `G = SLOCKW * pp0`. The columns are builder-defined from the amount
limbs and `G`, so once the limbs are in range and the lock amount clears 21002 each gate is plain
arithmetic. No ledger dependency. The `colNNNN` lemmas unfold the builder's definition of each
column; `lock_floor_alg` assembles the result.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.LockFloorAlg

open Specie.Machines.ColBuilder (col)

theorem amt_col0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) : col 0 fr pp pub r = fr r 0 := rfl
theorem amt_col1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) : col 1 fr pp pub r = fr r 1 := rfl
theorem col_unb4374 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4374 fr pp pub r = fr r 4374 := Specie.Machines.HbOf.col_unbuilt _ _ _ _ _ (by omega) (by decide +kernel)

theorem col6019 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6019 fr pp pub r = Specie.Machines.ColBuilder.c6019 fr pp pub r := rfl

theorem col6020 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6020 fr pp pub r = Specie.Machines.ColBuilder.c6020 fr pp pub r := rfl

theorem col6021 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6021 fr pp pub r = Specie.Machines.ColBuilder.c6021 fr pp pub r := rfl

theorem col6022 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6022 fr pp pub r = Specie.Machines.ColBuilder.c6022 fr pp pub r := rfl

theorem col6023 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6023 fr pp pub r = Specie.Machines.ColBuilder.c6023 fr pp pub r := rfl

theorem col6024 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6024 fr pp pub r = Specie.Machines.ColBuilder.c6024 fr pp pub r := rfl

theorem col6025 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6025 fr pp pub r = Specie.Machines.ColBuilder.c6025 fr pp pub r := rfl

theorem col6026 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6026 fr pp pub r = Specie.Machines.ColBuilder.c6026 fr pp pub r := rfl

theorem col6027 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6027 fr pp pub r = Specie.Machines.ColBuilder.c6027 fr pp pub r := rfl

theorem col6028 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6028 fr pp pub r = Specie.Machines.ColBuilder.c6028 fr pp pub r := rfl

theorem col6029 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6029 fr pp pub r = Specie.Machines.ColBuilder.c6029 fr pp pub r := rfl

theorem col6030 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6030 fr pp pub r = Specie.Machines.ColBuilder.c6030 fr pp pub r := rfl

theorem col6031 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6031 fr pp pub r = Specie.Machines.ColBuilder.c6031 fr pp pub r := rfl

theorem col6032 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6032 fr pp pub r = Specie.Machines.ColBuilder.c6032 fr pp pub r := rfl

theorem col6033 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6033 fr pp pub r = Specie.Machines.ColBuilder.c6033 fr pp pub r := rfl

theorem col6034 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6034 fr pp pub r = Specie.Machines.ColBuilder.c6034 fr pp pub r := rfl

theorem col6035 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6035 fr pp pub r = Specie.Machines.ColBuilder.c6035 fr pp pub r := rfl

theorem col6036 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6036 fr pp pub r = Specie.Machines.ColBuilder.c6036 fr pp pub r := rfl

theorem col6037 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6037 fr pp pub r = Specie.Machines.ColBuilder.c6037 fr pp pub r := rfl

theorem col6038 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6038 fr pp pub r = Specie.Machines.ColBuilder.c6038 fr pp pub r := rfl

theorem col6039 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6039 fr pp pub r = Specie.Machines.ColBuilder.c6039 fr pp pub r := rfl

theorem col6040 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6040 fr pp pub r = Specie.Machines.ColBuilder.c6040 fr pp pub r := rfl

theorem col6041 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6041 fr pp pub r = Specie.Machines.ColBuilder.c6041 fr pp pub r := rfl

theorem col6042 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6042 fr pp pub r = Specie.Machines.ColBuilder.c6042 fr pp pub r := rfl

theorem col6043 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6043 fr pp pub r = Specie.Machines.ColBuilder.c6043 fr pp pub r := rfl

theorem col6044 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6044 fr pp pub r = Specie.Machines.ColBuilder.c6044 fr pp pub r := rfl

theorem col6045 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6045 fr pp pub r = Specie.Machines.ColBuilder.c6045 fr pp pub r := rfl

theorem col6046 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6046 fr pp pub r = Specie.Machines.ColBuilder.c6046 fr pp pub r := rfl

theorem col6047 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6047 fr pp pub r = Specie.Machines.ColBuilder.c6047 fr pp pub r := rfl

theorem col6048 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6048 fr pp pub r = Specie.Machines.ColBuilder.c6048 fr pp pub r := rfl

theorem col6049 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6049 fr pp pub r = Specie.Machines.ColBuilder.c6049 fr pp pub r := rfl

theorem col6050 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6050 fr pp pub r = Specie.Machines.ColBuilder.c6050 fr pp pub r := rfl

theorem col6051 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6051 fr pp pub r = Specie.Machines.ColBuilder.c6051 fr pp pub r := rfl

theorem col6052 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 6052 fr pp pub r = Specie.Machines.ColBuilder.c6052 fr pp pub r := rfl

theorem bits16 (v : Int) : 0 + (v / 1 % 2) * 1 + (v / 2 % 2) * 2 + (v / 4 % 2) * 4 + (v / 8 % 2) * 8 + (v / 16 % 2) * 16 + (v / 32 % 2) * 32 + (v / 64 % 2) * 64 + (v / 128 % 2) * 128 + (v / 256 % 2) * 256 + (v / 512 % 2) * 512 + (v / 1024 % 2) * 1024 + (v / 2048 % 2) * 2048 + (v / 4096 % 2) * 4096 + (v / 8192 % 2) * 8192 + (v / 16384 % 2) * 16384 + (v / 32768 % 2) * 32768 = v % 65536 := by omega

theorem lowsum (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat)
    (hf : (fr r 4374 * pp r 0) = 0 ∨ (fr r 4374 * pp r 0) = 1) :
    0 + Specie.Machines.ColBuilder.c6019 fr pp pub r * 1 + Specie.Machines.ColBuilder.c6020 fr pp pub r * 2 + Specie.Machines.ColBuilder.c6021 fr pp pub r * 4 + Specie.Machines.ColBuilder.c6022 fr pp pub r * 8 + Specie.Machines.ColBuilder.c6023 fr pp pub r * 16 + Specie.Machines.ColBuilder.c6024 fr pp pub r * 32 + Specie.Machines.ColBuilder.c6025 fr pp pub r * 64 + Specie.Machines.ColBuilder.c6026 fr pp pub r * 128 + Specie.Machines.ColBuilder.c6027 fr pp pub r * 256 + Specie.Machines.ColBuilder.c6028 fr pp pub r * 512 + Specie.Machines.ColBuilder.c6029 fr pp pub r * 1024 + Specie.Machines.ColBuilder.c6030 fr pp pub r * 2048 + Specie.Machines.ColBuilder.c6031 fr pp pub r * 4096 + Specie.Machines.ColBuilder.c6032 fr pp pub r * 8192 + Specie.Machines.ColBuilder.c6033 fr pp pub r * 16384 + Specie.Machines.ColBuilder.c6034 fr pp pub r * 32768 = (fr r 4374 * pp r 0) * ((fr r 0 - 21084 + 65536 * Specie.Machines.ColBuilder.c6051 fr pp pub r) % 65536) := by
  simp only [Specie.Machines.ColBuilder.c6019, Specie.Machines.ColBuilder.c6020, Specie.Machines.ColBuilder.c6021, Specie.Machines.ColBuilder.c6022, Specie.Machines.ColBuilder.c6023, Specie.Machines.ColBuilder.c6024, Specie.Machines.ColBuilder.c6025, Specie.Machines.ColBuilder.c6026, Specie.Machines.ColBuilder.c6027, Specie.Machines.ColBuilder.c6028, Specie.Machines.ColBuilder.c6029, Specie.Machines.ColBuilder.c6030, Specie.Machines.ColBuilder.c6031, Specie.Machines.ColBuilder.c6032, Specie.Machines.ColBuilder.c6033, Specie.Machines.ColBuilder.c6034]
  rcases hf with hf | hf
  · simp [hf]
  · simp only [hf, one_mul]; exact bits16 _

theorem highsum (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat)
    (hf : (fr r 4374 * pp r 0) = 0 ∨ (fr r 4374 * pp r 0) = 1) :
    0 + Specie.Machines.ColBuilder.c6035 fr pp pub r * 1 + Specie.Machines.ColBuilder.c6036 fr pp pub r * 2 + Specie.Machines.ColBuilder.c6037 fr pp pub r * 4 + Specie.Machines.ColBuilder.c6038 fr pp pub r * 8 + Specie.Machines.ColBuilder.c6039 fr pp pub r * 16 + Specie.Machines.ColBuilder.c6040 fr pp pub r * 32 + Specie.Machines.ColBuilder.c6041 fr pp pub r * 64 + Specie.Machines.ColBuilder.c6042 fr pp pub r * 128 + Specie.Machines.ColBuilder.c6043 fr pp pub r * 256 + Specie.Machines.ColBuilder.c6044 fr pp pub r * 512 + Specie.Machines.ColBuilder.c6045 fr pp pub r * 1024 + Specie.Machines.ColBuilder.c6046 fr pp pub r * 2048 + Specie.Machines.ColBuilder.c6047 fr pp pub r * 4096 + Specie.Machines.ColBuilder.c6048 fr pp pub r * 8192 + Specie.Machines.ColBuilder.c6049 fr pp pub r * 16384 + Specie.Machines.ColBuilder.c6050 fr pp pub r * 32768 = (fr r 4374 * pp r 0) * ((fr r 1 - Specie.Machines.ColBuilder.c6051 fr pp pub r + 65536 * Specie.Machines.ColBuilder.c6052 fr pp pub r) % 65536) := by
  simp only [Specie.Machines.ColBuilder.c6035, Specie.Machines.ColBuilder.c6036, Specie.Machines.ColBuilder.c6037, Specie.Machines.ColBuilder.c6038, Specie.Machines.ColBuilder.c6039, Specie.Machines.ColBuilder.c6040, Specie.Machines.ColBuilder.c6041, Specie.Machines.ColBuilder.c6042, Specie.Machines.ColBuilder.c6043, Specie.Machines.ColBuilder.c6044, Specie.Machines.ColBuilder.c6045, Specie.Machines.ColBuilder.c6046, Specie.Machines.ColBuilder.c6047, Specie.Machines.ColBuilder.c6048, Specie.Machines.ColBuilder.c6049, Specie.Machines.ColBuilder.c6050]
  rcases hf with hf | hf
  · simp [hf]
  · simp only [hf, one_mul]; exact bits16 _

theorem lock_floor_alg {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row)
    (hf01 : ∀ r, (fr r 4374 * pp r 0) = 0 ∨ (fr r 4374 * pp r 0) = 1)
    (hwin : ∀ r, (fr r 4374 * pp r 0) = 1 → (0 ≤ fr r 0 ∧ fr r 0 ≤ 65535) ∧ (0 ≤ fr r 1 ∧ fr r 1 ≤ 65535) ∧ 21084 ≤ fr r 0 + 65536 * fr r 1) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub)
      [Specie.Extracted.LockFloor.ogc0, Specie.Extracted.LockFloor.ogc1, Specie.Extracted.LockFloor.ogc2] := by
  have hP : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  have mc : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).main r c = col c fr pp pub r := fun _ _ => rfl
  have mp : ∀ r c, (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pp r c = pp r c := fun _ _ => rfl
  intro g hg
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · intro r hr
    have hf := hf01 r
    have hw := hwin r
    simp only [Specie.Extracted.LockFloor.ogc0, mc, hP, col6019, col6020, col6021, col6022, col6023, col6024, col6025, col6026, col6027, col6028, col6029, col6030, col6031, col6032, col6033, col6034, col6035, col6036, col6037, col6038, col6039, col6040, col6041, col6042, col6043, col6044, col6045, col6046, col6047, col6048, col6049, col6050, col6051, col6052, amt_col0, amt_col1, col_unb4374, mp]
    try rw [lowsum fr pp pub r hf]
    try rw [highsum fr pp pub r hf]
    simp only [Specie.Machines.ColBuilder.c6051, Specie.Machines.ColBuilder.c6052]
    rcases hf with hf | hf
    · simp [hf]
    · obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩, hamt⟩ := hw hf
      simp only [hf, one_mul]
      by_cases hb1 : fr r 0 < 21084 <;> by_cases hb2 : fr r 1 - 1 < 0 <;> by_cases hb3 : fr r 1 - 0 < 0 <;> simp [hb1, hb2, hb3] <;> omega
  · intro r hr
    have hf := hf01 r
    have hw := hwin r
    simp only [Specie.Extracted.LockFloor.ogc1, mc, hP, col6019, col6020, col6021, col6022, col6023, col6024, col6025, col6026, col6027, col6028, col6029, col6030, col6031, col6032, col6033, col6034, col6035, col6036, col6037, col6038, col6039, col6040, col6041, col6042, col6043, col6044, col6045, col6046, col6047, col6048, col6049, col6050, col6051, col6052, amt_col0, amt_col1, col_unb4374, mp]
    try rw [lowsum fr pp pub r hf]
    try rw [highsum fr pp pub r hf]
    simp only [Specie.Machines.ColBuilder.c6051, Specie.Machines.ColBuilder.c6052]
    rcases hf with hf | hf
    · simp [hf]
    · obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩, hamt⟩ := hw hf
      simp only [hf, one_mul]
      by_cases hb1 : fr r 0 < 21084 <;> by_cases hb2 : fr r 1 - 1 < 0 <;> by_cases hb3 : fr r 1 - 0 < 0 <;> simp [hb1, hb2, hb3] <;> omega
  · intro r hr
    have hf := hf01 r
    have hw := hwin r
    simp only [Specie.Extracted.LockFloor.ogc2, mc, hP, col6019, col6020, col6021, col6022, col6023, col6024, col6025, col6026, col6027, col6028, col6029, col6030, col6031, col6032, col6033, col6034, col6035, col6036, col6037, col6038, col6039, col6040, col6041, col6042, col6043, col6044, col6045, col6046, col6047, col6048, col6049, col6050, col6051, col6052, amt_col0, amt_col1, col_unb4374, mp]
    try rw [lowsum fr pp pub r hf]
    try rw [highsum fr pp pub r hf]
    simp only [Specie.Machines.ColBuilder.c6051, Specie.Machines.ColBuilder.c6052]
    rcases hf with hf | hf
    · simp [hf]
    · obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩, hamt⟩ := hw hf
      simp only [hf, one_mul]
      by_cases hb1 : fr r 0 < 21084 <;> by_cases hb2 : fr r 1 - 1 < 0 <;> by_cases hb3 : fr r 1 - 0 < 0 <;> simp [hb1, hb2, hb3] <;> omega

end Specie.Block.LockFloorAlg
