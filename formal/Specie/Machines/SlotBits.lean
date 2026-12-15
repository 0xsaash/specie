import Specie.Machines.WitnessSel
import Mathlib.Tactic

/-!
Shows that the placement accumulator reads the slot index from the path bits.
Summing the path bits bit(start+i)*2^i over m rows recovers (slot / 2^off) % 2^m when row start+i
carries bit off+i of the slot. Consequently IDXLO_W and IDXHI_W are the slot's two limbs
(slot % 65536 and slot / 65536) on a placing segment, and 0 on a lock or register tail.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.SlotBits

open Specie.Machines.WitnessSel Specie.Gen.WitnessBool

theorem accBits_slot (b : Nat → Bool) (start slot off M : Nat)
    (hb : ∀ i, i < M → b (start + i) = decide ((slot / 2 ^ (off + i)) % 2 = 1)) :
    ∀ m, m ≤ M → accBits b start m = (slot / 2 ^ off) % 2 ^ m := by
  intro m
  induction m with
  | zero => intro _; simp [accBits, Nat.mod_one]
  | succ m ih =>
    intro hm
    rw [accBits, ih (by omega), Nat.mod_pow_succ]
    have hdiv : slot / 2 ^ off / 2 ^ m = slot / 2 ^ (off + m) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hbit := hb m (by omega)
    rw [hdiv]
    simp only [bitN, hbit]
    by_cases h : (slot / 2 ^ (off + m)) % 2 = 1
    · simp [h]
    · have : (slot / 2 ^ (off + m)) % 2 = 0 := by omega
      simp [this]

theorem seg_div (h j i : Nat) (hi : i < h) : (j * h + i) / h = j := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; rfl

theorem seg_mod (h j i : Nat) (hi : i < h) : (j * h + i) % h = i := by
  rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi

/-- The path bits of a placing segment: row j*h + 2 + i carries bit i of the slot. -/
theorem pbit_slot (s : SelData) (ss : List Specie.Protocol.ExecLink.OpSpec) (h j : Nat) (a : Specie.Protocol.ExecLink.OpSpec)
    (ha : ss[j]? = some a) (hh : 2 ≤ h)
    (hbit : ∀ r, hasBlockSlot ss h r = true → s.pBIT r = slotBit ss h r)
    (hbs : hasBlockSlot ss h (j * h) = true) (i : Nat) (hi : 2 + i < h) :
    s.pBIT (j * h + 2 + i) = decide ((a.slot / 2 ^ i) % 2 = 1) := by
  have e : j * h + 2 + i = j * h + (2 + i) := by omega
  have hd := seg_div h j (2 + i) hi
  have hm := seg_mod h j (2 + i) hi
  have hbs' : hasBlockSlot ss h (j * h + 2 + i) = true := by
    simp only [hasBlockSlot, e, hd] at hbs ⊢
    rw [Nat.mul_div_cancel _ (by omega)] at hbs
    exact hbs
  rw [hbit _ hbs']
  simp only [slotBit, segSlot, e, hd, hm, ha]
  simp

/-- A segment's SOPW flag on its last row is 1 for a placing op and 0 for a lock or register. -/
theorem sopw_val (s : SelData) (ss : List Specie.Protocol.ExecLink.OpSpec) (h j ncb : Nat) (a : Specie.Protocol.ExecLink.OpSpec)
    (ha : ss[j]? = some a) (hh : 2 ≤ h) (hp : opPreds (otOf ss h) s)
    (hscb : s.pSCB2 = fun r => decide (r / h = 1 ∧ 2 ≤ ncb)) (hj1 : 1 ≤ j) (hn : ncb ≤ j) (hn2 : ncb ≤ 2) (hop : a.op ≤ 5) :
    sopwAt s h (j * h + (h - 1)) = if a.op = 3 ∨ a.op = 5 then 0 else 1 := by
  obtain ⟨-, -, -, hL, hG, -, hA⟩ := hp
  have hd := seg_div h j (h - 1) (by omega)
  have ot : otOf ss h (j * h + (h - 1)) = some a.op := by simp [otOf, hd, ha]
  have e1 : ¬ (j * h + (h - 1) < h) := by
    have : h ≤ j * h := Nat.le_mul_of_pos_left h hj1
    omega
  have e2 : s.pSCB2 (j * h + (h - 1)) = false := by
    rw [hscb]; simp only [hd]; simp; omega
  simp only [sopwAt, e1, e2, hA, hL, hG, ot]
  obtain ⟨k, hk⟩ : ∃ k, a.op = k := ⟨_, rfl⟩
  rw [hk] at hop ⊢
  interval_cases k <;> simp

/-- IDXLO_W and IDXHI_W equal the slot's low and high limbs on every segment from ncb on. -/
theorem place_lanes (s : SelData) (ss : List Specie.Protocol.ExecLink.OpSpec) (h j ncb : Nat) (a : Specie.Protocol.ExecLink.OpSpec)
    (ha : ss[j]? = some a) (hh : 19 ≤ h) (hp : opPreds (otOf ss h) s)
    (hbit : ∀ r, hasBlockSlot ss h r = true → s.pBIT r = slotBit ss h r)
    (hscb : s.pSCB2 = fun r => decide (r / h = 1 ∧ 2 ≤ ncb)) (hj1 : 1 ≤ j) (hn : ncb ≤ j) (hn2 : ncb ≤ 2)
    (hop : a.op ≤ 5) (hcb : a.op = 1 → 1 ≤ a.txi) (hs35 : (a.op = 3 ∨ a.op = 5) → a.slot = 0)
    (hcap : a.op ≠ 3 → a.op ≠ 5 → a.slot < 2 ^ (h - 2)) (i : Nat) (hi : i < h) :
    placeLoW s h (j * h + i) = ((a.slot % 65536 : Nat) : Int) ∧ placeHiW s h (j * h + i) = ((a.slot / 65536 : Nat) : Int) := by
  have hdi := seg_div h j i hi
  have hsw := sopw_val s ss h j ncb a ha (by omega) hp hscb hj1 hn hn2 hop
  simp only [placeLoW, placeHiW, hdi, hsw]
  by_cases h35 : a.op = 3 ∨ a.op = 5
  · have := hs35 h35
    simp [h35, this]
  · have hn3 : a.op ≠ 3 := fun h' => h35 (Or.inl h')
    have hn5 : a.op ≠ 5 := fun h' => h35 (Or.inr h')
    have hbs : hasBlockSlot ss h (j * h) = true := by
      simp only [hasBlockSlot, Nat.mul_div_cancel _ (by omega : 0 < h), ha]
      have := hcb
      simp; omega
    have hcap' := hcap hn3 hn5
    have lo := accBits_slot s.pBIT (j * h + 2) a.slot 0 16 (fun i hi => by
      have := pbit_slot s ss h j a ha (by omega) hbit hbs i (by omega)
      simpa [Nat.zero_add] using this) 16 (le_refl _)
    have hi' := accBits_slot s.pBIT (j * h + 18) a.slot 16 (h - 18) (fun i hi => by
      have := pbit_slot s ss h j a ha (by omega) hbit hbs (16 + i) (by omega)
      have e : j * h + 2 + (16 + i) = j * h + 18 + i := by omega
      rw [e] at this; exact this) (h - 18) (le_refl _)
    have hlt : a.slot / 2 ^ 16 < 2 ^ (h - 18) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc a.slot < 2 ^ (h - 2) := hcap'
        _ = 2 ^ (h - 18) * 2 ^ 16 := by rw [← pow_add]; congr 1; omega
    rw [lo, hi', Nat.mod_eq_of_lt hlt]
    simp [h35]

end Specie.Machines.SlotBits
