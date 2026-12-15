
import Specie.Machines.ColBuilder
import Specie.Machines.LayoutJoint
import Specie.Machines.LockAuth
import Specie.Machines.MsgLane
import Specie.Block.MsgWeld
import Specie.Machines.SigLanes
import Specie.Machines.WotsPacking

/-!
Batch message family: the message sponge, message-set digest and their welds, on the construction.
Sections: `Sponge` (per-group packed words and the sponge state `MACC`), `SetDigest` (the gated
fold `MSDL` of the groups' messages), `GroupMessage` (a real group's final sponge state is the
message its signature verifies), `BlockLeaves` (the block's message leaves are the inputs'
transaction messages in block order) and `Welds` (the 12 gates `BatchMsg.ogc62..73`).
Together they show the public message digest is the fold of the block's transaction messages.
-/



set_option maxHeartbeats 4000000

namespace Specie.Block.BatchMsg.Sponge

open Specie.Machines.ColBuilder

variable {segs h n : Nat} {fr : Nat → Row} {pub : Row}

def dg (fr : Nat → Row) (r : Nat) : Int := fr r 6860 + fr r 6861 * 2

theorem pp49_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 49 = if r < n * 256 ∧ r % 256 < 128 ∧ r % 256 % 8 ≠ 7 then 1 else 0 := rfl
theorem pp50_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 50 = if r < n * 256 ∧ r % 256 < 128 then ((4 ^ (r % 256 % 8) : Nat) : Int) else 0 := rfl
theorem pp52_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 52 = if r < n * 256 ∧ r % 256 < 128 ∧ r % 256 % 8 = 7 then 1 else 0 := rfl

theorem wacc_step (r : Nat) (hr : r < n * 256) (hl : r % 256 < 128) (hk : r % 256 % 8 ≠ 7) :
    c7333 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1)
      = c7333 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r + dg fr r * ((4 ^ (r % 256 % 8) : Nat) : Int) := by
  simp only [c7333, pp49_val, pp50_val, if_pos (show r < n * 256 ∧ r % 256 < 128 ∧ r % 256 % 8 ≠ 7 from ⟨hr, hl, hk⟩),
    if_pos (show r < n * 256 ∧ r % 256 < 128 from ⟨hr, hl⟩), dg]
  ring

theorem wacc_reset (r : Nat) (h0 : Specie.Machines.LayoutJoint.ppAll segs h n r 49 = 0) :
    c7333 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1) = 0 := by
  simp only [c7333, h0]; ring

theorem wacc_start (g j : Nat) (hj : j < 16) (hg : g < n) :
    c7333 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 8 * j) = 0 := by
  rcases Nat.eq_zero_or_pos (g * 256 + 8 * j) with h0 | hpos
  · rw [h0]; rfl
  · obtain ⟨p, hp⟩ : ∃ p, g * 256 + 8 * j = p + 1 := ⟨g * 256 + 8 * j - 1, by omega⟩
    rw [hp]
    apply wacc_reset
    rw [pp49_val, if_neg]
    rintro ⟨-, h1, h2⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have : p = g * 256 - 1 := by omega
      have hg0 : 1 ≤ g := by omega
      have : p % 256 = 255 := by omega
      omega
    · have : p % 256 = 8 * j - 1 := by omega
      omega

/-- After k advance rows of word j of group g, `WACC` is the partial packed sum. -/
theorem wacc_word (g j : Nat) (hj : j < 16) (hg : g < n) :
    ∀ k, k ≤ 7 → c7333 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 8 * j + k)
      = ((List.range k).map (fun m => dg fr (g * 256 + 8 * j + m) * ((4 ^ m : Nat) : Int))).sum := by
  intro k
  induction k with
  | zero => intro _; simpa using wacc_start (fr := fr) (pub := pub) (segs := segs) (h := h) g j hj hg
  | succ k ih =>
    intro hk
    have e : g * 256 + 8 * j + (k + 1) = (g * 256 + 8 * j + k) + 1 := by omega
    have hlt : g * 256 + 8 * j + k < n * 256 := by
      have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
      rw [Nat.succ_mul] at this; omega
    have hm : (g * 256 + 8 * j + k) % 256 = 8 * j + k := by omega
    rw [e, wacc_step (g * 256 + 8 * j + k) hlt (by omega) (by omega), ih (by omega), List.range_succ, List.map_append, List.sum_append]
    have hm8 : (g * 256 + 8 * j + k) % 256 % 8 = k := by omega
    rw [hm8]
    simp

def wordAt (fr : Nat → Row) (g j : Nat) : Int := ((List.range 8).map (fun m => dg fr (g * 256 + 8 * j + m) * ((4 ^ m : Nat) : Int))).sum

/-- `WORD` on a word-end row is the packed word. -/
theorem word_end (g j : Nat) (hj : j < 16) (hg : g < n) :
    c7334 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 8 * j + 7) = wordAt fr g j := by
  have hlt : g * 256 + 8 * j + 7 < n * 256 := by
    have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
    rw [Nat.succ_mul] at this; omega
  have hm : (g * 256 + 8 * j + 7) % 256 = 8 * j + 7 := by omega
  have hm8 : (g * 256 + 8 * j + 7) % 256 % 8 = 7 := by omega
  have w := wacc_word (fr := fr) (pub := pub) (segs := segs) (h := h) g j hj hg 7 le_rfl
  have p52 : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 8 * j + 7) 52 = 1 := by
    rw [pp52_val, if_pos ⟨hlt, by omega, hm8⟩]
  have p50 : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 8 * j + 7) 50 = ((4 ^ 7 : Nat) : Int) := by
    rw [pp50_val, if_pos ⟨hlt, by omega⟩, hm8]
  simp only [c7334, p52, p50]
  rw [w]
  unfold wordAt
  simp [List.range_succ, dg]
  ring

theorem macc_next (r k : Nat) (hk : k < 12) :
    col (7336 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1)
      = Specie.Machines.LayoutJoint.ppAll segs h n r 52 * fr r (7539 + k)
        + (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 52) * (Specie.Machines.LayoutJoint.ppAll segs h n r 49 * col (7336 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) := by
  interval_cases k <;> rfl

def maccW (fr : Nat → Row) (pp : Nat → Row) (pub : Row) (r : Nat) : Specie.Machines.LockAuth.Word := fun i => col (7336 + i.val) fr pp pub r

theorem macc_start (g : Nat) (hg : g < n) :
    maccW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256) = Specie.Machines.LockAuth.ZERO := by
  funext i
  rcases Nat.eq_zero_or_pos (g * 256) with h0 | hpos
  · rw [h0]; show col (7336 + i.val) _ _ _ 0 = _
    have := i.isLt
    interval_cases (i.val) <;> rfl
  · obtain ⟨p, hp⟩ : ∃ p, g * 256 = p + 1 := ⟨g * 256 - 1, by omega⟩
    show col (7336 + i.val) _ _ _ (g * 256) = _
    rw [hp, macc_next _ _ i.isLt]
    have hg1 : 1 ≤ g := by omega
    have hp255 : p % 256 = 255 := by omega
    have a : Specie.Machines.LayoutJoint.ppAll segs h n p 52 = 0 := by rw [pp52_val, if_neg]; rintro ⟨-, h1, -⟩; omega
    have b : Specie.Machines.LayoutJoint.ppAll segs h n p 49 = 0 := by rw [pp49_val, if_neg]; rintro ⟨-, h1, -⟩; omega
    rw [a, b]; simp [Specie.Machines.LockAuth.ZERO]

theorem macc_hold (g j : Nat) (hj : j < 16) (hg : g < n) :
    ∀ k, k ≤ 7 → maccW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 8 * j + k)
      = maccW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 8 * j) := by
  intro k
  induction k with
  | zero => intro _; rw [Nat.add_zero]
  | succ k ih =>
    intro hk
    have hlt : g * 256 + 8 * j + k < n * 256 := by
      have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
      rw [Nat.succ_mul] at this; omega
    have hm8 : (g * 256 + 8 * j + k) % 256 % 8 = k := by omega
    have a : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 8 * j + k) 52 = 0 := by
      rw [pp52_val, if_neg]; rintro ⟨-, -, h2⟩; omega
    have b : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 8 * j + k) 49 = 1 := by
      rw [pp49_val, if_pos]; exact ⟨hlt, by omega, by omega⟩
    rw [← ih (by omega)]
    funext i
    show col (7336 + i.val) _ _ _ (g * 256 + 8 * j + (k + 1)) = col (7336 + i.val) _ _ _ (g * 256 + 8 * j + k)
    rw [show g * 256 + 8 * j + (k + 1) = (g * 256 + 8 * j + k) + 1 by omega, macc_next _ _ i.isLt, a, b]
    ring

/-- At word j's first row `MACC` is the P-fold of the first j packed words, given a faithful perm. -/
theorem macc_words
    (hmsp : ∀ r, r < n * 256 → (fun i : Fin 12 => fr r (7539 + i.val))
      = Specie.Poseidon2.PZ (maccW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
          (Specie.Machines.MsgLane.single (c7334 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)))
    (g : Nat) (hg : g < n) :
    ∀ j, j ≤ 16 → maccW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 8 * j)
      = ((List.range j).map (wordAt fr g)).foldl (fun A w => Specie.Poseidon2.PZ A (Specie.Machines.MsgLane.single w)) Specie.Machines.LockAuth.ZERO := by
  intro j
  induction j with
  | zero => intro _; simpa using macc_start (fr := fr) (pub := pub) (segs := segs) (h := h) g hg
  | succ j ih =>
    intro hj
    have hlt : g * 256 + 8 * j + 7 < n * 256 := by
      have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
      rw [Nat.succ_mul] at this; omega
    have hm8 : (g * 256 + 8 * j + 7) % 256 % 8 = 7 := by omega
    have a : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 8 * j + 7) 52 = 1 := by
      rw [pp52_val, if_pos]; exact ⟨hlt, by omega, hm8⟩
    have we := word_end (fr := fr) (pub := pub) (segs := segs) (h := h) g j (by omega) hg
    have hold := macc_hold (fr := fr) (pub := pub) (segs := segs) (h := h) g j (by omega) hg 7 le_rfl
    have hp := hmsp (g * 256 + 8 * j + 7) hlt
    rw [List.range_succ, List.map_append, List.foldl_append, ← ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [← we, ← hold, ← hp]
    funext i
    show col (7336 + i.val) _ _ _ (g * 256 + 8 * (j + 1)) = _
    rw [show g * 256 + 8 * (j + 1) = (g * 256 + 8 * j + 7) + 1 by omega, macc_next _ _ i.isLt, a]
    ring

end Specie.Block.BatchMsg.Sponge



set_option maxHeartbeats 4000000

namespace Specie.Block.BatchMsg.SetDigest

open Specie.Machines.ColBuilder Specie.Block.BatchMsg.Sponge

variable {segs h n : Nat} {fr : Nat → Row} {pub : Row}

theorem pp53_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 53 = if r < n * 256 ∧ r % 256 = 127 then 1 else 0 := rfl
theorem pp54_val (r : Nat) : Specie.Machines.LayoutJoint.ppAll segs h n r 54 = if r = (n - 1) * 256 + 127 then 1 else 0 := rfl

def msdlW (fr : Nat → Row) (pp : Nat → Row) (pub : Row) (r : Nat) : Specie.Machines.LockAuth.Word := fun i => col (7563 + i.val) fr pp pub r

theorem msdl_next (r k : Nat) (hk : k < 12) :
    col (7563 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1)
      = Specie.Machines.LayoutJoint.ppAll segs h n r 53 * (fr r 8005 * fr r (7766 + k) + (1 - fr r 8005) * col (7563 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
        + (1 - Specie.Machines.LayoutJoint.ppAll segs h n r 53) * col (7563 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := by
  interval_cases k <;> rfl

def foldMsg (ir : Nat → Int) (m : Nat → Specie.Machines.LockAuth.Word) : Nat → Specie.Machines.LockAuth.Word
  | 0 => Specie.Machines.LockAuth.ZERO
  | g + 1 => if ir g = 1 then Specie.Poseidon2.PZ (foldMsg ir m g) (m g) else foldMsg ir m g

theorem msdl_hold (r : Nat) (h0 : Specie.Machines.LayoutJoint.ppAll segs h n r 53 = 0) :
    msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r + 1) = msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r := by
  funext i
  show col (7563 + i.val) _ _ _ (r + 1) = col (7563 + i.val) _ _ _ r
  rw [msdl_next _ _ i.isLt, h0]; ring

theorem msdl_hold_span (a : Nat) : ∀ d, (∀ r, a ≤ r → r < a + d → Specie.Machines.LayoutJoint.ppAll segs h n r 53 = 0) →
    msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (a + d) = msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub a := by
  intro d
  induction d with
  | zero => intro _; rw [Nat.add_zero]
  | succ d ih =>
    intro hz
    rw [← Nat.add_assoc, msdl_hold _ (hz _ (by omega) (by omega)), ih (fun r h1 h2 => hz r h1 (by omega))]

theorem pp53_off (g l : Nat) (hl : l ≠ 127) (hl2 : l < 256) : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + l) 53 = 0 := by
  rw [pp53_val, if_neg]; rintro ⟨-, h2⟩; omega

theorem pp53_on (g : Nat) (hg : g < n) : Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 127) 53 = 1 := by
  rw [pp53_val, if_pos]
  refine ⟨?_, by omega⟩
  have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
  rw [Nat.succ_mul] at this; omega

/-- At group g's first row `MSDL` is the gated fold of the earlier groups' messages. -/
theorem msdl_fold (ir : Nat → Int) (m : Nat → Specie.Machines.LockAuth.Word)
    (hir : ∀ g, g < n → fr (g * 256 + 127) 8005 = ir g) (hb : ∀ g, g < n → ir g = 0 ∨ ir g = 1)
    (hmsd : ∀ g, g < n → (fun i : Fin 12 => fr (g * 256 + 127) (7766 + i.val))
      = Specie.Poseidon2.PZ (msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 127)) (m g)) :
    ∀ g, g ≤ n → msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256) = foldMsg ir m g := by
  intro g
  induction g with
  | zero =>
    intro _
    funext i
    show col (7563 + i.val) _ _ _ 0 = _
    have := i.isLt
    interval_cases (i.val) <;> rfl
  | succ g ih =>
    intro hg
    have hgn : g < n := by omega
    have e1 : msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 127) = msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256) := by
      have := msdl_hold_span (fr := fr) (pub := pub) (segs := segs) (h := h) (n := n) (g * 256) 127
        (fun r h1 h2 => by
          have : r = g * 256 + (r - g * 256) := by omega
          rw [this]; exact pp53_off g _ (by omega) (by omega))
      exact this
    have e2 : msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 128) = foldMsg ir m (g + 1) := by
      funext i
      show col (7563 + i.val) _ _ _ (g * 256 + 128) = _
      rw [show g * 256 + 128 = (g * 256 + 127) + 1 by omega, msdl_next _ _ i.isLt, pp53_on g hgn, hir g hgn]
      have hp := congrFun (hmsd g hgn) i
      show _ = (foldMsg ir m (g + 1)) i
      unfold foldMsg
      rcases hb g hgn with h0 | h1
      · rw [h0]; simp
        exact congrFun (e1.trans (ih (by omega))) i
      · rw [h1]; simp
        rw [hp, e1, ih (by omega)]
    have e3 := msdl_hold_span (fr := fr) (pub := pub) (segs := segs) (h := h) (n := n) (g * 256 + 128) 128
      (fun r h1 h2 => by
        have : r = g * 256 + (r - g * 256) := by omega
        rw [this]; exact pp53_off g _ (by omega) (by omega))
    rw [show (g + 1) * 256 = g * 256 + 128 + 128 by omega, e3, e2]

/-- The weld expression at the last group's message row is the gated fold of all n groups. -/
theorem msg_weld (ir : Nat → Int) (m : Nat → Specie.Machines.LockAuth.Word) (hn : 1 ≤ n)
    (hir : ∀ g, g < n → fr (g * 256 + 127) 8005 = ir g) (hb : ∀ g, g < n → ir g = 0 ∨ ir g = 1)
    (hmsd : ∀ g, g < n → (fun i : Fin 12 => fr (g * 256 + 127) (7766 + i.val))
      = Specie.Poseidon2.PZ (msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 127)) (m g)) (k : Nat) (hk : k < 12) :
    fr ((n - 1) * 256 + 127) 8005 * fr ((n - 1) * 256 + 127) (7766 + k)
      + (1 - fr ((n - 1) * 256 + 127) 8005) * col (7563 + k) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((n - 1) * 256 + 127)
      = foldMsg ir m n ⟨k, hk⟩ := by
  obtain ⟨g, rfl⟩ : ∃ g, n = g + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hgn : g < g + 1 := by omega
  have e1 : msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h (g + 1)) pub (g * 256 + 127) = msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h (g + 1)) pub (g * 256) :=
    msdl_hold_span (fr := fr) (pub := pub) (segs := segs) (h := h) (n := g + 1) (g * 256) 127
      (fun r h1 h2 => by
        have : r = g * 256 + (r - g * 256) := by omega
        rw [this]; exact pp53_off g _ (by omega) (by omega))
  have ef := msdl_fold ir m hir hb hmsd g (by omega)
  have hp := congrFun (hmsd g hgn) ⟨k, hk⟩
  have hl := congrFun (e1.trans ef) ⟨k, hk⟩
  simp only [msdlW] at hl
  rw [hir g hgn]
  unfold foldMsg
  rcases hb g hgn with h0 | h1
  · rw [h0]; simp; exact hl
  · rw [h1]; simp; rw [hp, e1.trans ef]

end Specie.Block.BatchMsg.SetDigest


set_option maxRecDepth 100000

set_option maxHeartbeats 4000000

namespace Specie.Block.BatchMsg.GroupMessage

open Specie.Machines.ColBuilder Specie.Block.BatchMsg.Sponge Specie.Block.BatchMsg.SetDigest Specie.Machines.SigLanes Specie.Protocol.SigVerifyInst Specie.Gen.WitnessBool Specie.Machines.WitnessOf

variable {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Row}

theorem pk_eq (d : Nat → Int) (wb m : Nat) : Specie.Machines.WotsPacking.pk d wb m = ((List.range m).map (fun x => d (wb + x) * ((4 ^ x : Nat) : Int))).sum := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Specie.Machines.WotsPacking.pk, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem dg_row (sigs : List SigWitness) (hD0 : s.pMB_D0 = mbD0 sigs) (hD1 : s.pMB_D1 = mbD1 sigs) (r : Nat)
    (hch : r % 256 < 133) (hd : 0 ≤ (sigAt sigs r).digits (r % 256) ∧ (sigAt sigs r).digits (r % 256) ≤ 3) :
    dg (frOf (witOf s) wired) r = (sigAt sigs r).digits (r % 256) := by
  have e0 : frOf (witOf s) wired r 6860 = if s.pMB_D0 r then 1 else 0 := rfl
  have e1 : frOf (witOf s) wired r 6861 = if s.pMB_D1 r then 1 else 0 := rfl
  have hc : isChain r = true := by unfold isChain; simp [GROUP, CHAINS]; first | omega | exact decide_eq_true (by omega)
  unfold dg
  rw [e0, e1, hD0, hD1]
  unfold mbD0 mbD1
  rw [hc]
  simp only [Specie.Machines.SigLanes.GROUP]
  have key : ∀ x : Int, 0 ≤ x → x ≤ 3 → (if (true && decide (x % 2 = 1)) = true then (1 : Int) else 0)
      + (if (true && decide (x / 2 % 2 = 1)) = true then (1 : Int) else 0) * 2 = x := by
    intro x a b; interval_cases x <;> simp
  exact key _ hd.1 hd.2

theorem wordAt_eq (sigs : List SigWitness) (hD0 : s.pMB_D0 = mbD0 sigs) (hD1 : s.pMB_D1 = mbD1 sigs) (g : Nat) (sg : SigWitness)
    (hg : sigs[g]? = some sg) (hd : ∀ i, i < 133 → 0 ≤ sg.digits i ∧ sg.digits i ≤ 3) (j : Nat) (hj : j < 16) :
    wordAt (frOf (witOf s) wired) g j = Specie.Machines.WotsPacking.pk sg.digits (8 * j) 8 := by
  rw [pk_eq]
  unfold wordAt
  congr 1
  apply List.map_congr_left
  intro m hm
  rw [List.mem_range] at hm
  have hsa : sigAt sigs (g * 256 + 8 * j + m) = sg := by
    unfold Specie.Machines.SigLanes.sigAt Specie.Machines.SigLanes.GROUP
    rw [show (g * 256 + 8 * j + m) / 256 = g by omega, List.getD_eq_getElem?_getD, hg]; rfl
  have hmod : (g * 256 + 8 * j + m) % 256 = 8 * j + m := by omega
  rw [dg_row sigs hD0 hD1 _ (by omega) (by rw [hsa, hmod]; exact hd _ (by omega)), hsa, hmod]

theorem ir_val (sigs : List SigWitness) (hIR : s.pMB_IS_REAL = isReal sigs) (g : Nat) :
    frOf (witOf s) wired (g * 256 + 127) 8005 = if g < sigs.length then 1 else 0 := by
  have e : frOf (witOf s) wired (g * 256 + 127) 8005 = if s.pMB_IS_REAL (g * 256 + 127) then 1 else 0 := rfl
  rw [e, hIR]
  unfold isReal Specie.Machines.SigLanes.GROUP
  rw [show (g * 256 + 127) / 256 = g by omega]
  by_cases hg : g < sigs.length <;> simp [hg]

/-- The sponge's final state is the message the group's signature verifies. -/
theorem group_msg (sigs : List SigWitness) (hD0 : s.pMB_D0 = mbD0 sigs) (hD1 : s.pMB_D1 = mbD1 sigs)
    (hmsp : ∀ r, r < n * 256 → (fun i : Fin 12 => frOf (witOf s) wired r (7539 + i.val))
      = Specie.Poseidon2.PZ (maccW (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
          (Specie.Machines.MsgLane.single (c7334 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)))
    (g : Nat) (hgn : g < n) (sg : SigWitness) (hg : sigs[g]? = some sg) (owner mm : Specie.Machines.LockAuth.Word)
    (hv : VerifyReconstructed Specie.Poseidon2.PZ owner mm sg) :
    maccW (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 128) = mm := by
  have hd : ∀ i, i < 133 → 0 ≤ sg.digits i ∧ sg.digits i ≤ 3 := hv.2.2.1
  have hw := macc_words (fr := frOf (witOf s) wired) (pub := pub) (segs := segs) (h := h) hmsp g hgn 16 le_rfl
  rw [show g * 256 + 128 = g * 256 + 8 * 16 by omega, hw]
  have hm : (List.range 16).map (wordAt (frOf (witOf s) wired) g) = sg.words := by
    rw [hv.2.1]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact wordAt_eq sigs hD0 hD1 g sg hg hd j hj
  rw [hm, ← hv.1, List.foldl_map]

end Specie.Block.BatchMsg.GroupMessage



set_option maxHeartbeats 4000000

namespace Specie.Block.BatchMsg.BlockLeaves

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel

theorem flatMap_range_getElem {α β : Type} (l : List α) (F : α → List β) :
    (List.range l.length).flatMap (fun k => match l[k]? with | some x => F x | none => []) = l.flatMap F := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.flatMap_cons]
    rw [← ih]

theorem leaves_gen (dm : Nat → Nat → Int) (h : Nat) (w : OpSpec → Specie.Machines.LockAuth.Word) :
    ∀ ss : List OpSpec, (∀ j a, ss[j]? = some a → a.op = 0 → (fun k : Fin 12 => dm (j * h) k.val) = w a) →
      Specie.Block.MsgWeld.msgLeaves dm ss h = ss.filterMap (fun a => if a.op = 0 then some (w a) else none) := by
  intro ss
  induction ss using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton ss a ih =>
    intro hdm
    have ih' := ih (fun j b hj hb => hdm j b (by rw [List.getElem?_append_left (by exact (List.getElem?_eq_some_iff.1 hj).1)]; exact hj) hb)
    unfold Specie.Block.MsgWeld.msgLeaves at ih' ⊢
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append, List.filterMap_append]
    have e1 : (List.range ss.length).flatMap (fun j => if Specie.Block.OwnWeld.isDel (ss ++ [a])[j]? = true then [fun k : Fin 12 => dm (j * h) k.val] else [])
        = (List.range ss.length).flatMap (fun j => if Specie.Block.OwnWeld.isDel ss[j]? = true then [fun k : Fin 12 => dm (j * h) k.val] else []) := by
      apply List.flatMap_congr
      intro j hj
      rw [List.mem_range] at hj
      rw [List.getElem?_append_left hj]
    rw [e1, ih']
    congr 1
    simp only [List.flatMap_singleton, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    by_cases ha : a.op = 0
    · simp [Specie.Block.OwnWeld.isDel_some, ha]
      exact hdm ss.length a (by simp) ha
    · simp [Specie.Block.OwnWeld.isDel_some, ha]

theorem fm_const {α β : Type} (l : List α) (c : β) : l.filterMap (fun _ => some c) = List.replicate l.length c := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.filterMap_cons, ih, List.replicate_succ]

theorem fm_none {α β : Type} (l : List α) : l.filterMap (fun _ => (none : Option β)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.filterMap_cons, ih]

/-- The block's message leaves are one `Protocol.message` per input, in block order. -/
theorem leaves_block {Sig : Type} (Q : Params) (height : Int) (H : Prim) (b : Body Sig) (h : Nat) (hh : 0 < h) :
    Specie.Block.MsgWeld.msgLeaves (Specie.Machines.SigLanes.msgLaneTx Q height H b (segSpecsOf H b) h) (segSpecsOf H b) h
      = b.txs.flatMap (fun tx => tx.inputs.map (fun _ => message Q height H tx)) := by
  rw [leaves_gen _ h (fun a => Specie.Machines.SigLanes.txMsgOf Q height H b a.txi)]
  · unfold segSpecsOf opSpecs
    simp only [List.filterMap_append]
    have c1 : (b.coinbase.map (fun c => (⟨1, 0, 0, commit H c, commit H c, 0⟩ : OpSpec))).filterMap
        (fun a => if a.op = 0 then some (Specie.Machines.SigLanes.txMsgOf Q height H b a.txi) else none) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro a ha; rw [List.mem_map] at ha; obtain ⟨c, -, rfl⟩ := ha; simp
    have c2 : (b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec))).filterMap
        (fun a => if a.op = 0 then some (Specie.Machines.SigLanes.txMsgOf Q height H b a.txi) else none) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro a ha; rw [List.mem_map] at ha; obtain ⟨c, -, rfl⟩ := ha; simp
    have c3 : (b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec))).filterMap
        (fun a => if a.op = 0 then some (Specie.Machines.SigLanes.txMsgOf Q height H b a.txi) else none) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro a ha; rw [List.mem_map] at ha; obtain ⟨c, -, rfl⟩ := ha; simp
    rw [c1, c2, c3, List.nil_append, List.nil_append, List.append_nil]
    rw [List.filterMap_flatMap]
    rw [← flatMap_range_getElem b.txs (fun tx => tx.inputs.map (fun _ => message Q height H tx))]
    apply List.flatMap_congr
    intro k hk
    rw [List.mem_range] at hk
    obtain ⟨tx, htx⟩ : ∃ tx, b.txs[k]? = some tx := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [htx]
    simp only []
    unfold txSpecs
    obtain ⟨kind, ins, outs, fm, ex⟩ := tx
    cases kind <;> simp [List.filterMap_append, List.filterMap_map, Function.comp_def, Specie.Machines.SigLanes.txMsgOf, htx, fm_const, fm_none]
  · intro j a hj ha
    funext k
    unfold Specie.Machines.SigLanes.msgLaneTx
    rw [if_pos ⟨Nat.mul_mod_left _ _, by rw [Nat.mul_div_cancel _ hh, hj]; simp [ha]⟩, Nat.mul_div_cancel _ hh, hj]
    simp [Specie.Gen.PubOfBlock.lb, k.isLt]

end Specie.Block.BatchMsg.BlockLeaves



set_option maxHeartbeats 4000000

namespace Specie.Block.BatchMsg.Welds

open Specie.Machines.ColBuilder Specie.Block.BatchMsg.Sponge Specie.Block.BatchMsg.SetDigest Specie.Block.BatchMsg.GroupMessage Specie.Machines.SigLanes Specie.Protocol.SigVerifyInst Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Protocol

variable {Sig : Type}

theorem foldMsg_real (m : Nat → Specie.Machines.LockAuth.Word) (K n : Nat) (hK : K ≤ n) :
    foldMsg (fun g => if g < K then 1 else 0) m n = ((List.range K).map m).foldl Specie.Poseidon2.PZ Specie.Machines.LockAuth.ZERO := by
  have key : ∀ g, g ≤ n → foldMsg (fun g => if g < K then 1 else 0) m g = ((List.range (min g K)).map m).foldl Specie.Poseidon2.PZ Specie.Machines.LockAuth.ZERO := by
    intro g
    induction g with
    | zero => intro _; simp [foldMsg]
    | succ g ih =>
      intro hg
      unfold foldMsg
      by_cases hgk : g < K
      · rw [if_pos (by simp [hgk]), ih (by omega), show min (g + 1) K = g + 1 by omega, show min g K = g by omega, List.range_succ,
          List.map_append, List.foldl_append]
        simp
      · rw [if_neg (by simp [hgk]), ih (by omega), show min (g + 1) K = min g K by omega]
  rw [key n le_rfl, show min n K = K by omega]

def pairs (b : Body Sig) : List (Tx Sig × Input Sig) := b.txs.flatMap (fun tx => tx.inputs.map (fun i => (tx, i)))

theorem sigsOf_eq (sw : Sig → SigWitness) (b : Body Sig) : sigsOf sw b = (pairs b).map (fun p => sw p.2.sig) := by
  unfold sigsOf pairs
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro tx _
  simp [List.map_map, Function.comp_def]

theorem leaves_eq (Q : Params) (height : Int) (H : Prim) (b : Body Sig) :
    b.txs.flatMap (fun tx => tx.inputs.map (fun _ => message Q height H tx)) = (pairs b).map (fun p => message Q height H p.1) := by
  unfold pairs
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro tx _
  simp [List.map_map, Function.comp_def]

/-- The 12 BatchMsg weld gates hold on the constructed trace, given faithful perms and valid witnesses. -/
theorem batch_msg_weld {segs h n : Nat} {s : SelData} {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Row}
    (Q : Params) (height : Int) (H : Prim) (b : Body Sig) (sw : Sig → SigWitness)
    (hn : 1 ≤ n) (hK : (sigsOf sw b).length ≤ n)
    (hD0 : s.pMB_D0 = mbD0 (sigsOf sw b)) (hD1 : s.pMB_D1 = mbD1 (sigsOf sw b)) (hIR : s.pMB_IS_REAL = isReal (sigsOf sw b))
    (hmsp : ∀ r, r < n * 256 → (fun i : Fin 12 => frOf (witOf s) wired r (7539 + i.val))
      = Specie.Poseidon2.PZ (maccW (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
          (Specie.Machines.MsgLane.single (c7334 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)))
    (hmsdP : ∀ r, r < n * 256 → (fun i : Fin 12 => frOf (witOf s) wired r (7766 + i.val))
      = Specie.Poseidon2.PZ (msdlW (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) (fun i : Fin 12 => frOf (witOf s) wired r (7539 + i.val)))
    (hauth : ∀ tx ∈ b.txs, ∀ i ∈ tx.inputs, VerifyReconstructed Specie.Poseidon2.PZ i.coin.owner (message Q height H tx) (sw i.sig))
    (hpub : ∀ k (hk : k < 12), pub (78 + k) = Specie.Gen.PubOfBlock.lb
      ((b.txs.flatMap (fun tx => tx.inputs.map (fun _ => message Q height H tx))).foldl Specie.Poseidon2.PZ Specie.Machines.LockAuth.ZERO) k)
    (k : Nat) (hk : k < 12) (r : Nat) (hr : Specie.Machines.LayoutJoint.ppAll segs h n r 54 = 1) :
    frOf (witOf s) wired r 8005 * frOf (witOf s) wired r (7766 + k)
      + (1 - frOf (witOf s) wired r 8005) * col (7563 + k) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = pub (78 + k) := by
  have hr' : r = (n - 1) * 256 + 127 := by
    have := hr; rw [pp54_val] at this; by_contra hne; rw [if_neg hne] at this; exact absurd this (by norm_num)
  subst hr'
  set sigs := sigsOf sw b with hsigs
  set fr := frOf (witOf s) wired with hfr
  have a52 : ∀ g, g < n → Specie.Machines.LayoutJoint.ppAll segs h n (g * 256 + 127) 52 = 1 := fun g hg => by
    rw [pp52_val, if_pos]
    refine ⟨?_, by omega, by omega⟩
    have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
    rw [Nat.succ_mul] at this; omega
  have mout : ∀ g, g < n → ∀ i : Fin 12, maccW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 128) i = fr (g * 256 + 127) (7539 + i.val) := by
    intro g hg i
    show col (7336 + i.val) _ _ _ (g * 256 + 128) = _
    rw [show g * 256 + 128 = (g * 256 + 127) + 1 by omega, macc_next _ _ i.isLt, a52 g hg]; ring
  have hpr : ∀ g, g < sigs.length → ∃ tx ∈ b.txs, ∃ i ∈ tx.inputs, sigs[g]? = some (sw i.sig) ∧ (pairs b)[g]? = some (tx, i) := by
    intro g hg
    have hg' : g < (pairs b).length := by rw [hsigs, sigsOf_eq, List.length_map] at hg; exact hg
    obtain ⟨⟨tx, i⟩, hp⟩ : ∃ p, (pairs b)[g]? = some p := ⟨_, List.getElem?_eq_getElem hg'⟩
    have hmem := List.mem_of_getElem? hp
    unfold pairs at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨tx', htx', hi'⟩ := hmem
    rw [List.mem_map] at hi'
    obtain ⟨i', hi'', heq⟩ := hi'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨_, htx', _, hi'', ?_, hp⟩
    rw [hsigs, sigsOf_eq]; simp [hp]
  let ir : Nat → Int := fun g => if g < sigs.length then 1 else 0
  let m : Nat → Specie.Machines.LockAuth.Word := fun g => maccW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 128)
  have hmg : ∀ g, g < sigs.length → ∃ tx, ((pairs b)[g]?).map (fun p => p.1) = some tx ∧ m g = message Q height H tx := by
    intro g hg
    obtain ⟨tx, htx, i, hi, hsg, hp⟩ := hpr g hg
    refine ⟨tx, by simp [hp], ?_⟩
    exact group_msg sigs hD0 hD1 hmsp g (by omega) (sw i.sig) hsg i.coin.owner (message Q height H tx) (hauth tx htx i hi)
  have hlist : (List.range sigs.length).map m = (pairs b).map (fun p => message Q height H p.1) := by
    apply List.ext_getElem
    · simp [hsigs, sigsOf_eq]
    · intro g h1 h2
      simp only [List.getElem_map, List.getElem_range]
      obtain ⟨tx, hp, hm⟩ := hmg g (by simpa using h1)
      rw [List.getElem?_eq_getElem (by simpa [hsigs, sigsOf_eq] using h1)] at hp
      simp only [Option.map_some, Option.some.injEq] at hp
      rw [hm, hp]
  have hmsd0 : ∀ g, g < n → (fun i : Fin 12 => fr (g * 256 + 127) (7766 + i.val))
      = Specie.Poseidon2.PZ (msdlW fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (g * 256 + 127)) (m g) := by
    intro g hg
    have hlt : g * 256 + 127 < n * 256 := by
      have : (g + 1) * 256 ≤ n * 256 := Nat.mul_le_mul_right 256 hg
      rw [Nat.succ_mul] at this; omega
    have e := hmsdP (g * 256 + 127) hlt
    have e2 : (fun i : Fin 12 => fr (g * 256 + 127) (7539 + i.val)) = m g := funext (fun i => (mout g hg i).symm)
    rw [e2] at e
    exact e
  have hirv : ∀ g, g < n → fr (g * 256 + 127) 8005 = ir g := fun g _ => ir_val sigs hIR g
  have hbv : ∀ g, g < n → ir g = 0 ∨ ir g = 1 := fun g _ => by
    by_cases h : g < sigs.length <;> simp [ir, h]
  have W := msg_weld ir m hn hirv hbv hmsd0 k hk
  rw [W, hpub k hk, leaves_eq Q height H b, ← hlist]
  have F := foldMsg_real m sigs.length n hK
  have : foldMsg ir m n = foldMsg (fun g => if g < sigs.length then 1 else 0) m n := rfl
  rw [this, F]
  simp [Specie.Gen.PubOfBlock.lb, hk]

end Specie.Block.BatchMsg.Welds

