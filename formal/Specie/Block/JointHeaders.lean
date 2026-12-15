import Specie.Block.JointIdentifier

/-!
Forward header chain: two PoW header limb vectors linked by parent identifier.

The base vector `pw0` has a genesis `hashPrev` window of sixteen zeros; the successor `pw1` carries
`idOf pw0` in that window. Every other limb is a literal (domain tag at 0, the two `nBits` limbs at
37 and 38, zeros elsewhere), so `DomainOk` is proved for both vectors from only the identifier's
length and 16-bit bound. The identifier's value is never computed.
Two obligations stay open: the all-zero genesis window is a fixture choice, not the native genesis
identifier, and `DomainOk` gives a decodable vector, not a valid header (no target check).
-/

set_option autoImplicit false

namespace Specie.Block.JointHeaders

open Specie.Machines.PowSpec

/-- Header limb vector with the given `hashPrev` window and a fixed literal skeleton. -/
def pwAt (hp : List Nat) : List Nat :=
  [DOM_POW, 0, 0] ++ hp.take 16 ++ List.replicate 18 0 ++ [0, 7681] ++ List.replicate 69 0

/-- Base header vector: its parent window is sixteen zeros. -/
def pw0 : List Nat := pwAt (List.replicate 16 0)

/-- Successor header vector: its parent window is the base's identifier. -/
noncomputable def pw1 : List Nat := pwAt (Specie.Block.JointIdentifier.idOf pw0)

/-- The vector has exactly `POW_LIMB_SLOTS` limbs. -/
theorem pwAt_len {hp : List Nat} (h : hp.length = 16) : (pwAt hp).length = POW_LIMB_SLOTS := by
  unfold pwAt POW_LIMB_SLOTS
  simp [List.length_append, List.length_take, h]

theorem pwAt_dom (hp : List Nat) : (pwAt hp).getD 0 0 = DOM_POW := by
  simp [pwAt]

/-- Every limb is the domain tag, 0, 7681, or a window limb. -/
theorem pwAt_mem {hp : List Nat} :
    ∀ x ∈ pwAt hp, x = DOM_POW ∨ x = 0 ∨ x = 7681 ∨ x ∈ hp := by
  intro x hx
  have hsub : x ∈ hp.take 16 → x ∈ hp := List.mem_of_mem_take
  unfold pwAt at hx
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
    or_false, false_or] at hx
  tauto


/-- Indexing inside the left part of an append reads the left list. -/
theorem getD_append_left : ∀ (A B : List Nat) (k : Nat), k < A.length →
    (A ++ B).getD k 0 = A.getD k 0
  | [], _, k, h => by simp at h
  | _ :: _, _, 0, _ => by simp
  | _ :: A, B, (k + 1), h => by
      have ht : k < A.length := by simpa using h
      simpa using getD_append_left A B k ht

/-- Indexing past the left part of an append reads the right list, shifted. -/
theorem getD_append_right : ∀ (A B : List Nat) (k : Nat), A.length ≤ k →
    (A ++ B).getD k 0 = B.getD (k - A.length) 0
  | [], _, _, _ => by simp
  | _ :: _, _, 0, h => by simp at h
  | _ :: A, B, (k + 1), h => by
      have ht : A.length ≤ k := by simpa using h
      simpa using getD_append_right A B k ht

/-- The three leading limbs: the domain tag and two zeros. -/
def pre3 : List Nat := [DOM_POW, 0, 0]

/-- The literal limbs after the window (positions 19 to 107). -/
def tailBlock : List Nat := List.replicate 18 0 ++ [0, 7681] ++ List.replicate 69 0

theorem tail_len : tailBlock.length = 89 := by decide

theorem tail_vals (k : Nat) (h : k < 89) : tailBlock.getD k 0 = 0 ∨ tailBlock.getD k 0 = 7681 := by
  revert h; revert k; decide

theorem tail_pad (k : Nat) (h1 : 80 ≤ k) (h2 : k < 89) : tailBlock.getD k 0 = 0 := by
  revert h2; revert h1; revert k; decide

theorem pwAt_eq (hp : List Nat) : pwAt hp = pre3 ++ (hp.take 16 ++ tailBlock) := by
  unfold pwAt pre3 tailBlock
  simp [List.append_assoc]

/-- Every position's limb bound exceeds the largest nonzero literal limb, 7681. -/
theorem limbBound_gt_7681 (j : Nat) : 7681 < limbBoundAt j := by
  unfold limbBoundAt ORDER
  split_ifs <;> omega

/-- Inside the window (positions 3 to 18) the vector reads the parent identifier's limb. -/
theorem pwAt_window {hp : List Nat} (hlen : hp.length = 16) (j : Nat)
    (h1 : 3 ≤ j) (h2 : j < 19) : (pwAt hp).getD j 0 = hp.getD (j - 3) 0 := by
  have h16 : hp.take 16 = hp := by rw [List.take_of_length_le]; omega
  rw [pwAt_eq, getD_append_right pre3 _ j (by simp [pre3]; omega),
    show pre3.length = 3 from by decide, h16,
    getD_append_left hp tailBlock (j - 3) (by rw [hlen]; omega)]

/-- Past the window every limb is 0 or 7681. -/
theorem pwAt_tail {hp : List Nat} (hlen : hp.length = 16) (j : Nat)
    (h1 : 19 ≤ j) (h2 : j < POW_LIMB_SLOTS) :
    (pwAt hp).getD j 0 = 0 ∨ (pwAt hp).getD j 0 = 7681 := by
  have h16 : hp.take 16 = hp := by rw [List.take_of_length_le]; omega
  unfold POW_LIMB_SLOTS at h2
  rw [pwAt_eq, getD_append_right pre3 _ j (by simp [pre3]; omega),
    show pre3.length = 3 from by decide, h16,
    getD_append_right hp tailBlock (j - 3) (by rw [hlen]; omega), hlen]
  exact tail_vals (j - 3 - 16) (by omega)

/-- Positions 1 and 2 are zero. -/
theorem pwAt_pre {hp : List Nat} (j : Nat) (h1 : 1 ≤ j) (h2 : j < 3) :
    (pwAt hp).getD j 0 = 0 := by
  rw [pwAt_eq, getD_append_left pre3 _ j (by simp [pre3]; omega)]
  interval_cases j <;> decide

/-- Positions 99 and above are zero, as `DomainOk.padding` requires. -/
theorem pwAt_padding {hp : List Nat} (hlen : hp.length = 16) (j : Nat)
    (h1 : 99 ≤ j) (h2 : j < POW_LIMB_SLOTS) : (pwAt hp).getD j 0 = 0 := by
  have h16 : hp.take 16 = hp := by rw [List.take_of_length_le]; omega
  unfold POW_LIMB_SLOTS at h2
  rw [pwAt_eq, getD_append_right pre3 _ j (by simp [pre3]; omega),
    show pre3.length = 3 from by decide, h16,
    getD_append_right hp tailBlock (j - 3) (by rw [hlen]; omega), hlen]
  exact tail_pad (j - 3 - 16) (by omega) (by omega)

/-- Any index into a list of zeros reads zero. -/
theorem getD_replicate_zero : ∀ (n k : Nat), (List.replicate n (0 : Nat)).getD k 0 = 0
  | 0, _ => by simp
  | (_ + 1), 0 => by simp
  | (n + 1), (k + 1) => by
    have := getD_replicate_zero n k
    simp only [List.replicate_succ, List.getD_cons_succ]; exact this

/-- An in-range indexed read is a member of the list. -/
theorem getD_mem : ∀ (l : List Nat) (k : Nat), k < l.length → l.getD k 0 ∈ l
  | [], _, h => by simp at h
  | _ :: _, 0, _ => by simp
  | _ :: t, (k + 1), h => by
      have ht : k < t.length := by simpa using h
      exact List.mem_cons_of_mem _ (getD_mem t k ht)

/-- Positions 1 to 98 respect the per-position limb bound. -/
theorem pwAt_bounded {hp : List Nat} (hlen : hp.length = 16)
    (hb : ∀ z ∈ hp, z < 65536) (j : Nat) (h1 : 1 ≤ j) (h2 : j < 99) :
    (pwAt hp).getD j 0 < limbBoundAt j := by
  rcases Nat.lt_or_ge j 3 with hj | hj
  · rw [pwAt_pre j h1 hj]; exact Nat.lt_trans (by omega) (limbBound_gt_7681 j)
  rcases Nat.lt_or_ge j 19 with hj2 | hj2
  · rw [pwAt_window hlen j hj hj2,
      limbBoundAt_scalar j (Or.inl (by unfold PW_OFF_STATEROOT; omega))]
    exact hb _ (getD_mem hp (j - 3) (by rw [hlen]; omega))
  · rcases pwAt_tail hlen j hj2 (by unfold POW_LIMB_SLOTS; omega) with h | h
    · rw [h]; exact Nat.lt_trans (by omega) (limbBound_gt_7681 j)
    · rw [h]; exact limbBound_gt_7681 j

/-- Past the window the vector is the concrete tail block, re-indexed. -/
theorem pwAt_tail_at {hp : List Nat} (hlen : hp.length = 16) (j : Nat)
    (h1 : 19 ≤ j) (h2 : j < POW_LIMB_SLOTS) :
    (pwAt hp).getD j 0 = tailBlock.getD (j - 19) 0 := by
  have h16 : hp.take 16 = hp := by rw [List.take_of_length_le]; omega
  unfold POW_LIMB_SLOTS at h2
  rw [pwAt_eq, getD_append_right pre3 _ j (by simp [pre3]; omega),
    show pre3.length = 3 from by decide, h16,
    getD_append_right hp tailBlock (j - 3) (by rw [hlen]; omega), hlen,
    show j - 3 - 16 = j - 19 from by omega]

/-- The low `nBits` limb at position 37 is 0. -/
theorem pwAt_nbits_lo {hp : List Nat} (hlen : hp.length = 16) : (pwAt hp).getD 37 0 = 0 := by
  rw [pwAt_tail_at hlen 37 (by omega) (by unfold POW_LIMB_SLOTS; omega)]
  decide

/-- The high `nBits` limb at position 38 is 7681 (0x1e01). -/
theorem pwAt_nbits_hi {hp : List Nat} (hlen : hp.length = 16) : (pwAt hp).getD 38 0 = 7681 := by
  rw [pwAt_tail_at hlen 38 (by omega) (by unfold POW_LIMB_SLOTS; omega)]
  decide

/-- The state-root window (positions 41 to 52) is zero. -/
theorem pwAt_state_zero {hp : List Nat} (hlen : hp.length = 16) (i : Nat) (hi : i < 12) :
    (pwAt hp).getD (41 + i) 0 = 0 := by
  rw [pwAt_tail_at hlen (41 + i) (by omega) (by unfold POW_LIMB_SLOTS; omega)]
  have : 41 + i - 19 = 22 + i := by omega
  rw [this]
  interval_cases i <;> decide

/-- The ring-root window (positions 59 to 70) is zero. -/
theorem pwAt_ring_zero {hp : List Nat} (hlen : hp.length = 16) (i : Nat) (hi : i < 12) :
    (pwAt hp).getD (59 + i) 0 = 0 := by
  rw [pwAt_tail_at hlen (59 + i) (by omega) (by unfold POW_LIMB_SLOTS; omega)]
  have : 59 + i - 19 = 40 + i := by omega
  rw [this]
  interval_cases i <;> decide

/-- The domain tag at position 0 is under the position-0 bound. -/
theorem pwAt_bounded_zero (hp : List Nat) :
    (pwAt hp).getD 0 0 < Specie.Block.AggDescent.prodPowLimbBound 0 := by
  rw [pwAt_dom hp]
  unfold Specie.Block.AggDescent.prodPowLimbBound DOM_POW Specie.Block.AggInterface.p Specie.Poseidon2.p
  norm_num

/-- `DomainOk` holds for any sixteen-limb window of 16-bit limbs. -/
theorem domainOk_pwAt {hp : List Nat} (hlen : hp.length = 16) (hb : ∀ z ∈ hp, z < 65536) :
    DomainOk (pwAt hp) where
  len := pwAt_len hlen
  dom := pwAt_dom hp
  padding := pwAt_padding hlen
  bounded := pwAt_bounded hlen hb

/-- `DomainOk` holds for the base vector. -/
theorem domainOk_pw0 : DomainOk pw0 :=
  domainOk_pwAt (by decide) (by intro z hz; simp at hz; omega)

/-- `DomainOk` holds for the successor, using the identifier's length and bound. -/
theorem domainOk_pw1 : DomainOk pw1 :=
  domainOk_pwAt (Specie.Block.JointIdentifier.idOf_len pw0) (Specie.Block.JointIdentifier.idOf_bounded pw0)


/-- The configuration's `hashPrev` offset is production's `PW_OFF_HASHPREV`. -/
theorem cfg_offHashPrev : Specie.JointModel.cfg.pwOffHashPrev = PW_OFF_HASHPREV := rfl

/-- The successor's `hashPrev` window, read at the pinned offset, is the base's identifier. -/
theorem pw1_parent_at_offset (k : Nat) (hk : k < 16) :
    pw1.getD (Specie.JointModel.cfg.pwOffHashPrev + k) 0
      = (Specie.Block.JointIdentifier.idOf pw0).getD k 0 := by
  rw [cfg_offHashPrev, show PW_OFF_HASHPREV = 3 from rfl]
  unfold pw1
  rw [pwAt_window (Specie.Block.JointIdentifier.idOf_len pw0) (3 + k) (by omega) (by omega)]
  congr 1
  omega

/-- The base's `hashPrev` window, read at the pinned offset, is all zeros. -/
theorem pw0_parent_at_offset (k : Nat) (hk : k < 16) :
    pw0.getD (Specie.JointModel.cfg.pwOffHashPrev + k) 0 = 0 := by
  rw [cfg_offHashPrev, show PW_OFF_HASHPREV = 3 from rfl]
  unfold pw0
  rw [pwAt_window (by decide) (3 + k) (by omega) (by omega),
    show 3 + k - 3 = k from by omega]
  interval_cases k <;> decide

end Specie.Block.JointHeaders
