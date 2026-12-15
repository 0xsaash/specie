import Specie.Machines.DigestSpend

/-!
The leaf of a lock or register tail.

The tail's right operand is the commitment perm's output on the tail's row 0, carried to row 1
through the `c48..c59` latch (`RIGHTB = (SLOCKW + SREGW) * c(48+i)` there).
Row 0 of a tail loads the amount word (or chain id) into input lanes 0 and 1 and the mint (or
chain id) into lanes 12..23. A register tail's `SREGW * pp0 * c(12+i)` term copies the owner
lanes into lanes 2..11, so the perm reads `[amountWord a | mint]` (lock) or `[cid | cid]`
(register) and writes its output.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.DigestTail

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain
open Specie.Machines.ColBuilder (col)

open Specie.Gen.PubOfBlock in
/-- Row 0 of a lock tail: the commitment perm reads the amount word followed by the mint. -/
theorem row0_lock (segs h n k : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hk : k < segs)
    (f76 : fr (k * h) 4376 = 0) (aw ow : Specie.Machines.LockAuth.Word)
    (hz : ∀ i, 2 ≤ i → i < 12 → lb aw i = 0)
    (hi0 : fr (k * h) 0 = lb aw 0) (hi1 : fr (k * h) 1 = lb aw 1)
    (hown : ∀ i, i < 12 → fr (k * h) (12 + i) = lb ow i) :
    (∀ i, i < 12 → col i fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = lb aw i) ∧
    (∀ i, i < 12 → col (12 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = lb ow i) := by
  have hlt : k * h < segs * h := Nat.mul_lt_mul_of_pos_right hk (by omega)
  have p0 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 0 = 1 := by
    rw [Specie.Machines.EnvOf.pp_0]; simp [Nat.mul_mod_left, hlt]
  have p1 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 1 = 0 := by
    rw [Specie.Machines.EnvOf.pp_1]; simp [Nat.mul_mod_left]
  have p2 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 2 = 0 := by
    rw [Specie.Machines.EnvOf.pp_2]; simp [Nat.mul_mod_left]
  have p6 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 6 = Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 6 := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hi2 : i < 2
    · interval_cases i
      · have : col 0 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = fr (k * h) 0 := rfl
        rw [this, hi0]
      · have : col 1 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = fr (k * h) 1 := rfl
        rw [this, hi1]
    · have := hz i (by omega) hi
      rw [this]
      interval_cases i <;> first | omega | (simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c2, Specie.Machines.ColBuilder.c3, Specie.Machines.ColBuilder.c4, Specie.Machines.ColBuilder.c5, Specie.Machines.ColBuilder.c6, Specie.Machines.ColBuilder.c7, Specie.Machines.ColBuilder.c8, Specie.Machines.ColBuilder.c9, Specie.Machines.ColBuilder.c10, Specie.Machines.ColBuilder.c11, p0, p1, p2, f76])
  · have := hown i hi
    rw [← this]
    have c4 : Specie.Machines.ColBuilder.c4824 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = 0 := by
      simp [Specie.Machines.ColBuilder.c4824, p1]
    interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c12, Specie.Machines.ColBuilder.c13, Specie.Machines.ColBuilder.c14, Specie.Machines.ColBuilder.c15, Specie.Machines.ColBuilder.c16, Specie.Machines.ColBuilder.c17, Specie.Machines.ColBuilder.c18, Specie.Machines.ColBuilder.c19, Specie.Machines.ColBuilder.c20, Specie.Machines.ColBuilder.c21, Specie.Machines.ColBuilder.c22, Specie.Machines.ColBuilder.c23, c4, p0, p1, p2, f76]


open Specie.Gen.PubOfBlock in
/-- Row 0 of a register tail: the commitment perm reads the chain id twice. -/
theorem row0_reg (segs h n k : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hk : k < segs)
    (f76 : fr (k * h) 4376 = 1) (cid : Specie.Machines.LockAuth.Word)
    (hi0 : fr (k * h) 0 = lb cid 0) (hi1 : fr (k * h) 1 = lb cid 1)
    (hown : ∀ i, i < 12 → fr (k * h) (12 + i) = lb cid i) :
    (∀ i, i < 12 → col i fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = lb cid i) ∧
    (∀ i, i < 12 → col (12 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = lb cid i) := by
  have hlt : k * h < segs * h := Nat.mul_lt_mul_of_pos_right hk (by omega)
  have p0 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 0 = 1 := by
    rw [Specie.Machines.EnvOf.pp_0]; simp [Nat.mul_mod_left, hlt]
  have p1 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 1 = 0 := by
    rw [Specie.Machines.EnvOf.pp_1]; simp [Nat.mul_mod_left]
  have p2 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 2 = 0 := by
    rw [Specie.Machines.EnvOf.pp_2]; simp [Nat.mul_mod_left]
  have c4 : Specie.Machines.ColBuilder.c4824 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = 0 := by
    simp [Specie.Machines.ColBuilder.c4824, p1]
  have hhi : ∀ i, i < 12 → col (12 + i) fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = lb cid i := by
    intro i hi
    rw [← hown i hi]
    interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c12, Specie.Machines.ColBuilder.c13, Specie.Machines.ColBuilder.c14, Specie.Machines.ColBuilder.c15, Specie.Machines.ColBuilder.c16, Specie.Machines.ColBuilder.c17, Specie.Machines.ColBuilder.c18, Specie.Machines.ColBuilder.c19, Specie.Machines.ColBuilder.c20, Specie.Machines.ColBuilder.c21, Specie.Machines.ColBuilder.c22, Specie.Machines.ColBuilder.c23, c4, p0, p1, p2]
  refine ⟨fun i hi => ?_, hhi⟩
  by_cases hi2 : i < 2
  · interval_cases i
    · have : col 0 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = fr (k * h) 0 := rfl
      rw [this, hi0]
    · have : col 1 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h) = fr (k * h) 1 := rfl
      rw [this, hi1]
  · have h2 := hhi i hi
    rw [← h2]
    interval_cases i <;> first | omega | (simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c2, Specie.Machines.ColBuilder.c3, Specie.Machines.ColBuilder.c4, Specie.Machines.ColBuilder.c5, Specie.Machines.ColBuilder.c6, Specie.Machines.ColBuilder.c7, Specie.Machines.ColBuilder.c8, Specie.Machines.ColBuilder.c9, Specie.Machines.ColBuilder.c10, Specie.Machines.ColBuilder.c11, Specie.Machines.ColBuilder.c12, Specie.Machines.ColBuilder.c13, Specie.Machines.ColBuilder.c14, Specie.Machines.ColBuilder.c15, Specie.Machines.ColBuilder.c16, Specie.Machines.ColBuilder.c17, Specie.Machines.ColBuilder.c18, Specie.Machines.ColBuilder.c19, Specie.Machines.ColBuilder.c20, Specie.Machines.ColBuilder.c21, Specie.Machines.ColBuilder.c22, Specie.Machines.ColBuilder.c23, c4, p0, p1, p2, f76])

/-- The latch column of lane `i`. -/
def latchC (i : Nat) : (Nat → Specie.Machines.ColBuilder.Row) → (Nat → Specie.Machines.ColBuilder.Row) → Specie.Machines.ColBuilder.Row → Nat → Int :=
  match i with
  | 0 => Specie.Machines.ColBuilder.c48 | 1 => Specie.Machines.ColBuilder.c49 | 2 => Specie.Machines.ColBuilder.c50 | 3 => Specie.Machines.ColBuilder.c51
  | 4 => Specie.Machines.ColBuilder.c52 | 5 => Specie.Machines.ColBuilder.c53 | 6 => Specie.Machines.ColBuilder.c54 | 7 => Specie.Machines.ColBuilder.c55
  | 8 => Specie.Machines.ColBuilder.c56 | 9 => Specie.Machines.ColBuilder.c57 | 10 => Specie.Machines.ColBuilder.c58 | _ => Specie.Machines.ColBuilder.c59

/-- The `c48..c59` latch holds row 0's perm output on row 1. -/
theorem latch_row1 (segs h n k : Nat) (fr : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hh : 4 ≤ h) (hk : k < segs)
    (i : Nat) (hi : i < 12) :
    latchC i fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub (k * h + 1) = fr (k * h) (263 + i) := by
  have hlt : k * h < segs * h := Nat.mul_lt_mul_of_pos_right hk (by omega)
  have p0 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 0 = 1 := by
    rw [Specie.Machines.EnvOf.pp_0]; simp [Nat.mul_mod_left, hlt]
  have p1 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 1 = 0 := by
    rw [Specie.Machines.EnvOf.pp_1]; simp [Nat.mul_mod_left]
  have p2 : Specie.Machines.LayoutJoint.ppAll segs h n (k * h) 2 = 0 := by
    rw [Specie.Machines.EnvOf.pp_2]; simp [Nat.mul_mod_left]
  interval_cases i <;> simp [latchC, Specie.Machines.ColBuilder.c48, Specie.Machines.ColBuilder.c49, Specie.Machines.ColBuilder.c50, Specie.Machines.ColBuilder.c51, Specie.Machines.ColBuilder.c52, Specie.Machines.ColBuilder.c53, Specie.Machines.ColBuilder.c54, Specie.Machines.ColBuilder.c55, Specie.Machines.ColBuilder.c56, Specie.Machines.ColBuilder.c57, Specie.Machines.ColBuilder.c58, Specie.Machines.ColBuilder.c59, p0, p1, p2]

/-- RIGHTB on a lock or register tail's row 1 is the latch. -/
theorem rightb_tail (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat)
    (h5 : fr r 4375 = 0) (hag : fr r 4374 + fr r 4376 = 1) (i : Nat) (hi : i < 12) :
    col (1018 + i) fr pp pub r =
      latchC i fr pp pub r := by
  interval_cases i <;> simp [latchC, Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1018, Specie.Machines.ColBuilder.c1019, Specie.Machines.ColBuilder.c1020, Specie.Machines.ColBuilder.c1021, Specie.Machines.ColBuilder.c1022, Specie.Machines.ColBuilder.c1023, Specie.Machines.ColBuilder.c1024, Specie.Machines.ColBuilder.c1025, Specie.Machines.ColBuilder.c1026, Specie.Machines.ColBuilder.c1027, Specie.Machines.ColBuilder.c1028, Specie.Machines.ColBuilder.c1029, h5, hag]

open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.ConstructProbe Specie.Machines.DigestSpend Specie.Machines.OpDigest

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The record's cells on row 0 of a segment whose coin it records. -/
theorem row0_cells (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (aw ow sl : Specie.Machines.LockAuth.Word)
    (hc : (commitCoins H b)[j]? = some (some (aw, ow, sl))) (l : Nat) (hl : l < 24) (hn : l = 0 ∨ l = 1 ∨ 12 ≤ l) :
    frOf (witOf s) wired (j * h) l = if l < 12 then wlimb aw l else wlimb ow (l - 12) := by
  have hh := F.hh
  have hd0 : j * h / h = j := Nat.mul_div_cancel j (by omega)
  have hm0 : j * h % h = 0 := Nat.mul_mod_left j h
  rw [Specie.Machines.CommitAtWitness.frOf_ino _ _ _ l hl hn, F.hI _ _ (by omega)]
  simp [inoOf, hd0, hm0, hc]
  split_ifs <;> simp_all

theorem tail_flags (F : RecFacts H b T segs h n s wired pub rest) (j i : Nat) (hi : i < h) (a : Specie.Protocol.ExecLink.OpSpec)
    (ha : (segSpecsOf H b)[j]? = some a) :
    (witOf s).SLOCKW (j * h + i) = (if a.op = 3 then 1 else 0) ∧ (witOf s).SREGW (j * h + i) = (if a.op = 5 then 1 else 0)
      ∧ (witOf s).SRELW (j * h + i) = (if a.op = 4 then 1 else 0) := by
  obtain ⟨-, -, -, hL, hG, hR, -⟩ := F.hp
  have ot := ot_seg (H := H) (b := b) (h := h) j i hi a ha
  refine ⟨?_, ?_, ?_⟩
  · show (if s.pSLOCKW (j * h + i) = true then (1 : Int) else 0) = _
    rw [hL]; simp [ot]
  · show (if s.pSREGW (j * h + i) = true then (1 : Int) else 0) = _
    rw [hG]; simp [ot]
  · show (if s.pSRELW (j * h + i) = true then (1 : Int) else 0) = _
    rw [hR]; simp [ot]

open Specie.Gen.PubOfBlock in
/-- RIGHTB of a lock or register tail is the commitment perm's row-0 output, through the latch. -/
theorem word_right_tail (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs)
    (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op = 3 ∨ a.op = 5)
    (aw ow sl : Specie.Machines.LockAuth.Word) (hc : (commitCoins H b)[j]? = some (some (aw, ow, sl)))
    (hin : (a.op = 3 ∧ ∃ amt, aw = Specie.Protocol.amountWord amt) ∨ (a.op = 5 ∧ aw = ow))
    (hr : a.right = H.P aw ow) :
    Specie.Machines.LockAuth.word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) 1018 = a.right := by
  have hh := F.hh
  obtain ⟨l0, g0, -⟩ := tail_flags F j 0 (by omega) a ha
  obtain ⟨l1, g1, r1⟩ := tail_flags F j 1 (by omega) a ha
  have cell := fun l hl hn => row0_cells F j aw ow sl hc l hl hn
  have hi0 : frOf (witOf s) wired (j * h) 0 = lb aw 0 := by rw [cell 0 (by omega) (by omega)]; simp [wlimb, lb]
  have hi1 : frOf (witOf s) wired (j * h) 1 = lb aw 1 := by rw [cell 1 (by omega) (by omega)]; simp [wlimb, lb]
  have hown : ∀ i, i < 12 → frOf (witOf s) wired (j * h) (12 + i) = lb ow i := by
    intro i hi
    rw [cell (12 + i) (by omega) (by omega)]
    simp [wlimb, lb, show ¬ (12 + i < 12) by omega, hi]
  have f4_0 : frOf (witOf s) wired (j * h) 4374 = (if a.op = 3 then 1 else 0) := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag74]; exact l0
  have f6_0 : frOf (witOf s) wired (j * h) 4376 = (if a.op = 5 then 1 else 0) := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag76]; exact g0
  have hout : ∀ i, i < 12 → frOf (witOf s) wired (j * h) (263 + i) = lb (PZ aw ow) i := by
    intro i hi
    rcases hin with ⟨h3, amt, hamt⟩ | ⟨h5, hao⟩
    · have f76 : frOf (witOf s) wired (j * h) 4376 = 0 := by rw [f6_0]; simp [h3]
      have hz : ∀ i, 2 ≤ i → i < 12 → lb aw i = 0 := by
        intro i h2 h12; subst hamt; simp [lb, Specie.Protocol.amountWord, Specie.Protocol.w, show i ≠ 0 by omega, show i ≠ 1 by omega, h12]
      obtain ⟨hlo, hhi⟩ := row0_lock segs h n j (frOf (witOf s) wired) pub (by omega) hjs f76 aw ow hz hi0 hi1 hown
      exact commit_out _ _ pub (wired 72) (Specie.Machines.WitnessOf.frOf_carries (witOf s) wired 72 (by decide)) F.hW (j * h) aw ow hlo hhi i hi
    · have f76 : frOf (witOf s) wired (j * h) 4376 = 1 := by rw [f6_0]; simp [h5]
      subst hao
      obtain ⟨hlo, hhi⟩ := row0_reg segs h n j (frOf (witOf s) wired) pub (by omega) hjs f76 aw hi0 hi1 hown
      exact commit_out _ _ pub (wired 72) (Specie.Machines.WitnessOf.frOf_carries (witOf s) wired 72 (by decide)) F.hW (j * h) aw aw hlo hhi i hi
  have f5 : frOf (witOf s) wired (j * h + 1) 4375 = 0 := by
    rw [Specie.Machines.DigestRows.frOf_free _ _ _ _ (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
    show (witOf s).SRELW (j * h + 1) = 0
    rw [r1]
    rcases hop with h3 | h5 <;> simp [*]
  have hag : frOf (witOf s) wired (j * h + 1) 4374 + frOf (witOf s) wired (j * h + 1) 4376 = 1 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag74, Specie.Machines.CommitAtWitness.frOf_flag76, l1, g1]
    rcases hop with h3 | h5 <;> simp [*]
  funext i
  rcases i with ⟨i, hi⟩
  rw [hr, F.hHP]
  show (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main (j * h + 1) (1018 + i) = _
  rw [Specie.Machines.DigestSpend.main_col, rightb_tail _ _ pub _ f5 hag i hi,
    latch_row1 segs h n j (frOf (witOf s) wired) pub (by omega) hjs i hi, hout i hi]
  simp [lb, hi]

open Specie.Gen.PubOfBlock in
/-- Every segment but a matured insert or release has its spec's leaf, including tails. -/
theorem leaf_known (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs)
    (hn : b.coinbase.length ≤ j) (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a)
    (hop : a.op ≠ 2 ∧ a.op ≠ 4) :
    PZ (opWord (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1))
      (Specie.Machines.LockAuth.word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) 1018)
      = Specie.Protocol.ExecLink.specLeaf H a := by
  obtain ⟨oc, hc, hcr⟩ := Specie.Machines.CoinCorr.corr_at H b j a ha
  cases oc with
  | none => simp only [Specie.Machines.CoinCorr.CR] at hcr; omega
  | some t3 =>
    obtain ⟨aw, ow, sl⟩ := t3
    simp only [Specie.Machines.CoinCorr.CR] at hcr
    rcases hcr with ⟨h01, ⟨amt, hamt⟩, hr⟩ | ⟨h3, ⟨amt, hamt⟩, hr, -⟩ | ⟨h5, hao, hr, -⟩ | ⟨h4, -⟩
    · exact leaf_spend F j hjs hn a ha h01 aw ow sl (by simpa using hc)
        (by subst hamt; intro i h2 h12; simp [lb, Specie.Protocol.amountWord, Specie.Protocol.w, show i ≠ 0 by omega, show i ≠ 1 by omega, h12]) hr
    · have hr' := word_right_tail F j hjs a ha (Or.inl h3) aw ow sl (by simpa using hc) (Or.inl ⟨h3, amt, hamt⟩) hr
      rw [opword_seg F j hjs hn a ha, hr']
      simp [Specie.Protocol.ExecLink.specLeaf, F.hHP]
    · have hr' := word_right_tail F j hjs a ha (Or.inr h5) aw ow sl (by simpa using hc) (Or.inr ⟨h5, hao⟩) hr
      rw [opword_seg F j hjs hn a ha, hr']
      simp [Specie.Protocol.ExecLink.specLeaf, F.hHP]
    · omega

end Specie.Machines.DigestTail
