import Specie.Machines.RailRow1
import Specie.Machines.BlockPermLift
import Specie.Machines.RecFactsOf

/-!
The coinbase commitment welds: a coinbase coin's commitment equals the public commitment inputs.

Row 1 of a coinbase segment reads its salt lanes from the two salt permutations (columns 4158
and 4609), whose inputs are `[height | 0]` and `[height | 1]`, rather than from the input cells.
The coinbase salt is defined that way (`H.coinbaseSalt height k = PZ [height] [k]`), so the row's
commitment output is the coin's commitment and equals the public inputs `ccb` / `ccb1`.
This module proves the two weld constraints (`StateRail.ogc48..59` for the first coinbase,
`ogc168..179` for the second) from the honest wiring of the salt permutations, and that the
second weld is vacuous when the block has fewer than two coinbase coins.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.CbWeld

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain Specie.Machines.LockAuth Specie.Protocol
open Specie.Machines.ColBuilder (col)

/-- The height word the salt permutations read: the limb sum in lane 0, zeros elsewhere. -/
def hwOf (pub : Specie.Machines.ColBuilder.Row) : Word := fun i => if i.val = 0 then pub 118 + 65536 * pub 119 else 0

theorem wired4158_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_4158 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord (hwOf pub)) (ofWord ZERO) := by
  funext i
  unfold wired_4158 packW ofWord hwOf ZERO
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp
  · simp only [h1, if_false]
    by_cases h2 : i < 24
    · have h3 : i - 12 < 12 := by omega
      interval_cases i <;> simp
    · have h3 : ¬ (i - 12 < 12) := by omega
      simp only [h3, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

theorem wired4609_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    wired_4609 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord (hwOf pub)) (ofWord (Specie.Machines.BlockPermLift.indexW 1)) := by
  funext i
  unfold wired_4609 packW ofWord hwOf Specie.Machines.BlockPermLift.indexW
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    interval_cases i <;> simp
  · simp only [h1, if_false]
    by_cases h2 : i < 24
    · have h3 : i - 12 < 12 := by omega
      interval_cases i <;> simp
    · have h3 : ¬ (i - 12 < 12) := by omega
      simp only [h3, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

open Specie.Gen.PubOfBlock in
/-- The first salt permutation's outputs are the lanes of the salt for coinbase index 0. -/
theorem salt_out0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 4158 W) (hW : ∀ r, W r = wired_4158 (fun r' c => col c fr pp pub r') pp pub r) (r i : Nat) (hi : i < 12) :
    fr r (4349 + i) = lb (PZ (hwOf pub) ZERO) i := by
  have h1 := out_is_perm hP r i hi
  have e : 4158 + 191 + i = 4349 + i := by omega
  rw [e] at h1
  rw [h1, hW r, wired4158_pack fr pp pub r]
  simp only [lb, hi, dif_pos, PZ, compress, permute, toInt]

open Specie.Gen.PubOfBlock in
theorem salt_out1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 4609 W) (hW : ∀ r, W r = wired_4609 (fun r' c => col c fr pp pub r') pp pub r) (r i : Nat) (hi : i < 12) :
    fr r (4800 + i) = lb (PZ (hwOf pub) (Specie.Machines.BlockPermLift.indexW 1)) i := by
  have h1 := out_is_perm hP r i hi
  have e : 4609 + 191 + i = 4800 + i := by omega
  rw [e] at h1
  rw [h1, hW r, wired4609_pack fr pp pub r]
  simp only [lb, hi, dif_pos, PZ, compress, permute, toInt]

theorem col01 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 2) :
    col i fr pp pub r = fr r i := by interval_cases i <;> rfl

/-- On a row 1, the high lanes select among the three salt sources. -/
theorem col_hi_row1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12)
    (p0 : pp r 0 = 0) (p1 : pp r 1 = 1) (p2 : pp r 2 = 0) :
    col (12 + i) fr pp pub r = pp r 6 * fr r (4349 + i) + (fr r 4608) * fr r (4800 + i)
      + ((1 - pp r 6) * (1 - fr r 4608) * (1 - fr r 4376)) * fr r (12 + i) := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c12, Specie.Machines.ColBuilder.c13, Specie.Machines.ColBuilder.c14, Specie.Machines.ColBuilder.c15, Specie.Machines.ColBuilder.c16, Specie.Machines.ColBuilder.c17, Specie.Machines.ColBuilder.c18, Specie.Machines.ColBuilder.c19, Specie.Machines.ColBuilder.c20, Specie.Machines.ColBuilder.c21, Specie.Machines.ColBuilder.c22, Specie.Machines.ColBuilder.c23, Specie.Machines.ColBuilder.c4824, p0, p1, p2]

/-- On a row 1, the low lanes copy the latch. -/
theorem col_lo_row1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : 2 ≤ i ∧ i < 12)
    (p0 : pp r 0 = 0) (p1 : pp r 1 = 1) (p2 : pp r 2 = 0) :
    col i fr pp pub r = col (48 + i) fr pp pub r := by
  obtain ⟨h1, h2⟩ := hi
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c2, Specie.Machines.ColBuilder.c3, Specie.Machines.ColBuilder.c4, Specie.Machines.ColBuilder.c5, Specie.Machines.ColBuilder.c6, Specie.Machines.ColBuilder.c7, Specie.Machines.ColBuilder.c8, Specie.Machines.ColBuilder.c9, Specie.Machines.ColBuilder.c10, Specie.Machines.ColBuilder.c11, p0, p1, p2]

open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.ConstructProbe Specie.Machines.DigestSpend Specie.Gen.PubOfBlock

section constructed

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The honest wiring of the two salt permutations and the coinbase salt formulas. -/
structure CbPremises {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) (segs h n : Nat) (s : SelData)
    (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row) : Prop where
  hW4158 : ∀ r, wired 4158 r = wired_4158
    (fun r' c => col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
  hW4609 : ∀ r, wired 4609 r = wired_4609
    (fun r' c => col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
  hsalt0 : ∀ c ∈ b.coinbase[0]?, c.salt = PZ (hwOf pub) ZERO
  hsalt1 : ∀ c ∈ b.coinbase[1]?, c.salt = PZ (hwOf pub) (Specie.Machines.BlockPermLift.indexW 1)

/-- A coinbase segment's row-1 output is the commitment of its coin. -/
theorem cb_row1_out (F : RecFacts H b T segs h n s wired pub rest) (CP : CbPremises H b segs h n s wired pub) (j : Nat)
    (hj : j = 0 ∨ (j = 1 ∧ 2 ≤ b.coinbase.length)) (hjs : j < segs) (c : Specie.Protocol.Coin)
    (hcoin : b.coinbase[j]? = some c) (i : Nat) (hi : i < 12) :
    frOf (witOf s) wired (j * h + 1) (263 + i) = lb (commit H c) i := by
  have hh := F.hh
  have hP : H.P = PZ := funext fun x => funext fun y => F.hHP x y
  have hjl : j < b.coinbase.length := (List.getElem?_eq_some_iff.1 hcoin).1
  have hcc : (commitCoins H b)[j]? = some (some (amountWord c.amount, c.owner, c.salt)) := by
    unfold commitCoins
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by simpa using hjl)]
    simp [List.getElem?_map, hcoin]
  have hss : (segSpecsOf H b)[j]? = some ⟨1, 0, 0, commit H c, commit H c, 0⟩ := by
    unfold segSpecsOf
    rw [List.getElem?_append_left (by simpa using hjl)]
    simp [List.getElem?_map, hcoin]
  have hd0 : j * h / h = j := Nat.mul_div_cancel j (by omega)
  have hm1 : (j * h + 1) % h = 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hd1 : (j * h + 1) / h = j := Specie.Machines.SlotBits.seg_div h j 1 (by omega)
  obtain ⟨l0, g0, -⟩ := Specie.Machines.DigestTail.tail_flags F j 0 (by omega) _ hss
  have f76 : frOf (witOf s) wired (j * h) 4376 = 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag76]; have := g0; simp at this; exact this
  have cell := fun l hl hn => Specie.Machines.DigestTail.row0_cells F j _ c.owner c.salt hcc l hl hn
  have hI0 : ∀ l, l < 24 → (l = 0 ∨ l = 1 ∨ 12 ≤ l) → frOf (witOf s) wired (j * h) l =
      if l < 12 then wlimb (amountWord c.amount) l else wlimb c.owner (l - 12) := cell
  have hrow0 := Specie.Machines.RailRow1.row0_out F j hjs _ c.owner hI0
    (Or.inl ⟨Specie.Machines.DigestMR.amountWord_hz c.amount, f76⟩)
  have hlt : j * h + 1 < segs * h := by
    have : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjs
    rw [Nat.add_mul] at this; omega
  have q0 : Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 1) 0 = 0 := by rw [Specie.Machines.EnvOf.pp_0]; simp [hm1]
  have q1 : Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 1) 1 = 1 := by rw [Specie.Machines.EnvOf.pp_1]; simp [hm1, hlt]
  have q2 : Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 1) 2 = 0 := by rw [Specie.Machines.EnvOf.pp_2]; simp [hm1]
  have hsal : ∀ i, i < 12 → col (12 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 1) = lb c.salt i := by
    intro i hi
    rw [col_hi_row1 _ _ pub _ i hi q0 q1 q2]
    have hcarry := fun k hk => frOf_carries (witOf s) wired k hk
    rcases hj with rfl | ⟨rfl, h2⟩
    · have p6 : Specie.Machines.LayoutJoint.ppAll segs h n (0 * h + 1) 6 = 1 := by
        rw [Specie.Machines.EnvOf.pp_6]; simp <;> omega
      have s8 : frOf (witOf s) wired (0 * h + 1) 4608 = 0 := by
        rw [Specie.Machines.CommitAtWitness.frOf_flag08]
        show (if s.pSCB2 (0 * h + 1) = true then (1 : Int) else 0) = 0
        rw [F.hscb]; have e : 1 / h = 0 := Nat.div_eq_of_lt (by omega); simp [e]
      rw [p6, s8, salt_out0 _ _ pub (wired 4158) (hcarry 4158 (by decide)) CP.hW4158 _ i hi,
        CP.hsalt0 c (by rw [hcoin]; simp)]
      simp
    · have p6 : Specie.Machines.LayoutJoint.ppAll segs h n (1 * h + 1) 6 = 0 := by
        rw [Specie.Machines.EnvOf.pp_6]; simp <;> omega
      have s8 : frOf (witOf s) wired (1 * h + 1) 4608 = 1 := by
        rw [Specie.Machines.CommitAtWitness.frOf_flag08]
        show (if s.pSCB2 (1 * h + 1) = true then (1 : Int) else 0) = 1
        rw [F.hscb]; have e : (h + 1) / h = 1 := by simpa using Specie.Machines.SlotBits.seg_div h 1 1 (by omega)
        simp [e, h2]
      rw [p6, s8, salt_out1 _ _ pub (wired 4609) (hcarry 4609 (by decide)) CP.hW4609 _ i hi,
        CP.hsalt1 c (by rw [hcoin]; simp)]
      simp
  have hlo : ∀ i, i < 12 → col i (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 1) = lb (PZ (amountWord c.amount) c.owner) i := by
    intro i hi
    by_cases hi2 : i < 2
    · rw [col01 _ _ pub _ i hi2, Specie.Machines.RailRow1.row1_seam F j hjs i hi2, hrow0 i hi]
    · rw [col_lo_row1 _ _ pub _ i ⟨by omega, hi⟩ q0 q1 q2]
      have := Specie.Machines.DigestTail.latch_row1 segs h n j (frOf (witOf s) wired) pub (by omega) hjs i hi
      have e : col (48 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 1) =
          Specie.Machines.DigestTail.latchC i (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 1) := by
        interval_cases i <;> rfl
      rw [e, this, hrow0 i hi]
  have hcarry72 := frOf_carries (witOf s) wired 72 (by decide)
  have := commit_out _ _ pub (wired 72) hcarry72 F.hW (j * h + 1) _ c.salt hlo hsal i hi
  rw [this]
  simp only [commit, hP]

theorem col4824_eq (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 4824 fr pp pub r = pp r 1 * fr r 4608 := rfl

/-- The first coinbase's commitment weld holds mod p on every row. -/
theorem cb0_weld (F : RecFacts H b T segs h n s wired pub rest) (CP : CbPremises H b segs h n s wired pub) (hT : segs * h < T)
    (c : Specie.Protocol.Coin) (hcoin : b.coinbase[0]? = some c)
    (hpub : ∀ i, i < 12 → pub (26 + i) = lb (commit H c) i) (i : Nat) (hi : i < 12) :
    Specie.Lift.SatModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      (fun l n lp np pub_ FIRST LAST TRANS => ((lp 6) * (lp 1)) * ((l (263 + i)) - (pub_ (26 + i)))) := by
  intro r hr
  have hh := F.hh
  have hjl : 0 < b.coinbase.length := (List.getElem?_eq_some_iff.1 hcoin).1
  have hjs : 0 < segs := by
    have := F.hL
    have : b.coinbase.length ≤ (segSpecsOf H b).length := by unfold segSpecsOf; simp
    omega
  show (((Specie.Machines.LayoutJoint.ppAll segs h n r 6) * (Specie.Machines.LayoutJoint.ppAll segs h n r 1)) *
    ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (263 + i) - pub (26 + i))) % 2130706433 = 0
  by_cases hc : r < h ∧ r < segs * h ∧ r % h = 1
  · obtain ⟨hrh, hrs, hrm⟩ := hc
    have hr1 : r = 1 := by rw [Nat.mod_eq_of_lt hrh] at hrm; exact hrm
    subst hr1
    rw [Specie.Machines.DigestSpend.main_col, Specie.Machines.DigestMR.col_unb _ _ _ _ _ (Or.inl ⟨by omega, by omega⟩)]
    have := cb_row1_out F CP 0 (Or.inl rfl) hjs c hcoin i hi
    simp only [Nat.zero_mul, Nat.zero_add] at this
    rw [this, hpub i hi]
    simp
  · have : Specie.Machines.LayoutJoint.ppAll segs h n r 6 * Specie.Machines.LayoutJoint.ppAll segs h n r 1 = 0 := by
      rw [Specie.Machines.EnvOf.pp_6, Specie.Machines.EnvOf.pp_1]
      by_cases a : r < h <;> by_cases bb : r < segs * h ∧ r % h = 1 <;> simp [a, bb]
      exact hc ⟨a, bb.1, bb.2⟩
    rw [this]; simp

/-- The second coinbase's commitment weld holds mod p on every row. -/
theorem cb1_weld (F : RecFacts H b T segs h n s wired pub rest) (CP : CbPremises H b segs h n s wired pub) (hT : segs * h < T)
    (c : Specie.Protocol.Coin) (hcoin : b.coinbase[1]? = some c)
    (hpub : ∀ i, i < 12 → pub (132 + i) = lb (commit H c) i) (i : Nat) (hi : i < 12) :
    Specie.Lift.SatModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      (fun l n lp np pub_ FIRST LAST TRANS => (l 4824) * ((l (263 + i)) - (pub_ (132 + i)))) := by
  intro r hr
  have hh := F.hh
  have hjl : 1 < b.coinbase.length := (List.getElem?_eq_some_iff.1 hcoin).1
  have hjs : 1 < segs := by
    have := F.hL
    have : b.coinbase.length ≤ (segSpecsOf H b).length := by unfold segSpecsOf; simp
    omega
  show ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4824 *
    ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (263 + i) - pub (132 + i))) % 2130706433 = 0
  simp only [Specie.Machines.DigestSpend.main_col, col4824_eq]
  by_cases hp : r < segs * h ∧ r % h = 1
  · have p1 : Specie.Machines.LayoutJoint.ppAll segs h n r 1 = 1 := by rw [Specie.Machines.EnvOf.pp_1]; simp [hp]
    have e8 : frOf (witOf s) wired r 4608 = if s.pSCB2 r = true then 1 else 0 := by
      rw [Specie.Machines.CommitAtWitness.frOf_flag08]; rfl
    by_cases hs : s.pSCB2 r = true
    · have hq := hs
      rw [F.hscb] at hq
      simp only [decide_eq_true_eq] at hq
      obtain ⟨hd1, h2⟩ := hq
      have hr1 : r = 1 * h + 1 := by
        have := Nat.div_add_mod r h; rw [hp.2, hd1] at this; omega
      have := cb_row1_out F CP 1 (Or.inr ⟨rfl, h2⟩) hjs c hcoin i hi
      rw [Specie.Machines.DigestMR.col_unb _ _ _ _ _ (Or.inl ⟨by omega, by omega⟩)]
      rw [hr1] at e8 p1 ⊢
      rw [this, hpub i hi]
      simp
    · have : frOf (witOf s) wired r 4608 = 0 := by rw [e8]; simp [hs]
      rw [this]; simp
  · have p1 : Specie.Machines.LayoutJoint.ppAll segs h n r 1 = 0 := by rw [Specie.Machines.EnvOf.pp_1]; simp [hp]
    rw [p1]; simp

/-- With fewer than two coinbase coins the second-coinbase weld is vacuous. -/
theorem cb1_weld_none (F : RecFacts H b T segs h n s wired pub rest) (hlen : ¬ 2 ≤ b.coinbase.length) (i : Nat) :
    Specie.Lift.SatModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      (fun l n lp np pub_ FIRST LAST TRANS => (l 4824) * ((l (263 + i)) - (pub_ (132 + i)))) := by
  intro r hr
  show ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r 4824 *
    ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (263 + i) - pub (132 + i))) % 2130706433 = 0
  simp only [Specie.Machines.DigestSpend.main_col, col4824_eq]
  have e8 : frOf (witOf s) wired r 4608 = 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag08]
    show (if s.pSCB2 r = true then (1 : Int) else 0) = 0
    rw [F.hscb]; simp [hlen]
  rw [e8]; simp

end constructed

end Specie.Machines.CbWeld
