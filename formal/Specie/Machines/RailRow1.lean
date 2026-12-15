import Specie.Machines.DigestMR

/-!
The rail's row-1 seam on the constructed trace: gates `Specie.Extracted.StateRail.ogc180` and
`ogc183` (`pp 1 * (INO[0..1] - c48..49)`).
On row 1 of every segment the free INO lanes 0, 1 equal the latch of row 0's commitment-perm
output (the left half of the first fold hash). For a segment with a recorded coin that output is
`PZ aw ow` (the commit chain) and `inoOf` loads the limbs of `H.P aw ow`. A matured insert's
lanes come from the record (`RecFacts.hmat`). An inactive segment reads all-zero inputs and
`inoOf` loads the limbs of `H.P 0 0`.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.RailRow1

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain
open Specie.Machines.ColBuilder (col)
open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.ConstructProbe Specie.Machines.DigestSpend

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

open Specie.Gen.PubOfBlock in
/-- Row 0's commitment-perm output for any segment kind, from its INO cells and lane shape. -/
theorem row0_out (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs) (aw ow : Specie.Machines.LockAuth.Word)
    (hI0 : ∀ l, l < 24 → (l = 0 ∨ l = 1 ∨ 12 ≤ l) → frOf (witOf s) wired (j * h) l = if l < 12 then wlimb aw l else wlimb ow (l - 12))
    (hk : ((∀ i, 2 ≤ i → i < 12 → lb aw i = 0) ∧ frOf (witOf s) wired (j * h) 4376 = 0) ∨ (aw = ow ∧ frOf (witOf s) wired (j * h) 4376 = 1))
    (i : Nat) (hi : i < 12) : frOf (witOf s) wired (j * h) (263 + i) = lb (PZ aw ow) i := by
  have hh := F.hh
  have hi0 : frOf (witOf s) wired (j * h) 0 = lb aw 0 := by rw [hI0 0 (by omega) (by omega)]; simp [wlimb, lb]
  have hi1 : frOf (witOf s) wired (j * h) 1 = lb aw 1 := by rw [hI0 1 (by omega) (by omega)]; simp [wlimb, lb]
  have hown : ∀ i, i < 12 → frOf (witOf s) wired (j * h) (12 + i) = lb ow i := by
    intro i hi
    rw [hI0 (12 + i) (by omega) (by omega)]
    simp [wlimb, lb, show ¬ (12 + i < 12) by omega, hi]
  have hcarry := frOf_carries (witOf s) wired 72 (by decide)
  rcases hk with ⟨hz, f76⟩ | ⟨haw, f76⟩
  · obtain ⟨hlo, hhi⟩ := Specie.Machines.DigestTail.row0_lock segs h n j (frOf (witOf s) wired) pub (by omega) hjs f76 aw ow hz hi0 hi1 hown
    exact commit_out _ _ pub (wired 72) hcarry F.hW (j * h) aw ow hlo hhi i hi
  · subst haw
    obtain ⟨hlo, hhi⟩ := Specie.Machines.DigestTail.row0_reg segs h n j (frOf (witOf s) wired) pub (by omega) hjs f76 aw hi0 hi1 hown
    exact commit_out _ _ pub (wired 72) hcarry F.hW (j * h) aw aw hlo hhi i hi

open Specie.Gen.PubOfBlock in
/-- On row 1 of every segment, INO lane `i < 2` is the latch of row 0's perm output lane `i`. -/
theorem row1_seam (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs) (i : Nat) (hi : i < 2) :
    frOf (witOf s) wired (j * h + 1) i = frOf (witOf s) wired (j * h) (263 + i) := by
  have hh := F.hh
  have hd0 : j * h / h = j := Nat.mul_div_cancel j (by omega)
  have hm0 : j * h % h = 0 := Nat.mul_mod_left j h
  have hm1 : (j * h + 1) % h = 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hd1 : (j * h + 1) / h = j := Specie.Machines.SlotBits.seg_div h j 1 (by omega)
  have hP : H.P = PZ := funext fun x => funext fun y => F.hHP x y
  have lane1 : frOf (witOf s) wired (j * h + 1) i = inoOf H b h rest (j * h + 1) i := by
    rw [Specie.Machines.CommitAtWitness.frOf_ino _ _ _ i (by omega) (by omega), F.hI _ _ (by omega)]
  have hcell0 : ∀ l, l < 24 → (l = 0 ∨ l = 1 ∨ 12 ≤ l) → frOf (witOf s) wired (j * h) l = inoOf H b h rest (j * h) l := by
    intro l hl hn; rw [Specie.Machines.CommitAtWitness.frOf_ino _ _ _ l hl hn, F.hI _ _ (by omega)]
  by_cases hj : j < (segSpecsOf H b).length
  · have ha : (segSpecsOf H b)[j]? = some (segSpecsOf H b)[j] := List.getElem?_eq_getElem hj
    obtain ⟨oc, hcc, hcr⟩ := Specie.Machines.CoinCorr.corr_at H b j _ ha
    obtain ⟨-, -, -⟩ : True ∧ True ∧ True := ⟨trivial, trivial, trivial⟩
    cases oc with
    | none =>
      simp only [Specie.Machines.CoinCorr.CR] at hcr
      obtain ⟨aw, ow, sl, ⟨amt, hamt⟩, hr, hr0, hr1⟩ := F.hmat j _ ha hcr
      obtain ⟨l0, g0, -⟩ := Specie.Machines.DigestTail.tail_flags F j 0 (by omega) _ ha
      have f76 : frOf (witOf s) wired (j * h) 4376 = 0 := by
        rw [Specie.Machines.CommitAtWitness.frOf_flag76]; have := g0; simp [hcr] at this; exact this
      have hI0 : ∀ l, l < 24 → (l = 0 ∨ l = 1 ∨ 12 ≤ l) → frOf (witOf s) wired (j * h) l = if l < 12 then wlimb aw l else wlimb ow (l - 12) := by
        intro l hl hn; rw [hcell0 l hl hn]; simp [inoOf, hd0, hm0, hcc]; exact hr0 l hl
      have hout := row0_out F j hjs aw ow hI0 (Or.inl ⟨by subst hamt; exact Specie.Machines.DigestMR.amountWord_hz amt, f76⟩) i (by omega)
      rw [lane1, hout]
      simp [inoOf, hd1, hm1, hcc]
      rw [hr1 i (by omega)]
      simp [wlimb, lb, hP, show i < 12 by omega]
    | some t3 =>
      obtain ⟨aw, ow, sl⟩ := t3
      obtain ⟨l0, g0, -⟩ := Specie.Machines.DigestTail.tail_flags F j 0 (by omega) _ ha
      have hI0 : ∀ l, l < 24 → (l = 0 ∨ l = 1 ∨ 12 ≤ l) → frOf (witOf s) wired (j * h) l = if l < 12 then wlimb aw l else wlimb ow (l - 12) := by
        intro l hl hn; rw [hcell0 l hl hn]; simp [inoOf, hd0, hm0, hcc]
        split_ifs <;> simp_all
      have hk : ((∀ i, 2 ≤ i → i < 12 → lb aw i = 0) ∧ frOf (witOf s) wired (j * h) 4376 = 0) ∨ (aw = ow ∧ frOf (witOf s) wired (j * h) 4376 = 1) := by
        simp only [Specie.Machines.CoinCorr.CR] at hcr
        rw [Specie.Machines.CommitAtWitness.frOf_flag76]
        have g0' := g0; simp only [Nat.add_zero] at g0'
        rcases hcr with ⟨h01, ⟨amt, hamt⟩, -⟩ | ⟨h3, ⟨amt, hamt⟩, -⟩ | ⟨h5, hao, -⟩ | ⟨h4, ⟨amt, hamt⟩, -⟩
        · exact Or.inl ⟨by subst hamt; exact Specie.Machines.DigestMR.amountWord_hz amt, by rw [g0']; simp; omega⟩
        · exact Or.inl ⟨by subst hamt; exact Specie.Machines.DigestMR.amountWord_hz amt, by rw [g0']; simp [h3]⟩
        · exact Or.inr ⟨hao, by rw [g0']; simp [h5]⟩
        · exact Or.inl ⟨by subst hamt; exact Specie.Machines.DigestMR.amountWord_hz amt, by rw [g0']; simp [h4]⟩
      have hout := row0_out F j hjs aw ow hI0 hk i (by omega)
      rw [lane1, hout]
      simp [inoOf, hd1, hm1, hcc, hP, wlimb, lb, show i < 12 by omega]
  ·
    have hnone : (commitCoins H b)[j]? = none := by
      apply List.getElem?_eq_none
      have := (Specie.Machines.CoinCorr.corr_all H b).length_eq
      omega
    have hot : otOf (segSpecsOf H b) h (j * h) = none := by
      simp [otOf, hd0, List.getElem?_eq_none (show (segSpecsOf H b).length ≤ j by omega)]
    have f76 : frOf (witOf s) wired (j * h) 4376 = 0 := by
      rw [Specie.Machines.CommitAtWitness.frOf_flag76]
      obtain ⟨-, -, -, -, hG, -, -⟩ := F.hp
      show (if s.pSREGW (j * h) = true then (1 : Int) else 0) = 0
      rw [hG]; simp [hot]
    have hI0 : ∀ l, l < 24 → (l = 0 ∨ l = 1 ∨ 12 ≤ l) → frOf (witOf s) wired (j * h) l =
        if l < 12 then wlimb Specie.Machines.LockAuth.ZERO l else wlimb Specie.Machines.LockAuth.ZERO (l - 12) := by
      intro l hl hn; rw [hcell0 l hl hn]; simp [inoOf, hd0, hm0, hnone, wlimb, Specie.Machines.LockAuth.ZERO]
    have hz : ∀ i, 2 ≤ i → i < 12 → lb Specie.Machines.LockAuth.ZERO i = 0 := by intro i _ _; simp [lb, Specie.Machines.LockAuth.ZERO]
    have hout := row0_out F j hjs Specie.Machines.LockAuth.ZERO Specie.Machines.LockAuth.ZERO hI0 (Or.inl ⟨hz, f76⟩) i (by omega)
    rw [lane1, hout]
    simp [inoOf, hd1, hm1, hnone, hP, wlimb, lb, show i < 12 by omega, show i < 2 from hi]

open Specie.Extracted in
/-- Gates `ogc180` and `ogc183` hold on the constructed trace. -/
theorem rail_row1_gates (F : RecFacts H b T segs h n s wired pub rest) (hT : segs * h < T) :
    Specie.Lift.SatModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Extracted.StateRail.ogc180
    ∧ Specie.Lift.SatModP (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) Specie.Extracted.StateRail.ogc183 := by
  have hh := F.hh
  have key : ∀ i : Nat, i < 2 → ∀ r, r < T →
      Specie.Machines.LayoutJoint.ppAll segs h n r 1 * (frOf (witOf s) wired r i -
        col (48 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) = 0 := by
    intro i hi r hr
    rw [Specie.Machines.EnvOf.pp_1]
    by_cases hc : r < segs * h ∧ r % h = 1
    · obtain ⟨hlt, hm⟩ := hc
      have hd : r / h = r / h := rfl
      have hr' : r = (r / h) * h + 1 := by
        have := Nat.div_add_mod r h; rw [hm] at this; rw [Nat.mul_comm]; omega
      have hjs : r / h < segs := by
        by_contra hge
        have : segs * h ≤ (r / h) * h := Nat.mul_le_mul_right h (by omega)
        omega
      rw [hr']
      have e1 := row1_seam F (r / h) hjs i hi
      have e2 : col (48 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (r / h * h + 1) =
          frOf (witOf s) wired (r / h * h) (263 + i) := by
        have := Specie.Machines.DigestTail.latch_row1 segs h n (r / h) (frOf (witOf s) wired) pub (by omega) hjs i (by omega)
        interval_cases i <;> exact this
      rw [e2, e1]; simp
    · simp [hc]
  have col01 : ∀ (fr : Nat → Specie.Machines.ColBuilder.Row) (i : Nat), i < 2 →
      col i fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub = fun r => fr r i := by
    intro fr i hi; funext r; interval_cases i <;> rfl
  have fin : ∀ i : Nat, i < 2 → ∀ r, r < T →
      ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).pp r 1 *
        ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r i -
          (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main r (48 + i))) % 2130706433 = 0 := by
    intro i hi r hr
    rw [Specie.Machines.DigestSpend.main_col, Specie.Machines.DigestSpend.main_col, congrFun (col01 _ i hi) r]
    show (Specie.Machines.LayoutJoint.ppAll segs h n r 1 * _) % 2130706433 = 0
    rw [key i hi r hr]; rfl
  refine ⟨fun r hr => fin 0 (by omega) r hr, fun r hr => fin 1 (by omega) r hr⟩

end Specie.Machines.RailRow1
