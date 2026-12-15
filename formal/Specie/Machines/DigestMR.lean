import Specie.Machines.DigestTail

/-!
The leaf of a matured insert and of a release.
A matured insert's right operand is the popped commitment: the perm-72 output on its row 1, which
is that commitment when the record's INO lanes hold a preimage (`RecFacts.hmat`). A release's
right operand is the pair hash `h2(C, nf)`: the pair permutation at base 2443 reads
`[perm-72 output | NF]`, where C is the release's derived coin and NF the witnessed nullifier,
and `RIGHTB = SRELW * RELPAIR_out` on the row. The file ends by showing every non-coinbase
segment's leaf is its spec's leaf, so the trace's op list is the wire op table.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.DigestMR

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain
open Specie.Machines.ColBuilder (col)
open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.ConstructProbe Specie.Machines.DigestSpend Specie.Machines.OpDigest Specie.Machines.DigestTail

open Specie.Gen.PubOfBlock in
theorem wired2443_pack (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (a b : Specie.Machines.LockAuth.Word)
    (hlo : ∀ i, i < 12 → col (263 + i) fr pp pub r = lb a i)
    (hhi : ∀ i, i < 12 → col (2216 + i) fr pp pub r = lb b i) :
    wired_2443 (fun r' c => col c fr pp pub r') pp pub r = packW (ofWord a) (ofWord b) := by
  funext i
  unfold wired_2443 packW ofWord
  by_cases h1 : i < 12
  · simp only [h1, if_true]
    have := hlo i h1
    interval_cases i <;> simp_all [lb]
  · simp only [h1, if_false]
    by_cases h2 : i < 24
    · have := hhi (i - 12) (by omega)
      have e : 2216 + (i - 12) = 2204 + i := by omega
      rw [e] at this
      have h3 : i - 12 < 12 := by omega
      interval_cases i <;> simp_all [lb]
    · have h3 : ¬ (i - 12 < 12) := by omega
      simp only [h3, dif_neg, not_false_eq_true]
      repeat rw [if_neg (by omega)]

open Specie.Gen.PubOfBlock in
theorem rel_out (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (W : Nat → St)
    (hP : PermCarried fr 2443 W)
    (hW : ∀ r, W r = wired_2443 (fun r' c => col c fr pp pub r') pp pub r) (r : Nat) (a b : Specie.Machines.LockAuth.Word)
    (hlo : ∀ i, i < 12 → col (263 + i) fr pp pub r = lb a i)
    (hhi : ∀ i, i < 12 → col (2216 + i) fr pp pub r = lb b i) (i : Nat) (hi : i < 12) :
    fr r (2634 + i) = lb (PZ a b) i := by
  have h1 := out_is_perm hP r i hi
  have e : 2443 + 191 + i = 2634 + i := by omega
  rw [e] at h1
  rw [h1, hW r, wired2443_pack fr pp pub r a b hlo hhi]
  simp only [lb, hi, dif_pos, PZ, compress, permute, toInt]

theorem col_unb (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r c : Nat)
    (hc : (263 ≤ c ∧ c < 275) ∨ (2216 ≤ c ∧ c < 2228)) : col c fr pp pub r = fr r c := by
  refine Specie.Machines.HbOf.col_unbuilt fr pp pub r c (by omega) ?_
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (interval_cases c <;> decide +kernel)

/-- On a release row RIGHTB is the pair permutation's output. -/
theorem rightb_rel (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat)
    (h5 : fr r 4375 = 1) (h4 : fr r 4374 = 0) (h6 : fr r 4376 = 0) (i : Nat) (hi : i < 12) :
    col (1018 + i) fr pp pub r = fr r (2634 + i) := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c1018, Specie.Machines.ColBuilder.c1019, Specie.Machines.ColBuilder.c1020, Specie.Machines.ColBuilder.c1021, Specie.Machines.ColBuilder.c1022, Specie.Machines.ColBuilder.c1023, Specie.Machines.ColBuilder.c1024, Specie.Machines.ColBuilder.c1025, Specie.Machines.ColBuilder.c1026, Specie.Machines.ColBuilder.c1027, Specie.Machines.ColBuilder.c1028, Specie.Machines.ColBuilder.c1029, h5, h4, h6]

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

open Specie.Gen.PubOfBlock in
theorem amountWord_hz (amt : Int) : ∀ i, 2 ≤ i → i < 12 → lb (Specie.Protocol.amountWord amt) i = 0 := by
  intro i h2 h12
  simp [lb, Specie.Protocol.amountWord, Specie.Protocol.w, show i ≠ 0 by omega, show i ≠ 1 by omega, h12]

open Specie.Gen.PubOfBlock in
/-- The RIGHTB word of a release segment is `h2(C, nf)`. -/
theorem word_right_release (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs)
    (hn : b.coinbase.length ≤ j) (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op = 4)
    (aw ow sl : Specie.Machines.LockAuth.Word) (hc : (commitCoins H b)[j]? = some (some (aw, ow, sl)))
    (hamt : ∃ amt, aw = Specie.Protocol.amountWord amt) (nf : Specie.Machines.LockAuth.Word)
    (hnfj : (segNF H b)[j]? = some (some nf)) (hleaf : a.leaf = H.P (H.P aw ow) sl) (hr : a.right = H.P a.leaf nf) :
    Specie.Machines.LockAuth.word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) 1018 = a.right := by
  have hh := F.hh
  have hj0 : 1 ≤ j := by have := F.h1; omega
  obtain ⟨l0, g0, -⟩ := tail_flags F j 0 (by omega) a ha
  obtain ⟨l1, g1, r1⟩ := tail_flags F j 1 (by omega) a ha
  obtain ⟨amt, rfl⟩ := hamt
  have hC : ∀ i, i < 12 → frOf (witOf s) wired (j * h + 1) (263 + i) = lb (PZ (PZ (Specie.Protocol.amountWord amt) ow) sl) i :=
    fun i hi => Specie.Machines.CommitAtWitness.commit_at_witness H b segs h n j (witOf s) wired rest pub F.hHP F.hW (by omega) hj0 hjs F.hI
      _ ow sl hc (amountWord_hz amt) (by simpa [hop] using l0) (by simpa [hop] using g0) (by rw [l1]; simp [hop]) (by rw [g1]; simp [hop])
      (scb2_zero F j hn) i hi
  have hd : (j * h + 1) / h = j := Specie.Machines.SlotBits.seg_div h j 1 (by omega)
  have hN : ∀ i, i < 12 → frOf (witOf s) wired (j * h + 1) (2216 + i) = lb nf i := by
    intro i hi
    rw [Specie.Machines.DigestRows.frOf_free _ _ _ _ (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
    have := F.hnf j nf hnfj 1 (by omega) i
    interval_cases i <;> simpa [frOfWit, witOf, lb, wlimb] using this
  have hout : ∀ i, i < 12 → frOf (witOf s) wired (j * h + 1) (2634 + i) =
      lb (PZ (PZ (PZ (Specie.Protocol.amountWord amt) ow) sl) nf) i :=
    fun i hi => rel_out _ _ pub (wired 2443) (frOf_carries (witOf s) wired 2443 (by decide)) F.hW2443 (j * h + 1) _ nf
      (fun i hi => by rw [col_unb _ _ _ _ _ (Or.inl ⟨by omega, by omega⟩)]; simpa using hC i hi)
      (fun i hi => by rw [col_unb _ _ _ _ _ (Or.inr ⟨by omega, by omega⟩)]; exact hN i hi) i hi
  have f5 : frOf (witOf s) wired (j * h + 1) 4375 = 1 := by
    rw [Specie.Machines.DigestRows.frOf_free _ _ _ _ (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
    show (witOf s).SRELW (j * h + 1) = 1
    rw [r1]; simp [hop]
  have f4 : frOf (witOf s) wired (j * h + 1) 4374 = 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag74, l1]; simp [hop]
  have f6 : frOf (witOf s) wired (j * h + 1) 4376 = 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag76, g1]; simp [hop]
  funext i
  rcases i with ⟨i, hi⟩
  rw [hr, hleaf, F.hHP, F.hHP, F.hHP]
  show (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main (j * h + 1) (1018 + i) = _
  rw [Specie.Machines.DigestSpend.main_col, rightb_rel _ _ pub _ f5 f4 f6 i hi, hout i hi]
  simp [lb, hi]

open Specie.Gen.PubOfBlock in
/-- The RIGHTB word of a matured insert is the popped commitment, via the commit chain. -/
theorem word_right_matured (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs)
    (hn : b.coinbase.length ≤ j) (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op = 2)
    (hcm : (commitCoins H b)[j]? = some none) :
    Specie.Machines.LockAuth.word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) 1018 = a.right := by
  have hh := F.hh
  have hj0 : 1 ≤ j := by have := F.h1; omega
  obtain ⟨aw, ow, sl, ⟨amt, hamt⟩, hr, hr0, hr1⟩ := F.hmat j a ha hop
  obtain ⟨l0, g0, -⟩ := tail_flags F j 0 (by omega) a ha
  obtain ⟨l1, g1, r1⟩ := tail_flags F j 1 (by omega) a ha
  have hd0 : j * h / h = j := Nat.mul_div_cancel j (by omega)
  have hm0 : j * h % h = 0 := Nat.mul_mod_left j h
  have hm1 : (j * h + 1) % h = 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hd1 : (j * h + 1) / h = j := Specie.Machines.SlotBits.seg_div h j 1 (by omega)
  have he0 : ∀ l, inoOf H b h rest (j * h) l = if l < 12 then wlimb aw l else if l < 24 then wlimb ow (l - 12) else rest (j * h) l := by
    intro l
    have : inoOf H b h rest (j * h) l = rest (j * h) l := by simp [inoOf, hd0, hm0, hcm]
    rw [this]
    by_cases h1 : l < 12
    · simp [h1, hr0 l (by omega)]
    · by_cases h2 : l < 24
      · simp [h1, h2, hr0 l h2]
      · simp [h1, h2]
  have he1 : ∀ l, inoOf H b h rest (j * h + 1) l = if l < 12 then wlimb (H.P aw ow) l else if l < 24 then wlimb sl (l - 12) else rest (j * h + 1) l := by
    intro l
    have : inoOf H b h rest (j * h + 1) l = rest (j * h + 1) l := by simp [inoOf, hd1, hm1, hcm]
    rw [this]
    by_cases h1 : l < 12
    · simp [h1, hr1 l (by omega)]
    · by_cases h2 : l < 24
      · simp [h1, h2, hr1 l h2]
      · simp [h1, h2]
  have hC := fun i hi => Specie.Machines.CommitAtWitness.commit_at_witness_core H b segs h n j (witOf s) wired rest pub F.hHP F.hW (by omega) hj0 hjs F.hI
      aw ow sl he0 he1 (by subst hamt; exact amountWord_hz amt) (by simpa [hop] using l0) (by simpa [hop] using g0) (by rw [l1]; simp [hop])
      (by rw [g1]; simp [hop]) (scb2_zero F j hn) i hi
  have f5 : frOf (witOf s) wired (j * h + 1) 4375 = 0 := by
    rw [Specie.Machines.DigestRows.frOf_free _ _ _ _ (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
    show (witOf s).SRELW (j * h + 1) = 0
    rw [r1]; simp [hop]
  have f4 : frOf (witOf s) wired (j * h + 1) 4374 = 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag74, l1]; simp [hop]
  have f6 : frOf (witOf s) wired (j * h + 1) 4376 = 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag76, g1]; simp [hop]
  funext i
  rcases i with ⟨i, hi⟩
  rw [hr, F.hHP, F.hHP]
  show (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main (j * h + 1) (1018 + i) = _
  rw [Specie.Machines.DigestSpend.main_col, Specie.Machines.DigestRows.rightb_spend _ _ pub _ f5 f4 f6 i hi, hC i hi]
  simp [lb, hi]

open Specie.Gen.PubOfBlock in
/-- The leaf of every segment after the coinbase ones is its spec's leaf. -/
theorem leaf_all (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs)
    (hn : b.coinbase.length ≤ j) (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a) :
    PZ (opWord (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1))
      (Specie.Machines.LockAuth.word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) 1018)
      = Specie.Protocol.ExecLink.specLeaf H a := by
  by_cases hmr : a.op = 2 ∨ a.op = 4
  · obtain ⟨oc, hc, hcr⟩ := Specie.Machines.CoinCorr.corr_at H b j a ha
    rcases hmr with h2 | h4
    · cases oc with
      | none =>
        have hr := word_right_matured F j hjs hn a ha h2 hc
        rw [opword_seg F j hjs hn a ha, hr]
        simp [Specie.Protocol.ExecLink.specLeaf, F.hHP]
      | some t3 => obtain ⟨aw, ow, sl⟩ := t3; simp only [Specie.Machines.CoinCorr.CR] at hcr; omega
    · cases oc with
      | none => simp only [Specie.Machines.CoinCorr.CR] at hcr; omega
      | some t3 =>
        obtain ⟨aw, ow, sl⟩ := t3
        simp only [Specie.Machines.CoinCorr.CR] at hcr
        obtain ⟨onf, hnfj, hnr⟩ := Specie.Machines.CoinCorr.nf_corr_at H b j a ha
        cases onf with
        | none => simp only [Specie.Machines.CoinCorr.NR] at hnr; omega
        | some nf =>
          simp only [Specie.Machines.CoinCorr.NR] at hnr
          rcases hcr with ⟨h01, -⟩ | ⟨h3, -⟩ | ⟨h5, -⟩ | ⟨-, hamt, hleaf⟩
          · omega
          · omega
          · omega
          · have hr := word_right_release F j hjs hn a ha h4 aw ow sl (by simpa using hc) hamt nf (by simpa using hnfj) hleaf hnr.2
            rw [opword_seg F j hjs hn a ha, hr]
            simp [Specie.Protocol.ExecLink.specLeaf, F.hHP]
  · exact leaf_known F j hjs hn a ha ⟨fun h => hmr (Or.inl h), fun h => hmr (Or.inr h)⟩

/-- The constructed trace's op list equals the wire op table. -/
theorem oplist_eq_table_all (F : RecFacts H b T segs h n s wired pub rest) (hT : segs * h < T) (hjs : (segSpecsOf H b).length ≤ segs) :
    opList (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) PZ
      ((traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).T - 1) = Specie.Protocol.opTable H b :=
  Specie.Machines.DigestAssemble.oplist_eq_table H b T segs h n s wired pub PZ F.hp (by have := F.hh; omega) F.h1 F.h2 hjs hT F.hscb
    (fun j hj _ => Specie.Machines.RecFactsOf.hops_of H b j _ (List.getElem?_eq_getElem hj))
    (fun j hj hn => leaf_all F j (by have := hjs; omega) hn _ (List.getElem?_eq_getElem hj))

end Specie.Machines.DigestMR
