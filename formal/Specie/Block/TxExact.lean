import Specie.Block.TxCountsRows
import Specie.Block.AmountSat
import Specie.Block.SecSat

/-!
Exact limb sums at a transaction's end window: `c538` / `c539` (the input amounts' low / high
limbs), `c540` / `c541` (the outputs'), and the lock amount's limbs `c1759` / `c1760`.
The run accumulators restart on a transaction's first delete and add a weight at every segment
start (`Specie.Block.TxCounts.accSeq`), so at the window they are plain sums of the weights over the
transaction's segment run. The weights are the INO limbs, which `commitCoins` aligns with the
transaction's own coins.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.TxExact

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Block.AmountSat Specie.Machines.DigestSpend

/-- The sum of W over the m segments starting at a. -/
def runSum (W : Nat → Int) (a m : Nat) : Int := ((List.range m).map (fun t => W (a + t))).sum

/-- An accumulator started at a run's first delete is the plain sum of its weights over the run. -/
theorem accSeq_run (d W : Nat → Int) (hd01 : ∀ j, d j = 0 ∨ d j = 1) (a : Nat) (hd1 : d a = 1) (hst : a = 0 ∨ d (a - 1) = 0) :
    ∀ m, (∀ j, a < j → j ≤ a + m → ¬ (d j = 1 ∧ d (j - 1) = 0)) → accSeq d W (a + m) = runSum W a (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro _
    unfold runSum
    rcases a with _ | a'
    · simp [accSeq, List.range_succ]
    · have hda : d a' = 0 := by
        rcases hst with h0 | h0
        · omega
        · simpa using h0
      simp [accSeq, hd1, hda, List.range_succ]
  | succ m ih =>
    intro hnr
    have h1 := ih (fun j hj1 hj2 => hnr j hj1 (by omega))
    have h2 := hnr (a + m + 1) (by omega) (by omega)
    have hdm := hd01 (a + m + 1)
    have hdp := hd01 (a + m)
    have hfac : (1 - d (a + m + 1) * (1 - d (a + m))) = 1 := by
      rcases hdm with h | h <;> rcases hdp with h' | h' <;> simp [h, h'] at h2 ⊢
    show accSeq d W (a + m + 1) = _
    simp only [accSeq]
    rw [hfac, mul_one, h1]
    unfold runSum
    rw [List.range_succ (n := m + 1), List.map_append, List.sum_append]
    simp [Nat.add_assoc]

section layout

variable {Sig : Type} (H : Prim) (b : Body Sig)

/-- The coins `commitCoins` lists for transaction k. -/
def blkC (k : Nat) : List (Option (Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word)) :=
  match b.txs[k]? with
  | some tx => tx.inputs.map (fun i => some (Specie.Protocol.amountWord i.coin.amount, i.coin.owner, i.coin.salt))
      ++ tx.outputs.map (fun o => some (Specie.Protocol.amountWord o.coin.amount, o.coin.owner, o.coin.salt))
      ++ (match tx.kind with
          | .spend => []
          | .lock a cid mc => [some (Specie.Protocol.amountWord a, mc, cid.chainId)]
          | .register cid _ => [some (cid, cid, Specie.Machines.LockAuth.ZERO)])
  | none => []

def cbmatC : List (Option (Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word × Specie.Machines.LockAuth.Word)) :=
  b.coinbase.map (fun c => some (Specie.Protocol.amountWord c.amount, c.owner, c.salt)) ++ b.matured.map (fun _ => none)

theorem commitCoins_eq : commitCoins H b = cbmatC b ++ (List.range b.txs.length).flatMap (blkC b)
    ++ b.releases.map (fun r => some (Specie.Protocol.amountWord (Specie.Protocol.releaseCoin H r).amount,
      (Specie.Protocol.releaseCoin H r).owner, (Specie.Protocol.releaseCoin H r).salt)) := by
  unfold commitCoins cbmatC blkC
  simp only [List.append_assoc]
  rfl

theorem blkC_len (k : Nat) : (blkC b k).length = (blk H b k).length := by
  unfold blkC blk
  cases hk : b.txs[k]? with
  | none => simp
  | some tx =>
    simp only []
    unfold txSpecs
    cases tx.kind <;> simp

theorem cbmatC_len : (cbmatC b).length = (cbmat H b).length := by
  unfold cbmatC cbmat; simp

theorem flatC_len (i : Nat) : ((List.range i).flatMap (blkC b)).length = ((List.range i).flatMap (blk H b)).length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Specie.Machines.DigestStructural.flatMap_range_len_succ, Specie.Machines.DigestStructural.flatMap_range_len_succ, ih, blkC_len]

end layout

theorem flat_get {α : Type} (g : Nat → List α) (n i t : Nat) (hi : i < n) (ht : t < (g i).length) :
    ((List.range n).flatMap g)[((List.range i).flatMap g).length + t]? = (g i)[t]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hin : i < n
    · have hlt : ((List.range i).flatMap g).length + t < ((List.range n).flatMap g).length := by
        have h1 := Specie.Machines.DigestStructural.flatMap_range_len_succ g i
        have h2 := Specie.Machines.DigestStructural.flatMap_range_len_mono g (i + 1) n (by omega)
        omega
      rw [List.getElem?_append_left hlt]
      exact ih hin
    · have hieq : i = n := by omega
      subst hieq
      rw [List.getElem?_append_right (by omega)]
      simp [Nat.add_sub_cancel_left]

section txlayout

variable {Sig : Type} (H : Prim) (b : Body Sig)

/-- The spec at a global position inside transaction i's block. -/
theorem spec_at_block (i t : Nat) (hi : i < b.txs.length) (ht : t < (blk H b i).length) :
    (segSpecsOf H b)[(cbmat H b ++ (List.range i).flatMap (blk H b)).length + t]? = (blk H b i)[t]? := by
  rw [segSpecs_eq]
  have hlt : (cbmat H b ++ (List.range i).flatMap (blk H b)).length + t < (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length := by
    have h1 := flat_get (blk H b) b.txs.length i t hi ht
    have h2 : ((List.range b.txs.length).flatMap (blk H b))[((List.range i).flatMap (blk H b)).length + t]?.isSome = true := by
      rw [h1]; exact (by simpa using ht)
    have := (List.getElem?_eq_some_iff.1 (Option.isSome_iff_exists.1 h2 |>.choose_spec)).1
    simp only [List.length_append]; omega
  rw [List.getElem?_append_left hlt]
  rw [List.length_append, Nat.add_assoc, List.getElem?_append_right (by omega)]
  rw [show (cbmat H b).length + (((List.range i).flatMap (blk H b)).length + t) - (cbmat H b).length = ((List.range i).flatMap (blk H b)).length + t by omega]
  exact flat_get (blk H b) b.txs.length i t hi ht

/-- The coin at the same global position inside transaction i's block. -/
theorem coin_at_block (i t : Nat) (hi : i < b.txs.length) (ht : t < (blkC b i).length) :
    (commitCoins H b)[(cbmat H b ++ (List.range i).flatMap (blk H b)).length + t]? = (blkC b i)[t]? := by
  rw [commitCoins_eq]
  have hlen : (cbmat H b ++ (List.range i).flatMap (blk H b)).length = (cbmatC b ++ (List.range i).flatMap (blkC b)).length := by
    simp only [List.length_append, cbmatC_len H b, flatC_len H b]
  rw [hlen]
  have hlt : (cbmatC b ++ (List.range i).flatMap (blkC b)).length + t < (cbmatC b ++ (List.range b.txs.length).flatMap (blkC b)).length := by
    have h1 := flat_get (blkC b) b.txs.length i t hi ht
    have h2 : ((List.range b.txs.length).flatMap (blkC b))[((List.range i).flatMap (blkC b)).length + t]?.isSome = true := by
      rw [h1]; exact (by simpa using ht)
    have := (List.getElem?_eq_some_iff.1 (Option.isSome_iff_exists.1 h2 |>.choose_spec)).1
    simp only [List.length_append]; omega
  rw [List.getElem?_append_left hlt]
  rw [List.length_append, Nat.add_assoc, List.getElem?_append_right (by omega)]
  rw [show (cbmatC b).length + (((List.range i).flatMap (blkC b)).length + t) - (cbmatC b).length = ((List.range i).flatMap (blkC b)).length + t by omega]
  exact flat_get (blkC b) b.txs.length i t hi ht

end txlayout

theorem get_ins {α : Type} (A B C : List α) (t : Nat) (h : t < A.length) : (A ++ B ++ C)[t]? = A[t]? := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left h]

theorem get_outs {α : Type} (A B C : List α) (t : Nat) (h : t < B.length) : (A ++ B ++ C)[A.length + t]? = B[t]? := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem get_outs' {α : Type} (A B C : List α) (n t : Nat) (hn : A.length = n) (h : t < B.length) : (A ++ B ++ C)[n + t]? = B[t]? := by
  subst hn; exact get_outs A B C t h

theorem get_tail {α : Type} (A B C : List α) (n t : Nat) (hn : (A ++ B).length = n) : (A ++ B ++ C)[n + t]? = C[t]? := by
  subst hn
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem get_tail0 {α : Type} (A B C : List α) (n : Nat) (hn : (A ++ B).length = n) : (A ++ B ++ C)[n]? = C[0]? := by
  simpa using get_tail A B C n 0 hn

section txlayout2

variable {Sig : Type} (H : Prim) (b : Body Sig)

/-- The segment layout of a transaction ending at the last-non-tail segment q. -/
theorem tx_layout (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (q : Nat)
    (hq : lastNonTail (segSpecsOf H b) q = true) :
    ∃ (i : Nat) (tx : Tx Sig) (a : Nat), b.txs[i]? = some tx ∧ a = (cbmat H b ++ (List.range i).flatMap (blk H b)).length
      ∧ q + 1 = a + tx.inputs.length + tx.outputs.length
      ∧ (a = 0 ∨ dS (segSpecsOf H b) (a - 1) = 0)
      ∧ (∀ t, t < tx.inputs.length → dS (segSpecsOf H b) (a + t) = 1 ∧ ovS (segSpecsOf H b) (a + t) = 0
          ∧ ∃ inp, tx.inputs[t]? = some inp
            ∧ (commitCoins H b)[a + t]? = some (some (amountWord inp.coin.amount, inp.coin.owner, inp.coin.salt)))
      ∧ (∀ t, t < tx.outputs.length → dS (segSpecsOf H b) (a + tx.inputs.length + t) = 0 ∧ ovS (segSpecsOf H b) (a + tx.inputs.length + t) = 1
          ∧ ∃ o, tx.outputs[t]? = some o
            ∧ (commitCoins H b)[a + tx.inputs.length + t]? = some (some (amountWord o.coin.amount, o.coin.owner, o.coin.salt))
            ∧ ∃ sp : OpSpec, (segSpecsOf H b)[a + tx.inputs.length + t]? = some sp ∧ sp.op = 1 ∧ sp.txi = i + 1)
      ∧ (∀ a' o mc, tx.kind = .lock a' o mc → (segSpecsOf H b)[a + tx.inputs.length + tx.outputs.length]? = some ⟨3, i + 1, 0, H.P (amountWord a') mc, Specie.Machines.LockAuth.ZERO, 0⟩
          ∧ (commitCoins H b)[a + tx.inputs.length + tx.outputs.length]? = some (some (amountWord a', mc, o.chainId)))
      ∧ ((segSpecsOf H b).take (q + 1)).foldl stepL (0, 0, 0) = ((tx.inputs.length : Int), (tx.outputs.length : Int), 0)
      ∧ (segSpecsOf H b).take (q + 1) = (cbmat H b ++ (List.range i).flatMap (blk H b))
        ++ (tx.inputs.map (fun i' => (⟨0, i + 1, i'.slot, commit H i'.coin, commit H i'.coin, 0⟩ : OpSpec))
          ++ tx.outputs.map (fun o => (⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec))) := by
  obtain ⟨i, tx, htx, hst, hdec⟩ := lnt_state H b hsh q hq
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
  have hqlen : q < (segSpecsOf H b).length := by
    unfold lastNonTail at hq
    cases ha : (segSpecsOf H b)[q]? with
    | none => rw [ha] at hq; simp at hq
    | some x => exact (List.getElem?_eq_some_iff.1 ha).1
  have hlen : ((segSpecsOf H b).take (q + 1)).length = q + 1 := by rw [List.length_take]; omega
  rw [hdec] at hlen
  simp only [List.length_append, List.length_map] at hlen
  set a := (cbmat H b ++ (List.range i).flatMap (blk H b)).length with ha
  have hak : a = (cbmat H b).length + ((List.range i).flatMap (blk H b)).length := by rw [ha]; simp only [List.length_append]
  have hparts := blk_parts H b i tx htx
  have hblk0 : (blk H b i).length ≥ tx.inputs.length + tx.outputs.length := by
    rw [hparts]; simp only [List.length_append, List.length_map]; omega
  refine ⟨i, tx, a, htx, rfl, by omega, ?_, ?_, ?_, ?_, hst, hdec⟩
  · by_cases h0 : a = 0
    · exact Or.inl h0
    · right
      have hlt : a - 1 < (segSpecsOf H b).length := by omega
      have hrun := accSeq_runL (segSpecsOf H b) (a - 1) hlt
      have htk : (segSpecsOf H b).take (a - 1 + 1) = cbmat H b ++ (List.range i).flatMap (blk H b) := by
        have : (segSpecsOf H b).take a = ((segSpecsOf H b).take (q + 1)).take a := by
          rw [List.take_take]; congr 1; omega
        rw [show a - 1 + 1 = a by omega, this, hdec]
        exact List.take_left' (by rw [ha])
      rw [hrun.2.2, htk]
      exact prefix_good H b hsh i (le_of_lt hi)
  · intro t ht
    have hs := spec_at_block H b i t hi (by omega)
    have hc := coin_at_block H b i t hi (by
      unfold blkC; rw [htx]; simp only [List.length_append, List.length_map]; omega)
    rw [hparts, get_ins _ _ _ t (by simp; omega), ← ha] at hs
    rw [← ha] at hc
    obtain ⟨inp, hinp⟩ : ∃ inp, tx.inputs[t]? = some inp := ⟨tx.inputs[t], List.getElem?_eq_getElem ht⟩
    simp only [List.getElem?_map, hinp] at hs
    refine ⟨?_, ?_, inp, hinp, ?_⟩
    · unfold dS; rw [hs]; simp
    · unfold ovS; rw [hs]; simp
    · rw [hc]; unfold blkC; rw [htx]; simp only []
      rw [get_ins _ _ _ t (by simp; omega)]
      simp [hinp]
  · intro t ht
    have hs := spec_at_block H b i (tx.inputs.length + t) hi (by omega)
    have hc := coin_at_block H b i (tx.inputs.length + t) hi (by
      unfold blkC; rw [htx]; simp only [List.length_append, List.length_map]; omega)
    rw [hparts, get_outs' _ _ _ tx.inputs.length t (by simp) (by simp; omega), ← ha] at hs
    rw [← ha] at hc
    rw [show a + tx.inputs.length + t = a + (tx.inputs.length + t) by omega]
    obtain ⟨o, ho⟩ : ∃ o, tx.outputs[t]? = some o := ⟨tx.outputs[t], List.getElem?_eq_getElem ht⟩
    simp only [List.getElem?_map, ho] at hs
    refine ⟨?_, ?_, o, ho, ?_, ?_⟩
    · unfold dS; rw [hs]; simp
    · unfold ovS; rw [hs]; simp
    · rw [hc]; unfold blkC; rw [htx]; simp only []
      rw [get_outs' _ _ _ tx.inputs.length t (by simp) (by simp; omega)]
      simp [ho]
    · refine ⟨⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩, ?_, rfl, rfl⟩
      exact hs

  · intro a' o mc hk
    have hparts' := hparts
    rw [hk] at hparts'
    have hbl : (blk H b i).length = tx.inputs.length + tx.outputs.length + 1 := by
      rw [hparts']; simp; omega
    have hs := spec_at_block H b i (tx.inputs.length + tx.outputs.length) hi (by omega)
    have hc := coin_at_block H b i (tx.inputs.length + tx.outputs.length) hi (by
      unfold blkC; rw [htx]; simp only [hk]; simp)
    rw [hparts', get_tail0 _ _ _ (tx.inputs.length + tx.outputs.length) (by simp), ← ha] at hs
    rw [← ha] at hc
    refine ⟨?_, ?_⟩
    · rw [Nat.add_assoc]; rw [hs]; simp
    · rw [Nat.add_assoc, hc]; unfold blkC; rw [htx]; simp only [hk]
      rw [get_tail0 _ _ _ (tx.inputs.length + tx.outputs.length) (by simp)]; simp

end txlayout2

section vals

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- The INO limbs at a segment start are the limbs of the coin `commitCoins` lists there. -/
theorem ino_val (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (aw ow sl : Specie.Machines.LockAuth.Word)
    (hc : (commitCoins H b)[j]? = some (some (aw, ow, sl))) :
    frOf (witOf s) wired (j * h) 0 = wlimb aw 0 ∧ frOf (witOf s) wired (j * h) 1 = wlimb aw 1 := by
  have hh := F.hh
  have hm0 : j * h % h = 0 := Nat.mul_mod_left j h
  have hd0 : j * h / h = j := Nat.mul_div_cancel j (by omega)
  have e0 := F.hI (j * h) 0 (by omega)
  have e1 := F.hI (j * h) 1 (by omega)
  rw [Specie.Machines.CommitAtWitness.frOf_ino _ _ _ 0 (by omega) (by omega), Specie.Machines.CommitAtWitness.frOf_ino _ _ _ 1 (by omega) (by omega), e0, e1]
  simp [inoOf, hd0, hm0, hc]

theorem amount_limbs (amt : Int) : wlimb (amountWord amt) 0 = amt % 65536 ∧ wlimb (amountWord amt) 1 = amt / 65536 := by
  simp [wlimb, amountWord, w, lo16, hi16]

end vals

theorem runSum_zero (W : Nat → Int) (a : Nat) : runSum W a 0 = 0 := by unfold runSum; simp

theorem runSum_succ (W : Nat → Int) (a m : Nat) : runSum W a (m + 1) = W a + runSum W (a + 1) m := by
  unfold runSum
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.sum_cons, List.map_map, Nat.add_zero]
  congr 1
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp]
  congr 1
  omega

theorem runSum_add (W : Nat → Int) (a m1 m2 : Nat) : runSum W a (m1 + m2) = runSum W a m1 + runSum W (a + m1) m2 := by
  induction m1 generalizing a with
  | zero => simp [runSum_zero]
  | succ m1 ih =>
    rw [show m1 + 1 + m2 = (m1 + m2) + 1 by omega, runSum_succ, ih, runSum_succ, Nat.add_assoc]
    rw [show a + (1 + m1) = a + (m1 + 1) by omega]; ring

theorem runSum_all_zero (W : Nat → Int) (a : Nat) : ∀ m, (∀ t, t < m → W (a + t) = 0) → runSum W a m = 0 := by
  intro m
  induction m generalizing a with
  | zero => intro _; exact runSum_zero W a
  | succ m ih =>
    intro h
    rw [runSum_succ, ih (a + 1) (fun t ht => by have := h (t + 1) (by omega); rwa [show a + (t + 1) = a + 1 + t by omega] at this)]
    have := h 0 (by omega); simp at this; simp [this]

theorem runSum_list {α : Type} (f : α → Int) (W : Nat → Int) :
    ∀ (l : List α) (a : Nat), (∀ t, t < l.length → ∃ x, l[t]? = some x ∧ W (a + t) = f x) → runSum W a l.length = (l.map f).sum := by
  intro l
  induction l with
  | nil => intro a _; exact runSum_zero W a
  | cons x l ih =>
    intro a h
    rw [List.length_cons, runSum_succ, ih (a + 1) (fun t ht => by
      obtain ⟨y, hy, hw⟩ := h (t + 1) (by simp; omega)
      exact ⟨y, by simpa using hy, by rwa [show a + (t + 1) = a + 1 + t by omega] at hw⟩)]
    obtain ⟨y, hy, hw⟩ := h 0 (by simp)
    simp at hy; subst hy
    simp only [Nat.add_zero] at hw
    simp [hw]

theorem limbs_sum (l : List Int) : (l.map (fun x => x % 65536)).sum + 65536 * (l.map (fun x => x / 65536)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := Int.emod_add_mul_ediv x 65536
    linarith

section window

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem rec540 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c540 fr pp pub (r + 1) = Specie.Machines.ColBuilder.c540 fr pp pub r * (1 - pp (r + 1) 0 * Specie.Machines.ColBuilder.c2962 fr pp pub (r + 1))
      + pp (r + 1) 0 * ((fr (r + 1) 2955 - pp (r + 1) 6 - fr (r + 1) 4608 - fr (r + 1) 4375) * fr (r + 1) 0) := by
  simp only [Specie.Machines.ColBuilder.c540]; ring

theorem rec541 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.c541 fr pp pub (r + 1) = Specie.Machines.ColBuilder.c541 fr pp pub r * (1 - pp (r + 1) 0 * Specie.Machines.ColBuilder.c2962 fr pp pub (r + 1))
      + pp (r + 1) 0 * ((fr (r + 1) 2955 - pp (r + 1) 6 - fr (r + 1) 4608 - fr (r + 1) 4375) * fr (r + 1) 1) := by
  simp only [Specie.Machines.ColBuilder.c541]; ring

/-- Exact limb sums at a transaction's end window for inputs, outputs and lock amount. -/
theorem sums_at_window (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hstx : s.dSTXEW = stxewAt (segSpecsOf H b) h) (r : Nat) (hr : frOf (witOf s) wired r 2963 = 1) :
    ∃ (i : Nat) (tx : Tx Sig) (q a : Nat), b.txs[i]? = some tx ∧ r = q * h + (h - 1) ∧ q < segs ∧ q < (segSpecsOf H b).length
      ∧ q + 1 = a + tx.inputs.length + tx.outputs.length
      ∧ (∀ a' o mc, tx.kind = .lock a' o mc → (segSpecsOf H b)[q + 1]? = some ⟨3, i + 1, 0, H.P (amountWord a') mc, Specie.Machines.LockAuth.ZERO, 0⟩
          ∧ (commitCoins H b)[q + 1]? = some (some (amountWord a', mc, o.chainId)))
      ∧ (∃ sp : OpSpec, (segSpecsOf H b)[q]? = some sp ∧ sp.op = 1 ∧ sp.txi = i + 1)
      ∧ Specie.Machines.ColBuilder.c4827 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.length : Int)
      ∧ Specie.Machines.ColBuilder.c4828 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.outputs.length : Int)
      ∧ Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.map (fun x => x.coin.amount % 65536)).sum
      ∧ Specie.Machines.ColBuilder.c539 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.inputs.map (fun x => x.coin.amount / 65536)).sum
      ∧ Specie.Machines.ColBuilder.c540 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.outputs.map (fun x => x.coin.amount % 65536)).sum
      ∧ Specie.Machines.ColBuilder.c541 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = (tx.outputs.map (fun x => x.coin.amount / 65536)).sum
      ∧ (segSpecsOf H b).take (q + 1) = (cbmat H b ++ (List.range i).flatMap (blk H b))
        ++ (tx.inputs.map (fun i' => (⟨0, i + 1, i'.slot, commit H i'.coin, commit H i'.coin, 0⟩ : OpSpec))
          ++ tx.outputs.map (fun o => (⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec))) := by
  have hh := F.hh
  have h2 : 2 ≤ h := by omega
  have hdiv : ∀ j, j * h / h = j := fun j => Nat.mul_div_cancel j (by omega)
  obtain ⟨q, hqr, hqlen, hqs, hlnt⟩ := window_seg F hstx r hr
  obtain ⟨i, tx, a, htx, ha, hq1, hstart, hins, houts, hlock, hst0, hdec0⟩ := tx_layout H b hsh q hlnt
  obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
  have hseq : ∀ rr, rr < segs * h → frOf (witOf s) wired rr 2954 = dS (segSpecsOf H b) (rr / h) := fun rr _ => d_row F rr
  have key : ∀ (l : Nat) (Gseg : Nat → Int) (Wrow : Nat → Int) (C : Nat → Int),
      (∀ j, j ≤ q → Wrow (j * h) = Gseg j * frOf (witOf s) wired (j * h) l) →
      C 0 = Wrow 0 →
      (∀ rr, C (rr + 1) = C rr * (1 - Specie.Machines.LayoutJoint.ppAll segs h n (rr + 1) 0 * Specie.Machines.ColBuilder.c2962 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (rr + 1))
        + Specie.Machines.LayoutJoint.ppAll segs h n (rr + 1) 0 * Wrow (rr + 1)) →
      C (q * h + (h - 1)) = runSum (fun j => Gseg j * frOf (witOf s) wired (j * h) l) a (tx.inputs.length + tx.outputs.length) := by
    intro l Gseg Wrow C hrow hC0 hC
    have hacc := acc_seg (frOf (witOf s) wired) pub segs h n h2 C Wrow (dS (segSpecsOf H b)) hC0 hC hseq q hqs
    rw [hacc.1]
    have e1 : accSeq (dS (segSpecsOf H b)) (fun j => Wrow (j * h)) q
        = accSeq (dS (segSpecsOf H b)) (fun j => Gseg j * frOf (witOf s) wired (j * h) l) q :=
      accSeq_congr _ _ _ q (fun j hj => hrow j hj)
    rw [e1]
    obtain ⟨m, hm⟩ : ∃ m, q = a + m := ⟨q - a, by omega⟩
    have hd1 : dS (segSpecsOf H b) a = 1 := by
      have := (hins 0 (by omega)).1; simpa using this
    have hrun := accSeq_run (dS (segSpecsOf H b)) (fun j => Gseg j * frOf (witOf s) wired (j * h) l) (Specie.Block.SecSat.dS_01 _) a hd1 hstart m (by
      intro j hj1 hj2 hbad
      by_cases hjn : j < a + tx.inputs.length
      · have := (hins (j - 1 - a) (by omega)).1
        rw [show a + (j - 1 - a) = j - 1 by omega] at this
        omega
      · have := (houts (j - a - tx.inputs.length) (by omega)).1
        rw [show a + tx.inputs.length + (j - a - tx.inputs.length) = j by omega] at this
        omega)
    rw [hm, hrun, show m + 1 = tx.inputs.length + tx.outputs.length by omega]
  have hrowD : ∀ l, ∀ j, j ≤ q → (frOf (witOf s) wired (j * h) 2954 * frOf (witOf s) wired (j * h) l)
      = dS (segSpecsOf H b) j * frOf (witOf s) wired (j * h) l := fun l j _ => by rw [d_row F, hdiv]
  have hrowO : ∀ l, ∀ j, j ≤ q → ((frOf (witOf s) wired (j * h) 2955 - Specie.Machines.LayoutJoint.ppAll segs h n (j * h) 6 - frOf (witOf s) wired (j * h) 4608 - frOf (witOf s) wired (j * h) 4375)
      * frOf (witOf s) wired (j * h) l) = ovS (segSpecsOf H b) j * frOf (witOf s) wired (j * h) l := fun l j hj => by rw [w_row F j (by omega)]
  have lane_in : ∀ l, (l = 0 ∨ l = 1) → ∀ t, t < tx.inputs.length → ∃ x, tx.inputs[t]? = some x ∧
      dS (segSpecsOf H b) (a + t) * frOf (witOf s) wired ((a + t) * h) l = (if l = 0 then x.coin.amount % 65536 else x.coin.amount / 65536) := by
    intro l hl t ht
    obtain ⟨hd, -, inp, hinp, hc⟩ := hins t ht
    refine ⟨inp, hinp, ?_⟩
    have hv := ino_val F (a + t) _ _ _ hc
    have hl' := amount_limbs inp.coin.amount
    rw [hd]
    rcases hl with rfl | rfl
    · rw [hv.1, hl'.1]; simp
    · rw [hv.2, hl'.2]; simp
  have lane_out : ∀ l, (l = 0 ∨ l = 1) → ∀ t, t < tx.outputs.length → ∃ x, tx.outputs[t]? = some x ∧
      ovS (segSpecsOf H b) (a + tx.inputs.length + t) * frOf (witOf s) wired ((a + tx.inputs.length + t) * h) l
        = (if l = 0 then x.coin.amount % 65536 else x.coin.amount / 65536) := by
    intro l hl t ht
    obtain ⟨hd, ho, o, hoo, hc, -⟩ := houts t ht
    refine ⟨o, hoo, ?_⟩
    have hv := ino_val F (a + tx.inputs.length + t) _ _ _ hc
    have hl' := amount_limbs o.coin.amount
    rw [ho]
    rcases hl with rfl | rfl
    · rw [hv.1, hl'.1]; simp
    · rw [hv.2, hl'.2]; simp
  refine ⟨i, tx, q, a, htx, hqr, hqs, hqlen, hq1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdec0⟩
  · intro a' o mc hk
    rw [hq1]
    exact hlock a' o mc hk
  · obtain ⟨-, -, -, -, -, sp, hsp, hop, htxi⟩ := houts (tx.outputs.length - 1) (by omega)
    exact ⟨sp, by rw [show q = a + tx.inputs.length + (tx.outputs.length - 1) by omega]; exact hsp, hop, htxi⟩
  · rw [hqr]; exact (counts_core F q hqs hqlen tx hst0).1
  · rw [hqr]; exact (counts_core F q hqs hqlen tx hst0).2
  · have hk := key 0 (dS (segSpecsOf H b)) (fun rr => frOf (witOf s) wired rr 2954 * frOf (witOf s) wired rr 0) (Specie.Machines.ColBuilder.c538 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      (hrowD 0) rfl (fun rr => by rw [Specie.Block.SecSat.rec538]; ring)
    rw [hqr, hk, runSum_add, runSum_all_zero _ (a + tx.inputs.length) tx.outputs.length (fun t ht => by
      rw [(houts t ht).1]; simp), Int.add_zero]
    rw [runSum_list (fun x : Input Sig => if 0 = 0 then x.coin.amount % 65536 else x.coin.amount / 65536) _ tx.inputs a (fun t ht => lane_in 0 (by omega) t ht)]
    simp
  · have hk := key 1 (dS (segSpecsOf H b)) (fun rr => frOf (witOf s) wired rr 2954 * frOf (witOf s) wired rr 1) (Specie.Machines.ColBuilder.c539 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      (hrowD 1) rfl (fun rr => by rw [Specie.Block.SecSat.rec539]; ring)
    rw [hqr, hk, runSum_add, runSum_all_zero _ (a + tx.inputs.length) tx.outputs.length (fun t ht => by
      rw [(houts t ht).1]; simp), Int.add_zero]
    rw [runSum_list (fun x : Input Sig => if 1 = 0 then x.coin.amount % 65536 else x.coin.amount / 65536) _ tx.inputs a (fun t ht => lane_in 1 (by omega) t ht)]
    simp
  · have hk := key 0 (ovS (segSpecsOf H b)) (fun rr => (frOf (witOf s) wired rr 2955 - Specie.Machines.LayoutJoint.ppAll segs h n rr 6 - frOf (witOf s) wired rr 4608 - frOf (witOf s) wired rr 4375) * frOf (witOf s) wired rr 0)
      (Specie.Machines.ColBuilder.c540 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (hrowO 0) rfl (fun rr => by rw [rec540])
    rw [hqr, hk, runSum_add, runSum_all_zero _ a tx.inputs.length (fun t ht => by
      rw [(hins t ht).2.1]; simp), Int.zero_add]
    rw [runSum_list (fun x : Output => if 0 = 0 then x.coin.amount % 65536 else x.coin.amount / 65536) _ tx.outputs (a + tx.inputs.length) (fun t ht => lane_out 0 (by omega) t ht)]
    simp
  · have hk := key 1 (ovS (segSpecsOf H b)) (fun rr => (frOf (witOf s) wired rr 2955 - Specie.Machines.LayoutJoint.ppAll segs h n rr 6 - frOf (witOf s) wired rr 4608 - frOf (witOf s) wired rr 4375) * frOf (witOf s) wired rr 1)
      (Specie.Machines.ColBuilder.c541 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (hrowO 1) rfl (fun rr => by rw [rec541])
    rw [hqr, hk, runSum_add, runSum_all_zero _ a tx.inputs.length (fun t ht => by
      rw [(hins t ht).2.1]; simp), Int.zero_add]
    rw [runSum_list (fun x : Output => if 1 = 0 then x.coin.amount % 65536 else x.coin.amount / 65536) _ tx.outputs (a + tx.inputs.length) (fun t ht => lane_out 1 (by omega) t ht)]
    simp

end window

end Specie.Block.TxExact
