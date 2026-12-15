import Specie.Block.AcbRows2
import Specie.Block.AcbRows1

/-!
Transaction-end windows of the block circuit's segment list.
Within transaction `i`'s block of segments, the flag `lastNonTail` holds at exactly the last
output segment, so the windows (rows where per-transaction accumulators are sampled) are in
bijection with the transactions. Also shows no coinbase, matured or release segment ends a
transaction.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.AcbRows3

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Block.TxCounts Specie.Block.TxExact Specie.Block.AcbRows1

variable {Sig : Type} {H : Prim} {b : Body Sig}

/-- Segment index at which transaction `i`'s block of segments starts. -/
def startOf (H : Prim) (b : Body Sig) (i : Nat) : Nat := (cbmat H b ++ (List.range i).flatMap (blk H b)).length

/-- The segment list splits around transaction `i`: prefix, inputs, outputs, tail, then the rest. -/
theorem ss_decomp (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx) :
    ∃ (Tl R : List OpSpec), segSpecsOf H b = (cbmat H b ++ (List.range i).flatMap (blk H b))
        ++ ((tx.inputs.map (fun i' => (⟨0, i + 1, i'.slot, commit H i'.coin, commit H i'.coin, 0⟩ : OpSpec))
          ++ tx.outputs.map (fun o => (⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec))) ++ Tl) ++ R
      ∧ blk H b i = (tx.inputs.map (fun i' => (⟨0, i + 1, i'.slot, commit H i'.coin, commit H i'.coin, 0⟩ : OpSpec))
          ++ tx.outputs.map (fun o => (⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec))) ++ Tl
      ∧ (∀ x ∈ Tl, x.op ≠ 0 ∧ x.op ≠ 1)
      ∧ (∀ x ∈ R, ¬ (x.txi = i + 1 ∧ (x.op = 0 ∨ x.op = 1))) := by
  have hi : i < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
  obtain ⟨postF, hF, hpost⟩ := flat_split (blk H b) b.txs.length i hi
  have hparts := blk_parts H b i tx htx
  refine ⟨(match tx.kind with
          | .spend => []
          | .lock a _ mc => [(⟨3, i + 1, 0, H.P (amountWord a) mc, Specie.Machines.LockAuth.ZERO, 0⟩ : OpSpec)]
          | .register cid _ => [(⟨5, i + 1, 0, H.P cid cid, Specie.Machines.LockAuth.ZERO, 0⟩ : OpSpec)]),
    postF ++ b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec)), ?_, hparts, ?_, ?_⟩
  · rw [segSpecs_eq, hF, hparts]; simp only [List.append_assoc]; rfl
  · intro x hx
    cases hk : tx.kind with
    | spend => rw [hk] at hx; simp at hx
    | lock a' o mc => rw [hk] at hx; simp at hx; subst hx; simp
    | register cid p => rw [hk] at hx; simp at hx; subst hx; simp
  · intro x hx ⟨h1, h2⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨j, hij, -, hxj⟩ := hpost x hx
      have := blk_txi H b j x hxj
      omega
    · simp only [List.mem_map] at hx
      obtain ⟨r, -, rfl⟩ := hx
      simp at h2

/-- In a middle block `A ++ Tl`, `lastNonTail` fires exactly at the last element of `A`. -/
theorem lnt_slice (L1 A Tl R : List OpSpec) (c : Nat) (hc : 1 ≤ c)
    (hA : ∀ x ∈ A, x.txi = c ∧ (x.op = 0 ∨ x.op = 1)) (hTl : ∀ x ∈ Tl, x.op ≠ 0 ∧ x.op ≠ 1)
    (hR : ∀ x ∈ R, ¬ (x.txi = c ∧ (x.op = 0 ∨ x.op = 1))) (t : Nat) (ht : t < (A ++ Tl).length) :
    lastNonTail (L1 ++ (A ++ Tl) ++ R) (L1.length + t) = true ↔ t + 1 = A.length := by
  have getZ : ∀ u, u < (A ++ Tl).length → (L1 ++ (A ++ Tl) ++ R)[L1.length + u]? = (A ++ Tl)[u]? := by
    intro u hu
    have := get_in_slice L1 (A ++ Tl) R (L1.length + u) (by omega) (by omega)
    rwa [Nat.add_sub_cancel_left] at this
  have getR : (L1 ++ (A ++ Tl) ++ R)[L1.length + (A ++ Tl).length]? = R[0]? := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    simp
  have hlen : (A ++ Tl).length = A.length + Tl.length := List.length_append
  unfold lastNonTail
  rw [getZ t ht]
  by_cases h1 : t < A.length
  · rw [List.getElem?_append_left h1]
    obtain ⟨a, ha⟩ : ∃ a, A[t]? = some a := ⟨A[t], List.getElem?_eq_getElem h1⟩
    rw [ha]
    have haA := hA a (List.mem_of_getElem? ha)
    rw [show L1.length + t + 1 = L1.length + (t + 1) by omega]
    by_cases h2 : t + 1 < A.length
    · rw [getZ (t + 1) (by omega), List.getElem?_append_left h2]
      obtain ⟨a', ha'⟩ : ∃ a', A[t + 1]? = some a' := ⟨A[t + 1], List.getElem?_eq_getElem h2⟩
      rw [ha']
      have := hA a' (List.mem_of_getElem? ha')
      simp [haA.1, haA.2, this.1, this.2] <;> omega
    · have h2' : t + 1 = A.length := by omega
      by_cases h3 : t + 1 < (A ++ Tl).length
      · rw [getZ (t + 1) h3, List.getElem?_append_right (by omega)]
        obtain ⟨c', hc'⟩ : ∃ c', Tl[t + 1 - A.length]? = some c' :=
          ⟨Tl[t + 1 - A.length]'(by omega), List.getElem?_eq_getElem _⟩
        rw [hc']
        have := hTl c' (List.mem_of_getElem? hc')
        simp [haA.1, haA.2, this.1, this.2, hc, h2']
      · have h4 : t + 1 = (A ++ Tl).length := by omega
        have hTl0 : Tl = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [h4, getR]
        cases hR0 : R[0]? with
        | none => simp [haA.1, haA.2, hc, h2', hTl0]
        | some x =>
          have := hR x (List.mem_of_getElem? hR0)
          have hx2 : ¬ (x.txi = c) ∨ (¬ x.op = 0 ∧ ¬ x.op = 1) := by tauto
          simp [haA.1, haA.2, hc, hx2, h2', hTl0]
  · rw [List.getElem?_append_right (by omega)]
    obtain ⟨c', hc'⟩ : ∃ c', Tl[t - A.length]? = some c' :=
      ⟨Tl[t - A.length]'(by omega), List.getElem?_eq_getElem _⟩
    rw [hc']
    have := hTl c' (List.mem_of_getElem? hc')
    simp [this.1, this.2] <;> omega

/-- Inside transaction `i`'s block, `lastNonTail` fires exactly at its last output segment. -/
theorem block_lnt (i : Nat) (tx : Tx Sig) (htx : b.txs[i]? = some tx)
    (t : Nat) (ht : t < (blk H b i).length) :
    lastNonTail (segSpecsOf H b) (startOf H b i + t) = true ↔ t + 1 = tx.inputs.length + tx.outputs.length := by
  obtain ⟨Tl, R, hss, hblk, hTl, hR⟩ := ss_decomp (H := H) i tx htx
  rw [hblk] at ht
  have hA : ∀ x ∈ (tx.inputs.map (fun i' => (⟨0, i + 1, i'.slot, commit H i'.coin, commit H i'.coin, 0⟩ : OpSpec))
          ++ tx.outputs.map (fun o => (⟨1, i + 1, o.slot, commit H o.coin, commit H o.coin, 0⟩ : OpSpec))), x.txi = i + 1 ∧ (x.op = 0 ∨ x.op = 1) := by
    intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp
  have key := lnt_slice (cbmat H b ++ (List.range i).flatMap (blk H b)) _ Tl R (i + 1) (by omega) hA hTl hR t ht
  rw [← hss] at key
  rw [show startOf H b i = (cbmat H b ++ (List.range i).flatMap (blk H b)).length from rfl, key]
  simp

/-- No coinbase or matured segment ends a transaction. -/
theorem lnt_cb (q : Nat) (hq : q < (cbmat H b).length) : lastNonTail (segSpecsOf H b) q = false := by
  have hget : (segSpecsOf H b)[q]? = (cbmat H b)[q]? := by
    rw [segSpecs_eq, List.append_assoc, List.getElem?_append_left hq]
  obtain ⟨a, ha⟩ : ∃ a, (cbmat H b)[q]? = some a := ⟨(cbmat H b)[q], List.getElem?_eq_getElem hq⟩
  have := cbmat_txi H b a (List.mem_of_getElem? ha)
  unfold lastNonTail
  rw [hget, ha]
  simp [this]

/-- No segment past the transactions ends a transaction. -/
theorem lnt_rel (q : Nat) (hq : (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length ≤ q) :
    lastNonTail (segSpecsOf H b) q = false := by
  unfold lastNonTail
  cases hs : (segSpecsOf H b)[q]? with
  | none => simp
  | some a =>
    have hget : (segSpecsOf H b)[q]? = (b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec)))[q - (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length]? := by
      rw [segSpecs_eq, List.getElem?_append_right hq]
    rw [hget] at hs
    have hm := List.mem_of_getElem? hs
    simp only [List.mem_map] at hm
    obtain ⟨r, -, rfl⟩ := hm
    simp

/-- A run sum with a single nonzero term equals that term. -/
theorem runSum_single (G : Nat → Int) (a len t0 : Nat) (ht0 : t0 < len) (hz : ∀ t, t < len → t ≠ t0 → G (a + t) = 0) :
    runSum G a len = G (a + t0) := by
  obtain ⟨rest, rfl⟩ : ∃ rest, len = t0 + 1 + rest := ⟨len - t0 - 1, by omega⟩
  have h1 : runSum G a t0 = 0 := runSum_all_zero G a t0 (fun t ht => hz t (by omega) (by omega))
  have h2 : runSum G (a + (t0 + 1)) rest = 0 := runSum_all_zero G _ _ (fun t ht => by
    have := hz (t0 + 1 + t) (by omega) (by omega)
    rwa [show a + (t0 + 1 + t) = a + (t0 + 1) + t by omega] at this)
  rw [runSum_add G a (t0 + 1) rest, runSum_add G a t0 1, runSum_succ, runSum_zero, h1, h2]
  simp

theorem startOf_succ (m : Nat) : startOf H b (m + 1) = startOf H b m + (blk H b m).length := by
  unfold startOf
  rw [List.range_succ, List.flatMap_append]
  simp [List.length_append]
  omega

theorem window_sum (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (G Φ : Nat → Int)
    (hoff : ∀ q, lastNonTail (segSpecsOf H b) q = false → G q = 0)
    (hon : ∀ i tx, b.txs[i]? = some tx → G (startOf H b i + tx.inputs.length + tx.outputs.length - 1) = Φ i)
    (segs : Nat) (hseg : (segSpecsOf H b).length ≤ segs) :
    runSum G 0 segs = runSum Φ 0 b.txs.length := by
  have claim : ∀ m, m ≤ b.txs.length → runSum G 0 (startOf H b m) = runSum Φ 0 m := by
    intro m
    induction m with
    | zero =>
      intro _
      have e : startOf H b 0 = (cbmat H b).length := by simp [startOf]
      rw [e, runSum_zero]
      exact runSum_all_zero G 0 _ (fun t ht => hoff _ (by rw [Nat.zero_add]; exact lnt_cb t ht))
    | succ m ih =>
      intro hm
      obtain ⟨tx, htx⟩ : ∃ tx, b.txs[m]? = some tx := ⟨b.txs[m], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
      obtain ⟨Tl, R, hss, hblk, hTl, hR⟩ := ss_decomp (H := H) m tx htx
      have hlen : tx.inputs.length + tx.outputs.length ≤ (blk H b m).length := by
        rw [hblk]; simp
      rw [startOf_succ, runSum_add, ih (by omega), runSum_snoc]
      congr 1
      rw [runSum_single G _ _ (tx.inputs.length + tx.outputs.length - 1) (by omega) (fun t ht hne => by
        apply hoff
        by_contra hc
        have hc' : lastNonTail (segSpecsOf H b) (startOf H b m + t) = true := by
          simpa [Nat.zero_add] using hc
        have := (block_lnt m tx htx t ht).1 hc'
        omega)]
      have := hon m tx htx
      rw [show 0 + startOf H b m + (tx.inputs.length + tx.outputs.length - 1)
        = startOf H b m + tx.inputs.length + tx.outputs.length - 1 by omega]
      exact this
  have hle : startOf H b b.txs.length ≤ (segSpecsOf H b).length := by
    rw [segSpecs_eq]; simp [startOf]
  have e : runSum G 0 segs = runSum G 0 (startOf H b b.txs.length + (segs - startOf H b b.txs.length)) := by
    rw [Nat.add_sub_cancel' (by omega)]
  rw [e, runSum_add, claim _ (le_refl _)]
  have hz : runSum G (0 + startOf H b b.txs.length) (segs - startOf H b b.txs.length) = 0 :=
    runSum_all_zero G _ _ (fun t ht => hoff _ (by
      rw [Nat.zero_add]; exact lnt_rel _ (by unfold startOf at *; omega)))
  rw [hz, Int.add_zero]

end Specie.Block.AcbRows3
