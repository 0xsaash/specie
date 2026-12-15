import Specie.Block.BridgeWeldAlg
import Specie.Block.AcbRows3
import Specie.Block.FloorRows
import Specie.Machines.PermWired

/-!
Proves the bridge lock weld on the constructed trace. At the last row, the transaction-side lock
digest register `LKD` (a latch of the `LKPERM` output over the tail rows) equals the lock-segment
digest register `LK2D` (a latch of the `LK2PERM` output over the lock rows).
Both registers fold the same words, the bridge tail's mint, chain id and amount, starting from
zero and through the same permutation: the host segment's `CPERM` witness lane is set to exactly
what `LWIN` reads on the tail. So the two registers agree step by step. Each host segment is
paired with the bridge tail that follows it, for any number of transactions.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace Specie.Block.BridgeWeldRows

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxExact Specie.Block.AcbRows3 Specie.Machines.DigestSpend

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem cbmat_op (x : OpSpec) (hx : x ∈ cbmat H b) : x.op = 1 ∨ x.op = 2 := by
  simp only [cbmat, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨c, -, rfl⟩ | ⟨m, -, rfl⟩ <;> simp

private theorem tail_at (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (j : Nat) (a : OpSpec) (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op = 3 ∨ a.op = 5) :
    ∃ (k : Nat) (tx : Tx Sig) (x : OpSpec), b.txs[k]? = some tx ∧
      j = startOf H b k + tx.inputs.length + tx.outputs.length ∧
      (segSpecsOf H b)[j-1]? = some x ∧ x.op = 1 ∧ x.txi = k+1 ∧ 2 ≤ j ∧
      ((a.op = 3 ∧ ∃ val out mc, tx.kind = .lock val out mc) ∨
       (a.op = 5 ∧ ∃ cid params, tx.kind = .register cid params)) := by
  have hse := segSpecs_eq H b
  have hlenF : ∀ k, ((cbmat H b ++ (List.range k).flatMap (blk H b))).length = (cbmat H b).length + ((List.range k).flatMap (blk H b)).length := fun k => by
    simp only [List.length_append]
  have hloc : ∃ k, k < b.txs.length ∧ ∃ t, t < (blk H b k).length ∧ j = (cbmat H b).length + ((List.range k).flatMap (blk H b)).length + t := by
    by_cases hj1 : j < (cbmat H b).length
    · exfalso
      have e : j < (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length := by rw [hlenF]; omega
      rw [hse, List.getElem?_append_left e, List.getElem?_append_left hj1] at ha
      have hm : a ∈ cbmat H b := List.mem_of_getElem? ha
      have := cbmat_op (H := H) (b := b) a hm; omega
    · by_cases hj2 : j < (cbmat H b).length + ((List.range b.txs.length).flatMap (blk H b)).length
      · obtain ⟨k, hk, t, ht, hoff⟩ := Specie.Machines.DigestStructural.flatMap_range_split (blk H b) b.txs.length (j - (cbmat H b).length) (by omega)
        exact ⟨k, hk, t, ht, by omega⟩
      · exfalso
        have e : (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length ≤ j := by rw [hlenF]; omega
        rw [hse, List.getElem?_append_right e] at ha
        have hm := List.mem_of_getElem? ha
        simp only [List.mem_map] at hm
        obtain ⟨r, -, rfl⟩ := hm
        simp at hop
  obtain ⟨k, hk, t, ht, hjt⟩ := hloc
  obtain ⟨tx, htx⟩ : ∃ tx, b.txs[k]? = some tx := ⟨b.txs[k], List.getElem?_eq_getElem hk⟩
  obtain ⟨hI1, hO1⟩ := hsh tx (List.mem_of_getElem? htx)
  have hlen : (blk H b k).length = tx.inputs.length + tx.outputs.length + (match tx.kind with | .spend => 0 | _ => 1) := by
    rw [blk_parts H b k tx htx]; simp only [List.length_append, List.length_map]; cases tx.kind <;> simp
  have hpos : ∀ t', t' < (blk H b k).length → (segSpecsOf H b)[(cbmat H b).length + ((List.range k).flatMap (blk H b)).length + t']? = (blk H b k)[t']? := by
    intro t' ht'
    have := spec_at_block H b k t' hk ht'
    rwa [hlenF] at this
  rw [hjt, hpos t ht] at ha
  have hcls := Specie.Block.FloorRows.blk_spec_cases (H := H) (b := b) k tx htx t a ha
  have off : t = tx.inputs.length + tx.outputs.length := by
    have cap : (match tx.kind with | .spend => 0 | _ => 1 : Nat) ≤ 1 := by cases e : tx.kind <;> simp [e]
    rcases hcls with ⟨_,e⟩ | ⟨_,_,e⟩ | ⟨lo,_⟩ <;> omega
  obtain ⟨o,ho⟩ : ∃ o, tx.outputs[tx.outputs.length-1]? = some o :=
    ⟨tx.outputs[tx.outputs.length-1],List.getElem?_eq_getElem (by omega)⟩
  let x : OpSpec := ⟨1,k+1,o.slot,commit H o.coin,commit H o.coin,0⟩
  refine ⟨k,tx,x,htx,by unfold startOf; rw [List.length_append]; omega,?_,rfl,rfl,by omega,?_⟩
  · have eq : j-1 = (cbmat H b).length + ((List.range k).flatMap (blk H b)).length +
        (tx.inputs.length + (tx.outputs.length-1)) := by omega
    rw [eq,hpos _ (by omega),blk_parts H b k tx htx,List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel_left,List.getElem?_map,ho]
    rfl
  · rw [off,blk_parts H b k tx htx,List.getElem?_append_right (by simp),
        List.length_append,List.length_map,List.length_map,Nat.sub_self] at ha
    cases kind : tx.kind with
    | spend => simp [kind] at ha
    | lock v o mc => simp [kind] at ha; subst a; exact Or.inl ⟨rfl,v,o,mc,rfl⟩
    | register cid ps => simp [kind] at ha; subst a; exact Or.inr ⟨rfl,cid,ps,rfl⟩


theorem latch_hold (R E L : Nat → Int) (hR : ∀ r, R (r + 1) = E r * L r + (1 - E r) * R r) (a : Nat) :
    ∀ m, (∀ t, t < m → E (a + t) = 0) → R (a + m) = R a := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hE
    have h0 := hE m (by omega)
    have h1 := ih (fun t ht => hE t (by omega))
    rw [← Nat.add_assoc, hR, h0, h1]
    ring

theorem latch_event (R E L : Nat → Int) (hR : ∀ r, R (r + 1) = E r * L r + (1 - E r) * R r) (e : Nat) (hE : E e = 1) :
    R (e + 1) = L e := by
  rw [hR, hE]; ring

theorem latch_zero (R E L : Nat → Int) (hR : ∀ r, R (r + 1) = E r * L r + (1 - E r) * R r) (hR0 : R 0 = 0) (m : Nat)
    (hE : ∀ t, t < m → E t = 0) : R m = 0 := by
  have := latch_hold R E L hR 0 m (fun t ht => by simpa using hE t ht)
  simpa [hR0] using this

/-- Row recurrence of lane `i` of the transaction-side lock digest register `LKD`. -/
theorem rec_lkd (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (i : Nat) (hi : i < 12) (r : Nat) :
    Specie.Machines.ColBuilder.col (1762 + i) fr pp pub (r + 1)
      = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r (1965 + i) + (1 - Specie.Machines.ColBuilder.c4379 fr pp pub r) * Specie.Machines.ColBuilder.col (1762 + i) fr pp pub r := by
  interval_cases i <;> rfl

/-- Advance selector of the lock-side digest register `LK2D`. -/
def S2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (r : Nat) : Int := fr r 4374 * ((pp r 0 + pp r 1) + pp (r + 1) 3) + fr r 4376 * pp r 0

theorem rec_lk2d_0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1989 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2192 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 1989 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col1989, Specie.Block.BridgeWeldAlg.col1989]
  simp only [Specie.Machines.ColBuilder.c1989, S2]
  ring

theorem rec_lk2d_1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1990 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2193 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 1990 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col1990, Specie.Block.BridgeWeldAlg.col1990]
  simp only [Specie.Machines.ColBuilder.c1990, S2]
  ring

theorem rec_lk2d_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1991 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2194 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 1991 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col1991, Specie.Block.BridgeWeldAlg.col1991]
  simp only [Specie.Machines.ColBuilder.c1991, S2]
  ring

theorem rec_lk2d_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1992 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2195 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 1992 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col1992, Specie.Block.BridgeWeldAlg.col1992]
  simp only [Specie.Machines.ColBuilder.c1992, S2]
  ring

theorem rec_lk2d_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1993 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2196 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 1993 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col1993, Specie.Block.BridgeWeldAlg.col1993]
  simp only [Specie.Machines.ColBuilder.c1993, S2]
  ring

theorem rec_lk2d_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1994 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2197 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 1994 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col1994, Specie.Block.BridgeWeldAlg.col1994]
  simp only [Specie.Machines.ColBuilder.c1994, S2]
  ring

theorem rec_lk2d_6 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1995 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2198 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 1995 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col1995, Specie.Block.BridgeWeldAlg.col1995]
  simp only [Specie.Machines.ColBuilder.c1995, S2]
  ring

theorem rec_lk2d_7 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1996 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2199 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 1996 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col1996, Specie.Block.BridgeWeldAlg.col1996]
  simp only [Specie.Machines.ColBuilder.c1996, S2]
  ring

theorem rec_lk2d_8 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1997 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2200 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 1997 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col1997, Specie.Block.BridgeWeldAlg.col1997]
  simp only [Specie.Machines.ColBuilder.c1997, S2]
  ring

theorem rec_lk2d_9 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1998 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2201 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 1998 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col1998, Specie.Block.BridgeWeldAlg.col1998]
  simp only [Specie.Machines.ColBuilder.c1998, S2]
  ring

theorem rec_lk2d_10 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 1999 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2202 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 1999 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col1999, Specie.Block.BridgeWeldAlg.col1999]
  simp only [Specie.Machines.ColBuilder.c1999, S2]
  ring

theorem rec_lk2d_11 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 2000 fr pp pub (r + 1)
      = S2 fr pp r * fr r 2203 + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col 2000 fr pp pub r := by
  rw [Specie.Block.BridgeWeldAlg.col2000, Specie.Block.BridgeWeldAlg.col2000]
  simp only [Specie.Machines.ColBuilder.c2000, S2]
  ring

theorem rec_lk2d (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (i : Nat) (hi : i < 12) (r : Nat) :
    Specie.Machines.ColBuilder.col (1989 + i) fr pp pub (r + 1)
      = S2 fr pp r * fr r (2192 + i) + (1 - S2 fr pp r) * Specie.Machines.ColBuilder.col (1989 + i) fr pp pub r := by
  interval_cases i
  · exact rec_lk2d_0 fr pp pub r
  · exact rec_lk2d_1 fr pp pub r
  · exact rec_lk2d_2 fr pp pub r
  · exact rec_lk2d_3 fr pp pub r
  · exact rec_lk2d_4 fr pp pub r
  · exact rec_lk2d_5 fr pp pub r
  · exact rec_lk2d_6 fr pp pub r
  · exact rec_lk2d_7 fr pp pub r
  · exact rec_lk2d_8 fr pp pub r
  · exact rec_lk2d_9 fr pp pub r
  · exact rec_lk2d_10 fr pp pub r
  · exact rec_lk2d_11 fr pp pub r

theorem zero_lkd (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (i : Nat) (hi : i < 12) :
    Specie.Machines.ColBuilder.col (1762 + i) fr pp pub 0 = 0 := by
  interval_cases i <;> rfl

theorem zero_lk2d (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (i : Nat) (hi : i < 12) :
    Specie.Machines.ColBuilder.col (1989 + i) fr pp pub 0 = 0 := by
  interval_cases i <;> rfl


theorem lane_eq (hw1774 : ∀ r, wired 1774 r = Specie.Machines.PermWired.wired_1774 (fun r' c => Specie.Machines.ColBuilder.col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (hw2001 : ∀ r, wired 2001 r = Specie.Machines.PermWired.wired_2001 (fun r' c => Specie.Machines.ColBuilder.col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (r r' : Nat)
    (h1 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r')
    (h2 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (3431 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = Specie.Machines.ColBuilder.col (5396 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') :
    ∀ i, i < 12 → (frOf (witOf s) wired) r (1965 + i) = (frOf (witOf s) wired) r' (2192 + i) := by
  have hX : wired 1774 r = wired 2001 r' := by
    rw [hw1774, hw2001]
    have a : ∀ i, i < 12 → (((Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r : Int)) : Specie.Poseidon2.K) = (((Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r' : Int)) : Specie.Poseidon2.K) :=
      fun i hi => by rw [h1 i hi]
    have b : ∀ i, i < 12 → (((Specie.Machines.ColBuilder.col (3431 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r : Int)) : Specie.Poseidon2.K) = (((Specie.Machines.ColBuilder.col (5396 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r' : Int)) : Specie.Poseidon2.K) :=
      fun i hi => by rw [h2 i hi]
    funext j
    simp only [Specie.Machines.PermWired.wired_1774, Specie.Machines.PermWired.wired_2001]
    by_cases hj0 : j = 0
    · subst hj0; simpa using a 0 (by norm_num)
    by_cases hj1 : j = 1
    · subst hj1; simpa using a 1 (by norm_num)
    by_cases hj2 : j = 2
    · subst hj2; simpa using a 2 (by norm_num)
    by_cases hj3 : j = 3
    · subst hj3; simpa using a 3 (by norm_num)
    by_cases hj4 : j = 4
    · subst hj4; simpa using a 4 (by norm_num)
    by_cases hj5 : j = 5
    · subst hj5; simpa using a 5 (by norm_num)
    by_cases hj6 : j = 6
    · subst hj6; simpa using a 6 (by norm_num)
    by_cases hj7 : j = 7
    · subst hj7; simpa using a 7 (by norm_num)
    by_cases hj8 : j = 8
    · subst hj8; simpa using a 8 (by norm_num)
    by_cases hj9 : j = 9
    · subst hj9; simpa using a 9 (by norm_num)
    by_cases hj10 : j = 10
    · subst hj10; simpa using a 10 (by norm_num)
    by_cases hj11 : j = 11
    · subst hj11; simpa using a 11 (by norm_num)
    by_cases hj12 : j = 12
    · subst hj12; simpa using b 0 (by norm_num)
    by_cases hj13 : j = 13
    · subst hj13; simpa using b 1 (by norm_num)
    by_cases hj14 : j = 14
    · subst hj14; simpa using b 2 (by norm_num)
    by_cases hj15 : j = 15
    · subst hj15; simpa using b 3 (by norm_num)
    by_cases hj16 : j = 16
    · subst hj16; simpa using b 4 (by norm_num)
    by_cases hj17 : j = 17
    · subst hj17; simpa using b 5 (by norm_num)
    by_cases hj18 : j = 18
    · subst hj18; simpa using b 6 (by norm_num)
    by_cases hj19 : j = 19
    · subst hj19; simpa using b 7 (by norm_num)
    by_cases hj20 : j = 20
    · subst hj20; simpa using b 8 (by norm_num)
    by_cases hj21 : j = 21
    · subst hj21; simpa using b 9 (by norm_num)
    by_cases hj22 : j = 22
    · subst hj22; simpa using b 10 (by norm_num)
    by_cases hj23 : j = 23
    · subst hj23; simpa using b 11 (by norm_num)
    rw [if_neg hj0, if_neg hj0]
    rw [if_neg hj1, if_neg hj1]
    rw [if_neg hj2, if_neg hj2]
    rw [if_neg hj3, if_neg hj3]
    rw [if_neg hj4, if_neg hj4]
    rw [if_neg hj5, if_neg hj5]
    rw [if_neg hj6, if_neg hj6]
    rw [if_neg hj7, if_neg hj7]
    rw [if_neg hj8, if_neg hj8]
    rw [if_neg hj9, if_neg hj9]
    rw [if_neg hj10, if_neg hj10]
    rw [if_neg hj11, if_neg hj11]
    rw [if_neg hj12, if_neg hj12]
    rw [if_neg hj13, if_neg hj13]
    rw [if_neg hj14, if_neg hj14]
    rw [if_neg hj15, if_neg hj15]
    rw [if_neg hj16, if_neg hj16]
    rw [if_neg hj17, if_neg hj17]
    rw [if_neg hj18, if_neg hj18]
    rw [if_neg hj19, if_neg hj19]
    rw [if_neg hj20, if_neg hj20]
    rw [if_neg hj21, if_neg hj21]
    rw [if_neg hj22, if_neg hj22]
    rw [if_neg hj23, if_neg hj23]
  intro i hi
  have c1 := Specie.Machines.WitnessOf.frOf_carries (witOf s) wired 1774 (by simp [Specie.Machines.WitnessPerm.permBases]) r (191 + i) (by omega)
  have c2 := Specie.Machines.WitnessOf.frOf_carries (witOf s) wired 2001 (by simp [Specie.Machines.WitnessPerm.permBases]) r' (191 + i) (by omega)
  rw [show 1965 + i = 1774 + (191 + i) by omega, c1, show 2192 + i = 2001 + (191 + i) by omega, c2, hX]
  simp [Specie.Machines.PermComplete.cellsOf]


theorem c12x_0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c12 fr pp pub r = fr r 12 := by
  simp only [Specie.Machines.ColBuilder.c12, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x_1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c13 fr pp pub r = fr r 13 := by
  simp only [Specie.Machines.ColBuilder.c13, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c14 fr pp pub r = fr r 14 := by
  simp only [Specie.Machines.ColBuilder.c14, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c15 fr pp pub r = fr r 15 := by
  simp only [Specie.Machines.ColBuilder.c15, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c16 fr pp pub r = fr r 16 := by
  simp only [Specie.Machines.ColBuilder.c16, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c17 fr pp pub r = fr r 17 := by
  simp only [Specie.Machines.ColBuilder.c17, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x_6 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c18 fr pp pub r = fr r 18 := by
  simp only [Specie.Machines.ColBuilder.c18, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x_7 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c19 fr pp pub r = fr r 19 := by
  simp only [Specie.Machines.ColBuilder.c19, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x_8 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c20 fr pp pub r = fr r 20 := by
  simp only [Specie.Machines.ColBuilder.c20, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x_9 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c21 fr pp pub r = fr r 21 := by
  simp only [Specie.Machines.ColBuilder.c21, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x_10 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c22 fr pp pub r = fr r 22 := by
  simp only [Specie.Machines.ColBuilder.c22, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x_11 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c23 fr pp pub r = fr r 23 := by
  simp only [Specie.Machines.ColBuilder.c23, Specie.Machines.ColBuilder.c4824, hp0, hp1, hp2]; ring

theorem c12x (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) (hp0 : pp r 0 = 1) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.col (12 + i) fr pp pub r = fr r (12 + i) := by
  interval_cases i
  · exact c12x_0 fr pp pub r hp0 hp1 hp2
  · exact c12x_1 fr pp pub r hp0 hp1 hp2
  · exact c12x_2 fr pp pub r hp0 hp1 hp2
  · exact c12x_3 fr pp pub r hp0 hp1 hp2
  · exact c12x_4 fr pp pub r hp0 hp1 hp2
  · exact c12x_5 fr pp pub r hp0 hp1 hp2
  · exact c12x_6 fr pp pub r hp0 hp1 hp2
  · exact c12x_7 fr pp pub r hp0 hp1 hp2
  · exact c12x_8 fr pp pub r hp0 hp1 hp2
  · exact c12x_9 fr pp pub r hp0 hp1 hp2
  · exact c12x_10 fr pp pub r hp0 hp1 hp2
  · exact c12x_11 fr pp pub r hp0 hp1 hp2

theorem cLo_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (h4376 : fr r 4376 = 0) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c2 fr pp pub r = 0 := by
  simp only [Specie.Machines.ColBuilder.c2, h4376, hp1, hp2]; ring

theorem cLo_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (h4376 : fr r 4376 = 0) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c3 fr pp pub r = 0 := by
  simp only [Specie.Machines.ColBuilder.c3, h4376, hp1, hp2]; ring

theorem cLo_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (h4376 : fr r 4376 = 0) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c4 fr pp pub r = 0 := by
  simp only [Specie.Machines.ColBuilder.c4, h4376, hp1, hp2]; ring

theorem cLo_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (h4376 : fr r 4376 = 0) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c5 fr pp pub r = 0 := by
  simp only [Specie.Machines.ColBuilder.c5, h4376, hp1, hp2]; ring

theorem cLo_6 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (h4376 : fr r 4376 = 0) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c6 fr pp pub r = 0 := by
  simp only [Specie.Machines.ColBuilder.c6, h4376, hp1, hp2]; ring

theorem cLo_7 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (h4376 : fr r 4376 = 0) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c7 fr pp pub r = 0 := by
  simp only [Specie.Machines.ColBuilder.c7, h4376, hp1, hp2]; ring

theorem cLo_8 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (h4376 : fr r 4376 = 0) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c8 fr pp pub r = 0 := by
  simp only [Specie.Machines.ColBuilder.c8, h4376, hp1, hp2]; ring

theorem cLo_9 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (h4376 : fr r 4376 = 0) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c9 fr pp pub r = 0 := by
  simp only [Specie.Machines.ColBuilder.c9, h4376, hp1, hp2]; ring

theorem cLo_10 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (h4376 : fr r 4376 = 0) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c10 fr pp pub r = 0 := by
  simp only [Specie.Machines.ColBuilder.c10, h4376, hp1, hp2]; ring

theorem cLo_11 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (h4376 : fr r 4376 = 0) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.c11 fr pp pub r = 0 := by
  simp only [Specie.Machines.ColBuilder.c11, h4376, hp1, hp2]; ring

theorem cLo (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi2 : 2 ≤ i) (hi : i < 12) (h4376 : fr r 4376 = 0) (hp1 : pp r 1 = 0) (hp2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.col i fr pp pub r = 0 := by
  interval_cases i
  · exact cLo_2 fr pp pub r h4376 hp1 hp2
  · exact cLo_3 fr pp pub r h4376 hp1 hp2
  · exact cLo_4 fr pp pub r h4376 hp1 hp2
  · exact cLo_5 fr pp pub r h4376 hp1 hp2
  · exact cLo_6 fr pp pub r h4376 hp1 hp2
  · exact cLo_7 fr pp pub r h4376 hp1 hp2
  · exact cLo_8 fr pp pub r h4376 hp1 hp2
  · exact cLo_9 fr pp pub r h4376 hp1 hp2
  · exact cLo_10 fr pp pub r h4376 hp1 hp2
  · exact cLo_11 fr pp pub r h4376 hp1 hp2

theorem rec_amt_0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5408 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (fr (r + 1) 0) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5408 fr pp pub r := rfl

theorem rec_amt_1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5409 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (fr (r + 1) 1) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5409 fr pp pub r := rfl

theorem rec_amt_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5410 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (Specie.Machines.ColBuilder.c2 fr pp pub (r + 1)) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5410 fr pp pub r := rfl

theorem rec_amt_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5411 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (Specie.Machines.ColBuilder.c3 fr pp pub (r + 1)) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5411 fr pp pub r := rfl

theorem rec_amt_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5412 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (Specie.Machines.ColBuilder.c4 fr pp pub (r + 1)) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5412 fr pp pub r := rfl

theorem rec_amt_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5413 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (Specie.Machines.ColBuilder.c5 fr pp pub (r + 1)) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5413 fr pp pub r := rfl

theorem rec_amt_6 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5414 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (Specie.Machines.ColBuilder.c6 fr pp pub (r + 1)) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5414 fr pp pub r := rfl

theorem rec_amt_7 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5415 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (Specie.Machines.ColBuilder.c7 fr pp pub (r + 1)) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5415 fr pp pub r := rfl

theorem rec_amt_8 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5416 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (Specie.Machines.ColBuilder.c8 fr pp pub (r + 1)) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5416 fr pp pub r := rfl

theorem rec_amt_9 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5417 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (Specie.Machines.ColBuilder.c9 fr pp pub (r + 1)) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5417 fr pp pub r := rfl

theorem rec_amt_10 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5418 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (Specie.Machines.ColBuilder.c10 fr pp pub (r + 1)) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5418 fr pp pub r := rfl

theorem rec_amt_11 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    Specie.Machines.ColBuilder.col 5419 fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * (Specie.Machines.ColBuilder.c11 fr pp pub (r + 1)) + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col 5419 fr pp pub r := rfl


theorem cperm_slf_0 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3431 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3431 := by
  simp only [Specie.Machines.ColBuilder.c3431, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf_1 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3432 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3432 := by
  simp only [Specie.Machines.ColBuilder.c3432, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf_2 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3433 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3433 := by
  simp only [Specie.Machines.ColBuilder.c3433, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf_3 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3434 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3434 := by
  simp only [Specie.Machines.ColBuilder.c3434, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf_4 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3435 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3435 := by
  simp only [Specie.Machines.ColBuilder.c3435, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf_5 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3436 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3436 := by
  simp only [Specie.Machines.ColBuilder.c3436, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf_6 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3437 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3437 := by
  simp only [Specie.Machines.ColBuilder.c3437, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf_7 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3438 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3438 := by
  simp only [Specie.Machines.ColBuilder.c3438, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf_8 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3439 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3439 := by
  simp only [Specie.Machines.ColBuilder.c3439, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf_9 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3440 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3440 := by
  simp only [Specie.Machines.ColBuilder.c3440, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf_10 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3441 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3441 := by
  simp only [Specie.Machines.ColBuilder.c3441, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf_11 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.c3442 fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r 3442 := by
  simp only [Specie.Machines.ColBuilder.c3442, Specie.Machines.ColBuilder.c3443, hp1]; ring

theorem cperm_slf (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) (hp1 : pp r 1 = 0) :
    Specie.Machines.ColBuilder.col (3431 + i) fr pp pub r = Specie.Machines.ColBuilder.c4379 fr pp pub r * fr r (3431 + i) := by
  interval_cases i
  · exact cperm_slf_0 fr pp pub r hp1
  · exact cperm_slf_1 fr pp pub r hp1
  · exact cperm_slf_2 fr pp pub r hp1
  · exact cperm_slf_3 fr pp pub r hp1
  · exact cperm_slf_4 fr pp pub r hp1
  · exact cperm_slf_5 fr pp pub r hp1
  · exact cperm_slf_6 fr pp pub r hp1
  · exact cperm_slf_7 fr pp pub r hp1
  · exact cperm_slf_8 fr pp pub r hp1
  · exact cperm_slf_9 fr pp pub r hp1
  · exact cperm_slf_10 fr pp pub r hp1
  · exact cperm_slf_11 fr pp pub r hp1

theorem frOf_cperm (w : Specie.Machines.WitnessInput.Wit) (wired : Nat → Nat → Specie.Poseidon2.St) (r i : Nat) (hi : i < 12) :
    Specie.Machines.WitnessOf.frOf w wired r (3431 + i) = w.CPERM r i := by
  interval_cases i <;> rfl

/-- The hi lanes `c12..c23` on a segment's row 1, which carry the three salt sources. -/
theorem col_hi_row1' (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12)
    (p0 : pp r 0 = 0) (p1 : pp r 1 = 1) (p2 : pp r 2 = 0) :
    Specie.Machines.ColBuilder.col (12 + i) fr pp pub r = pp r 6 * fr r (4349 + i) + (fr r 4608) * fr r (4800 + i)
      + ((1 - pp r 6) * (1 - fr r 4608) * (1 - fr r 4376)) * fr r (12 + i) := by
  interval_cases i <;> simp [Specie.Machines.ColBuilder.col, Specie.Machines.ColBuilder.c12, Specie.Machines.ColBuilder.c13, Specie.Machines.ColBuilder.c14, Specie.Machines.ColBuilder.c15, Specie.Machines.ColBuilder.c16, Specie.Machines.ColBuilder.c17, Specie.Machines.ColBuilder.c18, Specie.Machines.ColBuilder.c19, Specie.Machines.ColBuilder.c20, Specie.Machines.ColBuilder.c21, Specie.Machines.ColBuilder.c22, Specie.Machines.ColBuilder.c23, Specie.Machines.ColBuilder.c4824, p0, p1, p2]

theorem lwin_formula (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) :
    Specie.Machines.ColBuilder.col (5396 + i) fr pp pub r
      = (fr r 4374 * pp (r + 1) 3) * Specie.Machines.ColBuilder.col (5408 + i) fr pp pub r
        + (pp r 0 * fr r 4374) * Specie.Machines.ColBuilder.col (12 + i) fr pp pub r + (pp r 0 * fr r 4376) * Specie.Machines.ColBuilder.col (12 + i) fr pp pub r
        + (pp r 1 * fr r 4374) * Specie.Machines.ColBuilder.col (12 + i) fr pp pub r := by
  interval_cases i <;> rfl

/-- Amount latch's loaded value: INO lane `i` for the first two lanes, the built column past them. -/
def XV (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (i r : Nat) : Int :=
  if i < 2 then fr r i else Specie.Machines.ColBuilder.col i fr pp pub r

theorem rec_amt (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (i : Nat) (hi : i < 12) (r : Nat) :
    Specie.Machines.ColBuilder.col (5408 + i) fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * XV fr pp pub i (r + 1)
        + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col (5408 + i) fr pp pub r := by
  interval_cases i
  · exact rec_amt_0 fr pp pub r
  · exact rec_amt_1 fr pp pub r
  · exact rec_amt_2 fr pp pub r
  · exact rec_amt_3 fr pp pub r
  · exact rec_amt_4 fr pp pub r
  · exact rec_amt_5 fr pp pub r
  · exact rec_amt_6 fr pp pub r
  · exact rec_amt_7 fr pp pub r
  · exact rec_amt_8 fr pp pub r
  · exact rec_amt_9 fr pp pub r
  · exact rec_amt_10 fr pp pub r
  · exact rec_amt_11 fr pp pub r

/-- The amount latch holds the value loaded at the tail's first row, `h - 2` rows later. -/
theorem latch_amt (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (i : Nat) (hi : i < 12) (f0 : Nat) (hf0 : 1 ≤ f0)
    (hload : fr f0 4374 * pp f0 0 = 1) (hhold : ∀ t, f0 < t → t ≤ f0 + 30 → pp t 0 = 0) :
    Specie.Machines.ColBuilder.col (5408 + i) fr pp pub (f0 + 30) = XV fr pp pub i f0 := by
  have hR : ∀ r, Specie.Machines.ColBuilder.col (5408 + i) fr pp pub (r + 1)
      = (fr (r + 1) 4374 * pp (r + 1) 0) * XV fr pp pub i (r + 1)
        + (1 - fr (r + 1) 4374 * pp (r + 1) 0) * Specie.Machines.ColBuilder.col (5408 + i) fr pp pub r := fun r => rec_amt fr pp pub i hi r
  have h1 := latch_event (fun r => Specie.Machines.ColBuilder.col (5408 + i) fr pp pub r) (fun r => fr (r + 1) 4374 * pp (r + 1) 0)
    (fun r => XV fr pp pub i (r + 1)) hR (f0 - 1) (by (try simp only); rw [show f0 - 1 + 1 = f0 by omega]; exact hload)
  simp only [show f0 - 1 + 1 = f0 by omega] at h1
  have h2 := latch_hold (fun r => Specie.Machines.ColBuilder.col (5408 + i) fr pp pub r) (fun r => fr (r + 1) 4374 * pp (r + 1) 0)
    (fun r => XV fr pp pub i (r + 1)) hR f0 30 (fun t ht => by
      try simp only
      rw [hhold (f0 + t + 1) (by omega) (by omega)]; ring)
  try simp only at h2
  rw [h2, h1]

/-- A lock amount word's lanes past the first two are zero (`[lo16, hi16, 0, ..]`). -/
theorem ino_tail_hi (a' : Int) (i : Nat) (hi2 : 2 ≤ i) (hi : i < 12) :
    wlimb (Specie.Protocol.amountWord a') i = 0 := by
  simp [wlimb, Specie.Protocol.amountWord, Specie.Protocol.w, hi, show i ≠ 0 by omega, show i ≠ 1 by omega]


/-- At the last trace row, every lane of `LKD` equals the matching lane of `LK2D`. -/
theorem lkd_eq_lk2d (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hh32 : h = 32) (hT : segs * h < T)
    (hS3 : s.pSRGTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 3))
    (hcp : s.dCPERM = lkwOf h (inoOf H b h rest))
    (hw1774 : ∀ r, wired 1774 r = Specie.Machines.PermWired.wired_1774 (fun r' c => Specie.Machines.ColBuilder.col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r)
    (hw2001 : ∀ r, wired 2001 r = Specie.Machines.PermWired.wired_2001 (fun r' c => Specie.Machines.ColBuilder.col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r') (Specie.Machines.LayoutJoint.ppAll segs h n) pub r) :
    ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (T - 1) = Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (T - 1) := by
  have hL := F.hL
  have hh := F.hh
  obtain ⟨hD, hI, hM, hLk, hG, hR, hA'⟩ := F.hp
  have hhost := hpl.host
  subst hh32
  let fr := frOf (witOf s) wired
  let pp := Specie.Machines.LayoutJoint.ppAll segs 32 n
  let A := fun i r => Specie.Machines.ColBuilder.col (1762+i) fr pp pub r
  let B := fun i r => Specie.Machines.ColBuilder.col (1989+i) fr pp pub r
  let E1 := Specie.Machines.ColBuilder.c4379 fr pp pub
  let E2 := S2 fr pp
  have holdA (i : Nat) (hi : i<12) (a m : Nat) (quiet : ∀ t, t<m → E1 (a+t)=0) :
      A i (a+m) = A i a := latch_hold _ _ _ (rec_lkd fr pp pub i hi) a m quiet
  have holdB (i : Nat) (hi : i<12) (a m : Nat) (quiet : ∀ t, t<m → E2 (a+t)=0) :
      B i (a+m) = B i a := latch_hold _ _ _ (rec_lk2d fr pp pub i hi) a m quiet
  have quiet (q : Nat) (off : ∀ a, (segSpecsOf H b)[q]? = some a → a.op ≠ 3 ∧ a.op ≠ 5) :
      (∀ r, r/32+1=q → E1 r=0) ∧ (∀ r, r/32=q → E2 r=0) := by
    constructor
    · intro r hr
      have z : fr r 5422 = 0 := by
        dsimp only [fr]; rw [Specie.Machines.WitnessOf.at_5422]
        change (if s.pHOSTW r then (1:Int) else 0) = 0
        rw [hhost]
        simp only [hostAt,otOf,Nat.mul_div_cancel _ (by decide : 0<32),hr]
        cases hl : (segSpecsOf H b)[q]? with
        | none => simp
        | some a => simp [(off a hl).1,(off a hl).2]
      simp [E1,Specie.Machines.ColBuilder.c4379,z]
    · intro r hr
      have fl : fr r 4374 = 0 ∧ fr r 4376 = 0 := by
        change (if s.pSLOCKW r then (1:Int) else 0) = 0 ∧ (if s.pSREGW r then (1:Int) else 0) = 0
        rw [hLk,hG]
        simp only [otOf,hr]
        cases hl : (segSpecsOf H b)[q]? with
        | none => simp
        | some a => simp [(off a hl).1,(off a hl).2]
      simp [E2,S2,fl.1,fl.2]
  have atTail (qt : Nat) (tl : OpSpec) (htl : (segSpecsOf H b)[qt]? = some tl)
      (op : tl.op = 3 ∨ tl.op = 5)
      (initial : ∀ i, i<12 → A i (32*(qt-1)) = B i (32*qt)) :
      ∀ i, i<12 → A i (32*qt) = B i (32*(qt+1)) := by
    obtain ⟨k,tx,x,htx,hqt,hx,hxop,hxtxi,hqt2,hkind⟩ := tail_at hsh qt tl htl op
    have hqts : qt < segs := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 htl).1 hL
    have htl35 : tl.op = 3 ∨ tl.op = 5 := by
      rcases hkind with ⟨h3, -⟩ | ⟨h5, -⟩
      · exact Or.inl h3
      · exact Or.inr h5
    have f4374 (r : Nat) (inside : r/32=qt) : (frOf (witOf s) wired) r 4374 = if (r/32=qt ∧ tl.op=3) then 1 else 0 := by
      change (if s.pSLOCKW r then (1:Int) else 0) = _
      rw [hLk]; simp [otOf,inside,htl]
    have f4376 (r : Nat) (inside : r/32=qt) : (frOf (witOf s) wired) r 4376 = if (r/32=qt ∧ tl.op=5) then 1 else 0 := by
      change (if s.pSREGW r then (1:Int) else 0) = _
      rw [hG]; simp [otOf,inside,htl]
    have f5422 (r : Nat) (inside : r/32+1=qt) : (frOf (witOf s) wired) r 5422 = 1 := by
      rw [Specie.Machines.WitnessOf.at_5422]
      change (if s.pHOSTW r then (1:Int) else 0) = _
      rw [hhost]; rcases htl35 with e | e <;> simp [hostAt,otOf,inside,htl,e]
    have f4380 : ∀ r, r / 32 + 1 = qt → (frOf (witOf s) wired) r 4380 = if tl.op = 5 then 1 else 0 := by
      intro r hr
      rw [Specie.Machines.WitnessOf.at_4380]
      show (if s.pSRGTX r then (1 : Int) else 0) = _
      rw [hS3]
      have hq1 : r / 32 = qt - 1 := by omega
      simp only [txVersionOf, hq1, hx, hxop, hxtxi]
      rw [if_pos (by omega : 1 ≤ k + 1 ∧ 1 ≠ 4)]
      simp only [Nat.add_sub_cancel, htx, Option.map_some]
      rcases hkind with ⟨h3, a, o, mc, hk⟩ | ⟨h5, cid, p, hk⟩
      · simp [hk, Kind.version, h3]
      · simp [hk, Kind.version, h5]
    have e1 : ∀ r, r/32+1=qt → Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r = if (r / 32 + 1 = qt ∧ (r % 32 = 2 ∨ (tl.op = 3 ∧ (r % 32 = 3 ∨ r % 32 = 4)))) then 1 else 0 := by
      intro r hq
      simp only [Specie.Machines.ColBuilder.c4379, f5422 r hq, Specie.Machines.EnvOf.pp_40, Specie.Machines.EnvOf.pp_41, Specie.Machines.EnvOf.pp_42]
      have hr : r < segs * 32 := by omega
      rw [f4380 r hq]
      rcases htl35 with h3 | h5
      · have h5' : ¬ tl.op = 5 := by omega
        simp only [h5', h3, if_false, if_true, true_and]
        split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
      · have h3' : ¬ tl.op = 3 := by omega
        simp only [h5, h3', if_false, if_true, true_and]
        split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
    have e2 : ∀ r, r/32=qt → S2 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) r = if (r / 32 = qt ∧ ((tl.op = 3 ∧ (r % 32 = 0 ∨ r % 32 = 1 ∨ r % 32 = 30)) ∨ (tl.op = 5 ∧ r % 32 = 0))) then 1 else 0 := by
      intro r hq
      unfold S2
      rw [f4374 r hq, f4376 r hq, Specie.Machines.EnvOf.pp_0, Specie.Machines.EnvOf.pp_1, Specie.Machines.EnvOf.pp_3]
      have hr : r < segs * 32 := by omega
      rcases htl35 with h3 | h5
      · have h5' : ¬ tl.op = 5 := by omega
        simp only [h5', h3, hq, and_true, and_false, if_false, if_true, true_and]
        split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
      · have h3' : ¬ tl.op = 3 := by omega
        simp only [h5, h3', hq, and_true, and_false, if_false, if_true, true_and]
        split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
    have hqq : 32 * (qt - 1) + 32 = 32 * qt := by omega
    have hE1_at : ∀ o, (o = 2 ∨ (tl.op = 3 ∧ (o = 3 ∨ o = 4))) → Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + o) = 1 := by
      intro o ho
      rw [e1 _ (by omega), if_pos]
      rcases ho with rfl | ⟨h3, rfl | rfl⟩ <;> omega
    have hE1_zero : ∀ t, t/32+1=qt → ¬ (t / 32 + 1 = qt ∧ (t % 32 = 2 ∨ (tl.op = 3 ∧ (t % 32 = 3 ∨ t % 32 = 4)))) → Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub t = 0 := by
      intro t hq ht; rw [e1 t hq, if_neg ht]
    have hE2_at : ∀ o, ((tl.op = 3 ∧ (o = 0 ∨ o = 1 ∨ o = 30)) ∨ (tl.op = 5 ∧ o = 0)) → S2 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt + o) = 1 := by
      intro o ho
      rw [e2 _ (by omega), if_pos]
      rcases ho with ⟨h3, rfl | rfl | rfl⟩ | ⟨h5, rfl⟩ <;> omega
    have hE2_zero : ∀ t, t/32=qt → ¬ (t / 32 = qt ∧ ((tl.op = 3 ∧ (t % 32 = 0 ∨ t % 32 = 1 ∨ t % 32 = 30)) ∨ (tl.op = 5 ∧ t % 32 = 0))) → S2 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) t = 0 := by
      intro t hq ht; rw [e2 t hq, if_neg ht]
    have hpp1_slf : ∀ o, (o = 2 ∨ o = 3 ∨ o = 4) → (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * (qt - 1) + o) 1 = 0 := by
      intro o ho
      rw [Specie.Machines.EnvOf.pp_1, if_neg]
      rintro ⟨-, hh⟩
      rcases ho with rfl | rfl | rfl <;> omega
    have hcperm : ∀ o i, (o = 2 ∨ o = 3 ∨ o = 4) → i < 12 →
        Specie.Machines.ColBuilder.col (3431 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + o) = Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + o) * s.dCPERM (32 * (qt - 1) + o) i := by
      intro o i ho hi
      rw [cperm_slf (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub _ i hi (hpp1_slf o ho), frOf_cperm _ _ _ _ hi]
      rfl
    have hpp_tail0 : (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt) 0 = 1 ∧ (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt) 1 = 0 ∧ (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt) 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Specie.Machines.EnvOf.pp_0, if_pos]; omega
      · rw [Specie.Machines.EnvOf.pp_1, if_neg]; omega
      · rw [Specie.Machines.EnvOf.pp_2, if_neg]; omega
    have hlw0 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (5396 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt) = inoOf H b 32 rest (32 * qt) (12 + i) := by
      intro i hi
      rw [lwin_formula (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt) i hi]
      have hp3 : (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt + 1) 3 = 0 := by rw [Specie.Machines.EnvOf.pp_3, if_neg]; omega
      have hd : 32 * qt / 32 = qt := by omega
      have e4 := f4374 (32 * qt) (by omega)
      have e6 := f4376 (32 * qt) (by omega)
      rw [hd] at e4 e6
      rw [hp3, hpp_tail0.1, hpp_tail0.2.1, c12x (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub _ i hi hpp_tail0.1 hpp_tail0.2.1 hpp_tail0.2.2, e4, e6,
        Specie.Machines.CommitAtWitness.frOf_ino _ _ _ (12 + i) (by omega) (Or.inr (Or.inr (by omega))), F.hI (32 * qt) (12 + i) (by omega)]
      rcases htl35 with h3 | h5
      · have h5' : ¬ tl.op = 5 := by omega
        simp [h3, h5']
      · have h3' : ¬ tl.op = 3 := by omega
        simp [h5, h3']
    have W0 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (3431 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + 2) = Specie.Machines.ColBuilder.col (5396 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt) := by
      intro i hi
      rw [hcperm 2 i (Or.inl rfl) hi, hE1_at 2 (Or.inl rfl), hcp, hlw0 i hi]
      unfold lkwOf
      rw [if_pos (by omega), show ((32 * (qt - 1) + 2) / 32 + 1) * 32 = 32 * qt by omega]
      ring
    have hf0pos : 1 ≤ 32 * qt := by omega
    have hTq : 32 * qt + 32 ≤ T - 1 := by omega
    rcases hkind with ⟨h3, a', o', mc', hk'⟩ | ⟨h5, cid, p, hk'⟩
    ·
      have hcoin : (commitCoins H b)[qt]? = some (some (Specie.Protocol.amountWord a', mc', o'.chainId)) := by
        have hk_lt : k < b.txs.length := (List.getElem?_eq_some_iff.1 htx).1
        have hlt : tx.inputs.length + tx.outputs.length < (blkC b k).length := by
          unfold blkC; rw [htx]; simp [hk']
        have hc := coin_at_block (H := H) (b := b) k (tx.inputs.length + tx.outputs.length) hk_lt hlt
        rw [show qt = (cbmat H b ++ (List.range k).flatMap (blk H b)).length + (tx.inputs.length + tx.outputs.length) by rw [hqt]; unfold startOf; omega, hc]
        unfold blkC; rw [htx]
        simp only [hk']
        rw [List.getElem?_append_right (by simp)]
        simp
      have hino_hi : ∀ i, 2 ≤ i → i < 12 → inoOf H b 32 rest (32 * qt) i = 0 := by
        intro i hi2 hi
        unfold inoOf
        have hd : 32 * qt / 32 = qt := by omega
        have hm : 32 * qt % 32 = 0 := by omega
        rw [hd, hcoin]
        simp [hm, hi, ino_tail_hi a' i hi2 hi]
      have W1 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (3431 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + 3) = Specie.Machines.ColBuilder.col (5396 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 1) := by
        intro i hi
        rw [hcperm 3 i (Or.inr (Or.inl rfl)) hi, hE1_at 3 (Or.inr ⟨h3, Or.inl rfl⟩), hcp]
        unfold lkwOf
        have n2 : ¬ ((32 * (qt - 1) + 3) % 32 = 2) := by omega
        have n3 : (32 * (qt - 1) + 3) % 32 = 3 := by omega
        rw [if_neg n2, if_pos n3, show ((32 * (qt - 1) + 3) / 32 + 1) * 32 + 1 = 32 * qt + 1 by omega]
        rw [lwin_formula (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 1) i hi]
        have hq3 : 3 ≤ qt := by
          have h1' := F.h1
          have h2' := hsh tx (List.mem_of_getElem? htx)
          rw [hqt]; unfold startOf; simp [cbmat]; omega
        have hp3 : (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt + 1 + 1) 3 = 0 := by rw [Specie.Machines.EnvOf.pp_3, if_neg]; omega
        have hp0 : (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt + 1) 0 = 0 := by rw [Specie.Machines.EnvOf.pp_0, if_neg]; omega
        have hp1 : (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt + 1) 1 = 1 := by rw [Specie.Machines.EnvOf.pp_1, if_pos]; omega
        have hp2 : (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt + 1) 2 = 0 := by rw [Specie.Machines.EnvOf.pp_2, if_neg]; omega
        have hp6 : (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt + 1) 6 = 0 := by rw [Specie.Machines.EnvOf.pp_6, if_neg]; omega
        have hd1 : (32 * qt + 1) / 32 = qt := by omega
        have e4 := f4374 (32 * qt + 1) (by omega)
        have e6 := f4376 (32 * qt + 1) (by omega)
        rw [hd1] at e4 e6
        have e8 : (frOf (witOf s) wired) (32 * qt + 1) 4608 = 0 := by
          rw [Specie.Machines.CommitAtWitness.frOf_flag08]
          show (if s.pSCB2 (32 * qt + 1) then (1 : Int) else 0) = 0
          rw [F.hscb]; simp [hd1]; omega
        rw [e4, e6, if_pos ⟨rfl, h3⟩] 
        rw [col_hi_row1' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 1) i hi hp0 hp1 hp2, hp6, e8, e6]
        rw [Specie.Machines.CommitAtWitness.frOf_ino _ _ _ (12 + i) (by omega) (Or.inr (Or.inr (by omega))), F.hI (32 * qt + 1) (12 + i) (by omega)]
        rw [hp3, hp0, hp1]
        simp [show ¬ tl.op = 5 by omega]
      have W2 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (3431 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + 4) = Specie.Machines.ColBuilder.col (5396 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 30) := by
        intro i hi
        rw [hcperm 4 i (Or.inr (Or.inr rfl)) hi, hE1_at 4 (Or.inr ⟨h3, Or.inr rfl⟩), hcp]
        unfold lkwOf
        have n2 : ¬ ((32 * (qt - 1) + 4) % 32 = 2) := by omega
        have n4 : (32 * (qt - 1) + 4) % 32 = 4 := by omega
        have n3' : ¬ ((32 * (qt - 1) + 4) % 32 = 3) := by omega
        rw [if_neg n2, if_neg n3', if_pos n4, show ((32 * (qt - 1) + 4) / 32 + 1) * 32 = 32 * qt by omega]
        rw [lwin_formula (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 30) i hi]
        have hp3 : (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt + 30 + 1) 3 = 1 := by rw [Specie.Machines.EnvOf.pp_3, if_pos]; omega
        have hp0 : (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt + 30) 0 = 0 := by rw [Specie.Machines.EnvOf.pp_0, if_neg]; omega
        have e4 := f4374 (32 * qt + 30) (by omega)
        have e4' := f4374 (32 * qt) (by omega)
        have hd : (32 * qt + 30) / 32 = qt := by omega
        have hd' : 32 * qt / 32 = qt := by omega
        rw [hd] at e4
        rw [hd'] at e4'
        have hl := latch_amt (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi (32 * qt) hf0pos (by rw [e4', if_pos ⟨rfl, h3⟩, hpp_tail0.1]; ring)
          (fun t h1 h2 => by rw [Specie.Machines.EnvOf.pp_0, if_neg]; omega)
        have hp1 : (Specie.Machines.LayoutJoint.ppAll segs 32 n) (32 * qt + 30) 1 = 0 := by rw [Specie.Machines.EnvOf.pp_1, if_neg]; omega
        rw [hp3, hp0, hp1, e4, if_pos (show qt = qt ∧ tl.op = 3 from ⟨rfl, h3⟩), hl]
        unfold XV
        by_cases hi2 : i < 2
        · rw [if_pos hi2, Specie.Machines.CommitAtWitness.frOf_ino _ _ _ i (by omega) (by omega), F.hI (32 * qt) i (by omega)]
          ring
        · rw [if_neg hi2, cLo (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt) i (by omega) hi
            (by rw [f4376 (32 * qt) (by omega), hd']; simp; omega) hpp_tail0.2.1 hpp_tail0.2.2, hino_hi i (by omega) hi]
          ring
      have before (i : Nat) (hi : i<12) : A i (32*(qt-1)+2) = B i (32*qt) := by
        rw [holdA i hi _ 2 (fun t ht => hE1_zero _ (by omega) (by omega)),initial i hi]
      have A1 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + 3) = (frOf (witOf s) wired) (32 * (qt - 1) + 2) (1965 + i) := fun i hi =>
        latch_event (fun r => Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => (frOf (witOf s) wired) r (1965 + i))
          (fun r => rec_lkd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * (qt - 1) + 2) (hE1_at 2 (Or.inl rfl))
      have A2 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + 4) = (frOf (witOf s) wired) (32 * (qt - 1) + 3) (1965 + i) := fun i hi =>
        latch_event (fun r => Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => (frOf (witOf s) wired) r (1965 + i))
          (fun r => rec_lkd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * (qt - 1) + 3) (hE1_at 3 (Or.inr ⟨h3, Or.inl rfl⟩))
      have A3 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + 5) = (frOf (witOf s) wired) (32 * (qt - 1) + 4) (1965 + i) := fun i hi =>
        latch_event (fun r => Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => (frOf (witOf s) wired) r (1965 + i))
          (fun r => rec_lkd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * (qt - 1) + 4) (hE1_at 4 (Or.inr ⟨h3, Or.inr rfl⟩))
      have B1 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 1) = (frOf (witOf s) wired) (32 * qt) (2192 + i) := fun i hi =>
        latch_event (fun r => Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (S2 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n)) (fun r => (frOf (witOf s) wired) r (2192 + i))
          (fun r => rec_lk2d (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * qt) (hE2_at 0 (Or.inl ⟨h3, Or.inl rfl⟩))
      have B2 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 2) = (frOf (witOf s) wired) (32 * qt + 1) (2192 + i) := fun i hi =>
        latch_event (fun r => Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (S2 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n)) (fun r => (frOf (witOf s) wired) r (2192 + i))
          (fun r => rec_lk2d (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * qt + 1) (hE2_at 1 (Or.inl ⟨h3, Or.inr (Or.inl rfl)⟩))
      have B3 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 31) = (frOf (witOf s) wired) (32 * qt + 30) (2192 + i) := fun i hi =>
        latch_event (fun r => Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (S2 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n)) (fun r => (frOf (witOf s) wired) r (2192 + i))
          (fun r => rec_lk2d (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * qt + 30) (hE2_at 30 (Or.inl ⟨h3, Or.inr (Or.inr rfl)⟩))
      have H1 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt) = Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + 5) := fun i hi => by
        have := latch_hold (fun r => Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => (frOf (witOf s) wired) r (1965 + i))
          (fun r => rec_lkd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * (qt - 1) + 5) (32 * qt - (32 * (qt - 1) + 5)) (fun t ht => hE1_zero _ (by omega) (by omega))
        rw [show 32 * (qt - 1) + 5 + (32 * qt - (32 * (qt - 1) + 5)) = 32 * qt by omega] at this
        exact this
      have H2 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 30) = Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 2) := fun i hi => by
        have := latch_hold (fun r => Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (S2 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n)) (fun r => (frOf (witOf s) wired) r (2192 + i))
          (fun r => rec_lk2d (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * qt + 2) 28 (fun t ht => hE2_zero _ (by omega) (by omega))
        exact this
      have H3 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt+1)) = Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 31) := fun i hi => by
        have := latch_hold (fun r => Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (S2 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n)) (fun r => (frOf (witOf s) wired) r (2192 + i))
          (fun r => rec_lk2d (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * qt + 31) (32 * (qt+1) - (32 * qt + 31)) (fun t ht => hE2_zero _ (by omega) (by omega))
        rw [show 32 * qt + 31 + (32 * (qt+1) - (32 * qt + 31)) = 32 * (qt+1) by omega] at this
        exact this
      have La : ∀ i, i < 12 → (frOf (witOf s) wired) (32 * (qt - 1) + 2) (1965 + i) = (frOf (witOf s) wired) (32 * qt) (2192 + i) :=
        lane_eq hw1774 hw2001 (32 * (qt - 1) + 2) (32 * qt) before W0
      have Lb : ∀ i, i < 12 → (frOf (witOf s) wired) (32 * (qt - 1) + 3) (1965 + i) = (frOf (witOf s) wired) (32 * qt + 1) (2192 + i) :=
        lane_eq hw1774 hw2001 (32 * (qt - 1) + 3) (32 * qt + 1) (fun i hi => by rw [A1 i hi, B1 i hi]; exact La i hi) W1
      have Lc : ∀ i, i < 12 → (frOf (witOf s) wired) (32 * (qt - 1) + 4) (1965 + i) = (frOf (witOf s) wired) (32 * qt + 30) (2192 + i) :=
        lane_eq hw1774 hw2001 (32 * (qt - 1) + 4) (32 * qt + 30)
          (fun i hi => by rw [A2 i hi, H2 i hi, B2 i hi]; exact Lb i hi) W2
      intro i hi
      change Specie.Machines.ColBuilder.col _ _ _ _ _ = Specie.Machines.ColBuilder.col _ _ _ _ _
      rw [H1 i hi, A3 i hi, Lc i hi, ← B3 i hi, ← H3 i hi]
    ·
      have before (i : Nat) (hi : i<12) : A i (32*(qt-1)+2) = B i (32*qt) := by
        rw [holdA i hi _ 2 (fun t ht => hE1_zero _ (by omega) (by omega)),initial i hi]
      have A1 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + 3) = (frOf (witOf s) wired) (32 * (qt - 1) + 2) (1965 + i) := fun i hi =>
        latch_event (fun r => Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => (frOf (witOf s) wired) r (1965 + i))
          (fun r => rec_lkd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * (qt - 1) + 2) (hE1_at 2 (Or.inl rfl))
      have B1 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 1) = (frOf (witOf s) wired) (32 * qt) (2192 + i) := fun i hi =>
        latch_event (fun r => Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (S2 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n)) (fun r => (frOf (witOf s) wired) r (2192 + i))
          (fun r => rec_lk2d (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * qt) (hE2_at 0 (Or.inr ⟨h5, rfl⟩))
      have H1 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt) = Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt - 1) + 3) := fun i hi => by
        have := latch_hold (fun r => Specie.Machines.ColBuilder.col (1762 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => Specie.Machines.ColBuilder.c4379 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (fun r => (frOf (witOf s) wired) r (1965 + i))
          (fun r => rec_lkd (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * (qt - 1) + 3) (32 * qt - (32 * (qt - 1) + 3)) (fun t ht => hE1_zero _ (by omega) (by omega))
        rw [show 32 * (qt - 1) + 3 + (32 * qt - (32 * (qt - 1) + 3)) = 32 * qt by omega] at this
        exact this
      have H3 : ∀ i, i < 12 → Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * (qt+1)) = Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub (32 * qt + 1) := fun i hi => by
        have := latch_hold (fun r => Specie.Machines.ColBuilder.col (1989 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub r) (S2 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n)) (fun r => (frOf (witOf s) wired) r (2192 + i))
          (fun r => rec_lk2d (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs 32 n) pub i hi r) (32 * qt + 1) (32 * (qt+1) - (32 * qt + 1)) (fun t ht => hE2_zero _ (by omega) (by omega))
        rw [show 32 * qt + 1 + (32 * (qt+1) - (32 * qt + 1)) = 32 * (qt+1) by omega] at this
        exact this
      have La : ∀ i, i < 12 → (frOf (witOf s) wired) (32 * (qt - 1) + 2) (1965 + i) = (frOf (witOf s) wired) (32 * qt) (2192 + i) :=
        lane_eq hw1774 hw2001 (32 * (qt - 1) + 2) (32 * qt) before W0
      intro i hi
      change Specie.Machines.ColBuilder.col _ _ _ _ _ = Specie.Machines.ColBuilder.col _ _ _ _ _
      rw [H1 i hi, A1 i hi, La i hi, ← B1 i hi, ← H3 i hi]

  have padded (q : Nat) (outside : segs ≤ q) :
      ∀ a, (segSpecsOf H b)[q]? = some a → a.op ≠ 3 ∧ a.op ≠ 5 := by
    intro a atq; have := (List.getElem?_eq_some_iff.mp atq).1; omega
  have eqSeg (q : Nat) : ∀ i, i<12 → A i (32*q) = B i (32*(q+1)) := by
    induction q with
    | zero =>
      intro i hi
      have noTail : ∀ a, (segSpecsOf H b)[0]? = some a → a.op ≠ 3 ∧ a.op ≠ 5 := by
        intro a atq
        have first := hpl.ot0
        simp [otOf,atq] at first
        omega
      have st := holdB i hi 0 32 (fun t ht => (quiet 0 noTail).2 _ (by omega))
      change A i 0 = B i 32
      exact (zero_lkd fr pp pub i hi).trans ((zero_lk2d fr pp pub i hi).symm.trans st.symm)
    | succ q ih =>
      by_cases hit : ∃ a, (segSpecsOf H b)[q+1]? = some a ∧ (a.op=3 ∨ a.op=5)
      · obtain ⟨a,atq,op⟩ := hit
        exact atTail (q+1) a atq op (by simpa using ih)
      · have noTail : ∀ a, (segSpecsOf H b)[q+1]? = some a → a.op ≠ 3 ∧ a.op ≠ 5 := by
          intro a atq; exact ⟨fun h=>hit ⟨a,atq,Or.inl h⟩,fun h=>hit ⟨a,atq,Or.inr h⟩⟩
        intro i hi
        have left := holdA i hi (32*q) 32 (fun t ht => (quiet _ noTail).1 _ (by omega))
        have right := holdB i hi (32*(q+1)) 32 (fun t ht => (quiet _ noTail).2 _ (by omega))
        simpa [Nat.mul_add] using left.trans ((ih i hi).trans right.symm)
  intro i hi
  change A i (T-1) = B i (T-1)
  have lastA := holdA i hi (32*segs) (T-1-32*segs) (fun t _ => (quiet _ (padded _ (by omega))).1 _ rfl)
  have lastB := holdB i hi (32*segs) (T-1-32*segs) (fun t _ => (quiet _ (padded _ (by omega))).2 _ rfl)
  have padB := holdB i hi (32*segs) 32 (fun t _ => (quiet _ (padded _ (by omega))).2 _ rfl)
  rw [show 32*segs+(T-1-32*segs)=T-1 by omega] at lastA lastB
  have stop : B i (32*(segs+1)) = B i (32*segs) := by simpa [Nat.mul_add] using padB
  exact lastA.trans ((eqSeg segs i hi).trans (stop.trans lastB.symm))

end Specie.Block.BridgeWeldRows
