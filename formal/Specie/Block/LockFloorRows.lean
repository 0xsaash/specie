import Specie.Block.FloorRows
import Specie.Block.LockFloorAlg

/-!
Lock-floor window derived from the transaction.
The lock-floor gate fires at the first row of a lock segment (`SLOCKW * pp0`). That segment is the
tail of a lock transaction and its coin is `amountWord a_lock`, so the amount limbs there are
`a_lock`'s and the circuit's comparison at 21002 is exactly `ValidTx.lock_amount`'s
`F_FEE + FLOOR <= a_lock`.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.LockFloorRows

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact Specie.Block.FloorRows

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- A lock segment is a lock transaction's tail and its coin is the lock amount's. -/
theorem lock_seg_coin (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (j : Nat) (a : OpSpec)
    (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op = 3) :
    ∃ (k : Nat) (tx : Tx Sig) (a' : Int) (o : MintOpening) (mc : Specie.Machines.LockAuth.Word), b.txs[k]? = some tx ∧ tx.kind = .lock a' o mc
      ∧ (commitCoins H b)[j]? = some (some (amountWord a', mc, o.chainId)) := by
  have hse := segSpecs_eq H b
  have hlenF : ∀ k, ((cbmat H b ++ (List.range k).flatMap (blk H b))).length = (cbmat H b).length + ((List.range k).flatMap (blk H b)).length := fun k => by
    simp only [List.length_append]
  have hloc : ∃ k, k < b.txs.length ∧ ∃ t, t < (blk H b k).length ∧ j = (cbmat H b).length + ((List.range k).flatMap (blk H b)).length + t := by
    by_cases hj1 : j < (cbmat H b).length
    · exfalso
      have e : j < (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length := by rw [hlenF]; omega
      rw [hse, List.getElem?_append_left e, List.getElem?_append_left hj1] at ha
      have hm : a ∈ cbmat H b := List.mem_of_getElem? ha
      simp only [cbmat, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨c, -, rfl⟩ | ⟨m, -, rfl⟩ <;> simp at hop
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
  have hlen : (blk H b k).length = tx.inputs.length + tx.outputs.length + (match tx.kind with | .spend => 0 | _ => 1) := by
    rw [blk_parts H b k tx htx]; simp only [List.length_append, List.length_map]; cases tx.kind <;> simp
  have hpos : (segSpecsOf H b)[(cbmat H b).length + ((List.range k).flatMap (blk H b)).length + t]? = (blk H b k)[t]? := by
    have := spec_at_block H b k t hk ht
    rwa [hlenF] at this
  rw [hjt, hpos] at ha
  have hcls := blk_spec_cases (H := H) (b := b) k tx htx t a ha
  have ht3 : tx.inputs.length + tx.outputs.length ≤ t := by
    rcases hcls with ⟨-, h0⟩ | ⟨-, -, h1⟩ | ⟨h3, -⟩
    · omega
    · omega
    · exact h3
  have hparts := blk_parts H b k tx htx
  cases hkd : tx.kind with
  | spend => rw [hkd] at hlen; simp at hlen; omega
  | register cid p =>
    exfalso
    rw [hkd] at hlen hparts; simp at hlen
    have hteq : t = tx.inputs.length + tx.outputs.length := by omega
    subst hteq
    rw [hparts, get_tail0 _ _ _ (tx.inputs.length + tx.outputs.length) (by simp)] at ha
    simp at ha
    rw [← ha] at hop
    simp at hop
  | lock a' o mc =>
    rw [hkd] at hlen hparts; simp at hlen
    have hteq : t = tx.inputs.length + tx.outputs.length := by omega
    refine ⟨k, tx, a', o, mc, htx, hkd, ?_⟩
    have hc := coin_at_block H b k t hk (by unfold blkC; rw [htx]; simp only [List.length_append, List.length_map]; rw [hkd]; simp; omega)
    rw [hlenF] at hc
    rw [hjt, hc]
    unfold blkC; rw [htx]; simp only []
    rw [hkd]
    subst hteq
    rw [get_tail0 _ _ _ (tx.inputs.length + tx.outputs.length) (by simp)]
    simp

/-- The three lock-floor gates hold on the constructed trace. -/
theorem lock_floor_sat (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hp : opPreds (otOf (segSpecsOf H b) h) s)
    (htxA : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (hlf : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → ∀ a o mc, tx.kind = .lock a o mc → Specie.Protocol.MIN_LOCK_AMOUNT ≤ a) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [Specie.Extracted.LockFloor.ogc0, Specie.Extracted.LockFloor.ogc1, Specie.Extracted.LockFloor.ogc2] := by
  have hh := F.hh
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hp
  refine Specie.Block.LockFloorAlg.lock_floor_alg _ _ _ (fun r => ?_) (fun r hr => ?_)
  · have b0 : (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = 0 ∨ (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = 1 := by rw [Specie.Machines.EnvOf.pp_0]; split_ifs <;> simp
    have b74 : frOf (witOf s) wired r 4374 = 0 ∨ frOf (witOf s) wired r 4374 = 1 := by
      show (if s.pSLOCKW r then (1 : Int) else 0) = 0 ∨ (if s.pSLOCKW r then (1 : Int) else 0) = 1
      split_ifs <;> simp
    rcases b0 with a | a <;> rcases b74 with c | c <;> simp [a, c]
  ·
    have b0 : (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = 0 ∨ (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = 1 := by rw [Specie.Machines.EnvOf.pp_0]; split_ifs <;> simp
    have b74 : frOf (witOf s) wired r 4374 = 0 ∨ frOf (witOf s) wired r 4374 = 1 := by
      show (if s.pSLOCKW r then (1 : Int) else 0) = 0 ∨ (if s.pSLOCKW r then (1 : Int) else 0) = 1
      split_ifs <;> simp
    have hk : (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = 1 ∧ frOf (witOf s) wired r 4374 = 1 := by
      rcases b0 with a | a <;> rcases b74 with c | c <;> simp [a, c] at hr ⊢ <;> omega
    obtain ⟨k0, k74⟩ := hk
    have hc := k0
    rw [Specie.Machines.EnvOf.pp_0] at hc
    have hc2 : r < segs * h ∧ r % h = 0 := by by_contra hn; simp [hn] at hc
    obtain ⟨j, rfl⟩ : ∃ j, r = j * h := ⟨r / h, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hc2.2)).symm⟩
    have hjs : j < segs := by
      by_contra hn; have : segs * h ≤ j * h := Nat.mul_le_mul_right h (by omega); have := hc2.1; omega
    have e74 : frOf (witOf s) wired (j * h) 4374 = if s.pSLOCKW (j * h) then 1 else 0 := by show (witOf s).SLOCKW (j * h) = _; rfl
    rw [e74, hL] at k74
    have hot3 : otOf (segSpecsOf H b) h (j * h) = some 3 := by
      by_contra hn; simp [hn] at k74
    obtain ⟨a, ha⟩ : ∃ a, (segSpecsOf H b)[j]? = some a := by
      by_contra hn
      push_neg at hn
      have : (segSpecsOf H b)[j]? = none := by
        cases hh' : (segSpecsOf H b)[j]? with
        | none => rfl
        | some a => exact absurd hh' (hn a)
      simp [otOf, Nat.mul_div_cancel j (by omega : 0 < h), this] at hot3
    have hop : a.op = 3 := by
      have := ot_seg (H := H) (b := b) (h := h) j 0 (by omega) a ha
      simp only [Nat.add_zero] at this
      rw [this] at hot3; simpa using hot3
    obtain ⟨k, tx, a', o, mc, htx, hkd, hcoin⟩ := lock_seg_coin hsh j a ha hop
    obtain ⟨-, -, hL3⟩ := htxA k tx htx
    have hbd := hL3 a' o mc hkd
    have hge : 21084 ≤ a' := hlf k tx htx a' o mc hkd
    have hv := ino_val F j _ _ _ hcoin
    have hl := amount_limbs a'
    rw [hv.1, hl.1, hv.2, hl.2]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩

end Specie.Block.LockFloorRows
