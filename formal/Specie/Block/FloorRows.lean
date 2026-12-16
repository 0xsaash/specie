import Specie.Block.TxExact
import Specie.Block.FloorAlg
import Specie.Machines.ReleaseBody
import Specie.Machines.FloorBool

/-!
Row-level facts that connect the output-floor window to the transaction structure.
The window flag (column 2968) fires at the first row of an ordinary output segment `j` that has
a neighbouring ordinary output: the previous segment (column 2965) or the next (`HASNEXT`).
This module shows such a `j` is an output of a transaction with at least two outputs, so its
amount must be at least the floor, and then discharges the three floor gates on the
constructed trace (`floor_sat`) using the arithmetic in `FloorAlg`.
-/

set_option maxHeartbeats 4000000

namespace Specie.Block.FloorRows

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.TxCounts Specie.Block.TxCountsRows Specie.Machines.DigestSpend Specie.Block.TxExact

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- Column 2959 is constant on a segment: its flags depend only on the segment index. -/
theorem c2959_const (F : RecFacts H b T segs h n s wired pub rest) (hp : opPreds (otOf (segSpecsOf H b) h) s) (hpl : PlaceRec (segSpecsOf H b) h s)
    (r r' : Nat) (hrr : r / h = r' / h) :
    Specie.Machines.ColBuilder.c2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = Specie.Machines.ColBuilder.c2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r' := by
  obtain ⟨hD, hI, hM, hL, hG, hR, hA⟩ := hp
  obtain ⟨L, hs2, hs2'⟩ := hpl.scb2
  have hh := F.hh
  simp only [Specie.Machines.ColBuilder.c2959]
  have e2955 : ∀ x, frOf (witOf s) wired x 2955 = if s.pINS x then 1 else 0 := fun x => rfl
  have e4375 : ∀ x, frOf (witOf s) wired x 4375 = if s.pSRELW x then 1 else 0 := fun x => rfl
  have e4608 : ∀ x, frOf (witOf s) wired x 4608 = if s.pSCB2 x then 1 else 0 := fun x => by
    rw [Specie.Machines.CommitAtWitness.frOf_flag08]; rfl
  have hot : otOf (segSpecsOf H b) h r = otOf (segSpecsOf H b) h r' := by simp [otOf, hrr]
  have hdz : ∀ x : Nat, x < h ↔ x / h = 0 := fun x =>
    ⟨Nat.div_eq_of_lt, fun hx => by
      by_contra hc
      have := Nat.div_pos (by omega : h ≤ x) (by omega)
      omega⟩
  have hlt : r < h ↔ r' < h := by rw [hdz r, hdz r', hrr]
  rw [e2955, e2955, e4375, e4375, e4608, e4608, Specie.Machines.EnvOf.pp_6, Specie.Machines.EnvOf.pp_6, hs2, hI, hR]
  simp only [hot, hrr, decide_eq_true_eq]
  by_cases a : r < h
  · have a' := hlt.1 a; simp [a, a']
  · have a' : ¬ r' < h := fun x => a (hlt.2 x); simp [a, a']

/-- At a segment's first row, column 2959 is the segment's ordinary-output indicator. -/
theorem c2959_first (F : RecFacts H b T segs h n s wired pub rest) (q : Nat) (hq : q < segs) :
    Specie.Machines.ColBuilder.c2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (q * h) = ovS (segSpecsOf H b) q := by
  have hw := w_row F q hq
  simp only [Specie.Machines.ColBuilder.c2959, Specie.Machines.ColBuilder.guardedMul_apply]
  have e2955 : frOf (witOf s) wired (q * h) 2955 = if s.pINS (q * h) then 1 else 0 := rfl
  have e4375 : frOf (witOf s) wired (q * h) 4375 = if s.pSRELW (q * h) then 1 else 0 := rfl
  have e4608 : frOf (witOf s) wired (q * h) 4608 = if s.pSCB2 (q * h) then 1 else 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag08]; rfl
  have b6 : (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) 6 = 0 ∨ (Specie.Machines.LayoutJoint.ppAll segs h n) (q * h) 6 = 1 := by rw [Specie.Machines.EnvOf.pp_6]; split_ifs <;> simp
  have b55 : frOf (witOf s) wired (q * h) 2955 = 0 ∨ frOf (witOf s) wired (q * h) 2955 = 1 := by rw [e2955]; split_ifs <;> simp
  have b75 : frOf (witOf s) wired (q * h) 4375 = 0 ∨ frOf (witOf s) wired (q * h) 4375 = 1 := by rw [e4375]; split_ifs <;> simp
  have b08 : frOf (witOf s) wired (q * h) 4608 = 0 ∨ frOf (witOf s) wired (q * h) 4608 = 1 := by rw [e4608]; split_ifs <;> simp
  have bov : ovS (segSpecsOf H b) q = 0 ∨ ovS (segSpecsOf H b) q = 1 := by
    unfold ovS
    cases ha : (segSpecsOf H b)[q]? with
    | none => simp
    | some a => by_cases hc : a.op = 1 ∧ 1 ≤ a.txi <;> simp [hc]
  rcases b55 with h55 | h55
  · rw [h55] at hw ⊢; omega
  · rw [h55] at hw ⊢; omega

/-- Column 2965 at segment m+1's first row is segment m's ordinary-output indicator. -/
theorem c2965_start (F : RecFacts H b T segs h n s wired pub rest) (hp : opPreds (otOf (segSpecsOf H b) h) s) (hpl : PlaceRec (segSpecsOf H b) h s)
    (m : Nat) (hm : m < segs) :
    Specie.Machines.ColBuilder.c2965 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub ((m + 1) * h) = ovS (segSpecsOf H b) m := by
  have hh := F.hh
  have hx : (m + 1) * h = (m * h + (h - 1)) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
  rw [hx]
  simp only [Specie.Machines.ColBuilder.c2965, Specie.Machines.ColBuilder.guardedMul_apply]
  rw [pp3_last segs h n (by omega) m hm, one_mul, sub_self, zero_mul, add_zero]
  have hdiv : (m * h + (h - 1)) / h = m := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  rw [c2959_const F hp hpl (m * h + (h - 1)) (m * h) (by rw [hdiv, Nat.mul_div_cancel m (by omega)])]
  rw [c2959_first F m hm]

/-- HASNEXT at a segment's first row is the next segment's ordinary-output indicator. -/
theorem hasnext_at (F : RecFacts H b T segs h n s wired pub rest) (hpl : PlaceRec (segSpecsOf H b) h s) (j : Nat) :
    frOf (witOf s) wired (j * h) 2966 = ovS (segSpecsOf H b) (j + 1) := by
  have hh := F.hh
  show s.dHASNEXT (j * h) = _
  rw [hpl.hasnext]
  have hdiv : j * h / h = j := Nat.mul_div_cancel j (by omega)
  simp only [hasNextAt, hdiv, ovS]
  cases ha : (segSpecsOf H b)[j + 1]? with
  | none => simp
  | some a => by_cases hc : a.op = 1 ∧ 1 ≤ a.txi <;> simp [hc]

/-- The floor window fires only at an ordinary output with a neighbouring ordinary output. -/
theorem window_char (F : RecFacts H b T segs h n s wired pub rest) (hp : opPreds (otOf (segSpecsOf H b) h) s) (hpl : PlaceRec (segSpecsOf H b) h s)
    (r : Nat) (hr : Specie.Machines.ColBuilder.c2968 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1) :
    ∃ j, r = j * h ∧ j < segs ∧ ovS (segSpecsOf H b) j = 1 ∧ ((1 ≤ j ∧ ovS (segSpecsOf H b) (j - 1) = 1) ∨ ovS (segSpecsOf H b) (j + 1) = 1) := by
  have hh := F.hh
  have h59 := fun x => Specie.Machines.FloorBool.c2959_01 segs h n (segSpecsOf H b) s hp hpl (by omega) wired pub x
  have h65 := Specie.Machines.FloorBool.c2965_01 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub h59 (fun x => by rw [Specie.Machines.EnvOf.pp_3]; split_ifs <;> simp) r
  have h66 : frOf (witOf s) wired r 2966 = 0 ∨ frOf (witOf s) wired r 2966 = 1 := by
    show s.dHASNEXT r = 0 ∨ s.dHASNEXT r = 1; rw [hpl.hasnext]; dsimp only; split_ifs <;> simp
  have p0 : (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = 0 ∨ (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = 1 := by rw [Specie.Machines.EnvOf.pp_0]; split_ifs <;> simp
  have h59r := h59 r
  simp only [Specie.Machines.ColBuilder.c2968, Specie.Machines.ColBuilder.c2967] at hr
  have key : (Specie.Machines.LayoutJoint.ppAll segs h n) r 0 = 1 ∧ Specie.Machines.ColBuilder.c2959 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 ∧
      (Specie.Machines.ColBuilder.c2965 (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 1 ∨ frOf (witOf s) wired r 2966 = 1) := by
    rcases p0 with a | a <;> rcases h59r with b | b <;> rcases h65 with c | c <;> rcases h66 with d | d <;> simp [a, b, c, d] at hr ⊢
  obtain ⟨k0, k1, k2⟩ := key
  have hcond := k0
  rw [Specie.Machines.EnvOf.pp_0] at hcond
  have hc : r < segs * h ∧ r % h = 0 := by
    by_contra hn; simp [hn] at hcond
  obtain ⟨j, rfl⟩ : ∃ j, r = j * h := ⟨r / h, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hc.2)).symm⟩
  have hjs : j < segs := by
    by_contra hn; have : segs * h ≤ j * h := Nat.mul_le_mul_right h (by omega); have := hc.1; omega
  refine ⟨j, rfl, hjs, ?_, ?_⟩
  · rw [← c2959_first F j hjs]; exact k1
  · rcases k2 with k | k
    · left
      rcases j with _ | m
      · simp [Specie.Machines.ColBuilder.c2965] at k
      · refine ⟨by omega, ?_⟩
        show ovS (segSpecsOf H b) m = 1
        rw [← c2965_start F hp hpl m (by omega)]; exact k
    · right
      rw [← hasnext_at F hpl j]; exact k

/-- The spec at place t of a transaction's block is an input, an output, or the tail. -/
theorem blk_spec_cases (k : Nat) (tx : Tx Sig) (htx : b.txs[k]? = some tx) (t : Nat) (a : OpSpec) (hs : (blk H b k)[t]? = some a) :
    (t < tx.inputs.length ∧ a.op = 0) ∨ (tx.inputs.length ≤ t ∧ t < tx.inputs.length + tx.outputs.length ∧ a.op = 1)
      ∨ (tx.inputs.length + tx.outputs.length ≤ t ∧ (a.op = 3 ∨ a.op = 5)) := by
  have hparts := blk_parts H b k tx htx
  rw [hparts] at hs
  by_cases h1 : t < tx.inputs.length
  · left
    refine ⟨h1, ?_⟩
    rw [get_ins _ _ _ t (by simp; omega)] at hs
    simp only [List.getElem?_map] at hs
    cases hi : tx.inputs[t]? with
    | none => rw [hi] at hs; simp at hs
    | some x => rw [hi] at hs; simp at hs; rw [← hs]
  · by_cases h2 : t < tx.inputs.length + tx.outputs.length
    · right; left
      refine ⟨by omega, h2, ?_⟩
      obtain ⟨u, hu⟩ : ∃ u, t = tx.inputs.length + u := ⟨t - tx.inputs.length, by omega⟩
      subst hu
      rw [get_outs' _ _ _ tx.inputs.length u (by simp) (by simp; omega)] at hs
      simp only [List.getElem?_map] at hs
      cases ho : tx.outputs[u]? with
      | none => rw [ho] at hs; simp at hs
      | some x => rw [ho] at hs; simp at hs; rw [← hs]
    · right; right
      refine ⟨by omega, ?_⟩
      obtain ⟨u, hu⟩ : ∃ u, t = (tx.inputs.length + tx.outputs.length) + u := ⟨t - (tx.inputs.length + tx.outputs.length), by omega⟩
      subst hu
      rw [get_tail _ _ _ (tx.inputs.length + tx.outputs.length) u (by simp)] at hs
      cases hk : tx.kind with
      | spend => rw [hk] at hs; simp at hs
      | lock x y z =>
        rw [hk] at hs
        rcases u with _ | u'
        · simp at hs; rw [← hs]; simp
        · simp at hs
      | register x y =>
        rw [hk] at hs
        rcases u with _ | u'
        · simp at hs; rw [← hs]; simp
        · simp at hs

/-- An output with an ordinary neighbour belongs to a transaction with 2 or more outputs. -/
theorem out_seg_floor (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length) (j : Nat) (a : OpSpec)
    (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op = 1) (htxi : 1 ≤ a.txi)
    (hnb : ((1 ≤ j ∧ ∃ a', (segSpecsOf H b)[j - 1]? = some a' ∧ a'.op = 1 ∧ 1 ≤ a'.txi) ∨ (∃ a', (segSpecsOf H b)[j + 1]? = some a' ∧ a'.op = 1 ∧ 1 ≤ a'.txi)) ∨ (b.txs[a.txi-1]?).map (fun tx => tx.kind.version) = some 2) :
    ∃ (i : Nat) (tx : Tx Sig) (o : Output), b.txs[i]? = some tx ∧ (2 ≤ tx.outputs.length ∨ tx.kind.version = 2) ∧ o ∈ tx.outputs
      ∧ (commitCoins H b)[j]? = some (some (amountWord o.coin.amount, o.coin.owner, o.coin.salt)) := by
  have hse := segSpecs_eq H b
  have hlenF : ∀ k, ((cbmat H b ++ (List.range k).flatMap (blk H b))).length = (cbmat H b).length + ((List.range k).flatMap (blk H b)).length := fun k => by
    simp only [List.length_append]
  have hloc : ∃ k, k < b.txs.length ∧ ∃ t, t < (blk H b k).length ∧ j = (cbmat H b).length + ((List.range k).flatMap (blk H b)).length + t := by
    by_cases hj1 : j < (cbmat H b).length
    · exfalso
      have e : j < (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length := by rw [hlenF]; omega
      rw [hse, List.getElem?_append_left e, List.getElem?_append_left hj1] at ha
      have hm : a ∈ cbmat H b := List.mem_of_getElem? ha
      have := cbmat_txi H b a hm; omega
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
  have hcls := blk_spec_cases (H := H) (b := b) k tx htx t a ha
  have hmid : tx.inputs.length ≤ t ∧ t < tx.inputs.length + tx.outputs.length := by
    rcases hcls with ⟨-, h0⟩ | ⟨h1, h2, -⟩ | ⟨-, h3⟩
    · omega
    · exact ⟨h1, h2⟩
    · omega
  have h2out : 2 ≤ tx.outputs.length ∨ tx.kind.version = 2 := by
    rcases hnb with hnb | lock
    · left
      rcases hnb with ⟨hj, a', ha', hop', htxi'⟩ | ⟨a', ha', hop', htxi'⟩
      · have hq : j - 1 = (cbmat H b).length + ((List.range k).flatMap (blk H b)).length + (t - 1) := by omega
        rw [hq, hpos (t - 1) (by omega)] at ha'
        rcases blk_spec_cases (H := H) (b := b) k tx htx (t - 1) a' ha' with ⟨-, h0⟩ | ⟨h1, -, -⟩ | ⟨-, h3⟩
        · omega
        · omega
        · omega
      · by_cases hlt : t + 1 < (blk H b k).length
        · have hq : j + 1 = (cbmat H b).length + ((List.range k).flatMap (blk H b)).length + (t + 1) := by omega
          rw [hq, hpos (t + 1) hlt] at ha'
          rcases blk_spec_cases (H := H) (b := b) k tx htx (t + 1) a' ha' with ⟨-, h0⟩ | ⟨-, h2, -⟩ | ⟨-, h3⟩
          · omega
          · omega
          · omega
        · exfalso
          have hsucc := Specie.Machines.DigestStructural.flatMap_range_len_succ (blk H b) k
          by_cases hk1 : k + 1 < b.txs.length
          · obtain ⟨tx', htx'⟩ : ∃ tx', b.txs[k + 1]? = some tx' := ⟨b.txs[k + 1], List.getElem?_eq_getElem hk1⟩
            obtain ⟨hI1', -⟩ := hsh tx' (List.mem_of_getElem? htx')
            have hl' : 0 < (blk H b (k + 1)).length := by
              rw [blk_parts H b (k + 1) tx' htx']; simp only [List.length_append, List.length_map]; omega
            have hsp := spec_at_block H b (k + 1) 0 hk1 hl'
            rw [hlenF, Nat.add_zero] at hsp
            have hq : (cbmat H b).length + ((List.range (k + 1)).flatMap (blk H b)).length = j + 1 := by omega
            rw [hq] at hsp
            rw [hsp] at ha'
            rcases blk_spec_cases (H := H) (b := b) (k + 1) tx' htx' 0 a' ha' with ⟨-, h0⟩ | ⟨h1, -, -⟩ | ⟨-, h3⟩
            · omega
            · omega
            · omega
          · have e : (cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)).length ≤ j + 1 := by
              rw [hlenF]
              have : k + 1 = b.txs.length := by omega
              rw [← this]; omega
            rw [hse, List.getElem?_append_right e] at ha'
            have hm := List.mem_of_getElem? ha'
            simp only [List.mem_map] at hm
            obtain ⟨r, -, rfl⟩ := hm
            simp at hop'
    · right
      have index := blk_txi H b k a (List.mem_of_getElem? ha)
      simpa [index,htx] using lock
  obtain ⟨o, ho⟩ : ∃ o, tx.outputs[t - tx.inputs.length]? = some o := ⟨tx.outputs[t - tx.inputs.length], List.getElem?_eq_getElem (by omega)⟩
  refine ⟨k, tx, o, htx, h2out, List.mem_of_getElem? ho, ?_⟩
  have hc := coin_at_block H b k t hk (by unfold blkC; rw [htx]; simp only [List.length_append, List.length_map]; omega)
  rw [hlenF] at hc
  rw [hjt, hc]
  unfold blkC; rw [htx]; simp only []
  obtain ⟨u, hu⟩ : ∃ u, t = tx.inputs.length + u := ⟨t - tx.inputs.length, by omega⟩
  subst hu
  rw [get_outs' _ _ _ tx.inputs.length u (by simp) (by simp; omega)]
  simp only [List.getElem?_map, Nat.add_sub_cancel_left] at ho ⊢
  rw [ho]; simp

theorem ovS_one (ss : List OpSpec) (j : Nat) (h1 : ovS ss j = 1) : ∃ a, ss[j]? = some a ∧ a.op = 1 ∧ 1 ≤ a.txi := by
  unfold ovS at h1
  cases ha : ss[j]? with
  | none => rw [ha] at h1; simp at h1
  | some a =>
    rw [ha] at h1
    by_cases hc : a.op = 1 ∧ 1 ≤ a.txi
    · exact ⟨a, rfl, hc⟩
    · simp [hc] at h1

private theorem release_coin_at (j : Nat) (flag : (segSpecsOf H b)[j]?.map (·.op) = some 4) :
    ∃ rel ∈ b.releases, (commitCoins H b)[j]? =
      some (some (amountWord rel.net,(releaseCoin H rel).owner,(releaseCoin H rel).salt)) := by
  let pre := cbmat H b ++ (List.range b.txs.length).flatMap (blk H b)
  have past : pre.length ≤ j := by
    by_contra! before
    rw [segSpecs_eq, List.getElem?_append_left before] at flag
    obtain ⟨a,look⟩ : ∃ a, pre[j]? = some a := ⟨pre[j],List.getElem?_eq_getElem before⟩
    change pre[j]?.map (·.op) = some 4 at flag
    rw [look] at flag
    have four : a.op = 4 := Option.some.inj flag
    have mem := List.mem_of_getElem? look
    rcases List.mem_append.mp mem with early | txpart
    · simp only [cbmat,List.mem_append,List.mem_map] at early
      rcases early with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · exact (by decide : (1:Nat) ≠ 4) four
      · exact (by decide : (2:Nat) ≠ 4) four
    · obtain ⟨k,_,atTx⟩ := List.mem_flatMap.mp txpart
      unfold blk at atTx
      split at atTx
      · exact Specie.Machines.ReleaseBody.txSpecs_op_ne_four _ _ _ a atTx four
      · simp at atTx
  have lens : (cbmatC b ++ (List.range b.txs.length).flatMap (blkC b)).length = pre.length := by
    simp [pre,cbmatC_len H b,flatC_len H b]
  rw [segSpecs_eq, List.getElem?_append_right past, List.getElem?_map] at flag
  rw [commitCoins_eq, List.getElem?_append_right (lens ▸ past), lens, List.getElem?_map]
  cases hit : b.releases[j-pre.length]? with
  | none => change Option.map _ (Option.map _ b.releases[j-pre.length]?) = some 4 at flag
            simp [hit] at flag
  | some rel => exact ⟨rel,List.mem_of_getElem? hit,rfl⟩

/-- The three output-floor gates (ogc4, ogc5, ogc6) are satisfied on the constructed trace. -/
theorem floor_sat (F : RecFacts H b T segs h n s wired pub rest)
    (hsh : ∀ tx ∈ b.txs, 1 ≤ tx.inputs.length ∧ 1 ≤ tx.outputs.length)
    (hp : opPreds (otOf (segSpecsOf H b) h) s) (hpl : PlaceRec (segSpecsOf H b) h s)
    (htxA : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx →
      (∀ i ∈ tx.inputs, 0 ≤ i.coin.amount ∧ i.coin.amount ≤ 4294967295) ∧ (∀ o ∈ tx.outputs, 0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ a cid mc, tx.kind = .lock a cid mc → 0 ≤ a ∧ a ≤ 4294967295))
    (hfl : ∀ (k : Nat) (tx : Tx Sig), b.txs[k]? = some tx → (2 ≤ tx.outputs.length ∨ tx.kind.version = 2) → ∀ o ∈ tx.outputs, 21000 ≤ o.coin.amount)
    (relBounds : ∀ a ∈ b.releases, 21000 ≤ a.net ∧ a.net ≤ 4294967295)
    (lockFlag : s.pSLKTX = fun r => decide (txVersionOf (segSpecsOf H b) h b r = some 2)) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      [Specie.Extracted.Floor.ogc4, Specie.Extracted.Floor.ogc5, Specie.Extracted.Floor.ogc6] := by
  have hh := F.hh
  let fr := frOf (witOf s) wired
  let pp := Specie.Machines.LayoutJoint.ppAll segs h n
  let oc := Specie.Machines.ColBuilder.c2967 fr pp pub
  let fl := Specie.Machines.ColBuilder.c2968 fr pp pub
  apply Specie.Block.FloorAlg.floor_alg
  intro r active
  have start_pos (nz : pp r 0 ≠ 0) : ∃ j, r=j*h ∧ j<segs ∧ pp r 0=1 := by
    change Specie.Machines.LayoutJoint.ppAll segs h n r 0 ≠ 0 at nz
    rw [Specie.Machines.EnvOf.pp_0] at nz
    split_ifs at nz with yes
    · obtain ⟨inside,zero⟩ := yes
      refine ⟨r/h,(Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero zero)).symm,
        (Nat.div_lt_iff_lt_mul (by omega)).2 inside,?_⟩
      change Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1
      simp [Specie.Machines.EnvOf.pp_0,inside,zero]
    · contradiction
  have represented (j : Nat) (x : Int) (ow salt) (ge : 21000 ≤ x) (le : x ≤ 4294967295)
      (coin : (commitCoins H b)[j]? = some (some (amountWord x,ow,salt))) :
      (0 ≤ fr (j*h) 0 ∧ fr (j*h) 0 ≤ 65535) ∧ (0 ≤ fr (j*h) 1 ∧ fr (j*h) 1 ≤ 65535) ∧
        21000 ≤ fr (j*h) 0 + 65536*fr (j*h) 1 := by
    obtain ⟨lo,hi⟩ := ino_val F j _ _ _ coin
    obtain ⟨a,b⟩ := amount_limbs x
    dsimp only [fr]
    rw [lo,hi,a,b]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,by omega⟩
  by_cases ordinary : fl r ≠ 0
  · have bit := Specie.Machines.FloorBool.c2968_01 segs h n (segSpecsOf H b) s hp hpl (by omega) wired pub r
      (by show s.dHASNEXT r = 0 ∨ s.dHASNEXT r = 1; rw [hpl.hasnext]; dsimp only; split_ifs <;> simp)
    obtain ⟨j,rfl,hjs,hov,hnb⟩ := window_char F hp hpl r (bit.resolve_left ordinary)
    obtain ⟨a,ha,hop,htxi⟩ := ovS_one _ _ hov
    obtain ⟨i,tx,o,htx,h2,hmem,hcoin⟩ := out_seg_floor hsh j a ha hop htxi (Or.inl (by
      rcases hnb with ⟨hj,hv⟩ | hv
      · exact Or.inl ⟨hj,ovS_one _ _ hv⟩
      · exact Or.inr (ovS_one _ _ hv)))
    exact represented j _ _ _ (hfl i tx htx h2 o hmem) ((htxA i tx htx).2.1 o hmem).2 hcoin
  by_cases lock : oc r * fr r 4378 ≠ 0
  · have ocnz := left_ne_zero_of_mul lock
    have locknz := right_ne_zero_of_mul lock
    change pp r 0 * Specie.Machines.ColBuilder.c2959 fr pp pub r ≠ 0 at ocnz
    obtain ⟨j,rfl,jlt,on⟩ := start_pos (left_ne_zero_of_mul ocnz)
    have ov := c2959_first F j jlt
    have bit := Specie.Machines.FloorBool.c2959_01 segs h n (segSpecsOf H b) s hp hpl (by omega) wired pub (j*h)
    have ov1 := ov.symm.trans (bit.resolve_left (right_ne_zero_of_mul ocnz))
    obtain ⟨a,look,op,idx⟩ := ovS_one _ _ ov1
    change (if s.pSLKTX (j*h) then (1:Int) else 0) ≠ 0 at locknz
    rw [lockFlag] at locknz
    simp [txVersionOf, Nat.mul_div_left j (by omega : 0<h),look,idx,op] at locknz
    obtain ⟨i,tx,o,htx,eligible,hmem,hcoin⟩ := out_seg_floor hsh j a look op idx (Or.inr (by simpa using locknz))
    exact represented j _ _ _ (hfl i tx htx eligible o hmem) ((htxA i tx htx).2.1 o hmem).2 hcoin
  · change fl r + oc r * fr r 4378 + pp r 0 * fr r 4375 ≠ 0 at active
    push_neg at ordinary lock
    have rel : pp r 0 * fr r 4375 ≠ 0 := by omega
    obtain ⟨j,rfl,_,_⟩ := start_pos (left_ne_zero_of_mul rel)
    have flag := right_ne_zero_of_mul rel
    change (if s.pSRELW (j*h) then (1:Int) else 0) ≠ 0 at flag
    rw [hp.2.2.2.2.2.1] at flag
    simp [otOf,Nat.mul_div_left j (by omega : 0<h)] at flag
    obtain ⟨a,mem,coin⟩ := release_coin_at (H := H) (b := b) j (by simpa using flag)
    exact represented j _ _ _ (relBounds a mem).1 (relBounds a mem).2 coin

end Specie.Block.FloorRows
