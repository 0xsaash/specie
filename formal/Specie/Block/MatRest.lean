
import Specie.Machines.ColBuilder
import Specie.Block.DerivRest
import Specie.Machines.DigestMR
import Specie.Machines.EnvOf
import Specie.Machines.MaturationGates
import Specie.Machines.RailLeafSeg

/-!
Maturation gates of the block AIR on the constructed trace, in five sections.
`Gates`: the commit-row-0 amount-tail zeros and the booleanity of the public `has2_mat`.
`Latches`: the maturation latches `PREVMAT` and `MAT2ACC` in closed form, as functions of the
row's segment index and offset, for a block whose matured inserts are consecutive segments.
`MaturedSegments`: with `cb` coinbase segments and `m` matured commitments, the op-2 segments
are exactly `cb .. cb+m-1`. `MaturedLeaf`: on a matured insert's commit row 1 the rail leaf
columns hold the popped commitment, and the `MAT` column is the op-2 indicator.
`WeldGates`: the four maturation weld gates (first and second matured leaf, the zero when
nothing matures, and the last-row `has2_mat` weld).
-/



set_option maxHeartbeats 4000000

namespace Specie.Block.MatRest.Gates

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.DerivRest.Structural Specie.Machines.ColBuilder

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row}

/-- On a row-0 row the preprocessed row-1 and row-2 selectors are off (segment height ≥ 2). -/
theorem pp12_off (hh : 2 ≤ h) (r : Nat) (h0 : Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1) :
    Specie.Machines.LayoutJoint.ppAll segs h n r 1 = 0 ∧ Specie.Machines.LayoutJoint.ppAll segs h n r 2 = 0 := by
  rw [Specie.Machines.EnvOf.pp_0] at h0
  rw [Specie.Machines.EnvOf.pp_1, Specie.Machines.EnvOf.pp_2]
  by_cases hc : r < segs * h ∧ r % h = 0
  · simp [hc.2]
  · simp [hc] at h0

/-- Limbs 2..11 of the commit-row-0 amount word are zero on every segment but a register. -/
theorem sat_amt_tail (hh : 2 ≤ h) (T' : Nat) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      Specie.Machines.MaturationGates.amtTailGates := by
  intro g hg
  rw [Specie.Machines.MaturationGates.amtTailGates_eq] at hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  have hi' := List.mem_range'_1.1 hi
  have hi2 : i < 12 := by omega
  have hi3 : 2 ≤ i := by omega
  refine sat_rows _ _ (fun r _ => ?_)
  simp only [Specie.Machines.MaturationGates.amtTailGate, mc_tr, mp_tr]
  rw [col_unb _ _ _ _ 4376 (by omega) (by decide +kernel)]
  have f6 : (frOf (witOf s) wired) r 4376 = 0 ∨ (frOf (witOf s) wired) r 4376 = 1 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag76]
    show (if s.pSREGW r then (1 : Int) else 0) = 0 ∨ (if s.pSREGW r then (1 : Int) else 0) = 1
    by_cases hb : s.pSREGW r <;> simp [hb]
  by_cases h0 : Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 0
  · rw [h0]; ring
  · have h0' : Specie.Machines.LayoutJoint.ppAll segs h n r 0 = 1 := by
      rw [Specie.Machines.EnvOf.pp_0] at h0 ⊢; split_ifs at h0 ⊢ <;> simp_all
    obtain ⟨p1, p2⟩ := pp12_off hh r h0'
    rcases f6 with e | e
    · rw [e]
      have key : Specie.Machines.ColBuilder.col i (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = 0 := by
        interval_cases i <;>
          simp only [Specie.Machines.ColBuilder.col_2, Specie.Machines.ColBuilder.col_3, Specie.Machines.ColBuilder.col_4, Specie.Machines.ColBuilder.col_5,
            Specie.Machines.ColBuilder.col_6, Specie.Machines.ColBuilder.col_7, Specie.Machines.ColBuilder.col_8, Specie.Machines.ColBuilder.col_9,
            Specie.Machines.ColBuilder.col_10, Specie.Machines.ColBuilder.col_11] <;>
          simp [Specie.Machines.ColBuilder.c2, Specie.Machines.ColBuilder.c3, Specie.Machines.ColBuilder.c4, Specie.Machines.ColBuilder.c5, Specie.Machines.ColBuilder.c6,
            Specie.Machines.ColBuilder.c7, Specie.Machines.ColBuilder.c8, Specie.Machines.ColBuilder.c9, Specie.Machines.ColBuilder.c10, Specie.Machines.ColBuilder.c11, e, p1, p2]
      rw [key]; ring
    · rw [e]; ring

/-- The public `has2_mat` is 0 or 1. -/
theorem sat_has2mat_bool (hbool : pub 157 = 0 ∨ pub 157 = 1) (T' : Nat) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      Specie.Machines.MaturationGates.g_has2mat_bool := by
  refine sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.MaturationAccum.ogc54 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.MaturationAccum.ogc54]
  show pub 157 * (pub 157 - 1) = 0
  rcases hbool with e | e <;> rw [e] <;> ring

end Specie.Block.MatRest.Gates



set_option maxHeartbeats 4000000

namespace Specie.Block.MatRest.Latches

open Specie.Machines.ColBuilder

/-- The row after `r`: same segment one step on, or the next segment's first row. -/
theorem step_qr (h r : Nat) (hh : 0 < h) :
    ((r % h + 1 < h) → (r + 1) / h = r / h ∧ (r + 1) % h = r % h + 1) ∧
    ((r % h + 1 = h) → (r + 1) / h = r / h + 1 ∧ (r + 1) % h = 0) := by
  have hr := Nat.div_add_mod r h
  have hm := Nat.mod_lt r hh
  constructor
  · intro hl
    exact Nat.div_mod_unique hh |>.2 ⟨by rw [Nat.mul_comm] at hr ⊢; omega, by omega⟩
  · intro hl
    exact Nat.div_mod_unique hh |>.2 ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, by omega⟩

theorem lt_seg (h r segs : Nat) (hh : 0 < h) : r < segs * h ↔ r / h < segs := (Nat.div_lt_iff_lt_mul hh).symm

/-- `PREVMAT` in closed form: some matured segment has already ended. -/
theorem prev_closed (segs h n cb m : Nat) (hh : 4 ≤ h) (hcm : cb + m ≤ segs) (fr : Nat → Row) (pub : Row)
    (hM : ∀ r, fr r 2969 = if cb ≤ r / h ∧ r / h < cb + m then 1 else 0) (r : Nat) :
    c4825 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r = if 1 ≤ m ∧ cb + 1 ≤ r / h then 1 else 0 := by
  induction r with
  | zero => simp [c4825]
  | succ r ih =>
    have hs := step_qr h r (by omega)
    have hm := Nat.mod_lt r (show 0 < h by omega)
    have p3 : Specie.Machines.LayoutJoint.ppAll segs h n r 3 = if r / h < segs ∧ r % h = h - 1 then 1 else 0 := by
      rw [Specie.Machines.EnvOf.pp_3]; simp only [lt_seg h r segs (by omega)]
    unfold c4825
    rw [ih, p3, hM r]
    simp only [guardedMul_apply]
    by_cases hl : r % h + 1 < h
    · obtain ⟨e1, -⟩ := hs.1 hl
      rw [e1]
      split_ifs <;> omega
    · have hl' : r % h + 1 = h := by omega
      obtain ⟨e1, -⟩ := hs.2 hl'
      rw [e1]
      by_cases hq : r / h < segs
      · split_ifs <;> omega
      · split_ifs <;> omega

/-- `MAT2ACC`: matured commit rows after an earlier maturation (at most one when m ≤ 2). -/
theorem acc_closed (segs h n cb m : Nat) (hh : 4 ≤ h) (hcm : cb + m ≤ segs) (hm2 : m ≤ 2) (fr : Nat → Row) (pub : Row)
    (hM : ∀ r, fr r 2969 = if cb ≤ r / h ∧ r / h < cb + m then 1 else 0) (r : Nat) :
    c4826 fr (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
      = if m = 2 ∧ (cb + 1 < r / h ∨ (cb + 1 = r / h ∧ 2 ≤ r % h)) then 1 else 0 := by
  induction r with
  | zero => simp [c4826]
  | succ r ih =>
    have hs := step_qr h r (by omega)
    have hm := Nat.mod_lt r (show 0 < h by omega)
    have p1 : Specie.Machines.LayoutJoint.ppAll segs h n r 1 = if r / h < segs ∧ r % h = 1 then 1 else 0 := by
      rw [Specie.Machines.EnvOf.pp_1]; simp only [lt_seg h r segs (by omega)]
    unfold c4826
    rw [ih]
    unfold c2970
    rw [p1, hM r, prev_closed segs h n cb m hh hcm fr pub hM r]
    simp only [guardedMul_apply]
    by_cases hl : r % h + 1 < h
    · obtain ⟨e1, e2⟩ := hs.1 hl
      rw [e1, e2]
      split_ifs <;> omega
    · have hl' : r % h + 1 = h := by omega
      obtain ⟨e1, e2⟩ := hs.2 hl'
      rw [e1, e2]
      split_ifs <;> omega

end Specie.Block.MatRest.Latches



set_option maxHeartbeats 4000000

namespace Specie.Block.MatRest.MaturedSegments

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel

variable {Sig : Type} (H : Prim) (b : Body Sig)

/-- No transaction or release spec is a matured insert. -/
theorem tail_not_two (x : OpSpec)
    (hx : x ∈ (List.range b.txs.length).flatMap (fun k => match b.txs[k]? with | some tx => txSpecs H (k + 1) tx | none => [])
      ++ b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec))) :
    x.op ≠ 2 := by
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨k, hk, hx⟩ | ⟨r, -, rfl⟩
  · rw [List.getElem?_eq_getElem hk] at hx
    simp only [txSpecs, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨i, -, rfl⟩ | ⟨o, -, rfl⟩) | hx
    · simp
    · simp
    · cases hk' : b.txs[k].kind <;> rw [hk'] at hx <;> simp at hx <;> (try rcases hx with rfl) <;> simp
  · simp

theorem tail_get (i : Nat) :
    (((List.range b.txs.length).flatMap (fun k => match b.txs[k]? with | some tx => txSpecs H (k + 1) tx | none => [])
      ++ b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec)))[i]?.map (·.op))
      ≠ some 2 := by
  cases hx : ((List.range b.txs.length).flatMap (fun k => match b.txs[k]? with | some tx => txSpecs H (k + 1) tx | none => [])
      ++ b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec)))[i]? with
  | none => simp
  | some x => simpa using tail_not_two H b x (List.mem_of_getElem? hx)

/-- The segment list as three blocks: coinbase, matured inserts, then the rest. -/
theorem seg_eq : segSpecsOf H b = b.coinbase.map (fun c => (⟨1, 0, 0, Specie.Protocol.commit H c, Specie.Protocol.commit H c, 0⟩ : OpSpec))
    ++ (b.matured.map (fun m => (⟨2, 0, m.2, m.1, m.1, 0⟩ : OpSpec))
    ++ ((List.range b.txs.length).flatMap (fun k => match b.txs[k]? with | some tx => txSpecs H (k + 1) tx | none => [])
      ++ b.releases.map (fun r => (⟨4, b.txs.length, r.slot, H.P (commit H (releaseCoin H r)) r.nf, commit H (releaseCoin H r), r.gross.toNat⟩ : OpSpec)))) := by
  unfold segSpecsOf opSpecs
  simp only [List.append_assoc]
  rfl

/-- The op-2 segments are the `m` segments after the coinbase ones. -/
theorem mat_op (q : Nat) :
    ((segSpecsOf H b)[q]?.map (·.op) = some 2) ↔ (b.coinbase.length ≤ q ∧ q < b.coinbase.length + b.matured.length) := by
  rw [seg_eq]
  by_cases h1 : q < b.coinbase.length
  · rw [List.getElem?_append_left (by simpa using h1)]
    simp [List.getElem?_map, h1]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map]
    by_cases h2 : q - b.coinbase.length < b.matured.length
    · rw [List.getElem?_append_left (by simpa using h2)]
      simp [List.getElem?_map, h2]; omega
    · rw [List.getElem?_append_right (by simp; omega)]
      constructor
      · intro hq; exact absurd hq (tail_get H b _)
      · intro hq; omega

/-- The matured segment `cb + k` is the insert of the `k`th matured commitment. -/
theorem mat_spec (k : Nat) (hk : k < b.matured.length) :
    (segSpecsOf H b)[b.coinbase.length + k]? = some ⟨2, 0, b.matured[k].2, b.matured[k].1, b.matured[k].1, 0⟩ := by
  rw [seg_eq, List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hk)]
  simp [List.getElem?_map, hk]

end Specie.Block.MatRest.MaturedSegments



set_option maxHeartbeats 4000000

namespace Specie.Block.MatRest.MaturedLeaf

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain
open Specie.Machines.ColBuilder (col)
open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.ConstructProbe Specie.Machines.DigestSpend Specie.Machines.OpDigest Specie.Machines.DigestTail Specie.Machines.DigestMR

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

open Specie.Gen.PubOfBlock in
/-- Columns 263.. on a matured insert's commit row 1 hold the popped commitment. -/
theorem col263_matured (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs)
    (hn : b.coinbase.length ≤ j) (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op = 2)
    (i : Nat) (hi : i < 12) :
    frOf (witOf s) wired (j * h + 1) (263 + i) = lb a.right i := by
  have hcm : (commitCoins H b)[j]? = some none := by
    obtain ⟨oc, hc, hcr⟩ := Specie.Machines.CoinCorr.corr_at H b j a ha
    cases oc with
    | none => exact hc
    | some t3 => obtain ⟨aw, ow, sl⟩ := t3; simp only [Specie.Machines.CoinCorr.CR] at hcr; omega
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
  rw [hr, F.hHP, F.hHP]
  exact hC i hi

/-- The `MAT` column is the op-2 indicator of the row's segment. -/
theorem mat_col (F : RecFacts H b T segs h n s wired pub rest) (r : Nat) :
    frOf (witOf s) wired r 2969 = if b.coinbase.length ≤ r / h ∧ r / h < b.coinbase.length + b.matured.length then 1 else 0 := by
  obtain ⟨-, -, hM, -⟩ := F.hp
  rw [Specie.Machines.WitnessOf.at_2969]
  show (if s.pMAT r then (1 : Int) else 0) = _
  rw [hM]
  have := Specie.Block.MatRest.MaturedSegments.mat_op H b (r / h)
  by_cases hq : b.coinbase.length ≤ r / h ∧ r / h < b.coinbase.length + b.matured.length
  · have h2 := this.2 hq
    simp [otOf, h2, hq]
  · have h2 : ¬ ((segSpecsOf H b)[r / h]?.map (·.op) = some 2) := fun hh => hq (this.1 hh)
    simp [otOf, h2, hq]

end Specie.Block.MatRest.MaturedLeaf



set_option maxHeartbeats 4000000

namespace Specie.Block.MatRest.WeldGates

open Specie.Protocol.ExecLink Specie.Protocol Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf Specie.Block.DerivRest.Structural Specie.Machines.DigestSpend
open Specie.Gen.PubOfBlock (lb)

variable {Sig : Type} {H : Prim} {b : Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem cm_le (hL : (segSpecsOf H b).length ≤ segs) : b.coinbase.length + b.matured.length ≤ segs := by
  rw [Specie.Block.MatRest.MaturedSegments.seg_eq] at hL
  simp only [List.length_append, List.length_map] at hL
  omega

/-- The public matured commitments, as the public-values builder states them. -/
structure MatPub (b : Body Sig) (pub : Specie.Machines.ColBuilder.Row) : Prop where
  p0 : ∀ i, i < 12 → pub (106 + i) = lb (match b.matured with | m :: _ => m.1 | [] => Specie.Machines.LockAuth.ZERO) i
  p1 : ∀ i, i < 12 → pub (145 + i) = lb (match b.matured with | _ :: m :: _ => m.1 | _ => Specie.Machines.LockAuth.ZERO) i
  p2 : pub 157 = if 2 ≤ b.matured.length then 1 else 0

theorem col263_unb (fr pp : Nat → Specie.Machines.ColBuilder.Row) (r i : Nat) (hi : i < 12) :
    Specie.Machines.ColBuilder.col (263 + i) fr pp pub r = fr r (263 + i) :=
  col_unb _ _ _ _ _ (by omega) (by interval_cases i <;> decide +kernel)

/-- The rail leaf of the first matured insert is `mcb0`. -/
theorem sat_first (F : RecFacts H b T segs h n s wired pub rest) (hP : MatPub b pub) (T' : Nat) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      Specie.Machines.MaturationGates.firstGates := by
  have hcm := cm_le F.hL
  have hh := F.hh
  intro g hg
  rw [Specie.Machines.MaturationGates.firstGates_eq] at hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  have hi12 := List.mem_range.1 hi
  refine sat_rows _ _ (fun r _ => ?_)
  simp only [Specie.Machines.MaturationGates.firstGate, mc_tr, mp_tr]
  show (Specie.Machines.ColBuilder.col 2970 _ _ _ r * (1 - Specie.Machines.ColBuilder.col 4825 _ _ _ r))
    * (Specie.Machines.ColBuilder.col (263 + i) _ _ _ r - pub (106 + i)) = 0
  rw [Specie.Machines.ColBuilder.col_2970, Specie.Machines.ColBuilder.col_4825, col263_unb _ _ _ _ hi12]
  unfold Specie.Machines.ColBuilder.c2970
  rw [Specie.Block.MatRest.Latches.prev_closed segs h n _ _ (by omega) hcm _ _ (Specie.Block.MatRest.MaturedLeaf.mat_col F), Specie.Block.MatRest.MaturedLeaf.mat_col F r, Specie.Machines.EnvOf.pp_1]
  by_cases A : r < segs * h ∧ r % h = 1
  · by_cases B : b.coinbase.length ≤ r / h ∧ r / h < b.coinbase.length + b.matured.length
    · by_cases C : 1 ≤ b.matured.length ∧ b.coinbase.length + 1 ≤ r / h
      · rw [if_pos A, if_pos B, if_pos C]; ring
      · rw [if_pos A, if_pos B, if_neg C]
        have hq : r / h = b.coinbase.length := by omega
        have hr : r = b.coinbase.length * h + 1 := by
          have := Nat.div_add_mod r h; rw [hq, A.2, Nat.mul_comm] at this; omega
        obtain ⟨x, rs, hmat⟩ : ∃ x rs, b.matured = x :: rs := List.exists_cons_of_length_pos (by omega)
        have hsp := Specie.Block.MatRest.MaturedSegments.mat_spec H b 0 (by omega)
        have hc := Specie.Block.MatRest.MaturedLeaf.col263_matured F b.coinbase.length (by omega) le_rfl _ (by simpa using hsp) rfl i hi12
        rw [hr, hc, hP.p0 i hi12]
        simp [hmat]
    · rw [if_pos A, if_neg B]; ring
  · rw [if_neg A]; ring

/-- The rail leaf of the second matured insert is `mcb1`. -/
theorem sat_second (F : RecFacts H b T segs h n s wired pub rest) (hP : MatPub b pub) (hm2 : b.matured.length ≤ 2) (T' : Nat) :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      Specie.Machines.MaturationGates.secondGates := by
  have hcm := cm_le F.hL
  have hh := F.hh
  intro g hg
  rw [Specie.Machines.MaturationGates.secondGates_eq] at hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  have hi12 := List.mem_range.1 hi
  refine sat_rows _ _ (fun r _ => ?_)
  simp only [Specie.Machines.MaturationGates.secondGate, mc_tr, mp_tr]
  show (Specie.Machines.ColBuilder.col 2970 _ _ _ r * Specie.Machines.ColBuilder.col 4825 _ _ _ r)
    * (Specie.Machines.ColBuilder.col (263 + i) _ _ _ r - pub (145 + i)) = 0
  rw [Specie.Machines.ColBuilder.col_2970, Specie.Machines.ColBuilder.col_4825, col263_unb _ _ _ _ hi12]
  unfold Specie.Machines.ColBuilder.c2970
  rw [Specie.Block.MatRest.Latches.prev_closed segs h n _ _ (by omega) hcm _ _ (Specie.Block.MatRest.MaturedLeaf.mat_col F), Specie.Block.MatRest.MaturedLeaf.mat_col F r, Specie.Machines.EnvOf.pp_1]
  by_cases A : r < segs * h ∧ r % h = 1
  · by_cases B : b.coinbase.length ≤ r / h ∧ r / h < b.coinbase.length + b.matured.length
    · by_cases C : 1 ≤ b.matured.length ∧ b.coinbase.length + 1 ≤ r / h
      · rw [if_pos A, if_pos B, if_pos C]
        have hq : r / h = b.coinbase.length + 1 := by omega
        have hr : r = (b.coinbase.length + 1) * h + 1 := by
          have := Nat.div_add_mod r h; rw [hq, A.2, Nat.mul_comm] at this; omega
        obtain ⟨x, y, hmat⟩ : ∃ x y, b.matured = [x, y] := List.length_eq_two.1 (by omega)
        have hsp := Specie.Block.MatRest.MaturedSegments.mat_spec H b 1 (by omega)
        have hc := Specie.Block.MatRest.MaturedLeaf.col263_matured F (b.coinbase.length + 1) (by omega) (by omega) _ (by simpa using hsp) rfl i hi12
        rw [hr, hc, hP.p1 i hi12]
        simp [hmat]
      · rw [if_pos A, if_pos B, if_neg C]; ring
    · rw [if_pos A, if_neg B]; ring
  · rw [if_neg A]; ring

/-- The last row is past every segment. -/
theorem last_facts (F : RecFacts H b T segs h n s wired pub rest) (T' r : Nat) (hT : segs * h < T') (hl : r + 1 = T') :
    segs ≤ r / h := by
  have hh := F.hh
  exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)

/-- With no maturation, `mcb0` is zero. -/
theorem sat_none (F : RecFacts H b T segs h n s wired pub rest) (hP : MatPub b pub) (T' : Nat) (hT : segs * h < T') :
    Specie.Lift.SatAllModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      Specie.Machines.MaturationGates.noneGates := by
  have hcm := cm_le F.hL
  have hh := F.hh
  intro g hg
  rw [Specie.Machines.MaturationGates.noneGates_eq] at hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  have hi12 := List.mem_range.1 hi
  refine sat_rows _ _ (fun r _ => ?_)
  simp only [Specie.Machines.MaturationGates.noneGate, mc_tr, mp_tr]
  show Specie.Trace.last T' r * ((1 - (Specie.Machines.ColBuilder.col 4825 _ _ _ r + Specie.Machines.ColBuilder.col 2969 _ _ _ r
    - Specie.Machines.ColBuilder.col 4825 _ _ _ r * Specie.Machines.ColBuilder.col 2969 _ _ _ r)) * pub (106 + i)) = 0
  unfold Specie.Trace.last
  by_cases hl : r + 1 = T'
  · rw [if_pos hl]
    have hq := last_facts F T' r hT hl
    rw [Specie.Machines.ColBuilder.col_4825, col_unb _ _ _ _ 2969 (by omega) (by decide +kernel),
      Specie.Block.MatRest.Latches.prev_closed segs h n _ _ (by omega) hcm _ _ (Specie.Block.MatRest.MaturedLeaf.mat_col F), Specie.Block.MatRest.MaturedLeaf.mat_col F r, hP.p0 i hi12]
    have hMat0 : ¬ (b.coinbase.length ≤ r / h ∧ r / h < b.coinbase.length + b.matured.length) := by omega
    rw [if_neg hMat0]
    by_cases hm0 : b.matured.length = 0
    · have : b.matured = [] := List.eq_nil_of_length_eq_zero hm0
      rw [this]
      simp [Specie.Machines.RailLeafSeg.lb_zero]
    · rw [if_pos (show 1 ≤ b.matured.length ∧ b.coinbase.length + 1 ≤ r / h by omega)]; ring
  · rw [if_neg hl]; ring

/-- The public `has2_mat` is the accumulated count of second maturations. -/
theorem sat_has2mat_last (F : RecFacts H b T segs h n s wired pub rest) (hP : MatPub b pub) (hm2 : b.matured.length ≤ 2)
    (T' : Nat) (hT : segs * h < T') :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T' (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub)
      Specie.Machines.MaturationGates.g_has2mat_last := by
  have hcm := cm_le F.hL
  have hh := F.hh
  refine sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.MaturationAccum.ogc50 _ _ _ _ _ _ _ _ = 0
  simp only [Specie.Extracted.MaturationAccum.ogc50, mc_tr, mp_tr]
  show Specie.Trace.last T' r * (pub 157 - Specie.Machines.ColBuilder.col 4826 _ _ _ r - Specie.Machines.ColBuilder.col 2970 _ _ _ r * Specie.Machines.ColBuilder.col 4825 _ _ _ r) = 0
  unfold Specie.Trace.last
  by_cases hl : r + 1 = T'
  · rw [if_pos hl]
    have hq := last_facts F T' r hT hl
    rw [Specie.Machines.ColBuilder.col_4826, Specie.Machines.ColBuilder.col_2970, Specie.Machines.ColBuilder.col_4825]
    unfold Specie.Machines.ColBuilder.c2970
    rw [Specie.Block.MatRest.Latches.acc_closed segs h n _ _ (by omega) hcm hm2 _ _ (Specie.Block.MatRest.MaturedLeaf.mat_col F),
      Specie.Block.MatRest.MaturedLeaf.mat_col F r, hP.p2]
    have hr : r % h < h := Nat.mod_lt _ (by omega)
    rw [if_neg (show ¬ (b.coinbase.length ≤ r / h ∧ r / h < b.coinbase.length + b.matured.length) by omega)]
    by_cases hm : b.matured.length = 2
    · rw [if_pos (show 2 ≤ b.matured.length by omega), if_pos (show b.matured.length = 2 ∧ _ from ⟨hm, Or.inl (by omega)⟩)]; ring
    · rw [if_neg (show ¬ 2 ≤ b.matured.length by omega), if_neg (by omega)]; ring
  · rw [if_neg hl]; ring

end Specie.Block.MatRest.WeldGates

