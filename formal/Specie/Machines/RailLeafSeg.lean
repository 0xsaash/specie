import Specie.Machines.DigestMR
import Specie.Machines.RailLeaf

/-!
The commit-row output of a segment is its spec's leaf, and so are the latches loaded from it.

For state ops, the perm output on row 1 of a segment equals the leaf of the segment's spec.
The old and new leaf latches loaded from that output therefore hold the delete's leaf and the
insert-like op's leaf respectively, and are empty otherwise.
-/

set_option maxHeartbeats 4000000

namespace Specie.Machines.RailLeafSeg

open Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain
open Specie.Machines.ColBuilder (col)
open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.ConstructProbe Specie.Machines.DigestSpend Specie.Machines.DigestMR Specie.Machines.DigestTail

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

/-- Every spec is one of the six op kinds, and delete/output/matured insert write `right` as leaf. -/
theorem spec_facts (a : Specie.Protocol.ExecLink.OpSpec) (ha : a ∈ segSpecsOf H b) : a.op ≤ 5 ∧ (a.op ≤ 2 → a.leaf = a.right) := by
  unfold segSpecsOf Specie.Protocol.ExecLink.opSpecs at ha
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at ha
  rcases ha with ⟨c, -, rfl⟩ | ((⟨m, -, rfl⟩ | ⟨k, -, hk⟩) | ⟨r, -, rfl⟩)
  · exact ⟨by simp, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => rfl⟩
  · cases hkk : b.txs[k]? with
    | none => simp [hkk] at hk
    | some tx =>
      obtain ⟨kind, ins, outs, fm, ex⟩ := tx
      simp only [hkk, Specie.Protocol.ExecLink.txSpecs, List.mem_append, List.mem_map] at hk
      rcases hk with (⟨i, -, rfl⟩ | ⟨o, -, rfl⟩) | hk
      · exact ⟨by simp, fun _ => rfl⟩
      · exact ⟨by simp, fun _ => rfl⟩
      · cases kind with
        | spend => simp at hk
        | lock a' x mc => simp at hk; subst hk; exact ⟨by simp, fun h => by simp at h⟩
        | register cid x => simp at hk; subst hk; exact ⟨by simp, fun h => by simp at h⟩
  · exact ⟨by simp, fun h => by simp at h⟩

open Specie.Gen.PubOfBlock in
/-- Row 1's perm output is the spec's leaf for a delete, output, matured insert or release. -/
theorem row1_out_leaf (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs)
    (hn : b.coinbase.length ≤ j) (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a)
    (hop : a.op = 0 ∨ a.op = 1 ∨ a.op = 2 ∨ a.op = 4) (i : Nat) (hi : i < 12) :
    frOf (witOf s) wired (j * h + 1) (263 + i) = lb a.leaf i := by
  have hh := F.hh
  have hj0 : 1 ≤ j := by have := F.h1; omega
  obtain ⟨oc, hc, hcr⟩ := Specie.Machines.CoinCorr.corr_at H b j a ha
  obtain ⟨-, hlr⟩ := spec_facts (H := H) (b := b) a (List.mem_of_getElem? ha)
  cases oc with
  | none =>
    simp only [Specie.Machines.CoinCorr.CR] at hcr
    have h2 : a.op = 2 := hcr
    obtain ⟨aw, ow, sl, ⟨amt, hamt⟩, hr, hr0, hr1⟩ := F.hmat j a ha h2
    obtain ⟨l0, g0, -⟩ := tail_flags F j 0 (by omega) a ha
    obtain ⟨l1, g1, r1⟩ := tail_flags F j 1 (by omega) a ha
    have hd0 : j * h / h = j := Nat.mul_div_cancel j (by omega)
    have hm0 : j * h % h = 0 := Nat.mul_mod_left j h
    have hm1 : (j * h + 1) % h = 1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    have hd1 : (j * h + 1) / h = j := Specie.Machines.SlotBits.seg_div h j 1 (by omega)
    have he0 : ∀ l, inoOf H b h rest (j * h) l = if l < 12 then wlimb aw l else if l < 24 then wlimb ow (l - 12) else rest (j * h) l := by
      intro l
      have : inoOf H b h rest (j * h) l = rest (j * h) l := by simp [inoOf, hd0, hm0, hc]
      rw [this]
      by_cases h1 : l < 12
      · simp [h1, hr0 l (by omega)]
      · by_cases h2 : l < 24
        · simp [h1, h2, hr0 l h2]
        · simp [h1, h2]
    have he1 : ∀ l, inoOf H b h rest (j * h + 1) l = if l < 12 then wlimb (H.P aw ow) l else if l < 24 then wlimb sl (l - 12) else rest (j * h + 1) l := by
      intro l
      have : inoOf H b h rest (j * h + 1) l = rest (j * h + 1) l := by simp [inoOf, hd1, hm1, hc]
      rw [this]
      by_cases h1 : l < 12
      · simp [h1, hr1 l (by omega)]
      · by_cases h2 : l < 24
        · simp [h1, h2, hr1 l h2]
        · simp [h1, h2]
    have hC := Specie.Machines.CommitAtWitness.commit_at_witness_core H b segs h n j (witOf s) wired rest pub F.hHP F.hW (by omega) hj0 hjs F.hI
      aw ow sl he0 he1 (by subst hamt; exact amountWord_hz amt) (by simpa [h2] using l0) (by simpa [h2] using g0) (by rw [l1]; simp [h2])
      (by rw [g1]; simp [h2]) (scb2_zero F j hn) i hi
    rw [hC, hlr (by omega), hr, F.hHP, F.hHP]
  | some t3 =>
    obtain ⟨aw, ow, sl⟩ := t3
    simp only [Specie.Machines.CoinCorr.CR] at hcr
    rcases hcr with ⟨h01, ⟨amt, hamt⟩, hr⟩ | ⟨h3, -⟩ | ⟨h5, -⟩ | ⟨h4, ⟨amt, hamt⟩, hleaf⟩
    · have := right_spend F j hj0 hjs hn a ha h01 aw ow sl hc (by subst hamt; exact amountWord_hz amt) i hi
      rw [this, hlr (by omega), hr, F.hHP, F.hHP]
    · omega
    · omega
    · obtain ⟨l0, g0, -⟩ := tail_flags F j 0 (by omega) a ha
      obtain ⟨l1, g1, r1⟩ := tail_flags F j 1 (by omega) a ha
      have := Specie.Machines.CommitAtWitness.commit_at_witness H b segs h n j (witOf s) wired rest pub F.hHP F.hW (by omega) hj0 hjs F.hI
        aw ow sl hc (by subst hamt; exact amountWord_hz amt) (by simpa [h4] using l0) (by simpa [h4] using g0) (by rw [l1]; simp [h4])
        (by rw [g1]; simp [h4]) (scb2_zero F j hn) i hi
      rw [this, hleaf, F.hHP, F.hHP]

open Specie.Gen.PubOfBlock in
theorem lb_zero (l : Nat) : lb Specie.Machines.LockAuth.ZERO l = 0 := by
  by_cases hl : l < 12 <;> simp [lb, Specie.Machines.LockAuth.ZERO, hl]

open Specie.Gen.PubOfBlock in
/-- The old and new leaf latches at the first fold row hold the spec's leaves or empty. -/
theorem latches_row1 (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs)
    (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a)
    (hout : (a.op = 0 ∨ a.op = 1 ∨ a.op = 2 ∨ a.op = 4) → b.coinbase.length ≤ j →
      ∀ i, i < 12 → frOf (witOf s) wired (j * h + 1) (263 + i) = lb a.leaf i) :
    (∀ l, l < 12 → col (48 + l) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2)
        = lb (if a.op = 0 then a.leaf else Specie.Machines.LockAuth.ZERO) l)
    ∧ (∀ l, l < 12 → col (60 + l) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 2)
        = lb (if (a.op = 1 ∧ b.coinbase.length ≤ j) ∨ a.op = 2 ∨ a.op = 4 then a.leaf else Specie.Machines.LockAuth.ZERO) l) := by
  have hh := F.hh
  have h2 := F.h2
  have h1 := F.h1
  obtain ⟨hop5, -⟩ := spec_facts (H := H) (b := b) a (List.mem_of_getElem? ha)
  obtain ⟨p0, p1, p2, p3⟩ := Specie.Machines.RailLeaf.row1_pp segs h n j (by omega) hjs
  have hot := ot_seg (H := H) (b := b) (h := h) j 1 (by omega) a ha
  have hd1 : (j * h + 1) / h = j := Specie.Machines.SlotBits.seg_div h j 1 (by omega)
  obtain ⟨hD, hI, hM, -, -, -, hA⟩ := F.hp
  have fDEL : frOf (witOf s) wired (j * h + 1) 2954 = if a.op = 0 then 1 else 0 := by
    rw [Specie.Machines.WitnessOf.at_2954]; show (if s.pDEL (j * h + 1) then (1 : Int) else 0) = _; rw [hD]; simp [hot]
  have fINS : frOf (witOf s) wired (j * h + 1) 2955 = if a.op = 1 ∨ a.op = 4 then 1 else 0 := by
    rw [Specie.Machines.WitnessOf.at_2955]; show (if s.pINS (j * h + 1) then (1 : Int) else 0) = _; rw [hI]; simp [hot]
  have fMAT : frOf (witOf s) wired (j * h + 1) 2969 = if a.op = 2 then 1 else 0 := by
    rw [Specie.Machines.WitnessOf.at_2969]; show (if s.pMAT (j * h + 1) then (1 : Int) else 0) = _; rw [hM]; simp [hot]
  have fACT : frOf (witOf s) wired (j * h + 1) 2953 = 1 := by
    rw [Specie.Machines.WitnessOf.at_2953]; show (if s.pISACT (j * h + 1) then (1 : Int) else 0) = _; rw [hA]; simp [hot]; omega
  have fSCB : frOf (witOf s) wired (j * h + 1) 4608 = if j = 1 ∧ 2 ≤ b.coinbase.length then 1 else 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag08]; show (if s.pSCB2 (j * h + 1) then (1 : Int) else 0) = _; rw [F.hscb]; simp [hd1]
  have f32 : Specie.Machines.LayoutJoint.ppAll segs h n (j * h + 1) 32 = if j = 0 then 1 else 0 := by
    rw [Specie.Machines.EnvOf.pp_32]
    have hlt : j * h + 1 < segs * h := by
      have : (j + 1) * h ≤ segs * h := Nat.mul_le_mul_right h hjs
      rw [Nat.add_mul] at this; omega
    by_cases hj : j = 0
    · subst hj; have h1' : 1 < segs * h := by simpa using hlt
      simp [h1']
    · have : j * h + 1 ≠ 1 := by
        intro e; have : j * h = 0 := by omega
        rcases Nat.mul_eq_zero.mp this with e | e <;> omega
      simp [this, hj] <;> omega
  have cbop : j < b.coinbase.length → a.op = 1 := by
    intro hj
    have hlen : j < (b.coinbase.map (fun c => (⟨1, 0, 0, Specie.Protocol.commit H c, Specie.Protocol.commit H c, 0⟩ : Specie.Protocol.ExecLink.OpSpec))).length := by simpa using hj
    unfold segSpecsOf at ha
    rw [List.getElem?_append_left hlen] at ha
    simp [List.getElem?_map, List.getElem?_eq_getElem hj] at ha
    rw [← ha]
  have hcoef : (if a.op = 1 ∨ a.op = 4 then (1 : Int) else 0) - (if j = 0 then 1 else 0) - (if j = 1 ∧ 2 ≤ b.coinbase.length then 1 else 0)
      + (if a.op = 2 then 1 else 0) = if (a.op = 1 ∧ b.coinbase.length ≤ j) ∨ a.op = 2 ∨ a.op = 4 then 1 else 0 := by
    by_cases hc : b.coinbase.length ≤ j
    · have e1 : ¬ (j = 0) := by omega
      have e2 : ¬ (j = 1 ∧ 2 ≤ b.coinbase.length) := by omega
      simp only [e1, e2, if_false]
      by_cases o1 : a.op = 1 <;> by_cases o2 : a.op = 2 <;> by_cases o4 : a.op = 4 <;> simp [o1, o2, o4, hc] <;> omega
    · have o1 := cbop (by omega)
      by_cases j0 : j = 0
      · subst j0; simp [o1, hc]
      · have j1 : j = 1 := by omega
        have : 2 ≤ b.coinbase.length := by omega
        subst j1; simp [o1, this, hc]
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [Specie.Machines.RailLeaf.base_old _ _ pub _ l hl p0 p1 p2 p3, fDEL, fACT]
    by_cases h0 : a.op = 0
    · have hc : b.coinbase.length ≤ j := by
        by_contra hc; have := cbop (by omega); omega
      rw [hout (Or.inl h0) hc l hl]; simp [h0]
    · simp [h0, lb_zero]
  · rw [Specie.Machines.RailLeaf.base_new _ _ pub _ l hl p0 p1 p2 p3, f32, fINS, fMAT, fSCB, fACT, hcoef]
    by_cases hq : (a.op = 1 ∧ b.coinbase.length ≤ j) ∨ a.op = 2 ∨ a.op = 4
    · have hc : b.coinbase.length ≤ j := by
        rcases hq with ⟨-, hc⟩ | h2 | h4
        · exact hc
        · by_contra hc; have := cbop (by omega); omega
        · by_contra hc; have := cbop (by omega); omega
      rw [hout (by omega) hc l hl]; simp [hq]
    · simp [hq, lb_zero]

end Specie.Machines.RailLeafSeg
