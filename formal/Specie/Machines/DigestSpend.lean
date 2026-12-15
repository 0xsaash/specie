import Specie.Machines.ReleaseLimbWitness
import Specie.Machines.DigestAssemble
import Specie.Machines.CommitAtWitness
import Specie.Machines.CoinCorr
import Specie.Machines.TxiChain
import Specie.Machines.SlotBits
import Specie.Machines.HbOf
import Specie.Machines.RecFactsOf

/-!
The leaf of a spend segment (an input or an output).
`P (opWord) (RIGHTB)` on its row 1 is `specLeaf` of its spec.
`RecFacts` collects the facts about the witness record this needs; each is a property of the
record `selDataOfBlock` builds (or of `segSpecsOf` for a valid block), gathered so the terminal
theorem's premise list stays one structure. The rest is arithmetic over the pieces proved in
`DigestRows` (op type, slot lanes, RIGHTB), `TxiChain` (the tx index) and `CommitAtWitness`
(the commitment chain).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Specie.Machines.DigestSpend

open Specie.Machines.WitnessInput Specie.Gen.WitnessBool Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Machines.ConstructProbe
open Specie.Machines.OpDigest Specie.Poseidon2 Specie.Machines.PermWired Specie.Machines.PermWiring Specie.Machines.CommitChain

/-- Facts about the witness record needed to identify each segment's leaf. -/
structure RecFacts {Sig : Type} (H : Specie.Protocol.Prim) (b : Specie.Protocol.Body Sig) (T segs h n : Nat)
    (s : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) (pub : Specie.Machines.ColBuilder.Row) (rest : Nat → Nat → Int) : Prop where
  hp : opPreds (otOf (segSpecsOf H b) h) s
  hh : 19 ≤ h
  h1 : 1 ≤ b.coinbase.length
  h2 : b.coinbase.length ≤ 2
  hL : (segSpecsOf H b).length ≤ segs
  hscb : s.pSCB2 = fun r => decide (r / h = 1 ∧ 2 ≤ b.coinbase.length)
  hbit : ∀ r, hasBlockSlot (segSpecsOf H b) h r = true → s.pBIT r = slotBit (segSpecsOf H b) h r
  hloW : s.dIDXLO_W = placeLoW s h
  hhiW : s.dIDXHI_W = placeHiW s h
  hI : ∀ r l, r % h < 2 → (witOf s).INO r l = inoOf H b h rest r l
  hHP : ∀ x y, H.P x y = PZ x y
  hW : ∀ r, wired 72 r = wired_72 (fun r' c => Specie.Machines.ColBuilder.col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r')
    (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
  hv : ∀ tx ∈ b.txs, Specie.Machines.SegGrammar.TxShape tx
  hW2443 : ∀ r, wired 2443 r = wired_2443 (fun r' c => Specie.Machines.ColBuilder.col c (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub r')
    (Specie.Machines.LayoutJoint.ppAll segs h n) pub r
  hnf : ∀ (j : Nat) (nf : Specie.Machines.LockAuth.Word), (segNF H b)[j]? = some (some nf) → ∀ i, i < h → ∀ l, s.dNF (j * h + i) l = wlimb nf l
  hmat : ∀ (j : Nat) (a : Specie.Protocol.ExecLink.OpSpec), (segSpecsOf H b)[j]? = some a → a.op = 2 →
    ∃ aw ow sl : Specie.Machines.LockAuth.Word, (∃ amt, aw = Specie.Protocol.amountWord amt) ∧ a.right = H.P (H.P aw ow) sl
      ∧ (∀ l, l < 24 → rest (j * h) l = if l < 12 then wlimb aw l else wlimb ow (l - 12))
      ∧ (∀ l, l < 24 → rest (j * h + 1) l = if l < 12 then wlimb (H.P aw ow) l else wlimb sl (l - 12))
  hB : Specie.Machines.DecodeRefinement.BodyRanges b
  hh32 : h = 32
  gross_bits : s.pRELG_BITS = releaseGrossBits (segSpecsOf H b) h

theorem main_col (T : Nat) (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r c : Nat) :
    (traceOfFree T fr pp pub).main r c = Specie.Machines.ColBuilder.col c fr pp pub r := rfl

variable {Sig : Type} {H : Specie.Protocol.Prim} {b : Specie.Protocol.Body Sig} {T segs h n : Nat} {s : SelData}
  {wired : Nat → Nat → Specie.Poseidon2.St} {pub : Specie.Machines.ColBuilder.Row} {rest : Nat → Nat → Int}

theorem ot_seg (j i : Nat) (hi : i < h) (a : Specie.Protocol.ExecLink.OpSpec)
    (ha : (segSpecsOf H b)[j]? = some a) : otOf (segSpecsOf H b) h (j * h + i) = some a.op := by
  simp [otOf, Specie.Machines.SlotBits.seg_div h j i hi, ha]

/-- The record's lock, register and release flags are zero on a spend segment's rows. -/
theorem flags_spend (F : RecFacts H b T segs h n s wired pub rest) (j i : Nat) (hi : i < h) (a : Specie.Protocol.ExecLink.OpSpec)
    (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op ≤ 1) :
    (witOf s).SLOCKW (j * h + i) = 0 ∧ (witOf s).SREGW (j * h + i) = 0 ∧ (witOf s).SRELW (j * h + i) = 0 := by
  obtain ⟨-, -, -, hL, hG, hR, -⟩ := F.hp
  have ot := ot_seg (H := H) (b := b) (h := h) j i hi a ha
  refine ⟨?_, ?_, ?_⟩
  · show (if s.pSLOCKW (j * h + i) then (1 : Int) else 0) = 0
    rw [hL]; simp [ot]; omega
  · show (if s.pSREGW (j * h + i) then (1 : Int) else 0) = 0
    rw [hG]; simp [ot]; omega
  · show (if s.pSRELW (j * h + i) then (1 : Int) else 0) = 0
    rw [hR]; simp [ot]; omega

theorem scb2_zero (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hn : b.coinbase.length ≤ j) :
    (witOf s).SCB2 (j * h + 1) = 0 := by
  have hh := F.hh
  have hd := Specie.Machines.SlotBits.seg_div h j 1 (by omega)
  show (if s.pSCB2 (j * h + 1) then (1 : Int) else 0) = 0
  rw [F.hscb]
  have : ¬ (j = 1 ∧ 2 ≤ b.coinbase.length) := by omega
  simp [hd, this]

open Specie.Gen.PubOfBlock in
/-- RIGHTB of a spend segment is its commitment: the perm-72 output on row 1. -/
theorem right_spend (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hj0 : 1 ≤ j) (hjs : j < segs)
    (hn : b.coinbase.length ≤ j) (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op ≤ 1)
    (aw ow sl : Specie.Machines.LockAuth.Word) (hc : (commitCoins H b)[j]? = some (some (aw, ow, sl)))
    (hz : ∀ i, 2 ≤ i → i < 12 → lb aw i = 0) (i : Nat) (hi : i < 12) :
    frOf (witOf s) wired (j * h + 1) (263 + i) = lb (PZ (PZ aw ow) sl) i := by
  have hh := F.hh
  obtain ⟨l0, r0, -⟩ := flags_spend F j 0 (by omega) a ha hop
  obtain ⟨l1, r1, -⟩ := flags_spend F j 1 (by omega) a ha hop
  exact Specie.Machines.CommitAtWitness.commit_at_witness H b segs h n j (witOf s) wired rest pub F.hHP F.hW (by omega) hj0 hjs F.hI
    aw ow sl hc hz (by simpa using l0) (by simpa using r0) l1 r1 (scb2_zero F j hn) i hi

open Specie.Gen.PubOfBlock in
/-- The leaf's right word of a spend segment is its spec's `right`. -/
theorem word_right_spend (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hj0 : 1 ≤ j) (hjs : j < segs)
    (hn : b.coinbase.length ≤ j) (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op ≤ 1)
    (aw ow sl : Specie.Machines.LockAuth.Word) (hc : (commitCoins H b)[j]? = some (some (aw, ow, sl)))
    (hz : ∀ i, 2 ≤ i → i < 12 → lb aw i = 0) (hr : a.right = H.P (H.P aw ow) sl) :
    Specie.Machines.LockAuth.word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) 1018 = a.right := by
  have hh := F.hh
  obtain ⟨l1, r1, e1⟩ := flags_spend F j 1 (by omega) a ha hop
  have f4 : frOf (witOf s) wired (j * h + 1) 4374 = 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag74]; exact l1
  have f6 : frOf (witOf s) wired (j * h + 1) 4376 = 0 := by
    rw [Specie.Machines.CommitAtWitness.frOf_flag76]; exact r1
  have f5 : frOf (witOf s) wired (j * h + 1) 4375 = 0 := by
    rw [Specie.Machines.DigestRows.frOf_free _ _ _ _ (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]; exact e1
  funext i
  rcases i with ⟨i, hi⟩
  have := right_spend F j hj0 hjs hn a ha hop aw ow sl hc hz i hi
  have hrb := Specie.Machines.DigestRows.rightb_spend (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 1) f5 f4 f6 i hi
  rw [hr, F.hHP, F.hHP]
  show Specie.Machines.ColBuilder.col (1018 + i) (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub (j * h + 1) = _
  rw [hrb, this]
  simp [Specie.Gen.PubOfBlock.lb, hi]

/-- The leaf's left word is the spec's word, for every op kind past the coinbase. -/
theorem opword_seg (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs)
    (hn : b.coinbase.length ≤ j) (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a) :
    opWord (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) = Specie.Protocol.ExecLink.specWord a := by
  have hh := F.hh
  have h1 := F.h1
  have hop := Specie.Machines.RecFactsOf.hops_of H b j a ha
  have hj0 : 1 ≤ j := by omega
  have hd1 := Specie.Machines.SlotBits.seg_div h j 1 (by omega)
  have hD : ∀ r, frOf (witOf s) wired r 2954 = if ((fun k => decide (((segSpecsOf H b)[k]?.map (·.op)) = some 0)) (r / h)) = true then 1 else 0 := by
    intro r
    rw [Specie.Machines.DigestRows.frOf_free _ _ _ _ (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
    obtain ⟨hD', -⟩ := F.hp
    show (if s.pDEL r then (1 : Int) else 0) = _
    rw [hD']; simp [otOf]
  have htx : (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main (j * h + 1) 4373 = (a.txi : Int) := by
    have := Specie.Machines.TxiTrace.c4373_row (frOf (witOf s) wired) pub segs h n (fun k => decide (((segSpecsOf H b)[k]?.map (·.op)) = some 0)) (by omega) hD j 1 hjs (by omega)
    rw [Specie.Machines.TxiChain.cntS_eq_txi H b F.hv (by intro e; rw [e] at h1; simp at h1) j a ha] at this
    exact this
  have hpl := Specie.Machines.SlotBits.place_lanes s (segSpecsOf H b) h j b.coinbase.length a ha hh F.hp F.hbit F.hscb (by omega) hn F.h2
    hop (Specie.Machines.RecFactsOf.hcb1_of H b j a ha hn) (fun h' => Specie.Machines.RecFactsOf.hs35_of H b j a ha h') (fun _ _ => Specie.Machines.RecFactsOf.hcap_of H b F.hB h F.hh32 j a ha) 1 (by omega)
  have hlo : (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main (j * h + 1) 5389 = ((a.slot % 65536 : Nat) : Int) := by
    rw [main_col]
    rw [Specie.Machines.HbOf.col_unbuilt _ _ _ _ 5389 (by norm_num) (by decide +kernel)]
    rw [Specie.Machines.DigestRows.frOf_free _ _ _ _ (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
    rw [Specie.Machines.WitnessInput.at_5389]
    show s.dIDXLO_W (j * h + 1) = _
    rw [F.hloW]; exact hpl.1
  have hhi : (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub).main (j * h + 1) 5390 = ((a.slot / 65536 : Nat) : Int) := by
    rw [main_col]
    rw [Specie.Machines.HbOf.col_unbuilt _ _ _ _ 5390 (by norm_num) (by decide +kernel)]
    rw [Specie.Machines.DigestRows.frOf_free _ _ _ _ (by unfold Specie.Machines.BitsAtWitness.permGuards; omega)]
    rw [Specie.Machines.WitnessInput.at_5390]
    show s.dIDXHI_W (j * h + 1) = _
    rw [F.hhiW]; exact hpl.2
  have mem := List.mem_of_getElem? ha
  have ops : a ∈ Specie.Protocol.ExecLink.opSpecs H b := by
    unfold segSpecsOf at ha
    rw [List.getElem?_append_right (by simpa using hn)] at ha
    exact List.mem_of_getElem? ha
  have bound := Specie.Machines.LeafConversion.opSpecs_gross_lt (H := H)
    (fun r hr => (F.hB.release_gross r hr).2) a ops
  have zero : a.op ≠ 4 → a.gross = 0 := by
    intro no
    simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append, List.mem_map, List.mem_flatMap] at ops
    rcases ops with (⟨_, _, rfl⟩ | ⟨k, _, hk⟩) | ⟨_, _, rfl⟩
    · rfl
    · cases e : b.txs[k]? with
      | none => simp [e] at hk
      | some tx =>
        simp only [e, Specie.Protocol.ExecLink.txSpecs, List.mem_append, List.mem_map] at hk
        rcases hk with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | tail
        · rfl
        · rfl
        · cases kt : tx.kind <;> simp [kt] at tail <;> subst a <;> rfl
    · contradiction
  let pp := Specie.Machines.LayoutJoint.ppAll segs h n
  let fr := frOf (witOf s) wired
  have L : Specie.Layout.Layout segs h pp := Specie.Machines.LayoutJoint.layout_ppAll segs h n (by omega)
  have real : j*h < segs*h := Nat.mul_lt_mul_of_pos_right hjs (by omega)
  have start : pp (j*h) 0 = 1 := by rw [L.sc0, if_pos ⟨real, by simp⟩]
  have nextOff : pp (j*h+1) 0 = 0 := by
    rw [L.sc0, if_neg]
    intro cond
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < h)] at cond
    omega
  have endOff : pp (j*h) 3 = 0 := by
    rw [L.smlast, if_neg]; simp; omega
  obtain ⟨lo, hi⟩ := ReleaseLimbWitness.gross_start _ h (by omega) s wired pp pub F.gross_bits j a ha start zero bound
  have nextLo : ColBuilder.c6056 fr pp pub (j*h+1) = ((a.gross%65536 : Nat):Int) := by
    simp only [ColBuilder.c6056, nextOff, endOff, sub_zero, one_mul, zero_mul, zero_add]; exact lo
  have nextHi : ColBuilder.c6057 fr pp pub (j*h+1) = ((a.gross/65536 : Nat):Int) := by
    simp only [ColBuilder.c6057, nextOff, endOff, sub_zero, one_mul, zero_mul, zero_add]; exact hi
  exact Specie.Machines.DigestRows.opWord_eq_specWord _ _ a
    (Specie.Machines.DigestRows.opType_val T segs h n s wired (segSpecsOf H b) pub F.hp b.coinbase.length j hj0 (by omega) F.hscb hn F.h2 a ha hop)
    htx hlo hhi nextLo nextHi

open Specie.Gen.PubOfBlock in
/-- The leaf of a spend segment is its spec's leaf. -/
theorem leaf_spend (F : RecFacts H b T segs h n s wired pub rest) (j : Nat) (hjs : j < segs)
    (hn : b.coinbase.length ≤ j) (a : Specie.Protocol.ExecLink.OpSpec) (ha : (segSpecsOf H b)[j]? = some a) (hop : a.op ≤ 1)
    (aw ow sl : Specie.Machines.LockAuth.Word) (hc : (commitCoins H b)[j]? = some (some (aw, ow, sl)))
    (hz : ∀ i, 2 ≤ i → i < 12 → lb aw i = 0) (hr : a.right = H.P (H.P aw ow) sl) :
    PZ (opWord (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1))
      (Specie.Machines.LockAuth.word (traceOfFree T (frOf (witOf s) wired) (Specie.Machines.LayoutJoint.ppAll segs h n) pub) (j * h + 1) 1018)
      = Specie.Protocol.ExecLink.specLeaf H a := by
  have hj0 : 1 ≤ j := by have := F.h1; omega
  rw [opword_seg F j hjs hn a ha, word_right_spend F j hj0 hjs hn a ha hop aw ow sl hc hz hr]
  simp [Specie.Protocol.ExecLink.specLeaf, F.hHP]

end Specie.Machines.DigestSpend
