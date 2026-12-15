import Specie.Block.TxCounts
import Specie.Machines.BridgeSuffix
import Specie.Machines.LayoutJoint

/-!
Proves that the three bridge-suffix AIR gates hold on the trace constructed from a block body.
The gates carry a sticky flag that becomes nonzero only after a lock or registration row and
constrain the rows that follow it. Given that the body places every non-version-1 transaction
after all version-1 ones, the gate equations follow from that transaction order and the actual
operation selectors of the constructed trace.
-/

namespace Specie.Block.BridgeSuffixRows

open Specie.Protocol Specie.Protocol.ExecLink Specie.Block.TxCounts Specie.Trace
open Specie.Machines.WitnessSel Specie.Gen.WitnessBool Specie.Machines.WitnessOf
open Specie.Machines.ColBuilder Specie.Machines.ConstructProbe Specie.Machines
open Specie.Extracted.BridgeSuffix

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private theorem seen {fr pp : Nat → ColBuilder.Row} {pub : ColBuilder.Row}
    (r : Nat) (active : c6054 fr pp pub r ≠ 0) :
    ∃ i < r, fr i 4374 + fr i 4376 ≠ 0 := by
  induction r with
  | zero => simp [c6054] at active
  | succ r ih =>
    by_cases tail : fr r 4374 + fr r 4376 = 0
    · have before : c6054 fr pp pub r ≠ 0 := by
        intro z
        simp [c6054, z, tail] at active
      obtain ⟨i, hi, h⟩ := ih before
      exact ⟨i, by omega, h⟩
    · exact ⟨r, by omega, tail⟩

private theorem tx_of_segment {Sig : Type} (H : Prim) (b : Body Sig) (q : Nat)
    (a : OpSpec) (loc : (segSpecsOf H b)[q]? = some a)
    (kind : a.op = 0 ∨ a.op = 3 ∨ a.op = 5) :
    ∃ k tx, b.txs[k]? = some tx ∧ a.txi = k+1 ∧
      ((a.op = 3 ∨ a.op = 5) → tx.kind.version ≠ 1) := by
  have mem := List.mem_of_getElem? loc
  rw [segSpecs_eq] at mem
  simp only [cbmat, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at mem
  rcases mem with ((⟨c, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨k, hk, ha⟩) | ⟨rel, _, rfl⟩
  · simp at kind
  · simp at kind
  · let tx := b.txs[k]
    have ht : b.txs[k]? = some tx := List.getElem?_eq_getElem hk
    refine ⟨k, tx, ht, blk_txi H b k a ha, ?_⟩
    intro bridge version
    cases kt : tx.kind with
    | spend =>
      rw [blk_parts H b k tx ht, kt] at ha
      simp only [List.append_nil, List.mem_append, List.mem_map] at ha
      rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at bridge
    | lock => simp [kt, Kind.version] at version
    | register => simp [kt, Kind.version] at version
  · simp at kind

private theorem gate_rows (T segs h : Nat) (fr pp : Nat → ColBuilder.Row) (pub : ColBuilder.Row)
    (L : Specie.Layout.Layout segs h pp)
    (order : ∀ i r, i < r → fr i 4374 + fr i 4376 ≠ 0 → fr r 2954 ≠ 0 →
      (1-fr r 4378)-fr r 4380 = 0) :
    Specie.Lift.SatAllModP (traceOfFree T fr pp pub) BridgeSuffix.gates := by
  have last01 (r : Nat) : pp r 3 = 0 ∨ pp r 3 = 1 := by
    rw [L.smlast]; split_ifs <;> simp
  intro g mem r hr
  simp only [BridgeSuffix.gates, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · change ((c2962 fr pp pub r * c6054 fr pp pub r) * ((1-fr r 4378)-fr r 4380)) % _ = 0
    by_cases noneYet : c6054 fr pp pub r = 0
    · simp [noneYet]
    by_cases del : fr r 2954 = 0
    · simp [c2962, del]
    obtain ⟨i, hi, tail⟩ := seen r noneYet
    rw [order i r hi tail del]; simp
  · change (Specie.Trace.trans T r * ((1-pp r 3) *
      (c6054 fr pp pub (nextRow T r) - c6054 fr pp pub r))) % _ = 0
    by_cases hi : r+1 < T
    · rw [trans_of_lt hi, nextRow_of_lt hi]; rcases last01 r with off | on <;> simp [c6054, *]
    · simp [Specie.Trace.trans, hi]
  · change (Specie.Trace.trans T r * (pp r 3 * (c6054 fr pp pub (nextRow T r) -
      ((c6054 fr pp pub r + (fr r 4374 + fr r 4376)) - c6054 fr pp pub r * (fr r 4374 + fr r 4376))))) % _ = 0
    by_cases hi : r+1 < T
    · rw [trans_of_lt hi, nextRow_of_lt hi]; rcases last01 r with off | on <;> simp [c6054, *]
    · simp [Specie.Trace.trans, hi]

/-- On the constructed trace the three bridge-suffix equations hold, from tx order and selectors. -/
theorem gates {Sig : Type} (H : Prim) (b : Body Sig) (T segs h n pl ld sel : Nat)
    (rest : SelData) (wired : Nat → Nat → Specie.Poseidon2.St) (pub : ColBuilder.Row)
    (ordered : ∀ (j k : Nat) (txj txk : Tx Sig), b.txs[j]? = some txj →
      b.txs[k]? = some txk → j < k → txj.kind.version ≠ 1 → txk.kind.version ≠ 1)
    (place : PlaceRec (segSpecsOf H b) h (selDataOfBlock' H b h (segSpecsOf H b) pl ld sel rest)) :
    Specie.Lift.SatAllModP
      (traceOfFree T (frOf (witOf (selDataOfBlock' H b h (segSpecsOf H b) pl ld sel rest)) wired)
        (LayoutJoint.ppAll segs h n) pub) BridgeSuffix.gates := by
  let ss := segSpecsOf H b
  let pp := LayoutJoint.ppAll segs h n
  let fr := frOf (witOf (selDataOfBlock' H b h ss pl ld sel rest)) wired
  have L := LayoutJoint.layout_ppAll segs h n (by have := place.h19; omega)
  apply gate_rows T segs h fr pp pub L
  intro i r before tail del
  dsimp only [fr] at tail del
  rw [WitnessOf.at_4374, WitnessOf.at_4376] at tail
  rw [WitnessOf.at_2954] at del
  change (if decide (otOf ss h i = some 3) then (1:Int) else 0) +
    (if decide (otOf ss h i = some 5) then 1 else 0) ≠ 0 at tail
  change (if decide (otOf ss h r = some 0) then (1:Int) else 0) ≠ 0 at del
  simp only [decide_eq_true_eq] at tail del
  have lookup (k : Nat) (op : Nat) (hk : otOf ss h k = some op) :
      ∃ a, ss[k/h]? = some a ∧ a.op = op := by
    unfold otOf at hk
    cases ha : ss[k/h]? with
    | none => simp [ha] at hk
    | some a => exact ⟨a, rfl, by simpa [ha] using hk⟩
  have oldOp : otOf ss h i = some 3 ∨ otOf ss h i = some 5 := by
    by_contra! no
    simp [no.1, no.2] at tail
  obtain ⟨a, ha, isBridge⟩ : ∃ a, ss[i/h]? = some a ∧ (a.op = 3 ∨ a.op = 5) := by
    rcases oldOp with o | o
    · obtain ⟨a, ha, h3⟩ := lookup _ _ o; exact ⟨a, ha, Or.inl h3⟩
    · obtain ⟨a, ha, h5⟩ := lookup _ _ o; exact ⟨a, ha, Or.inr h5⟩
  obtain ⟨d, hd, hop⟩ := lookup r 0 (by by_contra hn; simp [hn] at del)
  obtain ⟨j, tj, hj, ai, br⟩ := tx_of_segment H b _ a ha (Or.inr isBridge)
  obtain ⟨k, tk, hk, di, _⟩ := tx_of_segment H b _ d hd (Or.inl hop)
  obtain ⟨_, _, mono, _⟩ := place.seg
  have le := mono _ _ _ _ (Nat.div_le_div_right (Nat.le_of_lt before)) ha hd
  have bridgeK : tk.kind.version ≠ 1 := by
    rcases Nat.lt_or_ge j k with lt | ge
    · exact ordered j k tj tk hj hk lt (br isBridge)
    · have : j = k := by omega
      subst k
      rw [hj] at hk
      exact (Option.some.inj hk) ▸ br isBridge
  have ver : txVersionOf ss h b r = some tk.kind.version := by
    simp [txVersionOf, hd, di, hop, hk]
  have sel2 : fr r 4378 = (if txVersionOf ss h b r = some 2 then 1 else 0) := by
    dsimp only [fr]; rw [WitnessOf.at_4378]
    change (if decide _ then (1:Int) else 0) = _
    simp
  have sel3 : fr r 4380 = (if txVersionOf ss h b r = some 3 then 1 else 0) := by
    dsimp only [fr]; rw [WitnessOf.at_4380]
    change (if decide _ then (1:Int) else 0) = _
    simp
  rw [sel2, sel3]
  cases kt : tk.kind <;> simp [ver, kt, Kind.version] at bridgeK ⊢

end Specie.Block.BridgeSuffixRows
