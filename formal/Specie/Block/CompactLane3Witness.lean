import Specie.Block.CompactLane3
import Specie.Machines.SegGrammar
import Specie.Machines.WitnessOf
import Specie.Machines.ConstructProbe
import Specie.Machines.LayoutJoint

/-!
Reads the lane-3 selectors of the compact layout from the wide block witness. The layout admits
inactive class segments and matrix padding after the last preprocessed segment. Proves that every
row of the block witness supplies the selectors, for any free witness data and permutation wiring,
and realizes a whole lane-3 row while preserving the original scalar assignment.
-/

namespace Specie.Block.CompactLane3Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Specie.Poseidon2 Specie.Gen.GenPermRaw Specie.Protocol Specie.Protocol.ExecLink
open Specie.Block.CompactLane3
open Specie.Machines.WitnessSel Specie.Machines.WitnessOf Specie.Gen.WitnessBool
open Specie.Machines.ColBuilder Specie.Machines.ConstructProbe Specie.Machines.LayoutJoint

/-- Bases of the twenty wide permutation windows, in ascending order. -/
def wideBases : List Nat :=
  [72, 287, 576, 791, 1078, 1305, 1544, 1774, 2001, 2228, 2443, 2672, 3001, 3216, 3459, 3733, 4158, 4393, 4609, 5551]

def wideColumn (j : Nat) : Nat := wideBases.foldl (fun c base => if base ≤ c then c + 215 else c) j

/-- The projection lists exactly the columns outside the wide permutation windows, in order. -/
theorem wideColumn_layout :
    (List.range 1903).map wideColumn =
      (List.range 6203).filter (fun j => !wideBases.any (fun base => base ≤ j && j < base + 215)) := by
  decide

def scalarRow (t : Specie.Trace.Trace) (n : Nat) : Nat → K :=
  fun j => if j < 1903 then (t.main n (wideColumn j) : K) else 0

def segment (k coins : Nat) : Option Nat → Segment
  | some 0 => .deletion
  | some 1 => if k = 0 then .firstCoinbase else if k = 1 ∧ 2 ≤ coins then .secondCoinbase else .output
  | some 2 => .matured
  | some 3 => .lock
  | some 4 => .release
  | some 5 => .register
  | _ => .inactive

private def version : Option Nat → Version
  | some 2 => .lock
  | some 3 => .register
  | _ => .spend

def bodyRow (b : Body Sig) (ss : List OpSpec) (segs h n : Nat) : CompactLane3.Row :=
  let k := n / h
  { segment := segment k b.coinbase.length (otOf ss h n)
    nextSegment := segment (k+1) b.coinbase.length ((ss[k+1]?).map (·.op))
    version := version (txVersionOf ss h b n)
    height := h
    pos := if n < segs*h then n % h else 0
    txEnd := lastNonTail ss k
    seedEnd := decide ((ss[k]?.map (·.txi)).getD 0 ≥ 1) && !(hasNextAt ss h n) }

private theorem cast_if (p : Prop) [Decidable p] :
    ((if p then 1 else 0 : Int) : K) = bit p := by classical by_cases hp : p <;> simp [bit, hp]

private theorem code_cases (o : Option Nat) :
    o = some 0 ∨ o = some 1 ∨ o = some 2 ∨ o = some 3 ∨ o = some 4 ∨ o = some 5 ∨
    (∀ k, k ≤ 5 → o ≠ some k) := by
  by_cases bounded : ∃ k, k ≤ 5 ∧ o = some k
  · obtain ⟨k,hk,rfl⟩ := bounded
    interval_cases k <;> simp
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (fun k hk eq => bounded ⟨k,hk,eq⟩))))))

private theorem fixed_bit (k l : Nat) (o : Option Nat)
    (first : k = 0 → o = some 1) (second : k = 1 ∧ 2 ≤ l → o = some 1) :
    (segment k l o = .firstCoinbase ↔ k = 0) ∧
    (segment k l o = .secondCoinbase ↔ k = 1 ∧ 2 ≤ l) := by
  cases o with
  | none => simp [segment] at *; tauto
  | some v =>
    cases v with
    | zero => simp [segment] at *; tauto
    | succ v =>
      cases v with
      | zero => by_cases a : k = 0 <;> by_cases b : k = 1 ∧ 2 ≤ l <;> simp [segment,a,b]
      | succ v =>
        cases v with
        | zero => simp_all [segment]
        | succ v =>
          cases v with
          | zero => simp_all [segment]
          | succ v =>
            cases v with
            | zero => simp_all [segment]
            | succ v => cases v <;> simp_all [segment]

private theorem flag_codes (k l : Nat) (o : Option Nat) :
    (segment k l o = .deletion ↔ o = some 0) ∧ (segment k l o = .lock ↔ o = some 3) ∧
    (segment k l o = .release ↔ o = some 4) ∧ (segment k l o = .register ↔ o = some 5) ∧
    (segment k l o ≠ .inactive ↔
      o = some 0 ∨ o = some 1 ∨ o = some 2 ∨ o = some 3 ∨ o = some 4 ∨ o = some 5) := by
  rcases code_cases o with e|e|e|e|e|e|e
  all_goals try (subst o; simp [segment]; done)
  · subst o; by_cases a : k = 0 <;> by_cases b : k = 1 ∧ 2 ≤ l <;> simp [segment,a,b]
  · have inactive : segment k l o = .inactive := by
      unfold segment; split <;> first | rfl | (exfalso; exact e _ (by decide) rfl)
    simp [inactive, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide),
      e 4 (by decide), e 5 (by decide)]

private theorem seed_eq (b : Body Sig) (ss : List OpSpec) (segs h n : Nat)
    (cb : ∀ a, ss[n/h]? = some a → a.op = 1 → 1 ≤ a.txi →
      n/h ≠ 0 ∧ ¬(n/h = 1 ∧ 2 ≤ b.coinbase.length)) :
    sloOf (fun i => decide (txVersionOf ss h b i = some 2))
          (fun i => decide (txVersionOf ss h b i = some 3)) ss h n = true ↔
      seedSegment (bodyRow b ss segs h n) := by
  cases e : ss[n/h]? with
  | none => simp [sloOf, seedSegment, bodyRow, otOf, e, segment]
  | some a =>
    have hv : version (txVersionOf ss h b n) = .spend ↔
        txVersionOf ss h b n ≠ some 2 ∧ txVersionOf ss h b n ≠ some 3 := by
      unfold version; split <;> simp_all
    simp only [sloOf,e,decide_eq_true_eq,decide_eq_false_iff_not,seedSegment,bodyRow,otOf,
      Option.map_some,Option.getD_some,Bool.and_eq_true,Bool.not_eq_true',hv]
    obtain ⟨_,l,_,g,_⟩ := flag_codes (n/h) b.coinbase.length (some a.op)
    simp only [l,g,Option.some.injEq]
    by_cases hop : a.op = 1
    · by_cases ht : 1 ≤ a.txi
      · obtain ⟨h0,h1⟩ := cb a e hop ht
        simp [hop, ht, segment, h0, h1, and_assoc]
      · simp [ht]
    · have hnot : segment (n/h) b.coinbase.length (some a.op) ≠ .output := by
        unfold segment; split <;> simp_all
      simp [hop,hnot]

/-- The only adjacent-segment comparison this adapter needs. -/
def TailOwnership (x : CompactLane3.Row) (ss : List OpSpec) (h n : Nat) : Prop :=
  (hostAt ss h n = true ↔ lockHost x ∨ regHost x)

open Specie.Machines.SegGrammar

private def Edge (v : Nat → Nat) (a b : OpSpec) : Prop :=
  (b.op = 3 ∨ b.op = 5) →
    a.op = 1 ∧ 1 ≤ a.txi ∧ (b.op = 3 → v a.txi = 2) ∧ (b.op = 5 → v a.txi = 3)

private def Chunk (v : Nat → Nat) (l : List OpSpec) : Prop :=
  List.IsChain (Edge v) l ∧ ∀ a ∈ l.head?, a.op ≠ 3 ∧ a.op ≠ 5

private theorem join_chunks (a : Chunk v xs) (b : Chunk v ys) : Chunk v (xs ++ ys) := by
  constructor
  · apply List.isChain_append.2
    exact ⟨a.1,b.1,fun _ _ y hy h => False.elim (h.elim (b.2 y hy).1 (b.2 y hy).2)⟩
  · intro y hy
    rcases head_append hy with h | ⟨_,h⟩
    · exact a.2 y h
    · exact b.2 y h

private theorem chunks_map (f : α → List OpSpec) (xs : List α)
    (hf : ∀ a ∈ xs, Chunk v (f a)) : Chunk v (xs.flatMap f) := by
  induction xs with
  | nil => simp [Chunk]
  | cons a xs ih =>
    exact join_chunks (hf a (by simp)) (ih (fun b hb => hf b (by simp [hb])))

private theorem ordinary_chunk (v : Nat → Nat) (f : α → OpSpec) (xs : List α)
    (h : ∀ a, (f a).op ≠ 3 ∧ (f a).op ≠ 5) : Chunk v (xs.map f) := by
  induction xs with
  | nil => simp [Chunk]
  | cons a xs ih => exact join_chunks (xs := [f a]) (by simp [Chunk,h]) ih

private theorem block_edges (H : Prim) (b : Body Sig) (hs : ∀ tx ∈ b.txs, TxShape tx) :
    List.IsChain (Edge (verOf b)) (segSpecsOf H b) := by
  have txs : Chunk (verOf b) (Tpart H b.txs) := by
    apply chunks_map
    intro k hk
    have e := List.getElem?_eq_getElem (List.mem_range.mp hk)
    have ht := hs _ (List.getElem_mem (l := b.txs) (List.mem_range.mp hk))
    rw [gk_of H b.txs k _ e]
    constructor
    · apply (chain_tx (verOf b) H (k+1) (by omega) _ ht (verOf_spec b k _ e)).imp
      intro a z g hz
      have ⟨_,same,positive⟩ := g.2.2.2.2.2.1 hz
      have version := g.2.2.2.2.2.2.2.1
      exact ⟨g.2.2.2.2.2.2.2.2.2 hz,positive,same ▸ version⟩
    · intro a ha
      have := (txSpecs_head H (k+1) _ ht a ha).1
      omega
  unfold segSpecsOf opSpecs
  suffices z : Chunk (verOf b) _ from z.1
  apply join_chunks
  · apply ordinary_chunk; simp
  · apply join_chunks
    · apply join_chunks
      · apply ordinary_chunk; simp
      · exact txs
    · apply ordinary_chunk; simp

theorem tailOwnership_of_body (H : Prim) (b : Body Sig) (hs : ∀ tx ∈ b.txs, TxShape tx)
    (segs h n : Nat) (hh : 0 < h) (hcb : 1 ≤ b.coinbase.length) :
    TailOwnership (bodyRow b (segSpecsOf H b) segs h n) (segSpecsOf H b) h n := by
  let ss := segSpecsOf H b
  let x := bodyRow b ss segs h n
  let k := n/h
  change hostAt ss h n = true ↔ lockHost x ∨ regHost x
  have host : hostAt ss h n = true ↔ (ss[k+1]?).map (·.op) = some 3 ∨
      (ss[k+1]?).map (·.op) = some 5 := by simp [hostAt,otOf,k,hh]
  obtain ⟨_,nl,_,nr,_⟩ := flag_codes (k+1) b.coinbase.length ((ss[k+1]?).map (·.op))
  change (x.nextSegment = .lock ↔ _) at nl
  change (x.nextSegment = .register ↔ _) at nr
  rw [host]
  constructor
  · intro tail
    cases ea : ss[k]? with
    | none =>
      have en : ss[k+1]? = none := List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp ea; omega)
      simp [en] at tail
    | some a =>
      cases ez : ss[k+1]? with
      | none => simp [ez] at tail
      | some z =>
        have hz : z.op = 3 ∨ z.op = 5 := by simpa [ez] using tail
        obtain ⟨ao,ap,vl,vr⟩ := adj_of_chain _ (block_edges H b hs) k a z ea ez hz
        have no0 : k ≠ 0 := by
          intro h0
          rw [h0] at ea
          have := segSpecsOf_cb0_txi H b hcb a ea
          omega
        have no2 : ¬(k = 1 ∧ 2 ≤ b.coinbase.length) := by
          rintro ⟨hk,cb⟩; rw [hk] at ea
          have := segSpecsOf_cb1_txi H b cb a ea
          omega
        have out : x.segment = .output := by
          change segment k b.coinbase.length ((ss[k]?).map (·.op)) = .output
          simp [ea,ao,segment,no0,no2]
        rcases hz with hz|hz
        · have hv := txVersion_dec H b h n 2 a ea
          have e : txVersionOf ss h b n = some 2 := by simpa [ss,ap,ao,vl hz] using hv
          exact Or.inl ⟨Or.inr out,by simp [x,bodyRow,e,version],nl.mpr (by simp [ez,hz])⟩
        · have hv := txVersion_dec H b h n 3 a ea
          have e : txVersionOf ss h b n = some 3 := by simpa [ss,ap,ao,vr hz] using hv
          exact Or.inr ⟨out,by simp [x,bodyRow,e,version],nr.mpr (by simp [ez,hz])⟩
  · rintro (hl|hr)
    · exact Or.inl (nl.mp hl.2.2)
    · exact Or.inr (nr.mp hr.2.2)

section
variable (H : Prim) (b : Body Sig) (h pl ld sel : Nat) (rest : SelData)
variable (wired : Nat → Nat → St) (pp : Nat → Nat → Int) (pub : Nat → Int)
private abbrev ss := segSpecsOf H b
private abbrev w := witOf (selDataOfBlock' H b h (ss H b) pl ld sel rest)
private abbrev fr := frOf (w H b h pl ld sel rest) wired
/-- Wide trace built from the same free assignment as the block completeness witness. -/
abbrev wideTrace (T : Nat) := traceOfFree T (fr H b h pl ld sel rest wired) pp pub

/-- Selector readback on every scheduled row, including inactive class segments. -/
theorem selectors_real (L : Specie.Layout.Layout segs h pp) (hh : 6 ≤ h)
    (hcb : 1 ≤ b.coinbase.length) (n T : Nat) (hn : n < segs*h)
    (tail : TailOwnership (bodyRow b (ss H b) segs h n) (ss H b) h n) :
    Selectors (scalarRow (wideTrace H b h pl ld sel rest wired pp pub T) n)
      (fun j => (pp n j : K)) (bodyRow b (ss H b) segs h n) := by
  classical
  let op := otOf (ss H b) h n
  let x := bodyRow b (ss H b) segs h n
  have pos : x.pos = n % h := by simp [x,bodyRow,hn]
  have first : n/h = 0 → op = some 1 := by
    intro hk
    cases hc : b.coinbase with
    | nil => simp [hc] at hcb
    | cons c cs =>
      have e := otOf_segSpecsOf_zero H b h c cs hc
      simpa [op,otOf,hk,ss] using e
  have second : n/h = 1 ∧ 2 ≤ b.coinbase.length → op = some 1 := by
    rintro ⟨hk,cb⟩
    have e := ot1_segSpecsOf H b h (by omega) cb
    simpa [op,otOf,hk,Nat.div_self (by omega : 0 < h),ss] using e
  obtain ⟨fst,snd⟩ := fixed_bit (n/h) b.coinbase.length op first second
  obtain ⟨del,lk,rel,reg,act⟩ := flag_codes (n/h) b.coinbase.length op
  change (x.segment = .firstCoinbase ↔ _) at fst
  change (x.segment = .secondCoinbase ↔ _) at snd
  change (x.segment = .deletion ↔ _) at del
  change (x.segment = .lock ↔ _) at lk
  change (x.segment = .release ↔ _) at rel
  change (x.segment = .register ↔ _) at reg
  change (x.segment ≠ .inactive ↔ _) at act
  have div0 : n/h = 0 ↔ n < h := Nat.div_eq_zero_iff_lt (by omega)
  have fsc : (pp n 6 : K) = bit (x.segment = .firstCoinbase) := by
    rw [L.scb, cast_if]; simp only [fst,div0]
  have sc1 : (pp n 1 : K) = bit (x.pos = 1) := by
    rw [L.sc1,cast_if]; simp [hn,pos]
  have cast_op (p : Prop) [Decidable p] :
      ((if decide p = true then (1:Int) else 0 : Int) : K) = bit p := by by_cases hp : p <;> simp [bit,hp]
  have hreg : (txVersionOf (ss H b) h b n = some 3) ↔ x.version = .register := by
    change _ ↔ version _ = .register
    unfold version; split <;> simp_all
  change Selectors _ _ x
  constructor
  · exact fsc
  · exact sc1
  · rw [L.scbc1_mul, Int.cast_mul, sc1, fsc]
    by_cases a : x.pos = 1 <;> simp [bit,a]
  · change (c4824 (fr H b h pl ld sel rest wired) pp pub n : K) = _
    rw [c4824,Int.cast_mul,sc1,fr,at_4608]
    change _ * ((if decide (n/h = 1 ∧ 2 ≤ b.coinbase.length) = true then (1:Int) else 0 : Int) : K) = _
    rw [cast_op, ← snd]
    by_cases a : x.pos = 1 <;> simp [bit,a]
  · change ((if decide _ = true then (1:Int) else 0 : Int) : K) = _
    rw [cast_op,act]
  · change ((if decide _ = true then (1:Int) else 0 : Int) : K) = _
    rw [cast_op,lk]
  · change ((if decide _ = true then (1:Int) else 0 : Int) : K) = _
    rw [cast_op,rel]
  · change ((if decide _ = true then (1:Int) else 0 : Int) : K) = _
    rw [cast_op,reg]
  · change (c4379 (fr H b h pl ld sel rest wired) pp pub n : K) = _
    apply extra_of_builder
    · rw [fr,at_5422]
      change (if hostAt (ss H b) h n = true then 1 else 0) = _
      change (hostAt (ss H b) h n = true ↔ lockHost x ∨ regHost x) at tail
      simp only [tail]
    · rw [fr,at_4380]
      change (if decide _ = true then 1 else 0) = _
      simp only [decide_eq_true_eq,hreg]
    · rw [L.p2]; simp [hn,pos,show 5 ≤ h by omega]
    · rw [L.p3]; simp [hn,pos,show 5 ≤ h by omega]
    · rw [L.p4]; simp [hn,pos,show 5 ≤ h by omega]
  · change (stxewAt (ss H b) h n : K) = _
    rw [stxewAt,cast_if]
    change bit _ = bit (lastNonTail _ _ = true ∧ x.pos + 1 = h)
    rw [pos]; congr 1; apply propext; constructor
    · rintro ⟨a,b⟩; exact ⟨b,by omega⟩
    · rintro ⟨a,b⟩; exact ⟨by omega,a⟩
  · change (c2956 (fr H b h pl ld sel rest wired) pp pub n : K) = _
    rw [c2956,Int.cast_mul,L.sc0,cast_if,fr,at_2954]
    change _ * ((if decide _ = true then (1:Int) else 0 : Int) : K) = _
    rw [cast_op,pos,del]
    by_cases a : n%h = 0 <;> simp [bit,hn,a,op,ss]
  · change ((if sloOf _ _ _ _ _ = true then (1:Int) else 0 : Int) : K) = _
    rw [cast_if]
    congr 1; apply propext; apply seed_eq
    intro a ha ho ht
    constructor
    · intro hk
      rw [hk] at ha
      have := segSpecsOf_cb0_txi H b hcb a ha
      omega
    · rintro ⟨hk,len⟩
      rw [hk] at ha
      have := segSpecsOf_cb1_txi H b len a ha
      omega
  · rw [L.lexp,cast_if]; simp [hn,x,bodyRow,and_comm]

/-- Past the preprocessed prefix every lane-3 request is idle. -/
theorem selectors_padding (L : Specie.Layout.Layout segs h pp) (hh : 6 ≤ h)
    (nonempty : 0 < segs) (fits : (ss H b).length ≤ segs) (n T : Nat) (hn : segs*h ≤ n) :
    Selectors (scalarRow (wideTrace H b h pl ld sel rest wired pp pub T) n)
      (fun j => (pp n j : K)) (bodyRow b (ss H b) segs h n) := by
  let ops := ss H b
  let x := bodyRow b ops segs h n
  have hp : 0 < h := by omega
  have hk : segs ≤ n/h := (Nat.le_div_iff_mul_le hp).mpr hn
  have e : ops[n/h]? = none := List.getElem?_eq_none (by change (ss H b).length ≤ _; omega)
  have off : ¬n < segs*h := by omega
  have later : ¬n < h := by
    have := Nat.mul_le_mul_right h nonempty; simp at this; omega
  have seg : x.segment = .inactive := by simp [x,bodyRow,otOf,e,segment]
  have pos : x.pos = 0 := by simp [x,bodyRow,off]
  have ot : otOf ops h n = none := by simp [otOf,e]
  have seed : ¬seedSegment x := by simp [seedSegment,seg]
  have tx : x.txEnd = false := by simp [x,bodyRow,lastNonTail,e]
  have extra : ¬wanted x .extra := by simp [wanted,lockHost,regHost,seg]
  have sc1 : pp n 1 = 0 := by simp [L.sc1,off]
  have sc0 : pp n 0 = 0 := by simp [L.sc0,off]
  have slf : c4379 (fr H b h pl ld sel rest wired) pp pub n = 0 := by
    simp [c4379,L.p2,L.p3,L.p4,off]
  change Selectors _ _ x
  constructor
  · simp [L.scb,later,seg,bit]
  · simp [sc1,pos,bit]
  · simp [L.scbc1,off,seg,bit]
  · change (c4824 (fr H b h pl ld sel rest wired) pp pub n : K) = _
    simp [c4824,sc1,seg,bit]
  · change ((if decide (otOf ops h n = some 0 ∨ otOf ops h n = some 1 ∨ otOf ops h n = some 2 ∨ otOf ops h n = some 3 ∨ otOf ops h n = some 4 ∨ otOf ops h n = some 5) = true then (1:Int) else 0 : Int) : K) = _
    simp [ot,seg,bit]
  · change ((if decide (otOf ops h n = some 3) = true then (1:Int) else 0 : Int) : K) = _
    simp [ot,seg,bit]
  · change ((if decide (otOf ops h n = some 4) = true then (1:Int) else 0 : Int) : K) = _
    simp [ot,seg,bit]
  · change ((if decide (otOf ops h n = some 5) = true then (1:Int) else 0 : Int) : K) = _
    simp [ot,seg,bit]
  · change (c4379 (fr H b h pl ld sel rest wired) pp pub n : K) = _
    simp [slf,extra,bit]
  · change (stxewAt ops h n : K) = _
    simp [stxewAt,lastNonTail,e,wanted,tx,bit]
  · change (c2956 (fr H b h pl ld sel rest wired) pp pub n : K) = _
    simp [c2956,sc0,seg,bit]
  · change ((if sloOf _ _ ops h n = true then (1:Int) else 0 : Int) : K) = _
    simp [sloOf,e,bit,seed]
  · simp [L.lexp,off,pos,bit]

/-- Every row of the block witness supplies the lane-3 selectors. -/
theorem selectors_of_block (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups n T : Nat) :
    let fixed := ppAll segs h groups
    Selectors (scalarRow (wideTrace H b h pl ld sel rest wired fixed pub T) n)
      (fun j => (fixed n j : K)) (bodyRow b (segSpecsOf H b) segs h n) := by
  have L := layout_ppAll segs h groups (by omega : 2 ≤ h)
  by_cases hn : n < segs*h
  · exact selectors_real H b h pl ld sel rest wired _ pub L hh hcb n T hn
      (tailOwnership_of_body H b hs segs h n (by omega) hcb)
  · have positive : 0 < segs := by
      have len : b.coinbase.length ≤ (segSpecsOf H b).length := by simp [segSpecsOf]
      omega
    exact selectors_padding H b h pl ld sel rest wired _ pub L hh positive fits n T (by omega)

/-- Realizes a whole lane-3 row from the block witness, keeping the scalar assignment. -/
theorem constructRow_of_block (hs : ∀ tx ∈ b.txs, TxShape tx) (hcb : 1 ≤ b.coinbase.length)
    (hh : 6 ≤ h) (fits : (segSpecsOf H b).length ≤ segs) (groups n T : Nat) (operands : Site → St) :
    let fixed := ppAll segs h groups
    let x := bodyRow b (segSpecsOf H b) segs h n
    let r := scalarRow (wideTrace H b h pl ld sel rest wired fixed pub T) n
    ∃ row : Nat → K, RequestGates row (fun j => (fixed n j : K)) ∧
      RawPermBlock row 2548 (fun j => row (3623 + j)) ∧
      (∀ i, row (flag i) = bit (wanted x i)) ∧
      (∀ i j, j < 24 → row (flag i) * (row (3623 + j) - operands i j) = 0) ∧
      ((∀ i, ¬wanted x i) → ∀ j, j < 24 → row (3623 + j) = 0) ∧
      (∀ j, ¬writtenColumns j → row j = r j) :=
  constructRow (selectors_of_block H b h pl ld sel rest wired pub hs hcb hh fits groups n T) hh operands

end
end Specie.Block.CompactLane3Witness
